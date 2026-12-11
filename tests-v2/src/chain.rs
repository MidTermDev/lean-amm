//! The chain the tests run on: LiteSVM with the runtime features active on devnet and mainnet, the real SPL Token,
//! Token-2022 and associated token account programs, the build under test, the Lean test hook and Meteora DAMM v2 as
//! dumped from mainnet; helpers for mints (with any Token-2022 extension), token accounts and transactions.
use super::*;

pub const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const TOKEN_2022: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const SYSTEM: Address = address!("11111111111111111111111111111111");
pub const ATA: Address = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
pub const CB: Address = address!("ComputeBudget111111111111111111111111111111");
pub const DAMM: Address = address!("cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG");
pub const DAMM_AUTH: Address = address!("HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC");
pub const DAMM_EVENT: Address = address!("3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet");
/// The test build's protocol fee destination (scripts/keys-v2.mjs TEST).
pub const FEE_DEST: Address = address!("Fee1111111111111111111111111111111111111111");
pub const SOL: u64 = 1_000_000_000;

pub fn rent(len: usize) -> u64 { (128 + len as u64) * 6960 }
pub fn w(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
pub fn ro(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
pub fn ws(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
pub fn rs(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, true) }
pub fn le(v: &[u64]) -> Vec<u8> { v.iter().flat_map(|x| x.to_le_bytes()).collect() }
pub fn pda(seeds: &[&[u8]], prog: &Address) -> Address { Address::find_program_address(seeds, prog).0 }
pub fn budget() -> Vec<Instruction> {
    vec![Instruction { program_id: CB, accounts: vec![], data: [vec![2u8], 1_400_000u32.to_le_bytes().to_vec()].concat() }]
}

/// The Token-2022 extensions a test mint can have.
#[derive(Clone, Debug, PartialEq)]
pub enum Ext {
    /// basis points, maximum fee
    TransferFee(u16, u64),
    PermanentDelegate(Address),
    /// the hook program
    TransferHook(Address),
    DefaultFrozen,
    CloseAuthority,
    InterestBearing(i16),
    NonTransferable,
    Pausable,
    ScaledUi,
    Confidential,
    MetadataPointer,
}
impl Ext {
    /// (extension type, its length, its initializing instruction's data)
    pub fn init(&self, auth: &Address, mint: &Address) -> (u16, usize, Vec<u8>) {
        let a = auth.as_ref().to_vec();
        match self {
            Ext::TransferFee(bps, max) => (1, 108, [vec![26u8, 0, 1], a.clone(), vec![1], a, bps.to_le_bytes().to_vec(), max.to_le_bytes().to_vec()].concat()),
            Ext::PermanentDelegate(d) => (12, 32, [vec![35u8], d.as_ref().to_vec()].concat()),
            Ext::TransferHook(p) => (14, 64, [vec![36u8, 0], a, p.as_ref().to_vec()].concat()),
            Ext::DefaultFrozen => (6, 1, vec![28u8, 0, 2]),
            Ext::CloseAuthority => (3, 32, [vec![25u8, 1], a].concat()),
            Ext::InterestBearing(rate) => (10, 52, [vec![33u8, 0], a, rate.to_le_bytes().to_vec()].concat()),
            Ext::NonTransferable => (9, 0, vec![32u8]),
            Ext::Pausable => (26, 33, [vec![44u8, 0], a].concat()),
            Ext::ScaledUi => (25, 56, [vec![43u8, 0], a, 2.0f64.to_le_bytes().to_vec()].concat()),
            Ext::Confidential => (4, 65, [vec![27u8, 0], a, vec![1], vec![0; 32]].concat()),
            Ext::MetadataPointer => (18, 64, [vec![39u8, 0], a, mint.as_ref().to_vec()].concat()),
        }
    }
}

pub struct Chain {
    pub svm: LiteSVM,
    pub payer: Keypair,
    pub prog: Address,
    pub hook: Address,
    pub last_cu: u64,
}

impl Chain {
    pub fn new(so: &[u8], root: &std::path::Path) -> Chain {
        let mut fs = agave_feature_set::FeatureSet::default();
        for id in std::fs::read_to_string(root.join("tests-v2/features.txt")).expect("tests-v2/features.txt").lines() {
            fs.activate(&id.parse().unwrap(), 0);
        }
        let mut svm = LiteSVM::default().with_feature_set(fs).with_builtins().with_lamports(1_000_000 * SOL).with_sysvars()
            .with_feature_accounts().with_default_programs().with_sigverify(true).with_blockhash_check(true);
        let payer = Keypair::new();
        let prog = Address::new_unique();
        svm.add_program(prog, so).expect("the build does not load");
        let hook = Address::new_unique();
        svm.add_program(hook, &std::fs::read(root.join("build/test_hook.so")).expect("build/test_hook.so")).unwrap();
        if let Ok(d) = std::fs::read(root.join("tests-v2/fixtures/damm_v2.so")) { svm.add_program(DAMM, &d).unwrap(); }
        svm.set_account(payer.pubkey(), Account { lamports: 1_000_000 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        let mut c = Chain { svm, payer, prog, hook, last_cu: 0 };
        c.set_time(1_000_000);
        c
    }
    pub fn now(&self) -> u64 { self.svm.get_sysvar::<Clock>().unix_timestamp as u64 }
    pub fn slot(&self) -> u64 { self.svm.get_sysvar::<Clock>().slot }
    pub fn set_time(&mut self, t: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.unix_timestamp = t as i64;
        clock.slot += 1;
        self.svm.set_sysvar(&clock);
    }
    pub fn warp(&mut self, dt: u64) { let t = self.now(); self.set_time(t + dt) }
    pub fn warp_slots(&mut self, n: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.slot += n;
        self.svm.set_sysvar(&clock);
    }
    pub fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
        self.svm.expire_blockhash();
        let mut all_ixs = budget();
        all_ixs.extend_from_slice(ixs);
        let pk = self.payer.pubkey();
        let msg = Message::new(&all_ixs, Some(&pk));
        let need = &msg.account_keys[..msg.header.num_required_signatures as usize];
        let mut all: Vec<&Keypair> = vec![&self.payer];
        for s in signers { if need.contains(&s.pubkey()) && !all.iter().any(|k| k.pubkey() == s.pubkey()) { all.push(s) } }
        let tx = Transaction::new(&all, msg, self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) {
            Ok(m) => { self.last_cu = m.compute_units_consumed; Ok(()) }
            Err(e) => Err(if std::env::var("LOGS").is_ok() { format!("{:?} {:#?}", e.err, e.meta.logs) } else { format!("{:?}", e.err) }),
        }
    }
    pub fn account(&self, a: &Address) -> Account { self.svm.get_account(a).unwrap_or_default() }
    pub fn data(&self, a: &Address) -> Vec<u8> { self.account(a).data }
    pub fn u64_at(&self, a: &Address, o: usize) -> u64 {
        let d = self.data(a);
        if d.len() < o + 8 { 0 } else { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
    }
    pub fn balance(&self, a: &Address) -> u64 { self.u64_at(a, 64) }
    pub fn wallet(&mut self) -> Keypair {
        let k = Keypair::new();
        self.svm.set_account(k.pubkey(), Account { lamports: 1_000 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        k
    }
    pub fn create_account(&self, payer: &Address, to: &Address, len: usize, owner: &Address) -> Instruction {
        let mut d = vec![0u8; 4];
        d.extend_from_slice(&self.svm.minimum_balance_for_rent_exemption(len).to_le_bytes());
        d.extend_from_slice(&(len as u64).to_le_bytes());
        d.extend_from_slice(owner.as_ref());
        Instruction { program_id: SYSTEM, accounts: vec![ws(*payer), ws(*to)], data: d }
    }

    // ------------------------------------------------ tokens

    /// A mint of SPL Token (no extensions) or Token-2022 (with `exts`), mint and freeze authority the payer (a freeze
    /// authority only with `freeze`).
    pub fn mint(&mut self, t22: bool, dec: u8, exts: &[Ext], freeze: bool) -> Address {
        let pk = self.payer.pubkey();
        let mint = Address::new_unique();
        let prog = if t22 || !exts.is_empty() { TOKEN_2022 } else { TOKEN };
        let mut ixs = vec![];
        let mut len = if prog == TOKEN_2022 { 166 } else { 82 };
        for e in exts {
            let (_, l, d) = e.init(&pk, &mint);
            len += 4 + l;
            ixs.push(Instruction { program_id: prog, accounts: vec![w(mint)], data: d });
        }
        if prog == TOKEN_2022 && exts.is_empty() { len = 82; }
        self.svm.set_account(mint, Account { lamports: SOL, data: vec![0; len], owner: prog, ..Default::default() }).unwrap();
        let mut d = vec![20u8, dec];
        d.extend_from_slice(pk.as_ref());
        if freeze || exts.contains(&Ext::DefaultFrozen) { d.push(1); d.extend_from_slice(pk.as_ref()); } else { d.push(0); }
        ixs.push(Instruction { program_id: prog, accounts: vec![w(mint)], data: d });
        self.send(&ixs, &[]).expect("the mint is not made");
        mint
    }
    pub fn prog_of(&self, mint: &Address) -> Address { self.account(mint).owner }
    pub fn ata_addr(&self, mint: &Address, owner: &Address) -> Address {
        let prog = self.prog_of(mint);
        pda(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA)
    }
    /// The associated token account of `owner` for `mint` (thawed if the mint makes accounts frozen).
    pub fn ata(&mut self, mint: &Address, owner: &Address) -> Address {
        let prog = self.prog_of(mint);
        let a = self.ata_addr(mint, owner);
        let ix = Instruction { program_id: ATA, accounts: vec![ws(self.payer.pubkey()), w(a), ro(*owner), ro(*mint), ro(SYSTEM), ro(prog)], data: vec![1] };
        self.send(&[ix], &[]).expect("the associated token account is not made");
        if self.data(&a)[108] == 2 { self.thaw(mint, &a); }
        a
    }
    pub fn thaw(&mut self, mint: &Address, acct: &Address) {
        let prog = self.prog_of(mint);
        let pk = self.payer.pubkey();
        self.send(&[Instruction { program_id: prog, accounts: vec![w(*acct), ro(*mint), rs(pk)], data: vec![11] }], &[]).expect("thaw");
    }
    pub fn mint_to(&mut self, mint: &Address, to: &Address, amount: u64) {
        let prog = self.prog_of(mint);
        let mut d = vec![7u8];
        d.extend_from_slice(&amount.to_le_bytes());
        let pk = self.payer.pubkey();
        self.send(&[Instruction { program_id: prog, accounts: vec![w(*mint), w(*to), rs(pk)], data: d }], &[]).expect("mint_to");
    }
    /// A wallet with an associated account of each mint holding `amount`.
    pub fn trader(&mut self, mints: &[Address], amount: u64) -> (Keypair, Vec<Address>) {
        let k = self.wallet();
        let accts = mints.iter().map(|m| { let a = self.ata(m, &k.pubkey()); if amount > 0 { self.mint_to(m, &a, amount); } a }).collect();
        (k, accts)
    }
    /// The test hook's validation account for `mint` (listing one extra account, the counter, writable) and the
    /// counter (owned by the hook). Returns the extra accounts a transfer of `mint` needs.
    pub fn hook_accounts(&mut self, mint: &Address) -> Vec<AccountMeta> {
        use sha2::Digest;
        let val = pda(&[b"extra-account-metas", mint.as_ref()], &self.hook);
        let counter = pda(&[b"counter", mint.as_ref()], &self.hook);
        let mut d = sha2::Sha256::digest(b"spl-transfer-hook-interface:execute")[..8].to_vec();
        d.extend_from_slice(&(4u32 + 35).to_le_bytes());
        d.extend_from_slice(&1u32.to_le_bytes());
        d.push(0);
        d.extend_from_slice(counter.as_ref());
        d.extend_from_slice(&[0, 1]);
        self.svm.set_account(val, Account { lamports: SOL, data: d, owner: self.hook, ..Default::default() }).unwrap();
        if self.account(&counter).data.is_empty() {
            self.svm.set_account(counter, Account { lamports: SOL, data: vec![0; 16], owner: self.hook, ..Default::default() }).unwrap();
        }
        vec![w(counter), ro(self.hook), ro(val)]
    }
    pub fn hook_count(&self, mint: &Address) -> u64 { self.u64_at(&pda(&[b"counter", mint.as_ref()], &self.hook), 0) }
}

impl Chain {
    /// A token account of `mint` owned by a fresh wallet (not an associated one).
    pub fn token_account_any(&mut self, mint: &Address) -> Address {
        let owner = Address::new_unique();
        self.ata(mint, &owner)
    }
}
