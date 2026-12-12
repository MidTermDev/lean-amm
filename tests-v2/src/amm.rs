//! Lean AMM v2's instructions as a client builds them, its accounts as a client reads them, and the formulas the
//! amounts are checked against (written here again from DESIGN-v2.md, not from the Lean).
use super::*;

pub const POOL_SIZE: usize = 1024;
pub const POS_SIZE: usize = 320;
pub const DEN: u128 = 1_000_000_000;
// errors (LeanAmmV2/Program.lean, namespace E)
pub const BAD_POOL: u32 = 1;
pub const BAD_POSITION: u32 = 2;
pub const NOT_HOLDER: u32 = 3;
pub const BAD_PARAMS: u32 = 4;
pub const NOT_ACTIVE: u32 = 5;
pub const IMPAIRED: u32 = 6;
pub const SLIPPAGE: u32 = 7;
pub const LOCKED: u32 = 8;
pub const NOT_ADJUSTABLE: u32 = 9;
pub const TOO_MANY_EXTRAS: u32 = 10;
pub const BAD_MINT: u32 = 11;
pub const BAD_VAULT: u32 = 12;
pub const MATH: u32 = 13;
pub const BAD_NFT: u32 = 14;

/// A pool's terms (CreatePool's data).
#[derive(Clone, Debug)]
pub struct Cfg {
    pub adjustable: bool, pub by_time: bool, pub mode: u8, pub sched: u8, pub dynf: u8,
    pub cliff: u64, pub periods: u64, pub freq: u64, pub red: u64, pub act: u64,
    pub virt_a: u64, pub virt_b: u64, pub send_a: u64, pub send_b: u64,
    pub comp: u16, pub filter: u16, pub decay: u16, pub dred: u16, pub maxva: u32, pub vfc: u32,
}
impl Default for Cfg {
    fn default() -> Cfg {
        Cfg { adjustable: false, by_time: true, mode: 0, sched: 0, dynf: 0, cliff: 10_000_000, periods: 0, freq: 0, red: 0, act: 0,
            virt_a: 0, virt_b: 0, send_a: 1_000_000_000, send_b: 4_000_000_000, comp: 0, filter: 0, decay: 0, dred: 0, maxva: 0, vfc: 0 }
    }
}

pub struct Pool {
    pub key: Address, pub auth: Address, pub bump: u8,
    pub mint_a: Address, pub mint_b: Address, pub vault_a: Address, pub vault_b: Address,
    pub prog_a: Address, pub prog_b: Address,
    pub xa: Vec<AccountMeta>, pub xb: Vec<AccountMeta>,
}
pub struct Position { pub key: Address, pub nft: Address, pub owner: Keypair, pub nft_acct: Address }

/// The pool's numbers (its account's bytes).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct State {
    pub res_a: u64, pub res_b: u64, pub virt_a: u64, pub virt_b: u64, pub liq: u64, pub perm: u64,
    pub acc_a: u128, pub acc_b: u128, pub owed_a: u64, pub owed_b: u64, pub proto_a: u64, pub proto_b: u64,
    pub va: u64, pub risk_a: u32, pub risk_b: u32, pub positions: u64, pub adjustable: u8,
    /// who can move or stop each token: [delegate, freeze authority, hook program, pause authority], A then B
    pub who_a: [Address; 4], pub who_b: [Address; 4],
}
pub fn state(c: &Chain, p: &Pool) -> State {
    let d = c.data(&p.key);
    let u = |o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
    let u128_ = |o: usize| u(o) as u128 | (u(o + 8) as u128) << 64;
    let u32_ = |o: usize| u32::from_le_bytes(d[o..o + 4].try_into().unwrap());
    State { res_a: u(176), res_b: u(184), virt_a: u(192), virt_b: u(200), liq: u(208), perm: u(216), acc_a: u128_(224), acc_b: u128_(240),
        owed_a: u(256), owed_b: u(264), proto_a: u(272), proto_b: u(280), va: u(352), risk_a: u32_(376), risk_b: u32_(380), positions: u(384), adjustable: d[12],
        who_a: std::array::from_fn(|i| Address::try_from(&d[424 + 32 * i..456 + 32 * i]).unwrap()),
        who_b: std::array::from_fn(|i| Address::try_from(&d[552 + 32 * i..584 + 32 * i]).unwrap()) }
}
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Pos { pub unlocked: u64, pub perm: u64, pub vested: u64, pub pend_a: u64, pub pend_b: u64 }
pub fn pos(c: &Chain, q: &Position) -> Pos {
    let d = c.data(&q.key);
    let u = |o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
    Pos { unlocked: u(72), perm: u(80), vested: u(88), pend_a: u(176), pend_b: u(184) }
}

/// The protocol's share (carved out) of a pool fee rate (DESIGN-v2.md §2): half below 0.5%, 0.25% to 1%, then 0.25%
/// plus a tenth of the excess.
pub fn proto_rate(fee: u64) -> u64 { if fee < 5_000_000 { fee / 2 } else if fee <= 10_000_000 { 2_500_000 } else { 2_500_000 + (fee - 10_000_000) / 10 } }
pub fn ceil_div(a: u128, b: u128) -> u128 { a.div_ceil(b) }

/// A swap of `net_in` (what reached the vault) by the formulas: (paid out, new real in, new real out, LPs' fee, protocol
/// fee). The trader pays exactly ⌈amount·fee⌉; the protocol's ⌈amount·proto⌉ is carved out of it.
pub fn model_swap(res_in: u64, res_out: u64, virt_in: u64, virt_out: u64, net_in: u64, fee: u64, comp: u64, fee_on_input: bool) -> Option<(u64, u64, u64, u64, u64)> {
    let (ei, eo) = ((res_in + virt_in) as u128, (res_out + virt_out) as u128);
    let proto = proto_rate(fee) as u128;
    let (fee, n) = (fee as u128, net_in as u128);
    if fee_on_input {
        let (t, pf) = (ceil_div(n * fee, DEN), ceil_div(n * proto, DEN));
        if pf > t || t >= n { return None; }
        let x = n - t;
        let out = x * eo / (ei + x);
        if out == 0 || out >= res_out as u128 { return None; }
        let c = (t - pf) * comp as u128 / 10000;
        Some((out as u64, (res_in as u128 + x + c) as u64, res_out - out as u64, (t - pf - c) as u64, pf as u64))
    } else {
        let g = n * eo / (ei + n);
        if g == 0 || g >= res_out as u128 { return None; }
        let (t, pf) = (ceil_div(g * fee, DEN), ceil_div(g * proto, DEN));
        if pf > t || t >= g { return None; }
        let c = (t - pf) * comp as u128 / 10000;
        Some(((g - t) as u64, res_in + net_in, (res_out as u128 - g + c) as u64, (t - pf - c) as u64, pf as u64))
    }
}

/// An NFT mint for a position of the pool whose authority is `auth`: SPL Token, no supply, no decimals.
pub fn nft_mint(c: &mut Chain, auth: &Address) -> Address {
    let m = Address::new_unique();
    let mut d = vec![0u8; 82];
    d[0] = 1;
    d[4..36].copy_from_slice(auth.as_ref());
    d[45] = 1;
    c.svm.set_account(m, Account { lamports: SOL, data: d, owner: TOKEN, ..Default::default() }).unwrap();
    m
}

pub fn cfg_bytes(bump: u8, cfg: &Cfg, na: u8, nb: u8) -> Vec<u8> {
    let mut d = vec![0u8, bump, cfg.adjustable as u8 | (cfg.by_time as u8) << 1, cfg.mode, cfg.sched, cfg.dynf, na, nb];
    d.extend(le(&[cfg.cliff, cfg.periods, cfg.freq, cfg.red, cfg.act, cfg.virt_a, cfg.virt_b, cfg.send_a, cfg.send_b]));
    for x in [cfg.comp, cfg.filter, cfg.decay, cfg.dred] { d.extend_from_slice(&x.to_le_bytes()); }
    d.extend_from_slice(&cfg.maxva.to_le_bytes());
    d.extend_from_slice(&cfg.vfc.to_le_bytes());
    assert_eq!(d.len(), 96);
    d
}

/// Everything a CreatePool needs but the instruction itself: the pool and position accounts (program-owned, zero),
/// the authority's vaults, the NFT mint and the creator's NFT account. Returns them with the instruction.
pub fn prepare_pool(c: &mut Chain, creator: &Keypair, ma: Address, mb: Address, cfg: &Cfg) -> (Pool, Position, Keypair, Keypair, Instruction) {
    let pool_kp = Keypair::new();
    let pos_kp = Keypair::new();
    let key = pool_kp.pubkey();
    let (auth, bump) = Address::find_program_address(&[b"auth", key.as_ref()], &c.prog);
    let (va, vb) = (c.ata(&ma, &auth), c.ata(&mb, &auth));
    let nft = nft_mint(c, &auth);
    let nft_acct = c.ata(&nft, &creator.pubkey());
    let (ua, ub) = (c.ata_addr(&ma, &creator.pubkey()), c.ata_addr(&mb, &creator.pubkey()));
    let xa = if c.account(&ma).data.len() > 82 && has_hook(c, &ma) { c.hook_accounts(&ma) } else { vec![] };
    let xb = if c.account(&mb).data.len() > 82 && has_hook(c, &mb) { c.hook_accounts(&mb) } else { vec![] };
    let p = Pool { key, auth, bump, mint_a: ma, mint_b: mb, vault_a: va, vault_b: vb, prog_a: c.prog_of(&ma), prog_b: c.prog_of(&mb), xa, xb };
    let mut accounts = vec![ws(creator.pubkey()), ws(key), ro(auth), ro(ma), ro(mb), w(va), w(vb), ws(pos_kp.pubkey()), w(nft), w(nft_acct),
        w(ua), w(ub), ro(TOKEN), ro(p.prog_a), ro(p.prog_b)];
    accounts.extend(p.xa.clone());
    accounts.extend(p.xb.clone());
    let ix = Instruction { program_id: c.prog, accounts, data: cfg_bytes(bump, cfg, p.xa.len() as u8, p.xb.len() as u8) };
    let q = Position { key: pos_kp.pubkey(), nft, owner: creator.insecure_clone(), nft_acct };
    (p, q, pool_kp, pos_kp, ix)
}
pub fn has_hook(c: &Chain, mint: &Address) -> bool { tlv(&c.data(mint)).iter().any(|(t, _)| *t == 14) }
/// A Token-2022 mint's extensions: (type, offset of its value).
pub fn tlv(d: &[u8]) -> Vec<(u16, usize)> {
    let mut v = vec![];
    if d.len() <= 166 { return v; }
    let mut o = 166;
    while o + 4 <= d.len() {
        let t = u16::from_le_bytes([d[o], d[o + 1]]);
        let l = u16::from_le_bytes([d[o + 2], d[o + 3]]) as usize;
        if t == 0 { break; }
        v.push((t, o + 4));
        o += 4 + l;
    }
    v
}
pub fn create_ixs(c: &Chain, creator: &Keypair, pool_kp: &Keypair, pos_kp: &Keypair, ix: Instruction) -> Vec<Instruction> {
    vec![c.create_account(&creator.pubkey(), &pool_kp.pubkey(), POOL_SIZE, &c.prog), c.create_account(&creator.pubkey(), &pos_kp.pubkey(), POS_SIZE, &c.prog), ix]
}
/// A pool opened by `creator` (holding enough of both tokens).
pub fn open_pool(c: &mut Chain, creator: &Keypair, ma: Address, mb: Address, cfg: &Cfg) -> Result<(Pool, Position), String> {
    let (p, q, pk, qk, ix) = prepare_pool(c, creator, ma, mb, cfg);
    let ixs = create_ixs(c, creator, &pk, &qk, ix);
    c.send(&ixs, &[creator, &pk, &qk])?;
    Ok((p, q))
}

/// A second (or later) position of the pool for `owner`.
pub fn new_position(c: &mut Chain, p: &Pool, owner: &Keypair) -> Result<Position, String> {
    let kp = Keypair::new();
    let nft = nft_mint(c, &p.auth);
    let nft_acct = c.ata(&nft, &owner.pubkey());
    let ix = Instruction { program_id: c.prog, accounts: vec![ws(owner.pubkey()), w(p.key), ro(p.auth), ws(kp.pubkey()), w(nft), w(nft_acct), ro(TOKEN)], data: vec![8] };
    let mk = c.create_account(&owner.pubkey(), &kp.pubkey(), POS_SIZE, &c.prog);
    c.send(&[mk, ix], &[owner, &kp])?;
    Ok(Position { key: kp.pubkey(), nft, owner: owner.insecure_clone(), nft_acct })
}

/// The accounts of AddLiquidity / RemoveLiquidity / ClaimFees / Adjust for `q`'s owner, paying from / to `ua`, `ub`.
pub fn pos_accounts(p: &Pool, q: &Position, ua: Address, ub: Address) -> Vec<AccountMeta> {
    let mut a = vec![ws(q.owner.pubkey()), w(p.key), ro(p.auth), w(q.key), ro(q.nft_acct), ro(p.mint_a), ro(p.mint_b), w(p.vault_a), w(p.vault_b),
        w(ua), w(ub), ro(p.prog_a), ro(p.prog_b)];
    a.extend(p.xa.clone());
    a.extend(p.xb.clone());
    a
}
pub fn add_ix(c: &Chain, p: &Pool, q: &Position, ua: Address, ub: Address, send_a: u64, send_b: u64, min_l: u64) -> Instruction {
    let mut d = vec![1u8];
    d.extend(le(&[send_a, send_b, min_l]));
    d.extend([p.xa.len() as u8, p.xb.len() as u8]);
    Instruction { program_id: c.prog, accounts: pos_accounts(p, q, ua, ub), data: d }
}
pub fn add(c: &mut Chain, p: &Pool, q: &Position, ua: Address, ub: Address, send_a: u64, send_b: u64, min_l: u64) -> Result<(), String> {
    let ix = add_ix(c, p, q, ua, ub, send_a, send_b, min_l);
    let o = q.owner.insecure_clone();
    c.send(&[ix], &[&o])
}
pub fn remove(c: &mut Chain, p: &Pool, q: &Position, ua: Address, ub: Address, l: u64, min_a: u64, min_b: u64) -> Result<(), String> {
    let mut d = vec![2u8];
    d.extend(le(&[l, min_a, min_b]));
    d.extend([p.xa.len() as u8, p.xb.len() as u8]);
    let ix = Instruction { program_id: c.prog, accounts: pos_accounts(p, q, ua, ub), data: d };
    let o = q.owner.insecure_clone();
    c.send(&[ix], &[&o])
}
pub fn claim(c: &mut Chain, p: &Pool, q: &Position, ua: Address, ub: Address) -> Result<(), String> {
    let ix = Instruction { program_id: c.prog, accounts: pos_accounts(p, q, ua, ub), data: vec![4, p.xa.len() as u8, p.xb.len() as u8] };
    let o = q.owner.insecure_clone();
    c.send(&[ix], &[&o])
}
pub fn adjust(c: &mut Chain, p: &Pool, q: &Position, ua: Address, ub: Address, ra: u64, rb: u64, va: u64, vb: u64) -> Result<(), String> {
    let mut d = vec![7u8];
    d.extend(le(&[ra, rb, va, vb]));
    d.extend([p.xa.len() as u8, p.xb.len() as u8]);
    let ix = Instruction { program_id: c.prog, accounts: pos_accounts(p, q, ua, ub), data: d };
    let o = q.owner.insecure_clone();
    c.send(&[ix], &[&o])
}
/// Lock: `perm` for ever, and a vesting of `cliff_amt` at `cliff` then `per` each `freq` for `periods`.
pub fn lock(c: &mut Chain, p: &Pool, q: &Position, perm: u64, cliff_amt: u64, per: u64, periods: u64, cliff: u64, freq: u64) -> Result<(), String> {
    let mut d = vec![5u8];
    d.extend(le(&[perm, cliff_amt, per, periods, cliff, freq]));
    let ix = Instruction { program_id: c.prog, accounts: vec![ws(q.owner.pubkey()), w(p.key), w(q.key), ro(q.nft_acct)], data: d };
    let o = q.owner.insecure_clone();
    c.send(&[ix], &[&o])
}
pub fn swap_ix(c: &Chain, p: &Pool, user: &Address, a_to_b: bool, uin: Address, uout: Address, amount: u64, min_out: u64) -> Instruction {
    let (mi, mo, vi, vo, pi, po, xi, xo) = if a_to_b { (p.mint_a, p.mint_b, p.vault_a, p.vault_b, p.prog_a, p.prog_b, &p.xa, &p.xb) }
        else { (p.mint_b, p.mint_a, p.vault_b, p.vault_a, p.prog_b, p.prog_a, &p.xb, &p.xa) };
    let mut a = vec![ws(*user), w(p.key), ro(p.auth), ro(mi), ro(mo), w(vi), w(vo), w(uin), w(uout), ro(pi), ro(po)];
    a.extend(xi.clone());
    a.extend(xo.clone());
    let mut d = vec![3u8, if a_to_b { 0 } else { 1 }];
    d.extend(le(&[amount, min_out]));
    d.extend([xi.len() as u8, xo.len() as u8]);
    Instruction { program_id: c.prog, accounts: a, data: d }
}
pub fn swap(c: &mut Chain, p: &Pool, user: &Keypair, a_to_b: bool, uin: Address, uout: Address, amount: u64, min_out: u64) -> Result<(), String> {
    let ix = swap_ix(c, p, &user.pubkey(), a_to_b, uin, uout, amount, min_out);
    c.send(&[ix], &[user])
}
pub fn claim_protocol(c: &mut Chain, p: &Pool, side: u8, dest: Address) -> Result<(), String> {
    let (m, v, pr, x) = if side == 0 { (p.mint_a, p.vault_a, p.prog_a, &p.xa) } else { (p.mint_b, p.vault_b, p.prog_b, &p.xb) };
    let mut a = vec![w(p.key), ro(p.auth), ro(m), w(v), w(dest), ro(pr)];
    a.extend(x.clone());
    let ix = Instruction { program_id: c.prog, accounts: a, data: vec![6, side, x.len() as u8] };
    c.send(&[ix], &[])
}
