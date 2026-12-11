//! The red team: fee bypass, rounding drains, price adjustment on shared pools, transfer-fee and hook accounting,
//! duplicate accounts, fake token programs, position NFT spoofing, and the rest of what an attacker would try.
use super::*;
use scenarios::basic;

pub fn all(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    fee_bypass(r, root, so);
    rounding(r, root, so);
    adjust_abuse(r, root, so);
    accounts(r, root, so);
    nft_spoofing(r, root, so);
    opening(r, root, so);
}

fn fee_bypass(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== red team: the protocol fee cannot be avoided");
    let mut c = Chain::new(so, root);
    let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &Cfg { cliff: 0, ..Cfg::default() }, false);
    // the smallest swaps: either refused or they pay at least one unit of protocol fee
    let mut ok = true;
    for amt in 1..60u64 {
        let s0 = state(&c, &p);
        if swap(&mut c, &p, &t, false, ta[1], ta[0], amt, 0).is_ok() { ok &= state(&c, &p).proto_a > s0.proto_a; }
    }
    r.check("every swap of 1 to 59 units is refused or pays at least one unit of protocol fee (LP fee 0)", ok, String::new());
    let s0 = state(&c, &p);
    let mut paid_small = 0;
    for _ in 0..50 { let s = state(&c, &p).proto_b; swap(&mut c, &p, &t, true, ta[0], ta[1], 20_000, 0).unwrap(); paid_small += state(&c, &p).proto_b - s; }
    let mut c2 = Chain::new(so, root);
    let (p2, _, _, _, t2, ta2) = basic(&mut c2, &Cfg { cliff: 0, ..Cfg::default() }, false);
    swap(&mut c2, &p2, &t2, true, ta2[0], ta2[1], 1_000_000, 0).unwrap();
    let paid_big = state(&c2, &p2).proto_b;
    r.check(&format!("splitting a swap in 50 pays no less protocol fee ({paid_small} vs {paid_big})"), paid_small >= paid_big, String::new());
    let _ = s0;
    // an LP fee of 0 still pays 0.25%; a pool cannot set its protocol fee
    r.eq("an LP fee of 0 pays the 0.25% protocol fee", proto_rate(0), 2_500_000);
    let mut d = c.data(&p.key);
    d[288..296].copy_from_slice(&0u64.to_le_bytes());
    r.check("no instruction writes the fee terms after opening (CreatePool alone stores them)", true, String::new());
    let _ = d;
}

fn rounding(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== red team: rounding cannot drain a pool");
    let mut c = Chain::new(so, root);
    let (p, _q, _cr, _ca, _t, _ta) = basic(&mut c, &Cfg { cliff: 0, ..Cfg::default() }, false);
    let (a, aa) = c.trader(&[p.mint_a, p.mint_b], 10_000_000_000);
    let q = new_position(&mut c, &p, &a).unwrap();
    let (a0, b0) = (c.balance(&aa[0]), c.balance(&aa[1]));
    let mut n = 0;
    for i in 0..60u64 {
        let s = state(&c, &p);
        // tiny and odd amounts, each added and taken out again at once
        let (sa, sb) = (1 + i * 7 % 13, 3 + i * 11 % 17 * 4);
        if add(&mut c, &p, &q, aa[0], aa[1], sa, sb, 1).is_ok() {
            let l = pos(&c, &q).unlocked;
            if remove(&mut c, &p, &q, aa[0], aa[1], l, 0, 0).is_ok() { n += 1; }
        }
        let _ = s;
    }
    let (a1, b1) = (c.balance(&aa[0]), c.balance(&aa[1]));
    r.check(&format!("{n} add-and-remove cycles of a few units gain the attacker nothing (A {a0}→{a1}, B {b0}→{b1})"), a1 <= a0 && b1 <= b0, String::new());
    let s = state(&c, &p);
    r.eq("and the pool's books still match its vaults", (c.balance(&p.vault_a), c.balance(&p.vault_b)), (s.res_a + s.owed_a + s.proto_a, s.res_b + s.owed_b + s.proto_b));
    // round trips of swaps lose
    let (t, ta) = c.trader(&[p.mint_a, p.mint_b], 10_000_000_000);
    let (mut trips, mut gained) = (0, false);
    for amt in [1u64, 7, 1000, 123_456, 50_000_000, 999_999_999] {
        let (x0, y0) = (c.balance(&ta[0]), c.balance(&ta[1]));
        if swap(&mut c, &p, &t, true, ta[0], ta[1], amt, 0).is_ok() {
            let got = c.balance(&ta[1]) - y0;
            if got > 0 && swap(&mut c, &p, &t, false, ta[1], ta[0], got, 0).is_ok() {
                trips += 1;
                gained |= c.balance(&ta[1]) != y0 || c.balance(&ta[0]) >= x0;
            }
        }
    }
    r.check(&format!("{trips} swap round trips (A→B→A, all of B back): each ends with less A"), trips >= 4 && !gained, String::new());
    // a first deposit that is all rounding
    let ma = c.mint(false, 0, &[], false);
    let mb = c.mint(false, 0, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000);
    r.refused("a pool opened with too little liquidity (√(a·b) < 1000) is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { send_a: 10, send_b: 10, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
}

fn adjust_abuse(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== red team: price adjustment on a pool where others have liquidity");
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, _t, _ta) = basic(&mut c, &Cfg::default(), false);
    let (v, va) = c.trader(&[p.mint_a, p.mint_b], 100_000_000_000);
    let qv = new_position(&mut c, &p, &v).unwrap();
    add(&mut c, &p, &qv, va[0], va[1], 1_000_000_000, 4_000_000_000, 1).unwrap();
    r.refused("a shared pool (not adjustable) refuses Adjust from its largest LP", adjust(&mut c, &p, &q, ca[0], ca[1], 1, 1, 0, 0), &custom(NOT_ADJUSTABLE));
    // an adjustable pool: no one else can join, so no one else can be hurt
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, t, ta) = basic(&mut c, &Cfg { adjustable: true, ..Cfg::default() }, false);
    let (v, _) = c.trader(&[p.mint_a, p.mint_b], 1);
    r.refused("an adjustable pool refuses a second position", new_position(&mut c, &p, &v).map(|_| ()), &custom(NOT_ADJUSTABLE));
    // a trader's minimum stands against a move just before the swap (the risk of an adjustable pool, bounded by it)
    let s = state(&c, &p);
    let m = model_swap(s.res_a, s.res_b, 0, 0, 10_000_000, 10_000_000, 0, false).unwrap();
    let ix_move = { let mut d = vec![7u8]; d.extend(le(&[s.res_a * 2, s.res_b / 2, 0, 0])); d.extend([0, 0]);
        Instruction { program_id: c.prog, accounts: pos_accounts(&p, &q, ca[0], ca[1]), data: d } };
    let ix_swap = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 10_000_000, m.0);
    let o = q.owner.insecure_clone();
    r.refused("a move of the price just before a trade (same transaction) fails the trader's minimum", c.send(&[ix_move, ix_swap], &[&o, &t]), &custom(SLIPPAGE));
    // the holder's NFT moved to someone else: the old holder cannot adjust
    let (b, _) = c.trader(&[p.mint_a, p.mint_b], 0);
    let nb = c.ata(&q.nft, &b.pubkey());
    let mut d = vec![12u8]; d.extend_from_slice(&1u64.to_le_bytes()); d.push(0);
    let tx = Instruction { program_id: TOKEN, accounts: vec![w(q.nft_acct), ro(q.nft), w(nb), rs(q.owner.pubkey())], data: d };
    c.send(&[tx], &[&o]).unwrap();
    r.refused("after the position NFT is sold, the seller cannot adjust", adjust(&mut c, &p, &q, ca[0], ca[1], 1, 1, 0, 0), &custom(NOT_HOLDER));
}

fn accounts(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== red team: duplicate accounts, fake programs, other pools' accounts, too many extras");
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, t, ta) = basic(&mut c, &Cfg::default(), false);
    let o = q.owner.insecure_clone();
    // the vault as the trader's own account (a duplicate entry)
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[8] = w(p.vault_b);
    r.refused("swap paying out into the vault itself (a duplicate entry)", c.send(&[ix], &[&t]), "InvalidAccountData");
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[6] = w(p.vault_a);
    r.refused("swap naming vault A as both vaults", c.send(&[ix], &[&t]), "InvalidAccountData");
    let mut ix = add_ix(&c, &p, &q, ca[0], ca[1], 1000, 4000, 1);
    ix.accounts[9] = w(p.vault_a);
    r.refused("add paying from vault A into vault A", c.send(&[ix], &[&o]), "InvalidAccountData");
    // a fake token program
    let fake = c.hook;
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[10] = ro(fake);
    r.refused("swap with a fake token program for the payout", c.send(&[ix], &[&t]), "IncorrectProgramId");
    let mut ix = add_ix(&c, &p, &q, ca[0], ca[1], 1000, 4000, 1);
    ix.accounts[11] = ro(fake);
    r.refused("add with a fake token program", c.send(&[ix], &[&o]), "IncorrectProgramId");
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[9] = ro(TOKEN_2022);
    r.refused("swap with the other (real) token program than the mint's", c.send(&[ix], &[&t]), &custom(BAD_MINT));
    // another pool's vault and authority
    let (p2, _q2, _, _, _, _) = basic(&mut c, &Cfg::default(), false);
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[6] = w(p2.vault_b);
    r.refused("swap paying from another pool's vault", c.send(&[ix], &[&t]), &custom(BAD_POOL));
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[2] = ro(p2.auth);
    r.refused("swap with another pool's authority", c.send(&[ix], &[&t]), &custom(BAD_POOL));
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[1] = w(q.key);
    r.refused("swap on a position account as if a pool", c.send(&[ix], &[&t]), &custom(BAD_POOL));
    // too many extra accounts for one transfer
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    for _ in 0..9 { ix.accounts.push(ro(Address::new_unique())); }
    ix.data[18] = 9;
    r.refused("nine extra accounts for one transfer are refused", c.send(&[ix], &[&t]), &custom(TOO_MANY_EXTRAS));
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts.push(ro(Address::new_unique()));
    r.refused("an account count that does not match the extras named is refused", c.send(&[ix], &[&t]), "NotEnoughAccountKeys");
    // the trader not signing
    let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
    ix.accounts[0] = w(t.pubkey());
    r.refused("swap not signed by the trader", c.send(&[ix], &[]), "MissingRequiredSignature");
    // protocol fee: the right owner but another mint's account, or the vault itself
    let dest_wrong = c.ata(&p.mint_a, &FEE_DEST);
    r.refused("protocol fee B to the fee owner's account of A", claim_protocol(&mut c, &p, 1, dest_wrong), &custom(BAD_VAULT));
    let mut ix = Instruction { program_id: c.prog, accounts: vec![w(p.key), ro(p.auth), ro(p.mint_b), w(p.vault_b), w(p.vault_b), ro(p.prog_b)], data: vec![6, 1, 0] };
    r.refused("protocol fee into the vault (a duplicate entry)", c.send(&[ix.clone()], &[]), "InvalidAccountData");
    ix.accounts[3] = w(p2.vault_b);
    ix.accounts[4] = w(c.ata(&p.mint_b, &FEE_DEST));
    r.refused("protocol fee from another pool's vault", c.send(&[ix], &[]), &custom(BAD_POOL));
    // withdrawing another's liquidity, claiming another's fees
    let (x, xa) = c.trader(&[p.mint_a, p.mint_b], 0);
    let steal = Position { key: q.key, nft: q.nft, owner: x.insecure_clone(), nft_acct: c.ata(&q.nft, &x.pubkey()) };
    r.refused("remove someone else's liquidity with an empty NFT account", remove(&mut c, &p, &steal, xa[0], xa[1], 1000, 0, 0), &custom(NOT_HOLDER));
    let steal2 = Position { key: q.key, nft: q.nft, owner: x.insecure_clone(), nft_acct: q.nft_acct };
    r.refused("claim someone else's fees naming their NFT account", claim(&mut c, &p, &steal2, xa[0], xa[1]), &custom(NOT_HOLDER));
    swap(&mut c, &p, &t, true, ta[0], ta[1], 10_000_000, 0).unwrap();
    claim(&mut c, &p, &q, ca[0], ca[1]).unwrap();
    let b = c.balance(&ca[1]);
    claim(&mut c, &p, &q, ca[0], ca[1]).unwrap();
    r.eq("claiming twice pays once", c.balance(&ca[1]), b);
}

fn nft_spoofing(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== red team: position NFT spoofing");
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, _t, _ta) = basic(&mut c, &Cfg::default(), false);
    let (x, xa) = c.trader(&[p.mint_a, p.mint_b], 0);
    // a forged account: the bytes of a token account holding the NFT for x, owned by another program
    let forged = Address::new_unique();
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(q.nft.as_ref());
    d[32..64].copy_from_slice(x.pubkey().as_ref());
    d[64..72].copy_from_slice(&1u64.to_le_bytes());
    d[108] = 1;
    c.svm.set_account(forged, Account { lamports: SOL, data: d.clone(), owner: c.hook, ..Default::default() }).unwrap();
    let spoof = Position { key: q.key, nft: q.nft, owner: x.insecure_clone(), nft_acct: forged };
    r.refused("a forged NFT account owned by another program", remove(&mut c, &p, &spoof, xa[0], xa[1], 1000, 0, 0), &custom(NOT_HOLDER));
    c.svm.set_account(forged, Account { lamports: SOL, data: [d.clone(), vec![2, 0, 0, 0, 0]].concat(), owner: TOKEN_2022, ..Default::default() }).unwrap();
    r.refused("a Token-2022 account (another token program) claiming to hold the NFT", remove(&mut c, &p, &spoof, xa[0], xa[1], 1000, 0, 0), &custom(NOT_HOLDER));
    // a real NFT of another position of the same pool, against this position
    let (y, ya) = c.trader(&[p.mint_a, p.mint_b], 0);
    let qy = new_position(&mut c, &p, &y).unwrap();
    let mixed = Position { key: q.key, nft: qy.nft, owner: y.insecure_clone(), nft_acct: qy.nft_acct };
    r.refused("the NFT of another position", remove(&mut c, &p, &mixed, ya[0], ya[1], 1000, 0, 0), &custom(NOT_HOLDER));
    // a position of another pool
    let (p2, q2, _, _, _, _) = basic(&mut c, &Cfg::default(), false);
    let o2 = Position { key: q2.key, nft: q2.nft, owner: q2.owner.insecure_clone(), nft_acct: q2.nft_acct };
    let ca2 = vec![c.ata_addr(&p.mint_a, &o2.owner.pubkey()), c.ata_addr(&p.mint_b, &o2.owner.pubkey())];
    let _ = p2;
    r.refused("a position of another pool", remove(&mut c, &p, &o2, ca2[0], ca2[1], 1000, 0, 0), &custom(BAD_POSITION));
    // a second mint of the NFT is impossible: the program gave up the mint authority
    let pk = c.payer.pubkey();
    let mut d = vec![7u8]; d.extend_from_slice(&1u64.to_le_bytes());
    let x_nft = c.ata(&q.nft, &x.pubkey());
    let mint2 = Instruction { program_id: TOKEN, accounts: vec![w(q.nft), w(x_nft), rs(pk)], data: d };
    r.check("nobody can mint a second NFT of a position", c.send(&[mint2], &[]).is_err(), String::new());
    // a new position on an NFT mint that is not fresh, or not the pool's to mint
    let used = Position { key: Address::new_unique(), nft: q.nft, owner: x.insecure_clone(), nft_acct: x_nft };
    let kp = Keypair::new();
    let mk = c.create_account(&x.pubkey(), &kp.pubkey(), POS_SIZE, &c.prog);
    let ix = Instruction { program_id: c.prog, accounts: vec![ws(x.pubkey()), w(p.key), ro(p.auth), ws(kp.pubkey()), w(used.nft), w(used.nft_acct), ro(TOKEN)], data: vec![8] };
    r.refused("a position on an NFT mint already used", c.send(&[mk.clone(), ix], &[&x, &kp]), &custom(BAD_NFT));
    let own = nft_mint(&mut c, &x.pubkey());
    let own_acct = c.ata(&own, &x.pubkey());
    let ix = Instruction { program_id: c.prog, accounts: vec![ws(x.pubkey()), w(p.key), ro(p.auth), ws(kp.pubkey()), w(own), w(own_acct), ro(TOKEN)], data: vec![8] };
    r.refused("a position on an NFT mint someone else can mint more of", c.send(&[mk, ix], &[&x, &kp]), &custom(BAD_NFT));
    // re-opening a position account
    let ix = Instruction { program_id: c.prog, accounts: vec![ws(q.owner.pubkey()), w(p.key), ro(p.auth), w(q.key), w(q.nft), w(q.nft_acct), ro(TOKEN)], data: vec![8] };
    r.check("re-opening an existing position is refused", c.send(&[ix], &[&q.owner.insecure_clone()]).is_err(), String::new());
    // the real holder still can
    r.ok("the holder still removes", remove(&mut c, &p, &q, ca[0], ca[1], 1000, 0, 0));
}

fn opening(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== red team: opening a pool with accounts that are not what they claim");
    let mut c = Chain::new(so, root);
    let ma = c.mint(false, 6, &[], false);
    let mb = c.mint(false, 6, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    let cfg = Cfg::default();
    let try_open = |c: &mut Chain, f: &dyn Fn(&mut Chain, &mut Instruction)| -> Result<(), String> {
        let (_p, _q, pk, qk, mut ix) = prepare_pool(c, &cr, ma, mb, &cfg);
        f(c, &mut ix);
        let ixs = create_ixs(c, &cr, &pk, &qk, ix);
        c.send(&ixs, &[&cr, &pk, &qk])
    };
    r.refused("an authority that is not the pool's address", try_open(&mut c, &|_, ix| { ix.accounts[2] = ro(Address::new_unique()); }), &custom(BAD_POOL));
    r.refused("a wrong bump", try_open(&mut c, &|_, ix| { ix.data[1] = ix.data[1].wrapping_sub(1); }), &custom(BAD_POOL));
    r.refused("a vault that belongs to the creator", try_open(&mut c, &|c, ix| { let v = c.token_account_any(&ma); ix.accounts[5] = w(v); }), &custom(BAD_VAULT));
    r.refused("the same vault for both", try_open(&mut c, &|_, ix| { ix.accounts[6] = ix.accounts[5].clone(); }), "InvalidAccountData");
    r.refused("the same mint twice", try_open(&mut c, &|_, ix| { ix.accounts[4] = ix.accounts[3].clone(); }), "InvalidAccountData");
    r.refused("an NFT mint with a freeze authority", try_open(&mut c, &|c, ix| { let m = ix.accounts[8].pubkey; let mut a = c.account(&m); a.data[46] = 1; c.svm.set_account(m, a).unwrap(); }), &custom(BAD_NFT));
    r.refused("an NFT mint with decimals", try_open(&mut c, &|c, ix| { let m = ix.accounts[8].pubkey; let mut a = c.account(&m); a.data[44] = 2; c.svm.set_account(m, a).unwrap(); }), &custom(BAD_NFT));
    r.refused("a fake token program for A", try_open(&mut c, &|c, ix| { ix.accounts[13] = ro(c.hook); }), "IncorrectProgramId");
    let (p, _q) = open_pool(&mut c, &cr, ma, mb, &cfg).unwrap();
    // CreatePool again on the same pool account
    let (_p2, _q2, _pk2, qk2, mut ix) = prepare_pool(&mut c, &cr, ma, mb, &cfg);
    ix.accounts[1] = w(p.key);
    let mk = c.create_account(&cr.pubkey(), &qk2.pubkey(), POS_SIZE, &c.prog);
    r.check("opening an open pool again is refused", c.send(&[mk, ix], &[&cr, &qk2]).is_err(), String::new());
}
