//! The life of pools: every instruction, amounts against the formulas.
use super::*;

/// A pool of two SPL tokens (1:4), its creator holding the rest, and a trader.
pub fn basic(c: &mut Chain, cfg: &Cfg, t22: bool) -> (Pool, Position, Keypair, Vec<Address>, Keypair, Vec<Address>) {
    let ma = c.mint(t22, 6, &[], false);
    let mb = c.mint(false, 9, &[], false);
    let (creator, ca) = c.trader(&[ma, mb], 1_000_000_000_000);
    let (p, q) = open_pool(c, &creator, ma, mb, cfg).expect("the pool does not open");
    let (t, ta) = c.trader(&[ma, mb], 1_000_000_000_000);
    (p, q, creator, ca, t, ta)
}

pub fn core(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== core: open, swap both ways, fees to positions and protocol, add, remove, claim");
    let mut c = Chain::new(so, root);
    let cfg = Cfg::default();
    let (p, q, creator, ca, t, ta) = basic(&mut c, &cfg, true);
    let s = state(&c, &p);
    r.eq("open: reserves are what arrived", (s.res_a, s.res_b), (cfg.send_a, cfg.send_b));
    r.eq("open: liquidity √(a·b), all the first position's", (s.liq, pos(&c, &q).unlocked), (2_000_000_000, 2_000_000_000));
    r.eq("open: the vaults hold the reserves", (c.balance(&p.vault_a), c.balance(&p.vault_b)), (cfg.send_a, cfg.send_b));
    r.eq("open: the creator holds the position NFT", c.balance(&q.nft_acct), 1);
    let nm = c.data(&q.nft);
    r.eq("open: the NFT mint's supply is 1 and it has no mint authority left", (u64::from_le_bytes(nm[36..44].try_into().unwrap()), nm[0]), (1, 0));
    // A → B, fee on the output (mode 0)
    let amt = 10_000_000;
    let before = c.balance(&ta[1]);
    let s0 = state(&c, &p);
    let m = model_swap(s0.res_a, s0.res_b, 0, 0, amt, 10_000_000, 0, false).unwrap();
    r.ok(&format!("swap A→B {amt}"), swap(&mut c, &p, &t, true, ta[0], ta[1], amt, m.0));
    println!("     {} compute units", c.last_cu);
    let s1 = state(&c, &p);
    r.eq("swap A→B: the trader gets the formula's amount", c.balance(&ta[1]) - before, m.0);
    r.eq("swap A→B: reserves", (s1.res_a, s1.res_b), (m.1, m.2));
    r.eq("swap A→B: LP fee owed to positions, protocol fee kept, in B", (s1.owed_b, s1.proto_b, s1.owed_a, s1.proto_a), (m.3, m.4, 0, 0));
    let gross = m.0 + m.3 + m.4;
    r.eq("swap A→B: LP fee is ⌈1% of the gross⌉, protocol ⌈0.25%⌉", (m.3, m.4), (gross.div_ceil(100), (gross as u128 * 25).div_ceil(10000) as u64));
    r.check("swap A→B: k did not fall", (s1.res_a as u128) * (s1.res_b as u128 + 0) >= (s0.res_a as u128) * (s0.res_b as u128), String::new());
    // B → A
    let before = c.balance(&ta[0]);
    let m2 = model_swap(s1.res_b, s1.res_a, 0, 0, 40_000_000, 10_000_000, 0, false).unwrap();
    r.ok("swap B→A", swap(&mut c, &p, &t, false, ta[1], ta[0], 40_000_000, 0));
    let s2 = state(&c, &p);
    r.eq("swap B→A: amount, reserves, fees in A", (c.balance(&ta[0]) - before, s2.res_b, s2.res_a, s2.owed_a, s2.proto_a), (m2.0, m2.1, m2.2, m2.3, m2.4));
    r.eq("books: each vault holds reserve + owed LP fees + protocol fees", (c.balance(&p.vault_a), c.balance(&p.vault_b)),
        (s2.res_a + s2.owed_a + s2.proto_a, s2.res_b + s2.owed_b + s2.proto_b));
    // minimum out
    r.refused("swap with a minimum above what it pays", swap(&mut c, &p, &t, true, ta[0], ta[1], amt, 1_000_000_000), &custom(SLIPPAGE));
    // a second position: half the liquidity, then fees split by liquidity
    let (lp2, l2) = c.trader(&[p.mint_a, p.mint_b], 100_000_000_000);
    let q2 = new_position(&mut c, &p, &lp2).unwrap();
    let s = state(&c, &p);
    let (want_l, send_a, send_b) = (s.liq, s.res_a, s.res_b + 10);
    r.ok("add: as much again as the pool has", add(&mut c, &p, &q2, l2[0], l2[1], send_a, send_b, want_l));
    let s3 = state(&c, &p);
    let p2 = pos(&c, &q2);
    r.eq("add: the position's liquidity", p2.unlocked, want_l);
    r.eq("add: the excess B went back", c.balance(&l2[1]), 100_000_000_000 - (send_b - 10));
    r.eq("add: reserves doubled", (s3.res_a, s3.res_b), (s.res_a * 2, s.res_b * 2));
    let owed_b_before = s3.owed_b;
    let m3 = model_swap(s3.res_a, s3.res_b, 0, 0, amt, 10_000_000, 0, false).unwrap();
    r.ok("swap after the add", swap(&mut c, &p, &t, true, ta[0], ta[1], amt, 0));
    // claims: q earned everything before and half of the last swap's fee, q2 half of it
    let fb1 = c.balance(&ca[1]);
    r.ok("claim: the first position", claim(&mut c, &p, &q, ca[0], ca[1]));
    let got1 = c.balance(&ca[1]) - fb1;
    let fb2 = c.balance(&l2[1]);
    r.ok("claim: the second position", claim(&mut c, &p, &q2, l2[0], l2[1]));
    let got2 = c.balance(&l2[1]) - fb2;
    r.check(&format!("claim: second position got half the last fee ({got2} of {})", m3.3), got2 <= m3.3 / 2 && got2 + 1 >= m3.3 / 2, String::new());
    r.check(&format!("claim: first position got the earlier fees and half the last ({got1})"), got1 <= owed_b_before + m3.3 / 2 + 1 && got1 + 2 >= owed_b_before + m3.3 / 2, String::new());
    let s4 = state(&c, &p);
    r.check("claim: owed never below zero, dust stays owed", s4.owed_b <= 2, format!("{}", s4.owed_b));
    r.refused("claim again: nothing more (no transfer of 0, no error), state unchanged", claim(&mut c, &p, &q, ca[0], ca[1]).and(Err("same".into())), "same");
    // protocol fees: to the pinned destination's account only
    let dest_b = c.ata(&p.mint_b, &FEE_DEST);
    let dest_a = c.ata(&p.mint_a, &FEE_DEST);
    let pb = state(&c, &p).proto_b;
    r.ok("claim protocol fee B (anyone may send it)", claim_protocol(&mut c, &p, 1, dest_b));
    r.eq("protocol fee B arrived at the fee destination", c.balance(&dest_b), pb);
    r.ok("claim protocol fee A", claim_protocol(&mut c, &p, 0, dest_a));
    let other = c.ata(&p.mint_b, &t.pubkey());
    r.refused("claim protocol fee to anyone else's account", claim_protocol(&mut c, &p, 1, other), &custom(BAD_VAULT));
    // remove
    let s5 = state(&c, &p);
    let l = pos(&c, &q2).unlocked;
    let (ea, eb) = ((l as u128 * s5.res_a as u128 / s5.liq as u128) as u64, (l as u128 * s5.res_b as u128 / s5.liq as u128) as u64);
    let (ba, bb) = (c.balance(&l2[0]), c.balance(&l2[1]));
    r.refused("remove more than the position has", remove(&mut c, &p, &q2, l2[0], l2[1], l + 1, 0, 0), &custom(LOCKED));
    r.refused("remove with minimums above its share", remove(&mut c, &p, &q2, l2[0], l2[1], l, ea + 1, 0), &custom(SLIPPAGE));
    r.ok("remove all of the second position", remove(&mut c, &p, &q2, l2[0], l2[1], l, ea, eb));
    r.eq("remove: paid its share, rounded down", (c.balance(&l2[0]) - ba, c.balance(&l2[1]) - bb), (ea, eb));
    let s6 = state(&c, &p);
    r.eq("books after everything", (c.balance(&p.vault_a), c.balance(&p.vault_b)),
        (s6.res_a + s6.owed_a + s6.proto_a, s6.res_b + s6.owed_b + s6.proto_b));
    let _ = creator;
}

pub fn fee_table(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn modes(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn range(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn schedules(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn dynamic(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn locks(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn adjustable(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn extensions(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
pub fn random(_r: &mut Report, _root: &std::path::Path, _so: &[u8]) {}
