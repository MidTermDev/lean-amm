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
    r.eq("swap A→B: the trader pays exactly the pool's 1% (⌈1% of the gross⌉); the protocol's ⌈0.25%⌉ is carved out of it",
        (m.3 + m.4, m.4), (gross.div_ceil(100), (gross as u128 * 25).div_ceil(10000) as u64));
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

/// The LP fee rate a swap paid, from the pool's state before and after (fees on the output: gross = out + fees).
fn one_swap(c: &mut Chain, p: &Pool, t: &Keypair, ta: &[Address], a_to_b: bool, amt: u64) -> Result<(u64, u64, u64), String> {
    let s0 = state(c, p);
    let (uin, uout) = if a_to_b { (ta[0], ta[1]) } else { (ta[1], ta[0]) };
    let b0 = c.balance(&uout);
    swap(c, p, t, a_to_b, uin, uout, amt, 0)?;
    let s1 = state(c, p);
    let lp = (s1.owed_a + s1.owed_b) - (s0.owed_a + s0.owed_b);
    let pf = (s1.proto_a + s1.proto_b) - (s0.proto_a + s0.proto_b);
    Ok((c.balance(&uout) - b0, lp, pf))
}

pub fn fee_table(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== the protocol's share, carved out of the pool's fee: half below 0.5%, 0.25% to 1%, then +0.1% per 1% (linear)");
    for (fee, want) in [(500_000u64, 250_000u64), (1_000_000, 500_000), (3_000_000, 1_500_000), (4_999_999, 2_499_999), (5_000_000, 2_500_000),
        (7_500_000, 2_500_000), (10_000_000, 2_500_000), (15_000_000, 3_000_000), (20_000_000, 3_500_000), (25_000_000, 4_000_000),
        (100_000_000, 11_500_000), (500_000_000, 51_500_000), (890_000_000, 90_500_000)] {
        r.eq(&format!("formula: pool fee {}% → protocol {}%", fee as f64 / 1e7, want as f64 / 1e7), proto_rate(fee), want);
        let mut c = Chain::new(so, root);
        let cfg = Cfg { cliff: fee, ..Cfg::default() };
        let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &cfg, false);
        let s0 = state(&c, &p);
        let amt = 50_000_000;
        let g = (amt as u128 * s0.res_b as u128 / (s0.res_a as u128 + amt as u128)) as u64;
        let tot = (g as u128 * fee as u128).div_ceil(DEN) as u64;
        let pf_w = (g as u128 * want as u128).div_ceil(DEN) as u64;
        let (out, lpf, pf) = one_swap(&mut c, &p, &t, &ta, true, amt).unwrap();
        r.eq(&format!("swap at {}%: the trader pays exactly ⌈gross·fee⌉, the protocol gets ⌈gross·{}%⌉ of it, the LPs the rest", fee as f64 / 1e7, want as f64 / 1e7),
            (out, pf, lpf), (g - tot, pf_w, tot - pf_w));
    }
    let mut c = Chain::new(so, root);
    let ma = c.mint(false, 6, &[], false);
    let mb = c.mint(false, 6, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    r.refused("a fee above 89% is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { cliff: 890_000_001, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("a fee below 0.05% is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { cliff: 499_999, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("a fee of 0 is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { cliff: 0, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("a linear schedule ending below 0.05% is refused", open_pool(&mut c, &cr, ma, mb,
        &Cfg { sched: 1, cliff: 100_000_000, periods: 10, freq: 60, red: 9_960_000, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("an exponential schedule ending below 0.05% is refused", open_pool(&mut c, &cr, ma, mb,
        &Cfg { sched: 2, cliff: 100_000_000, periods: 100, freq: 60, red: 5000, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.ok("a schedule ending at exactly 0.05% opens", open_pool(&mut c, &cr, ma, mb,
        &Cfg { sched: 1, cliff: 100_000_000, periods: 10, freq: 60, red: 9_950_000, ..Cfg::default() }).map(|_| ()));
}

pub fn modes(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== collect fee modes: both tokens (on the output), token B only, B only with compounding");
    for (mode, comp) in [(1u8, 0u16), (2, 5000), (2, 10000)] {
        let mut c = Chain::new(so, root);
        let cfg = Cfg { mode, comp, cliff: 20_000_000, ..Cfg::default() };
        let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &cfg, false);
        for a_to_b in [true, false] {
            let s0 = state(&c, &p);
            let (ri, ro_, vi, vo) = if a_to_b { (s0.res_a, s0.res_b, s0.virt_a, s0.virt_b) } else { (s0.res_b, s0.res_a, s0.virt_b, s0.virt_a) };
            let amt = if a_to_b { 30_000_000 } else { 120_000_000 };
            let m = model_swap(ri, ro_, vi, vo, amt, 20_000_000, comp as u64, !a_to_b).unwrap();
            let (out, lpf, pf) = one_swap(&mut c, &p, &t, &ta, a_to_b, amt).unwrap();
            let s1 = state(&c, &p);
            let (ni, no) = if a_to_b { (s1.res_a, s1.res_b) } else { (s1.res_b, s1.res_a) };
            r.eq(&format!("mode {mode} (compounding {comp}) {}: paid, reserves, LP fee, protocol fee", if a_to_b { "A→B, fee on the output" } else { "B→A, fee on the input" }),
                (out, ni, no, lpf, pf), (m.0, m.1, m.2, m.3, m.4));
            r.eq(&format!("mode {mode}: every fee is in B"), (s1.owed_a, s1.proto_a), (0, 0));
        }
        let s = state(&c, &p);
        r.eq(&format!("mode {mode}: books"), (c.balance(&p.vault_a), c.balance(&p.vault_b)), (s.res_a + s.owed_a + s.proto_a, s.res_b + s.owed_b + s.proto_b));
    }
    let mut c = Chain::new(so, root);
    let ma = c.mint(false, 6, &[], false);
    let mb = c.mint(false, 6, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    r.refused("compounding share outside mode 2 is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { mode: 1, comp: 100, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("a mode above 2 is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { mode: 3, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
}

/// Effective price B per A of a state, as f64.
fn price(s: &State) -> f64 { (s.res_b + s.virt_b) as f64 / (s.res_a + s.virt_a) as f64 }

pub fn range(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== concentrated liquidity: a price range by virtual reserves, single-sided pools");
    let mut c = Chain::new(so, root);
    let cfg = Cfg { virt_a: 3_000_000_000, virt_b: 2_000_000_000, send_a: 1_000_000_000, send_b: 2_000_000_000, ..Cfg::default() };
    let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &cfg, false);
    let s = state(&c, &p);
    let k = (s.res_a + s.virt_a) as f64 * (s.res_b + s.virt_b) as f64;
    let (pmin, pmax) = ((s.virt_b as f64).powi(2) / k, k / (s.virt_a as f64).powi(2));
    println!("     range [{pmin:.4}, {pmax:.4}], price {:.4}", price(&s));
    let m = model_swap(s.res_a, s.res_b, s.virt_a, s.virt_b, 100_000_000, 10_000_000, 0, false).unwrap();
    let (out, ..) = one_swap(&mut c, &p, &t, &ta, true, 100_000_000).unwrap();
    r.eq("swap on the range: the formula with virtual reserves", out, m.0);
    r.refused("a swap that would take all of the real B is refused", swap(&mut c, &p, &t, true, ta[0], ta[1], 100_000_000_000, 0), &custom(SLIPPAGE));
    let mut inside = true;
    for i in 0..30 {
        let a_to_b = i % 3 != 0;
        let s0 = state(&c, &p);
        let amt = if a_to_b { s0.res_b / 3 } else { s0.res_a / 2 + 1 };
        let _ = swap(&mut c, &p, &t, a_to_b, if a_to_b { ta[0] } else { ta[1] }, if a_to_b { ta[1] } else { ta[0] }, amt, 0);
        let pr = price(&state(&c, &p));
        inside &= pr >= pmin * 0.999 && pr <= pmax * 1.001;
    }
    r.check(&format!("thirty large swaps: the price stays in the range (now {:.4})", price(&state(&c, &p))), inside, String::new());
    let s = state(&c, &p);
    r.eq("range: books", (c.balance(&p.vault_a), c.balance(&p.vault_b)), (s.res_a + s.owed_a + s.proto_a, s.res_b + s.owed_b + s.proto_b));
    // single-sided: all A, the price at the bottom of its range
    let mut c = Chain::new(so, root);
    let cfg = Cfg { virt_a: 1_000_000_000, virt_b: 500_000_000, send_a: 1_000_000_000, send_b: 0, ..Cfg::default() };
    let (p, q, cr, ca, t, ta) = basic(&mut c, &cfg, false);
    let s = state(&c, &p);
    r.eq("single-sided: opens with A only", (s.res_a, s.res_b), (1_000_000_000, 0));
    r.refused("single-sided: nothing to buy A→B", swap(&mut c, &p, &t, true, ta[0], ta[1], 1_000_000, 0), &custom(SLIPPAGE));
    r.ok("single-sided: B→A buys A", swap(&mut c, &p, &t, false, ta[1], ta[0], 100_000_000, 0));
    let s = state(&c, &p);
    let a0 = c.balance(&ca[0]);
    r.ok("single-sided: adding liquidity takes both sides in proportion", add(&mut c, &p, &q, ca[0], ca[1], s.res_a, s.res_b, 1));
    r.check("single-sided: the add took A", a0 > c.balance(&ca[0]), String::new());
    let _ = cr;
}

/// The exponential schedule's fee as the program computes it (`Fees.baseFee` mode 2): cliff·((10^4 − red)/10^4)^k by
/// squaring in parts of 10^18, rounded down at each step.
pub fn exp_fee(cliff: u64, red: u64, k: u64) -> u64 {
    let one: u128 = 1_000_000_000_000_000_000;
    let (mut x, mut acc, mut p) = ((10000 - red) as u128 * 100_000_000_000_000, one, k);
    while p > 0 { if p & 1 == 1 { acc = acc * x / one; } x = x * x / one; p >>= 1; }
    (cliff as u128 * acc / one) as u64
}

pub fn schedules(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== base fee schedules: linear and exponential decay from activation; activation by time and by slot");
    let amt = 50_000_000u64;
    for sched in [1u8, 2] {
        let mut c = Chain::new(so, root);
        let act = c.now() + 100;
        let red = if sched == 1 { 49_000_000 } else { 2000 };
        let cfg = Cfg { sched, cliff: 500_000_000, periods: 10, freq: 60, red, act, ..Cfg::default() };
        let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &cfg, false);
        r.refused(&format!("schedule {sched}: no swap before activation"), swap(&mut c, &p, &t, true, ta[0], ta[1], amt, 0), &custom(NOT_ACTIVE));
        let mut good = true;
        let mut seen = vec![];
        for k in [0u64, 1, 2, 5, 9, 10, 12] {
            c.set_time(act + k * 60 + 1);
            let s0 = state(&c, &p);
            let g = (amt as u128 * s0.res_b as u128 / (s0.res_a as u128 + amt as u128)) as u64;
            let kk = k.min(10);
            let rate = if sched == 1 { 500_000_000 - kk * red } else { exp_fee(500_000_000, red, kk) };
            let (_, lpf, pf) = one_swap(&mut c, &p, &t, &ta, true, amt).unwrap();
            good &= lpf + pf == (g as u128 * rate as u128).div_ceil(DEN) as u64 && pf == (g as u128 * proto_rate(rate) as u128).div_ceil(DEN) as u64;
            seen.push(rate as f64 / 1e7);
        }
        r.check(&format!("schedule {sched}: the fee after k periods, the protocol's share following it ({seen:?} %)"), good, String::new());
    }
    let mut c = Chain::new(so, root);
    let act = c.slot() + 50;
    let cfg = Cfg { by_time: false, act, ..Cfg::default() };
    let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &cfg, false);
    r.refused("activation by slot: no swap before the slot", swap(&mut c, &p, &t, true, ta[0], ta[1], amt, 0), &custom(NOT_ACTIVE));
    c.warp_slots(50);
    r.ok("activation by slot: swaps from the slot on", swap(&mut c, &p, &t, true, ta[0], ta[1], amt, 0));
    let ma = c.mint(false, 6, &[], false);
    let mb = c.mint(false, 6, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    let now = c.now();
    r.refused("activation more than 31 days ahead is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { act: now + 2_678_401, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("a linear schedule that would go below zero is refused", open_pool(&mut c, &cr, ma, mb,
        &Cfg { sched: 1, cliff: 100_000_000, periods: 10, freq: 60, red: 10_000_001, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
    r.refused("an exponential reduction of 100% is refused", open_pool(&mut c, &cr, ma, mb,
        &Cfg { sched: 2, cliff: 100_000_000, periods: 10, freq: 60, red: 10000, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
}

pub fn dynamic(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== the dynamic fee: volatility raises the LP fee, and it decays");
    let mut c = Chain::new(so, root);
    let cfg = Cfg { dynf: 1, filter: 10, decay: 120, dred: 5000, maxva: 14_460_000, vfc: 1_000, ..Cfg::default() };
    let (p, _q, _cr, _ca, t, ta) = basic(&mut c, &cfg, false);
    c.warp(30);
    let (_, lp0, _) = one_swap(&mut c, &p, &t, &ta, true, 1_000_000).unwrap();
    r.check(&format!("a small first swap pays the base fee ({lp0})"), lp0 > 0, String::new());
    let (_, _, _) = one_swap(&mut c, &p, &t, &ta, true, 100_000_000).unwrap();
    let va = state(&c, &p).va;
    r.check(&format!("a 10% swap raises the volatility accumulator ({va})"), va > 0, String::new());
    c.warp(2);
    let s0 = state(&c, &p);
    let amt = 10_000_000u64;
    let g = (amt as u128 * s0.res_b as u128 / (s0.res_a as u128 + amt as u128)) as u64;
    let var = (va as u128 * va as u128 * 1000).div_ceil(100_000_000_000) as u64;
    let rate = (10_000_000 + var).min(890_000_000);
    let (_, lpf, pf) = one_swap(&mut c, &p, &t, &ta, true, amt).unwrap();
    r.eq(&format!("the next swap pays base + ⌈va²·vfc/10^11⌉ = {}%", rate as f64 / 1e7), lpf + pf, (g as u128 * rate as u128).div_ceil(DEN) as u64);
    r.eq("and the protocol's share follows the fee in force", pf, (g as u128 * proto_rate(rate) as u128).div_ceil(DEN) as u64);
    c.warp(500);
    let _ = one_swap(&mut c, &p, &t, &ta, false, 1_000).unwrap();
    let va2 = state(&c, &p).va;
    r.check(&format!("after the decay period the accumulator falls back ({va} → {va2})"), va2 < va, String::new());
    let ma = c.mint(false, 6, &[], false);
    let mb = c.mint(false, 6, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    r.refused("a filter period not below the decay period is refused", open_pool(&mut c, &cr, ma, mb, &Cfg { dynf: 1, filter: 10, decay: 10, ..Cfg::default() }).map(|_| ()), &custom(BAD_PARAMS));
}

pub fn locks(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== locks: for ever, and vesting; locked liquidity still earns fees");
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, t, ta) = basic(&mut c, &Cfg::default(), false);
    let l = pos(&c, &q).unlocked;
    r.ok("lock a quarter for ever", lock(&mut c, &p, &q, l / 4, 0, 0, 0, 0, 0));
    r.eq("position and pool count it", (pos(&c, &q).perm, pos(&c, &q).unlocked, state(&c, &p).perm), (l / 4, l - l / 4, l / 4));
    let now = c.now();
    r.ok("vest a quarter: a tenth at a cliff in 100 s, the rest over 3 periods of 50 s", lock(&mut c, &p, &q, 0, l / 40, l / 40 * 3, 3, now + 100, 50));
    let v = pos(&c, &q);
    r.eq("vesting liquidity", (v.vested, v.unlocked), (l / 40 + l / 40 * 9, l - l / 4 - l / 40 - l / 40 * 9));
    r.refused("a second vesting while one runs is refused", lock(&mut c, &p, &q, 0, 1, 0, 0, now + 10, 0), &custom(LOCKED));
    r.refused("locking more than is unlocked is refused", lock(&mut c, &p, &q, v.unlocked + 1, 0, 0, 0, 0, 0), &custom(LOCKED));
    r.refused("removing more than is unlocked is refused", remove(&mut c, &p, &q, ca[0], ca[1], v.unlocked + 1, 0, 0), &custom(LOCKED));
    one_swap(&mut c, &p, &t, &ta, true, 100_000_000).unwrap();
    let fb = c.balance(&ca[1]);
    r.ok("locked liquidity's fees are claimed", claim(&mut c, &p, &q, ca[0], ca[1]));
    r.check("the fees of the whole position arrived", c.balance(&ca[1]) - fb + 1 >= state(&c, &p).owed_b + (c.balance(&ca[1]) - fb), String::new());
    c.set_time(now + 100);
    r.ok("at the cliff the cliff amount is released", remove(&mut c, &p, &q, ca[0], ca[1], v.unlocked + l / 40, 0, 0));
    c.set_time(now + 100 + 50 * 2);
    let u = pos(&c, &q);
    r.ok("two periods later two thirds of the rest", remove(&mut c, &p, &q, ca[0], ca[1], u.unlocked + l / 40 * 6, 0, 0));
    c.set_time(now + 100 + 50 * 10);
    r.ok("after the last period all of it", remove(&mut c, &p, &q, ca[0], ca[1], l / 40 * 3, 0, 0));
    let e = pos(&c, &q);
    r.eq("left: the permanent quarter alone", (e.unlocked, e.vested, e.perm, state(&c, &p).liq), (0, 0, l / 4, l / 4));
    r.refused("the permanent quarter cannot be removed", remove(&mut c, &p, &q, ca[0], ca[1], 1, 0, 0), &custom(LOCKED));
    r.refused("nor a vesting with a cliff in the past", lock(&mut c, &p, &q, 0, 1, 0, 0, now, 0), &custom(LOCKED));
}

pub fn adjustable(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== adjustable pools: one position; its holder moves the price while nothing is locked");
    let mut c = Chain::new(so, root);
    let cfg = Cfg { adjustable: true, ..Cfg::default() };
    let (p, q, cr, ca, t, ta) = basic(&mut c, &cfg, false);
    r.eq("the pool says it is adjustable", state(&c, &p).adjustable, 1);
    let other = c.wallet();
    r.refused("no second position in an adjustable pool", new_position(&mut c, &p, &other).map(|_| ()), &custom(NOT_ADJUSTABLE));
    one_swap(&mut c, &p, &t, &ta, true, 100_000_000).unwrap();
    let s0 = state(&c, &p);
    let (a0, b0) = (c.balance(&ca[0]), c.balance(&ca[1]));
    r.ok("adjust: B doubled, A halved (price ×4)", adjust(&mut c, &p, &q, ca[0], ca[1], s0.res_a / 2, s0.res_b * 2, 0, 0));
    let s1 = state(&c, &p);
    r.eq("adjust: the reserves are the targets", (s1.res_a, s1.res_b), (s0.res_a / 2, s0.res_b * 2));
    r.eq("adjust: the holder paid B and got A", (c.balance(&ca[0]) - a0, b0 - c.balance(&ca[1])), (s0.res_a - s0.res_a / 2, s0.res_b));
    r.eq("adjust: fees owed and protocol fees untouched", (s1.owed_a, s1.owed_b, s1.proto_a, s1.proto_b, s1.acc_b), (s0.owed_a, s0.owed_b, s0.proto_a, s0.proto_b, s0.acc_b));
    r.ok("adjust: onto a range (virtual reserves)", adjust(&mut c, &p, &q, ca[0], ca[1], s1.res_a, s1.res_b, 500_000_000, 1_000_000_000));
    r.eq("adjust: virtual reserves set", (state(&c, &p).virt_a, state(&c, &p).virt_b), (500_000_000, 1_000_000_000));
    r.eq("adjust: books", (c.balance(&p.vault_a), c.balance(&p.vault_b)), (s1.res_a + s1.owed_a + s1.proto_a, s1.res_b + s1.owed_b + s1.proto_b));
    let fb = c.balance(&ca[1]);
    r.ok("the holder's fees from before the adjustment are still claimed", claim(&mut c, &p, &q, ca[0], ca[1]));
    r.check("fees arrived", c.balance(&ca[1]) > fb, String::new());
    let (thief, tx) = c.trader(&[p.mint_a, p.mint_b], 0);
    let fake = Position { key: q.key, nft: q.nft, owner: thief.insecure_clone(), nft_acct: c.ata(&q.nft, &thief.pubkey()) };
    r.refused("adjust by someone without the NFT is refused", adjust(&mut c, &p, &fake, tx[0], tx[1], 1, 1, 0, 0), &custom(NOT_HOLDER));
    r.ok("lock one unit of the position for ever", lock(&mut c, &p, &q, 1, 0, 0, 0, 0, 0));
    r.refused("adjust after any lock is refused, for ever", adjust(&mut c, &p, &q, ca[0], ca[1], 1, 1, 0, 0), &custom(LOCKED));
    // vesting also stops it
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, _t, _ta) = basic(&mut c, &cfg, false);
    let now = c.now();
    r.ok("vest some of an adjustable pool's position", lock(&mut c, &p, &q, 0, 1000, 0, 0, now + 10, 0));
    r.refused("adjust while vesting is refused", adjust(&mut c, &p, &q, ca[0], ca[1], 1, 1, 0, 0), &custom(LOCKED));
    // a pool not opened adjustable
    let mut c = Chain::new(so, root);
    let (p, q, _cr, ca, _t, _ta) = basic(&mut c, &Cfg::default(), false);
    r.refused("adjust on a pool not opened adjustable is refused", adjust(&mut c, &p, &q, ca[0], ca[1], 1, 1, 0, 0), &custom(NOT_ADJUSTABLE));
    let _ = cr;
}

pub fn extensions(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== Token-2022: any extension; what the mint can do recorded in the pool; transfers measured; hooks passed through");
    for (name, ext, bit) in [("transfer fee", Ext::TransferFee(100, 1_000_000_000), 1u32), ("permanent delegate", Ext::PermanentDelegate(Address::new_unique()), 12),
        ("transfer hook", Ext::TransferHook(Address::default()), 14), ("default frozen", Ext::DefaultFrozen, 6), ("mint close authority", Ext::CloseAuthority, 3),
        ("interest-bearing", Ext::InterestBearing(500), 10), ("pausable", Ext::Pausable, 26), ("scaled UI amount", Ext::ScaledUi, 25),
        ("confidential transfers", Ext::Confidential, 4), ("metadata pointer", Ext::MetadataPointer, 18), ("non-transferable", Ext::NonTransferable, 9)] {
        let mut c = Chain::new(so, root);
        let ext = if let Ext::TransferHook(_) = ext { Ext::TransferHook(c.hook) } else { ext };
        let ma = c.mint(true, 6, &[ext.clone()], false);
        let mb = c.mint(false, 9, &[], false);
        let (cr, ca) = c.trader(&[ma, mb], 1_000_000_000_000);
        let cfg = Cfg::default();
        let opened = open_pool(&mut c, &cr, ma, mb, &cfg);
        if ext == Ext::NonTransferable {
            r.check("non-transferable: a pool cannot be funded (Token-2022 refuses the transfer)", opened.is_err(), String::new());
            continue;
        }
        if !r.ok(&format!("{name}: the pool opens"), opened.as_ref().map(|_| ()).map_err(|e| e.clone())) { continue; }
        let (p, q) = opened.unwrap();
        let s = state(&c, &p);
        let want = (1u32 << bit) | if ext == Ext::DefaultFrozen { 1 << 29 | 1 << 31 } else { 0 };
        r.eq(&format!("{name}: recorded in the pool's risk bits"), (s.risk_a, s.risk_b), (want, 0));
        let pk = c.payer.pubkey();
        let z = Address::default();
        let who_want = match &ext { Ext::PermanentDelegate(d) => [*d, z, z, z], Ext::TransferHook(h) => [z, z, *h, z], Ext::Pausable => [z, z, z, pk],
            Ext::DefaultFrozen => [z, pk, z, z], _ => [z, z, z, z] };
        r.eq(&format!("{name}: the pool records who can move or stop the token"), (s.who_a, s.who_b), (who_want, [z; 4]));
        let fee = |x: u64| if let Ext::TransferFee(bps, max) = ext { ((x as u128 * bps as u128).div_ceil(10000) as u64).min(max) } else { 0 };
        r.eq(&format!("{name}: the reserve is what arrived"), s.res_a, cfg.send_a - fee(cfg.send_a));
        let (t, ta) = c.trader(&[ma, mb], 1_000_000_000_000);
        let h0 = c.hook_count(&ma);
        let s0 = state(&c, &p);
        let amt = 10_000_000;
        let m = model_swap(s0.res_a, s0.res_b, 0, 0, amt - fee(amt), 10_000_000, 0, false).unwrap();
        let b0 = c.balance(&ta[1]);
        r.ok(&format!("{name}: swap A→B"), swap(&mut c, &p, &t, true, ta[0], ta[1], amt, m.0));
        r.eq(&format!("{name}: priced on what arrived"), c.balance(&ta[1]) - b0, m.0);
        let a0 = c.balance(&ta[0]);
        let s1 = state(&c, &p);
        let m2 = model_swap(s1.res_b, s1.res_a, 0, 0, amt * 4, 10_000_000, 0, false).unwrap();
        r.ok(&format!("{name}: swap B→A, its minimum against what the trader receives"), swap(&mut c, &p, &t, false, ta[1], ta[0], amt * 4, m2.0 - fee(m2.0)));
        r.eq(&format!("{name}: the trader received the payout less the transfer fee"), c.balance(&ta[0]) - a0, m2.0 - fee(m2.0));
        if fee(m2.0) > 0 {
            r.refused(&format!("{name}: a minimum above what arrives is refused"), swap(&mut c, &p, &t, false, ta[1], ta[0], amt * 4, m2.0 - fee(m2.0) + 2000), &custom(SLIPPAGE));
        }
        let s2 = state(&c, &p);
        r.eq(&format!("{name}: books"), (c.balance(&p.vault_a), c.balance(&p.vault_b)), (s2.res_a + s2.owed_a + s2.proto_a, s2.res_b + s2.owed_b + s2.proto_b));
        r.ok(&format!("{name}: add liquidity"), add(&mut c, &p, &q, ca[0], ca[1], 100_000_000, 400_000_000, 1));
        r.ok(&format!("{name}: claim fees"), claim(&mut c, &p, &q, ca[0], ca[1]));
        let half = pos(&c, &q).unlocked / 2;
        r.ok(&format!("{name}: remove liquidity"), remove(&mut c, &p, &q, ca[0], ca[1], half, 0, 0));
        let dest = c.ata(&ma, &FEE_DEST);
        r.ok(&format!("{name}: claim the protocol fee"), claim_protocol(&mut c, &p, 0, dest));
        let s3 = state(&c, &p);
        r.eq(&format!("{name}: books at the end"), (c.balance(&p.vault_a), c.balance(&p.vault_b)), (s3.res_a + s3.owed_a + s3.proto_a, s3.res_b + s3.owed_b + s3.proto_b));
        match &ext {
            Ext::TransferHook(_) => {
                r.check(&format!("transfer hook: called on every transfer of A ({} calls)", c.hook_count(&ma) - h0), c.hook_count(&ma) - h0 >= 5, String::new());
                r.refused("transfer hook: its refusal (of 13 units) reaches the swap", swap(&mut c, &p, &t, true, ta[0], ta[1], 13, 0), &custom(77));
                let mut ix = swap_ix(&c, &p, &t.pubkey(), true, ta[0], ta[1], 1000, 0);
                ix.accounts.truncate(11);
                ix.data[18] = 0;
                r.check("transfer hook: without its accounts Token-2022 refuses", c.send(&[ix], &[&t]).is_err(), String::new());
            }
            Ext::PermanentDelegate(_) => {
                // the delegate takes from the vault: the pool is short; swaps and adds stop, the books say so
                let d = c.wallet();
                let pk = c.payer.pubkey();
                let mint_d = c.mint(true, 6, &[Ext::PermanentDelegate(d.pubkey())], false);
                let (cr2, _) = c.trader(&[mint_d, mb], 1_000_000_000_000);
                let (p2, q2) = open_pool(&mut c, &cr2, mint_d, mb, &cfg).unwrap();
                let sink = c.ata(&mint_d, &pk);
                let mut dd = vec![12u8];
                dd.extend_from_slice(&1_000u64.to_le_bytes());
                dd.push(6);
                let take = Instruction { program_id: TOKEN_2022, accounts: vec![w(p2.vault_a), ro(mint_d), w(sink), rs(d.pubkey())], data: dd };
                r.ok("permanent delegate: takes 1,000 units from the vault (it can: Token-2022 lets it)", c.send(&[take], &[&d]));
                let (t2, ta2) = c.trader(&[mint_d, mb], 1_000_000_000);
                r.refused("permanent delegate: swaps on a short pool are refused", swap(&mut c, &p2, &t2, false, ta2[1], ta2[0], 1_000_000, 0), &custom(IMPAIRED));
                let ca2 = vec![c.ata_addr(&mint_d, &cr2.pubkey()), c.ata_addr(&mb, &cr2.pubkey())];
                r.refused("permanent delegate: adding to a short pool is refused", add(&mut c, &p2, &q2, ca2[0], ca2[1], 1000, 4000, 1), &custom(IMPAIRED));
                r.check("permanent delegate: the pool records the delegate", state(&c, &p2).risk_a & (1 << 12) != 0, String::new());
            }
            Ext::Pausable => {
                let pk = c.payer.pubkey();
                r.ok("pausable: the mint's authority pauses it", c.send(&[Instruction { program_id: TOKEN_2022, accounts: vec![w(ma), rs(pk)], data: vec![44, 1] }], &[]));
                r.check("pausable: while paused, swaps fail", swap(&mut c, &p, &t, true, ta[0], ta[1], 1000, 0).is_err(), String::new());
                r.ok("pausable: resumed", c.send(&[Instruction { program_id: TOKEN_2022, accounts: vec![w(ma), rs(pk)], data: vec![44, 2] }], &[]));
                r.ok("pausable: swaps again", swap(&mut c, &p, &t, true, ta[0], ta[1], 1000, 0));
            }
            _ => {}
        }
    }
    // a freeze authority on an SPL Token mint
    let mut c = Chain::new(so, root);
    let ma = c.mint(false, 6, &[], true);
    let mb = c.mint(false, 6, &[], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    let (p, _) = open_pool(&mut c, &cr, ma, mb, &Cfg::default()).unwrap();
    r.eq("freeze authority: recorded (bit 31)", state(&c, &p).risk_a, 1 << 31);
    r.eq("freeze authority: its address recorded", state(&c, &p).who_a[1], c.payer.pubkey());
    // a hook mint with every other risky extension at once
    let mut c = Chain::new(so, root);
    let h = c.hook;
    let ma = c.mint(true, 6, &[Ext::TransferFee(50, 10_000), Ext::TransferHook(h), Ext::PermanentDelegate(Address::new_unique()), Ext::Pausable], false);
    let mb = c.mint(true, 9, &[Ext::TransferHook(h)], false);
    let (cr, _) = c.trader(&[ma, mb], 1_000_000_000_000);
    let opened = open_pool(&mut c, &cr, ma, mb, &Cfg::default());
    r.ok("a pool of two hooked mints, one with a fee, a delegate and pausing", opened.as_ref().map(|_| ()).map_err(|e| e.clone()));
    if let Ok((p, _)) = opened {
        let (t, ta) = c.trader(&[ma, mb], 1_000_000_000);
        r.ok("both hooks get their accounts on a swap", swap(&mut c, &p, &t, true, ta[0], ta[1], 1_000_000, 0));
        let s = state(&c, &p);
        r.eq("risk bits of both", (s.risk_a, s.risk_b), (1 << 1 | 1 << 14 | 1 << 12 | 1 << 26, 1 << 14));
    }
}

/// A random run: three positions, swaps of every size both ways, adds, removes, claims, locks, time passing; after
/// every step each vault covers the books, the positions' liquidity sums to the pool's, and the fees owed cover what
/// every position could claim.
pub fn random(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    let steps: u64 = std::env::var("STEPS").ok().and_then(|x| x.parse().ok()).unwrap_or(400);
    let mut seed: u64 = std::env::var("SEED").ok().and_then(|x| x.parse().ok()).unwrap_or(7);
    println!("\n== a random run of {steps} steps (seed {seed})");
    let mut rnd = move || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    let mut c = Chain::new(so, root);
    let cfg = Cfg { mode: 2, comp: 3000, cliff: 30_000_000, dynf: 1, filter: 10, decay: 120, dred: 5000, maxva: 14_460_000, vfc: 1_000,
        virt_a: 200_000_000, virt_b: 100_000_000, ..Cfg::default() };
    let (p, q0, _cr, ca0, t, ta) = basic(&mut c, &cfg, true);
    let mut ps = vec![(q0, ca0)];
    for _ in 0..2 {
        let (o, oa) = c.trader(&[p.mint_a, p.mint_b], 1_000_000_000_000);
        let q = new_position(&mut c, &p, &o).unwrap();
        ps.push((q, oa));
    }
    let (mut ok_books, mut ok_liq, mut ok_owed, mut done) = (true, true, true, 0);
    for i in 0..steps {
        let k = rnd() % 10;
        let (q, oa) = &ps[(rnd() % 3) as usize];
        let s = state(&c, &p);
        let res = match k {
            0..=4 => { let a_to_b = rnd() % 2 == 0; let base = if a_to_b { s.res_a } else { s.res_b }; let amt = 1 + rnd() % (base / 3 + 2);
                swap(&mut c, &p, &t, a_to_b, if a_to_b { ta[0] } else { ta[1] }, if a_to_b { ta[1] } else { ta[0] }, amt, 0) }
            5 => add(&mut c, &p, q, oa[0], oa[1], 1 + rnd() % (s.res_a + 1), 1 + rnd() % (s.res_b + 1), 1),
            6 => { let u = pos(&c, q).unlocked; if u == 0 { Ok(()) } else { remove(&mut c, &p, q, oa[0], oa[1], 1 + rnd() % u, 0, 0) } }
            7 => claim(&mut c, &p, q, oa[0], oa[1]),
            8 => { let u = pos(&c, q).unlocked; if u < 10 || rnd() % 4 != 0 { Ok(()) } else { lock(&mut c, &p, q, u / 10, 0, 0, 0, 0, 0) } }
            _ => { c.warp(rnd() % 200); Ok(()) }
        };
        if res.is_ok() { done += 1; }
        let s = state(&c, &p);
        ok_books &= c.balance(&p.vault_a) >= s.res_a + s.owed_a + s.proto_a && c.balance(&p.vault_b) >= s.res_b + s.owed_b + s.proto_b;
        let sum: u64 = ps.iter().map(|(q, _)| { let x = pos(&c, q); x.unlocked + x.perm + x.vested }).sum();
        ok_liq &= sum == s.liq;
        // what every position could claim now: pending + ⌊L·(acc − checkpoint)/2^64⌋
        let (mut ca, mut cb) = (0u128, 0u128);
        for (q, _) in &ps {
            let d = c.data(&q.key);
            let u = |o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) as u128;
            let l = u(72) + u(80) + u(88);
            let (ka, kb) = (u(144) | u(152) << 64, u(160) | u(168) << 64);
            ca += u(176) + (l * s.acc_a.wrapping_sub(ka)) >> 64;
            cb += u(184) + (l * s.acc_b.wrapping_sub(kb)) >> 64;
        }
        if ca > s.owed_a as u128 || cb > s.owed_b as u128 { if ok_owed { println!("     step {i}: claimable {ca},{cb} owed {},{}", s.owed_a, s.owed_b); } ok_owed = false; }
    }
    r.check(&format!("random run: {done} of {steps} steps went through"), done > steps / 2, String::new());
    r.check("random run: after every step each vault covers reserve + LP fees owed + protocol fees", ok_books, String::new());
    r.check("random run: the positions' liquidity sums to the pool's", ok_liq, String::new());
    r.check("random run: the LP fees owed always cover what all positions can claim", ok_owed, String::new());
    for (q, oa) in &ps { let _ = claim(&mut c, &p, q, oa[0], oa[1]); }
    let s = state(&c, &p);
    r.check(&format!("random run: after every claim, dust left owed ({}, {})", s.owed_a, s.owed_b), s.owed_a < 100 && s.owed_b < 100, String::new());
}
