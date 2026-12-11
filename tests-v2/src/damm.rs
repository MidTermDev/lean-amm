//! Meteora DAMM v2 (its mainnet bytes, `make v2-venues`) as a reference for the curve and the fee schedule: the same
//! reserves, range and fee terms in a DAMM v2 pool and in a Lean AMM v2 pool, the same swaps, the same outputs
//! (DAMM v2's trader gets the Lean AMM's trader's output plus the Lean AMM's protocol fee, which DAMM v2 does not charge
//! on top; to a unit or a part in a million, DAMM v2 working in Q64.64 square-root prices).
use super::*;

fn disc(n: &str) -> Vec<u8> { use sha2::Digest; sha2::Sha256::digest(format!("global:{n}").as_bytes())[..8].to_vec() }

/// DAMM v2's `InitializeCustomizablePoolParameters` (Borsh): base fee (cliff, periods, period, reduction, mode), no
/// dynamic fee, the range, no alpha vault, liquidity, price, activation by time now, collect mode 0.
fn damm_params(cliff: u64, periods: u16, freq: u64, red: u64, mode: u8, smin: u128, smax: u128, liq: u128, sp: u128) -> Vec<u8> {
    let mut d = vec![];
    d.extend_from_slice(&cliff.to_le_bytes());
    d.extend_from_slice(&periods.to_le_bytes());
    d.extend_from_slice(&freq.to_le_bytes());
    d.extend_from_slice(&red.to_le_bytes());
    d.push(mode);
    d.extend_from_slice(&[0, 0, 0, 0]);
    d.extend_from_slice(&smin.to_le_bytes());
    d.extend_from_slice(&smax.to_le_bytes());
    d.push(0);
    d.extend_from_slice(&liq.to_le_bytes());
    d.extend_from_slice(&sp.to_le_bytes());
    d.extend_from_slice(&[1, 0, 0]);
    d
}

struct Damm { pool: Address, va: Address, vb: Address, ma: Address, mb: Address }

/// A DAMM v2 customizable pool of `ma`/`mb` (SPL Token) on [smin, smax] holding at most `xa`, `xb`.
fn damm_open(c: &mut Chain, ma: Address, mb: Address, xa: u64, xb: u64, smin: u128, smax: u128, fee: (u64, u16, u64, u64, u8)) -> Result<Damm, String> {
    let creator = c.wallet();
    let (ua, ub) = (c.ata(&ma, &creator.pubkey()), c.ata(&mb, &creator.pubkey()));
    c.mint_to(&ma, &ua, xa);
    c.mint_to(&mb, &ub, xb);
    let nft = Keypair::new();
    let (hi, lo) = if ma.as_ref() > mb.as_ref() { (ma, mb) } else { (mb, ma) };
    let pool = pda(&[b"cpool", hi.as_ref(), lo.as_ref()], &DAMM);
    let (va, vb) = (pda(&[b"token_vault", ma.as_ref(), pool.as_ref()], &DAMM), pda(&[b"token_vault", mb.as_ref(), pool.as_ref()], &DAMM));
    let (liq, sp) = big::liquidity(xa, xb, smin, smax);
    let mut d = vec![20, 161, 241, 24, 189, 221, 180, 2];
    d.extend(damm_params(fee.0, fee.1, fee.2, fee.3, fee.4, smin, smax, liq, sp));
    let t = creator.pubkey();
    let ix = Instruction { program_id: DAMM, accounts: vec![ro(t), ws(nft.pubkey()), w(pda(&[b"position_nft_account", nft.pubkey().as_ref()], &DAMM)), ws(t),
        ro(DAMM_AUTH), w(pool), w(pda(&[b"position", nft.pubkey().as_ref()], &DAMM)), ro(ma), ro(mb), w(va), w(vb),
        w(ua), w(ub), ro(TOKEN), ro(TOKEN), ro(TOKEN_2022), ro(SYSTEM), ro(DAMM_EVENT), ro(DAMM)], data: d };
    c.send(&[ix], &[&creator, &nft])?;
    Ok(Damm { pool, va, vb, ma, mb })
}
fn damm_swap(c: &mut Chain, d: &Damm, t: &Keypair, uin: Address, uout: Address, amount: u64) -> Result<(), String> {
    let ix = Instruction { program_id: DAMM, accounts: vec![ro(DAMM_AUTH), w(d.pool), w(uin), w(uout), w(d.va), w(d.vb), ro(d.ma), ro(d.mb), rs(t.pubkey()),
        ro(TOKEN), ro(TOKEN), ro(DAMM), ro(DAMM_EVENT), ro(DAMM)], data: [disc("swap"), le(&[amount, 0])].concat() };
    c.send(&[ix], &[t])
}

/// The two venues side by side: DAMM v2 on [smin, smax], the Lean AMM with the same reserves and the range as virtual
/// reserves; swaps of each size both ways; returns the largest difference seen, in parts per million.
fn side_by_side(r: &mut Report, root: &std::path::Path, so: &[u8], name: &str, smin: u128, smax: u128, fee: (u64, u16, u64, u64, u8), times: &[u64]) {
    let mut c = Chain::new(so, root);
    let ma = c.mint(false, 6, &[], false);
    let mb = c.mint(false, 9, &[], false);
    let d = match damm_open(&mut c, ma, mb, 1_000_000_000, 4_000_000_000, smin, smax, fee) {
        Ok(d) => d,
        Err(e) => { r.check(&format!("{name}: DAMM v2 pool opens"), false, e); return; }
    };
    let (xa, xb) = (c.balance(&d.va), c.balance(&d.vb));
    let dd = c.data(&d.pool);
    let liq = u128::from_le_bytes(dd[360..376].try_into().unwrap());
    let (vir_a, vir_b) = big::virtuals(liq, smin, smax);
    let (cr, _) = c.trader(&[ma, mb], 100_000_000_000);
    let cfg = Cfg { cliff: fee.0, sched: if fee.1 == 0 { 0 } else { fee.4 + 1 }, periods: fee.1 as u64, freq: fee.2, red: fee.3,
        virt_a: vir_a, virt_b: vir_b, send_a: xa, send_b: xb, ..Cfg::default() };
    let (p, _q) = match open_pool(&mut c, &cr, ma, mb, &cfg) { Ok(x) => x, Err(e) => { r.check(&format!("{name}: Lean AMM pool opens"), false, e); return; } };
    let start = c.now();
    let (t, ta) = c.trader(&[ma, mb], 100_000_000_000);
    let (worst, mut n, mut maxd) = (std::cell::Cell::new(0f64), 0, 0f64);
    for (i, amt) in [1_000u64, 1_000_000, 37_000_000, 150_000_000, 3_000_000, 600_000_000].iter().enumerate() {
        if let Some(dt) = times.get(i) { c.set_time(start + dt); }
        for a_to_b in [true, false] {
            let amt = if a_to_b { *amt } else { amt * 4 };
            let (uin, uout) = if a_to_b { (ta[0], ta[1]) } else { (ta[1], ta[0]) };
            let (b0, p0) = (c.balance(&uout), state(&c, &p));
            let lean = swap(&mut c, &p, &t, a_to_b, uin, uout, amt, 0);
            let (b1, p1) = (c.balance(&uout), state(&c, &p));
            let damm = damm_swap(&mut c, &d, &t, uin, uout, amt);
            let b2 = c.balance(&uout);
            if lean.is_err() || damm.is_err() {
                r.check(&format!("{name}: swap of {amt} {} goes through on both or neither", if a_to_b { "A→B" } else { "B→A" }), lean.is_err() == damm.is_err(), format!("lean {lean:?} damm {damm:?}"));
                continue;
            }
            let ours = b1 - b0 + (p1.proto_a + p1.proto_b - p0.proto_a - p0.proto_b);
            let theirs = b2 - b1;
            let diff = (ours as f64 - theirs as f64).abs();
            let ppm = if theirs == 0 { 0.0 } else { diff * 1e6 / theirs as f64 };
            maxd = maxd.max(diff);
            if diff > 2.0 { worst.set(worst.get().max(ppm)); }
            n += 1;
        }
    }
    r.check(&format!("{name}: {n} swaps, the Lean AMM pays DAMM v2's amount less its protocol fee (largest difference {maxd} units; {:.3} ppm beyond 2 units)", worst.get()), n >= 10 && worst.get() <= 1.0, String::new());
}

pub fn reference(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    if !root.join("tests-v2/fixtures/damm_v2.so").exists() { println!("\n(no tests-v2/fixtures/damm_v2.so: make v2-venues)"); return; }
    println!("\n== Meteora DAMM v2 (mainnet bytes) as the reference: same reserves, range and fee terms, same swaps");
    side_by_side(r, root, so, "full range, 1%", big::SMIN, big::SMAX, (10_000_000, 0, 0, 0, 0), &[]);
    let one = 1u128 << 64;
    side_by_side(r, root, so, "range [0.25, 16] B per A (√: 0.5…4), 0.3%", one / 2, one * 4, (3_000_000, 0, 0, 0, 0), &[]);
    side_by_side(r, root, so, "narrow range [3.61, 4.41] B per A, 2%", one * 19 / 10, one * 21 / 10, (20_000_000, 0, 0, 0, 0), &[]);
    side_by_side(r, root, so, "linear schedule 50% → 1% over 10 minutes", big::SMIN, big::SMAX, (500_000_000, 10, 60, 49_000_000, 0), &[0, 61, 125, 300, 590, 700]);
    side_by_side(r, root, so, "exponential schedule 50%, −20% a minute", big::SMIN, big::SMAX, (500_000_000, 10, 60, 2000, 1), &[0, 61, 125, 300, 590, 700]);
}

/// DAMM v2's amounts for a liquidity, exactly (U256 by hand; lean-launch's tests, generalized to a range).
mod big {
    type Big = Vec<u64>;
    pub fn big(x: u128) -> Big { vec![x as u64, (x >> 64) as u64] }
    pub fn trim(mut a: Big) -> Big { while a.len() > 1 && *a.last().unwrap() == 0 { a.pop(); } a }
    pub fn mul(a: &Big, b: &Big) -> Big {
        let mut r = vec![0u64; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &y) in b.iter().enumerate() {
                let t = r[i + j] as u128 + x as u128 * y as u128 + carry;
                r[i + j] = t as u64;
                carry = t >> 64;
            }
            r[i + b.len()] = carry as u64;
        }
        trim(r)
    }
    pub fn cmp(a: &Big, b: &Big) -> std::cmp::Ordering {
        let (a, b) = (trim(a.clone()), trim(b.clone()));
        a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
    }
    pub fn sub(a: &Big, b: &Big) -> Big {
        let mut r = a.clone();
        let mut borrow = 0i128;
        for i in 0..r.len() {
            let t = r[i] as i128 - *b.get(i).unwrap_or(&0) as i128 - borrow;
            r[i] = t as u64;
            borrow = if t < 0 { 1 } else { 0 };
        }
        trim(r)
    }
    /// ⌊a / b⌋, bit by bit.
    pub fn div_floor(a: &Big, b: &Big) -> Big {
        let bits = a.len() * 64;
        let (mut q, mut r) = (vec![0u64; a.len()], vec![0u64]);
        for i in (0..bits).rev() {
            r = mul(&r, &vec![2]);
            if (a[i / 64] >> (i % 64)) & 1 == 1 { r[0] |= 1; }
            if cmp(&r, b) != std::cmp::Ordering::Less { r = sub(&r, b); q[i / 64] |= 1 << (i % 64); }
        }
        trim(q)
    }
    /// ⌈a / b⌉, as a u128 (saturating).
    pub fn ceil_div(a: &Big, b: &Big) -> u128 {
        let q = div_floor(a, b);
        let q = if cmp(&mul(&q, b), a) == std::cmp::Ordering::Less { add1(&q) } else { q };
        if q.len() > 2 { u128::MAX } else { q[0] as u128 | ((*q.get(1).unwrap_or(&0) as u128) << 64) }
    }
    pub fn add1(a: &Big) -> Big {
        let mut r = a.clone();
        r.push(0);
        for x in r.iter_mut() { let (v, c) = x.overflowing_add(1); *x = v; if !c { break; } }
        trim(r)
    }
    pub const SMIN: u128 = 4295048016;
    pub const SMAX: u128 = 79226673521066979257578248091;
    fn amount_a(l: u128, sp: u128, smax: u128) -> u128 { ceil_div(&mul(&big(l), &big(smax - sp)), &mul(&big(sp), &big(smax))) }
    fn amount_b(l: u128, sp: u128, smin: u128) -> u128 { ceil_div(&mul(&big(l), &big(sp - smin)), &vec![0, 0, 1]) }
    fn to128(q: &Big) -> u128 { q[0] as u128 | ((*q.get(1).unwrap_or(&0) as u128) << 64) }
    /// The liquidity and square-root price (Q64.64) of a position on [smin, smax] holding at most `xa` of A and `xb` of B
    /// in the ratio xb/xa: the price by bisection, then the largest liquidity that fits both.
    pub fn liquidity(xa: u64, xb: u64, smin: u128, smax: u128) -> (u128, u128) {
        use std::cmp::Ordering::Less;
        let (mut lo, mut hi) = (smin + 1, smax - 1);
        while hi - lo > 1 {
            let sp = lo + (hi - lo) / 2;
            let lhs = mul(&mul(&mul(&big(sp - smin), &big(sp)), &big(smax)), &big(xa as u128));
            let rhs = mul(&mul(&big(xb as u128), &big(smax - sp)), &vec![0, 0, 1]);
            if cmp(&lhs, &rhs) == Less { lo = sp } else { hi = sp }
        }
        let sp = lo;
        let la = div_floor(&mul(&mul(&big(xa as u128), &big(sp)), &big(smax)), &big(smax - sp));
        let lb = div_floor(&mul(&big(xb as u128), &vec![0, 0, 1]), &big(sp - smin));
        let pick = if cmp(&la, &lb) == Less { la } else { lb };
        let mut l = to128(&pick);
        while amount_a(l, sp, smax) > xa as u128 || amount_b(l, sp, smin) > xb as u128 { l -= 1 + l / 1_000_000_000_000_000; }
        (l, sp)
    }
    /// The range as virtual reserves for a liquidity `l` (Q64): A beyond √Pmax, `L/√Pmax`; B below √Pmin, `L·√Pmin`.
    pub fn virtuals(l: u128, smin: u128, smax: u128) -> (u64, u64) {
        let va = to128(&div_floor(&big(l), &big(smax)));
        let vb = to128(&div_floor(&mul(&big(l), &big(smin)), &vec![0, 0, 1]));
        (va as u64, vb as u64)
    }
}
