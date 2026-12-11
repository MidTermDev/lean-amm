//! Lean AMM v2 in LiteSVM: every instruction, the amounts compared with the formulas to the unit, every Token-2022
//! extension, the red team, and Meteora DAMM v2 (dumped from mainnet) as a reference for the curve.
//!
//!     make v2-test     (cargo run --release --manifest-path tests-v2/Cargo.toml)
#![allow(clippy::too_many_arguments)]
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

mod chain;
mod amm;
mod scenarios;
mod redteam;
mod damm;
use chain::*;
use amm::*;

pub struct Report { pub passed: u32, pub failed: u32 }
impl Report {
    pub fn check(&mut self, what: &str, ok: bool, detail: String) {
        if ok { self.passed += 1 } else { self.failed += 1 }
        println!("{}  {what}{}", if ok { "ok  " } else { "FAIL" }, if ok || detail.is_empty() { String::new() } else { format!(" ({detail})") });
    }
    pub fn ok(&mut self, what: &str, res: Result<(), String>) -> bool {
        let ok = res.is_ok();
        self.check(what, ok, if let Err(e) = res { e } else { String::new() });
        ok
    }
    /// Refused, with an error whose text contains `want`.
    pub fn refused(&mut self, what: &str, res: Result<(), String>, want: &str) {
        match res {
            Ok(_) => self.check(what, false, "it went through".into()),
            Err(e) => self.check(what, e.contains(want), format!("refused: {e}")),
        }
    }
    pub fn eq<T: PartialEq + std::fmt::Debug>(&mut self, what: &str, got: T, want: T) {
        let ok = got == want;
        self.check(what, ok, if ok { String::new() } else { format!("got {got:?}, want {want:?}") });
    }
}
pub fn custom(n: u32) -> String { format!("Custom({n})") }

fn main() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf();
    let path = root.join("build/lean_amm_v2_test.so");
    let so = std::fs::read(&path).expect("build/lean_amm_v2_test.so (make v2)");
    use sha2::Digest;
    let h: String = sha2::Sha256::digest(&so).iter().map(|b| format!("{b:02x}")).collect();
    println!("build/lean_amm_v2_test.so sha256 {h}, {} bytes", so.len());
    let mut r = Report { passed: 0, failed: 0 };
    let only = std::env::var("ONLY").unwrap_or_default();
    let run = |name: &str| only.is_empty() || only.split(',').any(|o| o == name);
    if run("core") { scenarios::core(&mut r, &root, &so); }
    if run("fees") { scenarios::fee_table(&mut r, &root, &so); }
    if run("modes") { scenarios::modes(&mut r, &root, &so); }
    if run("range") { scenarios::range(&mut r, &root, &so); }
    if run("sched") { scenarios::schedules(&mut r, &root, &so); }
    if run("dyn") { scenarios::dynamic(&mut r, &root, &so); }
    if run("locks") { scenarios::locks(&mut r, &root, &so); }
    if run("adjust") { scenarios::adjustable(&mut r, &root, &so); }
    if run("t22") { scenarios::extensions(&mut r, &root, &so); }
    if run("redteam") { redteam::all(&mut r, &root, &so); }
    if run("random") { scenarios::random(&mut r, &root, &so); }
    if run("damm") { damm::reference(&mut r, &root, &so); }
    println!("\n{} passed, {} failed", r.passed, r.failed);
    if r.failed > 0 { std::process::exit(1); }
}
