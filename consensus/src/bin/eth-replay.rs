//! Offline, pinned Fulu replay: checkpoint -> committee handoff -> finalized EL -> receipt.
//! This is a historical strict-subset verifier, not a live Ethereum light client.
#[path = "eth_replay/mod.rs"]
mod eth_replay;
fn main() {
    if let Err(e) = eth_replay::run() {
        eprintln!("eth-replay: {e}");
        std::process::exit(1);
    }
}
