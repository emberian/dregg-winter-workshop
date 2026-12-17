//! Offline, pinned Fulu replay: checkpoint -> committee handoff -> finalized EL -> receipt.
//! This is a historical strict-subset verifier, not a live Ethereum light client.
use checkpoint_relay::ethereum;
fn main() {
    if let Err(e) = ethereum::run() {
        eprintln!("eth-replay: {e}");
        std::process::exit(1);
    }
}
