//! Local buyer harness for the market-node command implementation.
#[path = "../src/market/mod.rs"]
mod market;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    market::run_args(std::env::args().skip(1).collect())
}
