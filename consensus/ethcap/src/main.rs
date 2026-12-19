//! `ethcap record [--block N] [--extra FILE] [--endpoint URL] [--code-endpoint URL] [--trace-endpoint URL]
//! [--proof-endpoints URL,...]` records a block under `mainnet/<N>/` (codes at N-1 from the code endpoint,
//! by default the endpoint; a block older than the endpoint's state window needs one that serves old state), adding to the touched set the accounts and slots FILE names (the
//! output of `evm-block-replay --missing`); `ethcap contracts --block N [--add name=0xaddress]...` records the named contracts (and any added) under
//! `mainnet/contracts/`; `ethcap verify [DIR]` re-verifies recordings offline.

use ethcap::{capture, recording};
use std::path::{Path, PathBuf};

const ENDPOINT: &str = "https://ethereum-rpc.publicnode.com";
const TRACE_ENDPOINT: &str = "https://eth.drpc.org";
/// Endpoints that serve `eth_getProof` for recent blocks; proofs are fetched from all at once.
const PROOF_ENDPOINTS: &[&str] = &[
    "https://ethereum-rpc.publicnode.com",
    "https://eth.drpc.org",
    "https://eth-mainnet.public.blastapi.io",
    "https://rpc.mevblocker.io/fast",
    "https://eth.blockrazor.xyz",
];

fn main() {
    if let Err(e) = run() {
        eprintln!("ethcap: {e}");
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let flag = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("mainnet");
    let endpoint = flag("--endpoint").unwrap_or_else(|| ENDPOINT.into());
    let block = flag("--block").map(|b| b.parse::<u64>().map_err(|e| format!("--block: {e}"))).transpose()?;
    match args.first().map(String::as_str) {
        Some("record") => {
            let trace = flag("--trace-endpoint").unwrap_or_else(|| TRACE_ENDPOINT.into());
            let proofs: Vec<String> = match flag("--proof-endpoints") {
                Some(list) => list.split(',').map(str::to_string).collect(),
                None => PROOF_ENDPOINTS.iter().map(|s| s.to_string()).collect(),
            };
            let extra = match flag("--extra") {
                Some(f) => capture::read_extra(Path::new(&f))?,
                None => Vec::new(),
            };
            let code = flag("--code-endpoint").unwrap_or_else(|| endpoint.clone());
            let n = capture::record(&endpoint, &code, &trace, &proofs, block, &extra, &root)?;
            report(&root.join(n.to_string()))
        }
        Some("contracts") => {
            let adds: Vec<(String, String)> = args
                .windows(2)
                .filter(|w| w[0] == "--add")
                .map(|w| match w[1].split_once('=') {
                    Some((n, a)) => Ok((n.to_string(), a.to_lowercase())),
                    None => Err(format!("--add takes name=0xaddress, not {}", w[1])),
                })
                .collect::<Result<_, _>>()?;
            capture::contracts(&endpoint, block.ok_or("contracts needs --block")?, &adds, &root.join("contracts"))
        }
        Some("verify") => match args.get(1) {
            Some(d) => report(Path::new(d)),
            None => {
                for d in ethcap_dirs(&root)? {
                    report(&d)?;
                }
                let n = capture::verify_contracts(&root.join("contracts"))?;
                println!("contracts: {n} files, each code hashes to its code hash");
                Ok(())
            }
        },
        _ => Err("usage: ethcap record [--block N] | contracts --block N | verify [DIR]".into()),
    }
}

fn report(dir: &Path) -> Result<(), String> {
    let s = recording::verify(dir)?;
    println!("{}", dir.display());
    for l in s.lines {
        println!("  {l}");
    }
    Ok(())
}

/// The block directories under `root` (names that are numbers).
pub fn ethcap_dirs(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(root)
        .map_err(|e| format!("{}: {e}", root.display()))?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.file_name().and_then(|f| f.to_str()).is_some_and(|f| f.bytes().all(|b| b.is_ascii_digit())))
        .collect();
    v.sort();
    Ok(v)
}
