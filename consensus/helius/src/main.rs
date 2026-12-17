#![doc = include_str!("summary.txt")]

mod block;
mod rpc;
mod transfer;
mod voters;
mod votes;
mod wire;

use std::path::PathBuf;

const HELP: &str = "\
helius: capture Solana mainnet data through the Helius RPC

usage: helius [--key FILE] [--out DIR] [--raw DIR] [--fresh] <command>

commands:
  block SLOT | block finalized
      getBlock (base64, full, rewards) at finalized commitment. Writes
      OUT/block-SLOT.json          header, rewards, every transaction: raw bytes, signatures,
                                   accounts with writability, pre/post lamports and token amounts,
                                   lookup tables, programs, fee, status
      OUT/block-SLOT-written.json  the accounts the block loaded writable, one row each: lamports
                                   and token amount before the block and after it; balance-chain
                                   breaks. A skipped SLOT moves to the next produced slot.
  votes SLOT
      tower votes naming SLOT (TowerBFT slots; mainnet blocks after the Alpenglow migration hold
      none), from getBlock on SLOT and up to 64 produced slots after it, with getVoteAccounts
      stake and getAgGenesisCert. Writes
      OUT/votes-SLOT.json      bank hashes named for SLOT and its parent with voters and stake,
                               the four largest voters' votes with their signed message bytes
      OUT/votes-SLOT-all.json  the same with every direct vote for SLOT and for its parent
  transfer [SLOT]
      a single-instruction SPL Token Transfer signed by the owner alone, from SLOT or else the
      newest of the last 48 finalized slots, its accounts read at once (getMultipleAccounts),
      the transactions since (getSignaturesForAddress), getHistoricalAccountInfo when the plan
      serves it. Writes
      OUT/transfer-SLOT-INDEX.json  transaction and message bytes; per written account the
                                    observed post image, the reconstructed pre image and which
                                    bytes differ, as SIMD-0215 lattice images
  voters
      the current epoch's Alpenglow voter table in Agave's rank order, from getVoteAccounts and
      the BLS key in each vote account (getMultipleAccounts, first 193 bytes). Writes
      OUT/voters-epochE.json  rank, vote account, node, compressed BLS key, stake, one row each
  call METHOD PARAMS LABEL
      one JSON-RPC call (PARAMS a JSON array), its response kept verbatim as
      RAW/METHOD-LABEL.json; with --fresh it is asked again
  summary
      print what the proofs need and what RPC gives of it

options:
  --key FILE   API key file (default ~/.helius-key); read at start, never printed or written
  --out DIR    derived files (default .)
  --raw DIR    verbatim responses, the cache, and requests.log (default OUT/raw)
  --fresh      ask again for answers that move with time (the finalized slot, current state)
";

fn main() {
    if let Err(e) = run() {
        eprintln!("helius: {e}");
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mut key = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".helius-key"));
    let mut out = PathBuf::from(".");
    let mut raw = None;
    let mut fresh = false;
    let mut rest = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--key" => key = args.next().map(PathBuf::from),
            "--out" => out = args.next().map(PathBuf::from).ok_or("--out needs a directory")?,
            "--raw" => raw = Some(args.next().map(PathBuf::from).ok_or("--raw needs a directory")?),
            "--fresh" => fresh = true,
            "-h" | "--help" | "help" => {
                print!("{HELP}");
                return Ok(());
            }
            _ => rest.push(a),
        }
    }
    let cmd: Vec<&str> = rest.iter().map(String::as_str).collect();
    if cmd == ["summary"] {
        print!("{}", include_str!("summary.txt"));
        return Ok(());
    }
    std::fs::create_dir_all(&out).map_err(|e| format!("creating {}: {e}", out.display()))?;
    let raw = raw.unwrap_or_else(|| out.join("raw"));
    let key = key.ok_or("no --key and no HOME")?;
    let mut rpc = rpc::Rpc::new(&key, raw, fresh)?;
    let r = match cmd.as_slice() {
        ["block", which] => block::run(&mut rpc, &out, which),
        ["votes", slot] => votes::run(&mut rpc, &out, slot),
        ["transfer"] => transfer::run(&mut rpc, &out, None),
        ["voters"] => voters::run(&mut rpc, &out),
        ["transfer", slot] => transfer::run(&mut rpc, &out, Some(slot)),
        ["call", method, params, label] => {
            let params = serde_json::from_str(params).map_err(|e| format!("call: params are not JSON: {e}"))?;
            rpc.call(method, params, label, true).map(|(_, p)| println!("{}", p.display()))
        }
        _ => Err(format!("unknown command {:?}; see --help", rest)),
    };
    eprintln!("network requests this run: {} (log: {})", rpc.requests(), rpc.raw_dir().join("requests.log").display());
    r
}
