//! `solcap`: capture a recent Solana mainnet block with its full pre-state, in the block-context
//! format Svm (`~/dev/ar-lean-svm`, `svm-test mainnet`) replays.
//!
//! The pieces: `repair` fetches a block's data shreds from validators over the repair protocol
//! (the only public source of the Alpenglow block footer, which carries the block's bank hash
//! and certificates: no RPC method serves it, Agave's Bigtable upload is private, and Old
//! Faithful's epoch archives, which lag by an epoch, had no markers in epoch 1116); `block`
//! decodes them into entries, transactions and the footer; `manifest` reads a snapshot's bank
//! fields; `capture` reads a snapshot of the parent slot as a stream and writes Svm's files.
//!
//! How a capture was made (persvati, 2026-12-17; the lane directory is
//! `/home/ember/mdpool/solcap`):
//!
//! 1. `getClusterNodes` once (Helius), saved as `nodes.json`: the peers' repair addresses and
//!    which nodes serve snapshots over HTTP (`http://<rpc>/snapshot.tar.bz2` and
//!    `/incremental-snapshot.tar.bz2` redirect to the newest archives). Download one full
//!    archive (116 GB) and an incremental archive based on it from the same validator; any
//!    later incremental archive gives the bank fields of its slot.
//! 2. `solcap repair --nodes nodes.json --slot N --out caps/blocks` for each block of the
//!    chain from the incremental slot S+1 on (about 5 s a block from 70+ peers; a fresh key, no
//!    stake). `solcap block --shreds caps/blocks/shreds-N.bin` shows what a block holds.
//! 3. `solcap capture --full <full> --incremental <incremental of S> --shreds caps/blocks
//!    --slot S+1 [--to M --end <incremental of M>] --svm ~/dev/ar-lean-svm --out caps/<name>`:
//!    one streaming pass over the full archive (two if lookup tables name new accounts).
//! 4. `svm-test mainnet caps/<name>/block-<S+1>.blockctx` replays the first block against the
//!    bank hash in its footer; `svm-test mainnet-chain caps/<name>` replays the chain, every
//!    block against its footer's bank hash and the last against the end snapshot's lattice hash
//!    and capitalization too.

mod block;
mod blockctx;
mod capture;
mod ids;
mod repair;
mod shred;
mod snapshot;
mod tx;

use std::collections::HashMap;
use std::fs;
use std::io::Write;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};

fn usage() -> ! {
    eprintln!(
        "usage:
  solcap repair --nodes <getClusterNodes.json> --slot <N> --out <dir> [--peers K] [--rounds R]
      fetch every data shred of slot N; writes <dir>/shreds-<N>.bin
  solcap block --shreds <dir/shreds-N.bin> [--leader <base58>]
      decode the slot's shreds: entries, transactions and footer
  solcap opening --shreds <dir/shreds-N.bin>
      print the opening of slot N at its BlockId: the batch roots before the last three, the
      five data shreds that bound the footer's batch and the final tick's with their paths, and
      the parent, as consensus/src/footer.rs `open` and Lean's Solana.AlpenglowBlock read it
  solcap leaf-after --leaf <transfer-checked-*.json> --bank <block-N.bank>
      add each account's image after the block, from svm-test's bank change of the block
  solcap manifest --archive <snapshot .tar.zst>
      print the bank fields of a snapshot's manifest
  solcap capture --full <snapshot> --incremental <snapshot> --shreds <dir> --slot <N>
                 [--to <M> [--end <snapshot of M>]] --svm <ar-lean-svm checkout> --out <dir>
      write block-<slot>.{{blockctx,wire,footer}} for the chain of blocks N..M: their
      transactions and footers from their shreds, the state of every account they can read
      from the snapshots (whose slot must be N's parent); with --end, the last footer file
      also carries the lattice hash and capitalization of the snapshot of M"
    );
    std::process::exit(2)
}

struct Args(HashMap<String, String>);

impl Args {
    fn parse(rest: &[String]) -> Args {
        let mut m = HashMap::new();
        let mut i = 0;
        while i < rest.len() {
            let k = rest[i].strip_prefix("--").unwrap_or_else(|| usage()).to_string();
            let v = rest.get(i + 1).cloned().unwrap_or_else(|| usage());
            m.insert(k, v);
            i += 2;
        }
        Args(m)
    }
    fn get(&self, k: &str) -> &str {
        self.0.get(k).map(String::as_str).unwrap_or_else(|| {
            eprintln!("missing --{k}");
            usage()
        })
    }
    fn opt(&self, k: &str) -> Option<&str> {
        self.0.get(k).map(String::as_str)
    }
    fn num(&self, k: &str, default: u64) -> u64 {
        self.opt(k).map(|v| v.parse().unwrap_or_else(|_| usage())).unwrap_or(default)
    }
}

/// Peers with a repair address, from a saved `getClusterNodes` result.
fn read_peers(path: &Path) -> Result<Vec<repair::Peer>, String> {
    let v: serde_json::Value =
        serde_json::from_slice(&fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?)
            .map_err(|e| format!("parsing {}: {e}", path.display()))?;
    let nodes = v.get("result").unwrap_or(&v).as_array().ok_or("not a getClusterNodes result")?;
    let mut peers = Vec::new();
    for n in nodes {
        let (Some(id), Some(addr)) = (n["pubkey"].as_str(), n["serveRepair"].as_str()) else { continue };
        let Ok(addr) = addr.parse::<SocketAddr>() else { continue };
        let Ok(id) = bs58::decode(id).into_vec() else { continue };
        let Ok(id) = <[u8; 32]>::try_from(id) else { continue };
        peers.push(repair::Peer { id, addr });
    }
    Ok(peers)
}

pub fn write_shreds(path: &Path, shreds: &[&shred::Shred]) -> Result<(), String> {
    let mut out = Vec::new();
    for s in shreds {
        out.extend_from_slice(&(s.payload.len() as u16).to_le_bytes());
        out.extend_from_slice(&s.payload);
    }
    fs::write(path, out).map_err(|e| format!("writing {}: {e}", path.display()))
}

pub fn read_shreds(path: &Path) -> Result<Vec<shred::Shred>, String> {
    let b = fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let mut out = Vec::new();
    let mut i = 0;
    while i + 2 <= b.len() {
        let n = u16::from_le_bytes([b[i], b[i + 1]]) as usize;
        let p = b.get(i + 2..i + 2 + n).ok_or("truncated shred file")?;
        out.push(shred::Shred::parse(p.to_vec())?);
        i += 2 + n;
    }
    Ok(out)
}

fn cmd_repair(a: &Args) -> Result<(), String> {
    let mut peers = read_peers(Path::new(a.get("nodes")))?;
    let slot = a.num("slot", 0);
    let out = PathBuf::from(a.get("out"));
    fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    // A spread of peers: the list order of getClusterNodes is arbitrary; take every k-th.
    let want = a.num("peers", 64) as usize;
    if peers.len() > want {
        let step = peers.len() / want;
        peers = peers.into_iter().step_by(step.max(1)).take(want).collect();
    }
    let mut client = repair::Client::new()?;
    let mut log = |s: String| {
        eprintln!("{s}");
        let _ = std::io::stderr().flush();
    };
    log(format!("slot {slot}: asking {} peers", peers.len()));
    let got = repair::fetch_slot(&mut client, &peers, slot, a.num("rounds", 20) as usize, &mut log);
    log(format!("{:?}", client.stats));
    let shreds: Vec<&shred::Shred> = got.data.values().collect();
    let path = out.join(format!("shreds-{slot}.bin"));
    write_shreds(&path, &shreds)?;
    log(format!(
        "wrote {} data shreds to {} (complete: {}, last index {:?}, from {} servers)",
        shreds.len(),
        path.display(),
        got.complete(),
        got.last,
        got.servers.len()
    ));
    if !got.complete() {
        return Err(format!("slot {slot} incomplete: {} indices missing", got.missing().len()));
    }
    Ok(())
}

fn cmd_block(a: &Args) -> Result<(), String> {
    let shreds = read_shreds(Path::new(a.get("shreds")))?;
    let leader = match a.opt("leader") {
        Some(l) => Some(
            <[u8; 32]>::try_from(bs58::decode(l).into_vec().map_err(|e| e.to_string())?)
                .map_err(|_| "leader is not 32 bytes")?,
        ),
        None => None,
    };
    let b = block::Block::decode(&shreds, leader.as_ref())?;
    println!("{}", b.summary());
    Ok(())
}

/// The witness that opens a block's footer and final tick at its BlockId. Every batch holds 32
/// data shreds; the footer is the component of the second-last batch and the final tick that
/// of the last (the reader checks both, and that the roots and the parent give the BlockId).
fn cmd_opening(a: &Args) -> Result<(), String> {
    let shreds = read_shreds(Path::new(a.get("shreds")))?;
    let b = block::Block::decode(&shreds, None)?;
    let mut s: Vec<&shred::Shred> = shreds.iter().filter(|s| s.is_data()).collect();
    s.sort_by_key(|s| s.index);
    let n = s.len();
    if n < 96 || n % 32 != 0 || s.iter().any(|x| x.fec_set_index != x.index / 32 * 32) {
        return Err(format!("slot {}: {n} data shreds are not batches of 32, at least three", b.slot));
    }
    // The BlockId's last leaf names the header's parent, as `consensus/src/footer.rs` `compact`
    // reads it; a block that changes its parent later is not one this opening reads.
    if b.markers.iter().any(|m| matches!(m, block::Marker::UpdateParent { .. })) {
        return Err(format!("slot {}: the block updates its parent", b.slot));
    }
    let Some((parent_slot, parent)) = b.markers.iter().find_map(|m| match m {
        block::Marker::Header { parent_slot, parent_block_id } => Some((*parent_slot, *parent_block_id)),
        _ => None,
    }) else {
        return Err(format!("slot {}: no header names the parent", b.slot));
    };
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let mut roots = Vec::new();
    for i in (0..n - 96).step_by(32) {
        roots.push(hex(&s[i].merkle_root()?[..20]));
    }
    let mut five = Vec::new();
    for i in [n - 65, n - 64, n - 33, n - 32, n - 1] {
        five.push(s[i].opening()?.iter().map(|p| hex(p)).collect::<Vec<_>>());
    }
    let doc = serde_json::json!({
        "slot": b.slot,
        "shred_version": b.shred_version,
        "parent": [parent_slot, hex(&parent)],
        "prefix": roots,
        "shreds": five,
    });
    println!("{}", serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?);
    Ok(())
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    if argv.len() < 2 {
        usage()
    }
    let a = Args::parse(&argv[2..]);
    let r = match argv[1].as_str() {
        "repair" => cmd_repair(&a),
        "block" => cmd_block(&a),
        "opening" => cmd_opening(&a),
        "leaf-after" => capture::cmd_leaf_after(Path::new(a.get("leaf")), Path::new(a.get("bank"))),
        "manifest" => capture::cmd_manifest(Path::new(a.get("archive"))),
        "capture" => capture::cmd_capture(&capture::CaptureArgs {
            full: Path::new(a.get("full")),
            incremental: Path::new(a.get("incremental")),
            shreds: Path::new(a.get("shreds")),
            first: a.num("slot", 0),
            last: a.num("to", a.num("slot", 0)),
            end: a.opt("end").map(Path::new),
            svm: Path::new(a.get("svm")),
            out: Path::new(a.get("out")),
        }),
        _ => usage(),
    };
    if let Err(e) = r {
        eprintln!("solcap: {e}");
        std::process::exit(1)
    }
}
