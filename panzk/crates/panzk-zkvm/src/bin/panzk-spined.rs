//! `panzk-spined`: the layerless spine host and its bushel host as a network daemon
//! ([`panzk_zkvm::spined`]).
//!
//! ```text
//! panzk-spined init --state-file PATH --chain-id HEX64 --controller MLDSA44_PK_HEX_OR_FILE [--principal MLDSA44_PK_HEX_OR_FILE]...
//! panzk-spined --listen ADDR --state-file PATH
//! ```

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();

use std::net::TcpListener;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use panzk_zkvm::spined::{SpineRpcClient, Spined, SpinedGenesis, TransitionRegistration};

const USAGE: &str = "\
panzk-spined init --state-file PATH --chain-id HEX64 --controller MLDSA44_PK_HEX_OR_FILE
                  [--principal MLDSA44_PK_HEX_OR_FILE]... [--zklean-face FILE]...
                  [--weight-registry-root HEX64] [--meta-floor-spec HEX100] [--meta-layout HEX100]
                  [--native-asset N] [--era-len N] [--nft-depth N] [--tct-log2-capacity N]
                  [--initial-target N] [--genesis-time-ms N] [--min-bond N]
                  [--transition-wprg FILE --transition-lanes N --transition-initial a,b,...
                   [--transition-advice i,j,...]]
    Write a new state file holding the genesis. An existing file is never overwritten.
    --principal enrolls a principal by its 1,312-byte ML-DSA-44 verifying key, as 2,624 hex
    digits or a file containing raw bytes or hex; its index is the one the key's bytes name, and
    init prints it. --controller enrolls the controller of the meta class the same way.
    --zklean-face adds the floor of a ZLFACE interface that class registrations are checked
    against. The one it takes is artifacts/zklean_floor.zlface, the example floor over tabs.
    Register a Lean word program as a recursive cycle with N applications per block, its
    initial state as unsigned decimal words and optional advice word indices, which each
    application publishes, in the order supplied by each lane.

panzk-spined submit-transition --connect ADDR --blocks N --end a,b,... --receipt FILE [--advice FILE]
    Submit the cycle receipt after N blocks and the state it ends in. The node replays the
    latest block from its advice: whitespace-separated unsigned decimal words, one lane after
    another, in the order registered at genesis.

panzk-spined export-transition --connect ADDR --out FILE
    Write the current cycle receipt to a new file and print its block count, state and digest.

panzk-spined --listen ADDR --state-file PATH [--snapshot-every N] [--gpu-policy auto|off]
    Load PATH's verified snapshot when present, replay only its journal tail, and serve the spine
    wire on ADDR (length-prefixed binary frames over TCP). Snapshot every N mutations (256 by
    default; 0 disables snapshots). Every state-changing request is appended to PATH and synced
    before its staged host state is committed. --gpu-policy requires the vulkan feature.";

fn value(args: &mut impl Iterator<Item = String>, flag: &str) -> Result<String, String> {
    args.next().ok_or_else(|| format!("missing value for {flag}"))
}

fn number<T: std::str::FromStr>(args: &mut impl Iterator<Item = String>, flag: &str) -> Result<T, String> {
    value(args, flag)?.parse().map_err(|_| format!("{flag} is not a number"))
}

fn state_words(text: &str, flag: &str) -> Result<Vec<u64>, String> {
    text.split(',').map(str::parse::<u64>).collect::<Result<Vec<_>, _>>()
        .map_err(|_| format!("{flag} expects comma-separated unsigned decimal words"))
}

fn hex<const N: usize>(s: &str, flag: &str) -> Result<[u8; N], String> {
    let bad = || format!("{flag} wants {} hex digits", 2 * N);
    if s.len() != 2 * N || !s.is_ascii() {
        return Err(bad());
    }
    let mut out = [0u8; N];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| bad())?;
    }
    Ok(out)
}

fn principal_public_key(spec: &str, flag: &str) -> Result<[u8; MLDSA44_PK_LEN], String> {
    if spec.len() == 2 * MLDSA44_PK_LEN && spec.bytes().all(|b| b.is_ascii_hexdigit()) {
        return hex(spec, flag);
    }
    let bytes = std::fs::read(spec).map_err(|e| format!("{flag} key file {spec}: {e}"))?;
    if bytes.len() == MLDSA44_PK_LEN {
        return Ok(bytes.try_into().expect("MLDSA44_PK_LEN bytes"));
    }
    let encoded = std::str::from_utf8(&bytes)
        .map_err(|_| format!("{flag} file wants 1,312 raw bytes or 2,624 hex digits"))?;
    hex(encoded.trim(), &format!("{flag} file"))
}

fn init(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut state_file: Option<PathBuf> = None;
    let mut chain_id: Option<[u8; 32]> = None;
    let mut controller: Option<u64> = None;
    let mut genesis = SpinedGenesis::new([0u8; 32], 0);
    let mut program = None;
    let mut lanes = None;
    let mut initial = None;
    let mut advice_indices = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--state-file" => state_file = Some(PathBuf::from(value(&mut args, &flag)?)),
            "--chain-id" => chain_id = Some(hex(&value(&mut args, &flag)?, &flag)?),
            "--controller" => {
                controller = Some(genesis.enroll(principal_public_key(&value(&mut args, &flag)?, &flag)?));
            }
            "--transition-wprg" => program = Some(value(&mut args, &flag)?),
            "--transition-lanes" => lanes = Some(number(&mut args, &flag)?),
            "--transition-initial" => initial = Some(state_words(&value(&mut args, &flag)?, &flag)?),
            "--transition-advice" => {
                let indices = value(&mut args, &flag)?;
                advice_indices = Some(indices.split(',').map(str::parse::<usize>)
                    .collect::<Result<Vec<_>, _>>().map_err(|_| "--transition-advice expects comma-separated word indices")?);
            }
            "--principal" => {
                genesis.enroll(principal_public_key(&value(&mut args, &flag)?, &flag)?);
            }
            "--zklean-face" => {
                let path = value(&mut args, &flag)?;
                let face = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
                genesis.zklean_faces.push(face);
            }
            "--weight-registry-root" => genesis.weight_registry_root = hex(&value(&mut args, &flag)?, &flag)?,
            "--meta-floor-spec" => genesis.meta_floor_spec = hex(&value(&mut args, &flag)?, &flag)?,
            "--meta-layout" => genesis.meta_layout = hex(&value(&mut args, &flag)?, &flag)?,
            "--native-asset" => genesis.native_asset = number(&mut args, &flag)?,
            "--era-len" => genesis.era_len = number(&mut args, &flag)?,
            "--nft-depth" => genesis.nft_depth = number(&mut args, &flag)?,
            "--tct-log2-capacity" => genesis.tct_log2_capacity = number(&mut args, &flag)?,
            "--initial-target" => genesis.initial_target = number(&mut args, &flag)?,
            "--genesis-time-ms" => genesis.genesis_time_ms = number(&mut args, &flag)?,
            "--min-bond" => genesis.min_bond = number(&mut args, &flag)?,
            other => return Err(format!("unknown flag for init: {other}")),
        }
    }
    genesis.chain_id = chain_id.ok_or("init needs --chain-id")?;
    genesis.controller = controller.ok_or("init needs --controller")?;
    if program.is_some() || lanes.is_some() || initial.is_some() || advice_indices.is_some() {
        let path = program.ok_or("transition registration needs --transition-wprg")?;
        genesis.transition = Some(TransitionRegistration {
            lanes: lanes.ok_or("transition registration needs --transition-lanes")?,
            initial: initial.ok_or("transition registration needs --transition-initial")?,
            advice_indices: advice_indices.unwrap_or_default(),
            wprg: std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?,
        });
    }
    let state_file = state_file.ok_or("init needs --state-file")?;
    Spined::create(&state_file, &genesis).map_err(|e| format!("{}: {e}", state_file.display()))?;
    println!("panzk-spined: wrote genesis to {}", state_file.display());
    println!("panzk-spined: controller {}", genesis.controller);
    for key in &genesis.principals {
        println!("panzk-spined: principal {}", dregg_authmesh::PrincipalGenesis::of_key(key).id());
    }
    Ok(())
}

fn submit_transition(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut address = None;
    let mut blocks = None;
    let mut end = None;
    let mut advice = Vec::new();
    let mut receipt = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--connect" => address = Some(value(&mut args, &flag)?),
            "--blocks" => blocks = Some(number(&mut args, &flag)?),
            "--end" => end = Some(state_words(&value(&mut args, &flag)?, &flag)?),
            "--advice" => {
                let path = value(&mut args, &flag)?;
                let text = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
                advice = text.split_whitespace().map(str::parse::<u64>)
                    .collect::<Result<Vec<_>, _>>().map_err(|_| format!("{path}: expected unsigned decimal advice words"))?;
            }
            "--receipt" => receipt = Some(value(&mut args, &flag)?),
            other => return Err(format!("unknown flag for submit-transition: {other}")),
        }
    }
    let address = address.ok_or("submit-transition needs --connect")?;
    let blocks = blocks.ok_or("submit-transition needs --blocks")?;
    let end = end.ok_or("submit-transition needs --end")?;
    let path = receipt.ok_or("submit-transition needs --receipt")?;
    let bytes = std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?;
    let mut client = SpineRpcClient::connect(&address).map_err(|e| format!("{address}: {e}"))?;
    client.submit_transition(blocks, &end, &advice, &bytes).map_err(|e| e.to_string())?;
    println!("accepted blocks={blocks} state={end:?}");
    Ok(())
}

fn export_transition(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut address = None;
    let mut output = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--connect" => address = Some(value(&mut args, &flag)?),
            "--out" => output = Some(value(&mut args, &flag)?),
            other => return Err(format!("unknown flag for export-transition: {other}")),
        }
    }
    let address = address.ok_or("export-transition needs --connect")?;
    let path = output.ok_or("export-transition needs --out")?;
    let mut client = SpineRpcClient::connect(&address).map_err(|e| format!("{address}: {e}"))?;
    let tip = client.export_transition().map_err(|e| e.to_string())?
        .ok_or("the node has no accepted recursive transition yet")?;
    let mut file = std::fs::File::create_new(&path).map_err(|e| format!("{path}: {e}"))?;
    file.write_all(&tip.receipt).and_then(|()| file.sync_all()).map_err(|e| format!("{path}: {e}"))?;
    let digest: String = tip.tip.digest.iter().map(|w| format!("{w:016x}")).collect();
    println!(
        "exported blocks={} state={:?} digest={digest} bytes={} path={path}",
        tip.tip.blocks, tip.tip.state, tip.receipt.len()
    );
    Ok(())
}

#[cfg(feature = "vulkan")]
fn configure_gpu(policy: Option<&str>) -> Result<(), String> {
    use dsig_slab::gpu::{GpuPolicy, set_gpu_policy};
    match policy {
        None => Ok(()),
        Some("auto") => {
            set_gpu_policy(GpuPolicy::Auto);
            Ok(())
        }
        Some("off") => {
            set_gpu_policy(GpuPolicy::Off);
            Ok(())
        }
        Some(other) => Err(format!("--gpu-policy wants auto or off, not {other}")),
    }
}

#[cfg(not(feature = "vulkan"))]
fn configure_gpu(policy: Option<&str>) -> Result<(), String> {
    match policy {
        None => Ok(()),
        Some(_) => Err("--gpu-policy requires a build with --features vulkan".to_string()),
    }
}

fn serve(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut listen: Option<String> = None;
    let mut state_file: Option<PathBuf> = None;
    let mut snapshot_every = panzk_zkvm::spined::DEFAULT_SNAPSHOT_EVERY;
    let mut gpu_policy: Option<String> = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--listen" => listen = Some(value(&mut args, &flag)?),
            "--state-file" => state_file = Some(PathBuf::from(value(&mut args, &flag)?)),
            "--snapshot-every" => snapshot_every = number(&mut args, &flag)?,
            "--gpu-policy" => gpu_policy = Some(value(&mut args, &flag)?),
            other => return Err(format!("unknown flag: {other}")),
        }
    }
    configure_gpu(gpu_policy.as_deref())?;
    let listen = listen.ok_or("missing --listen ADDR")?;
    let state_file = state_file.ok_or("missing --state-file PATH")?;
    let spined = Spined::open_with_snapshot_every(&state_file, snapshot_every)
        .map_err(|e| format!("{}: {e}", state_file.display()))?;
    let listener = TcpListener::bind(&listen).map_err(|e| format!("{listen}: {e}"))?;
    let host = spined.host();
    let state = host.state();
    println!(
        "panzk-spined: serving {} | height={} era={} bushel_log={}",
        listener.local_addr().map_err(|e| e.to_string())?,
        state.height,
        state.era_ring.era,
        host.bushel_host().log().len()
    );
    drop(host);
    spined.serve(&listener).map_err(|e| format!("state file write failed, stopping: {e}"))
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1).peekable();
    let result = match args.peek().map(String::as_str) {
        None | Some("-h") | Some("--help") => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Some("init") => {
            args.next();
            init(args)
        }
        Some("submit-transition") => {
            args.next();
            submit_transition(args)
        }
        Some("export-transition") => {
            args.next();
            export_transition(args)
        }
        Some(_) => serve(args),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("panzk-spined: {e}");
            ExitCode::FAILURE
        }
    }
}
