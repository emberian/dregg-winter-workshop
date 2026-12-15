//! The dead drop daemon and its command line clients (see `dragons_breath_condenser::dead_drop_net`).
//!
//! `dragon_dead_drop serve --epoch N --slots N --slot-bytes N [--listen HOST:PORT] [--query-log PATH]
//! [--pid-file PATH] [--admin-token HEX64 --sync-token HEX64] [--max-connections N] [--max-pir-inflight N]
//! [--deposit-admission relay-stamp --stamp-mint-pk FILE --stamp-relay-id N --stamp-epoch N]`
//! prints `LISTENING <addr>` and serves one board replica until stopped. With deposit admission,
//! every `/post` and every `/pir-*` request spends one `DRGSTMP2` stamp minted under the
//! `ML-DSA-44` public key in `--stamp-mint-pk` (raw `1,312 B`) for this relay id and epoch.
//! `--admin-token` is this replica's own operator secret (seal, rollover, quarantine);
//! `--sync-token` is the distinct secret the reconciliation coordinator presents for the
//! diff / fetch / merge data plane.
//!
//! `dragon_dead_drop submit --replica A --replica B --out-dir DIR --result FILE... [--deposit-credential FILE...]`
//! seals each file, posts it to both replicas and writes `DIR/ticket-<i>`.
//! Use a private directory for one batch. Retry with the same ordered inputs
//! and replicas. Keep hidden outbox files private, they contain decryption keys.
//! Only hand the recipient their ticket. Use a new directory for a new batch.
//! An interrupted paid post may have spent a stamp. For read-only recovery
//! after rollover, repeat the original command and append a pair of fresh
//! `--recovery-credential FILE` arguments per result, in replica order.
//! The deposit credential file still identifies a paid attempt.
//!
//! `dragon_dead_drop republish --source DIR/.ticket-I.outbox --out-dir NEW_DIR --replica A --replica B [--deposit-credential FILE]`
//! republishes a retained completed result under a new ticket.
//!
//! `dragon_dead_drop rollover --replica A --admin-token HEX64 [--replica B --admin-token HEX64
//! --sync-token HEX64 --sync-token HEX64 --epoch E]` freezes the active epoch immutably for PIR pickup and
//! opens the next epoch for new `/post`s. Tokens pair with `--replica` in order. With two replicas
//! it seals both, reconciles them slot by slot and bucket by bucket (conflicting slots are masked
//! and quarantined on each replica), and freezes both under one fence digest.
//! Pin --epoch on both the initial two-replica command and retries. Without
//! a pin, a pair that has already advanced together begins a fresh rollover.
//!
//! `dragon_dead_drop pickup --replica A [--replica B] --mode dpf|rlwe|xor --ticket FILE --out FILE`
//! Publish privately without replacing other files. For paid pickup, add
//! one `--pickup-credential FILE` per replica in order.

#[path = "dragon_dead_drop/delivery.rs"]
mod delivery;

use std::io::Write;
use std::net::{SocketAddr, TcpListener};
use std::process::ExitCode;
use std::sync::Arc;

use dragons_breath_condenser::dead_drop::{os_rng, Board};
use dragons_breath_condenser::dead_drop_net::{
    pickup_dpf_tcp, pickup_rlwe_tcp, pickup_xor_tcp, rollover_replicated_with_admin_token,
    pickup_xor_tcp_with_credentials, pickup_rlwe_tcp_with_credential, rollover_replicated_at,
    rollover_tcp_with_admin_token, pickup_dpf_tcp_with_credentials, unseal, Replica, ReplicaTokens, Ticket,
    DEFAULT_MAX_CONNECTIONS, DEFAULT_MAX_PIR_INFLIGHT,
};
use dregg_onion::stamps::{
    PqMintPublicKey, RelayStampVerifier, StampTier, TierMintKeys, MLDSA44_PK_BYTES,
};

struct Args(Vec<(String, String)>);

impl Args {
    fn all<'a>(&'a self, k: &'a str) -> impl Iterator<Item = &'a str> + 'a {
        self.0.iter().filter(move |(f, _)| f == k).map(|(_, v)| v.as_str())
    }
    fn get(&self, k: &str) -> Option<&str> {
        self.0.iter().find(|(f, _)| f == k).map(|(_, v)| v.as_str())
    }
    fn need(&self, k: &str) -> Result<&str, String> {
        self.get(k).ok_or_else(|| format!("{k} is required"))
    }
    fn number<T: std::str::FromStr>(&self, k: &str) -> Result<T, String> {
        self.need(k)?.parse().map_err(|_| format!("{k} needs a number"))
    }
    fn replicas(&self) -> Result<Vec<SocketAddr>, String> {
        self.all("--replica").map(|a| a.parse().map_err(|e| format!("{a}: {e}"))).collect()
    }
}

fn token_hex(flag: &str, hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 || !hex.is_ascii() {
        return Err(format!("{flag} needs exactly 64 hexadecimal characters"));
    }
    let mut token = [0u8; 32];
    for (i, byte) in token.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| format!("{flag} is not hexadecimal"))?;
    }
    Ok(token)
}

/// Every `flag` value, decoded, in command-line order.
fn tokens(args: &Args, flag: &str) -> Result<Vec<[u8; 32]>, String> {
    args.all(flag).map(|hex| token_hex(flag, hex)).collect()
}

/// The stamp admission policy named on the command line, if any.
fn deposit_admission(args: &Args) -> Result<Option<RelayStampVerifier>, String> {
    match args.get("--deposit-admission") {
        None => Ok(None),
        Some("relay-stamp") => {
            let path = args.need("--stamp-mint-pk")?;
            let raw = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            let bytes: [u8; MLDSA44_PK_BYTES] =
                raw.try_into().map_err(|_| format!("{path}: need a raw {MLDSA44_PK_BYTES}-byte ML-DSA-44 key"))?;
            let pk = PqMintPublicKey::from_bytes(bytes).map_err(|e| format!("{path}: {e:?}"))?;
            Ok(Some(RelayStampVerifier::new(
                args.number("--stamp-relay-id")?,
                args.number("--stamp-epoch")?,
                TierMintKeys::single(StampTier::StatelessDeadDropPir, pk),
                1024,
                1 << 20,
            )))
        }
        Some(other) => Err(format!("unknown --deposit-admission {other} (relay-stamp)")),
    }
}

fn run() -> Result<(), String> {
    let mut raw = std::env::args().skip(1);
    let command = raw.next().ok_or("usage: dragon_dead_drop serve|submit|republish|rollover|pickup ...")?;
    let mut args = Vec::new();
    while let Some(f) = raw.next() {
        let v = raw.next().ok_or_else(|| format!("{f} needs a value"))?;
        args.push((f, v));
    }
    let args = Args(args);
    let io = |p: &str, e: std::io::Error| format!("{p}: {e}");
    match command.as_str() {
        "serve" => {
            let board = Board::new(args.number("--epoch")?, args.number("--slots")?, args.number("--slot-bytes")?)
                .map_err(|e| e.to_string())?;
            let log = match args.get("--query-log") {
                Some(p) => Some(std::fs::File::create(p).map_err(|e| io(p, e))?),
                None => None,
            };
            let listen = args.get("--listen").unwrap_or("127.0.0.1:0");
            let listener = TcpListener::bind(listen).map_err(|e| io(listen, e))?;
            let addr = listener.local_addr().map_err(|e| e.to_string())?;
            if let Some(p) = args.get("--pid-file") {
                std::fs::write(p, format!("{}\n", std::process::id())).map_err(|e| io(p, e))?;
            }
            println!("LISTENING {addr}");
            std::io::stdout().flush().map_err(|e| e.to_string())?;
            let max_connections = match args.get("--max-connections") {
                Some(_) => args.number("--max-connections")?,
                None => DEFAULT_MAX_CONNECTIONS,
            };
            let max_pir_inflight = match args.get("--max-pir-inflight") {
                Some(_) => args.number("--max-pir-inflight")?,
                None => DEFAULT_MAX_PIR_INFLIGHT,
            };
            let mut replica = Replica::new(board, log).with_limits(max_connections, max_pir_inflight);
            match (tokens(&args, "--admin-token")?.as_slice(), tokens(&args, "--sync-token")?.as_slice()) {
                ([], []) => {}
                ([admin], [sync]) => {
                    replica = replica.with_admin_tokens(*admin, *sync).map_err(|e| e.to_string())?;
                }
                _ => return Err("serve takes one --admin-token and one distinct --sync-token, or neither".into()),
            }
            if let Some(verifier) = deposit_admission(&args)? {
                replica = replica.with_relay_stamp_admission(verifier);
            }
            Arc::new(replica).serve(listener).map_err(|e| e.to_string())
        }
        "submit" => {
            let r = args.replicas()?;
            let r: [SocketAddr; 2] = r.try_into().map_err(|_| "submit needs exactly two --replica")?;
            let dir = std::path::Path::new(args.need("--out-dir")?);
            let results: Vec<&str> = args.all("--result").collect();
            let credentials: Vec<&str> = args.all("--deposit-credential").collect();
            if !credentials.is_empty() && credentials.len() != results.len() {
                return Err("provide one --deposit-credential per --result, or none".into());
            }
            let recovery: Vec<_> = args.all("--recovery-credential").collect();
            if !recovery.is_empty() && (credentials.is_empty() || recovery.len() != 2 * results.len()) {
                return Err("recovery requires the original deposit and two fresh recovery credentials per result".into());
            }
            if results.is_empty() || r[0] == r[1] {
                return Err("submit requires a result and two distinct replicas".into());
            }
            for (i, p) in results.iter().enumerate() {
                let result = std::fs::read(p).map_err(|e| io(p, e))?;
                let credential = credentials.get(i).map(|p| std::fs::read(p).map_err(|e| io(p,e))).transpose()?;
                let out = if recovery.is_empty() {
                    delivery::submit_once(dir, i, r, &result, credential.as_deref())?
                } else {
                    let read = |name: &str| std::fs::read(name).map_err(|e| io(name, e));
                    let a = read(recovery[2 * i])?;
                    let b = read(recovery[2 * i + 1])?;
                    delivery::submit_with_recovery(dir, i, r, &result, credential.as_deref(), Some([&a, &b]))?
                };
                println!("{}", out.display());
            }
            Ok(())
        }
        "republish" => {
            let peers: [SocketAddr; 2] = args.replicas()?.try_into().map_err(|_| "republish needs two --replica")?;
            if peers[0] == peers[1] || args.all("--deposit-credential").count() > 1 {
                return Err("republish needs distinct replicas and at most one credential".into());
            }
            let source = std::path::Path::new(args.need("--source")?);
            let out = std::path::Path::new(args.need("--out-dir")?);
            let credential = args.get("--deposit-credential").map(|p| std::fs::read(p).map_err(|e| io(p,e))).transpose()?;
            let path = delivery::republish(source, out, peers, credential.as_deref())?;
            println!("{}", path.display());
            Ok(())
        }
        "rollover" => {
            let r = args.replicas()?;
            if args.all("--epoch").count() > 1 {
                return Err("rollover accepts one --epoch".into());
            }
            let admin = tokens(&args, "--admin-token")?;
            let sync = tokens(&args, "--sync-token")?;
            let meta = match (r.as_slice(), admin.as_slice(), sync.as_slice()) {
                ([a], [token], []) if args.get("--epoch").is_none() => rollover_tcp_with_admin_token(*a, token),
                ([a, b], [ta, tb], [sa, sb]) => {
                    let operators = [ReplicaTokens { admin: *ta, sync: *sa }, ReplicaTokens { admin: *tb, sync: *sb }];
                    if args.get("--epoch").is_some() {
                        rollover_replicated_at([*a, *b], &operators, args.number("--epoch")?)
                    } else {
                        rollover_replicated_with_admin_token([*a, *b], &operators)
                    }
                }
                _ => {
                    return Err(
                        "rollover needs one --replica with its --admin-token, or two --replica each with an --admin-token and a --sync-token"
                            .into(),
                    )
                }
            }
            .map_err(|e| e.to_string())?;
            println!("FROZEN {} ACTIVE {} DIGEST {}", meta.frozen_epoch, meta.active_epoch, meta.digest);
            Ok(())
        }
        "pickup" => {
            let r = args.replicas()?;
            let t = args.need("--ticket")?;
            let ticket = Ticket::from_bytes(&std::fs::read(t).map_err(|e| io(t, e))?).ok_or("not a ticket")?;
            let out = std::path::Path::new(args.need("--out")?);
            let credentials: Vec<_> = args.all("--pickup-credential")
                .map(|p| std::fs::read(p).map_err(|e| io(p, e))).collect::<Result<_, _>>()?;
            delivery::preflight(out, credentials.is_empty())?;
            if r.len() == 2 && r[0] == r[1] {
                return Err("pickup requires distinct replicas".into());
            }
            let mut rng = os_rng();
            let sealed = match (args.need("--mode")?, r.as_slice(), credentials.as_slice()) {
                ("dpf", [a, b], [ca, cb]) =>
                    pickup_dpf_tcp_with_credentials([*a, *b], [ca, cb], &ticket.receipt, &mut rng),
                ("xor", [a, b], [ca, cb]) =>
                    pickup_xor_tcp_with_credentials([*a, *b], [ca, cb], &ticket.receipt, &mut rng),
                ("rlwe", [a], [ca]) => pickup_rlwe_tcp_with_credential(*a, ca, &ticket.receipt, &mut rng),
                ("dpf", [a, b], []) => pickup_dpf_tcp([*a, *b], &ticket.receipt, &mut rng),
                ("rlwe", [a], []) => pickup_rlwe_tcp(*a, &ticket.receipt, &mut rng),
                ("xor", [a, b], []) => pickup_xor_tcp([*a, *b], &ticket.receipt, &mut rng),
                _ => return Err("dpf and xor need two replicas, rlwe needs one. Supply one pickup credential per replica or none.".into()),
            }
            .map_err(|e| e.to_string())?;
            let plain = unseal(&ticket.key, ticket.receipt.epoch, &sealed).map_err(|e| e.to_string())?;
            delivery::publish(out, &plain)
        }
        c => Err(format!("unknown command {c}")),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("dragon_dead_drop: {e}");
            ExitCode::FAILURE
        }
    }
}
