//! The dead drop daemon and its command line clients (see `dragons_breath_condenser::dead_drop_net`).
//!
//! `dragon_dead_drop serve --epoch N --slots N --slot-bytes N [--listen HOST:PORT] [--query-log PATH]
//! [--pid-file PATH] [--rollover-admin-token HEX64]` prints `LISTENING <addr>` and serves one board replica until stopped.
//!
//! `dragon_dead_drop submit --replica A --replica B --out-dir DIR --result FILE... [--deposit-credential FILE...]`
//! seals each file, posts it to both replicas and writes `DIR/ticket-<i>`.
//!
//! `dragon_dead_drop rollover --replica A [--replica B] --rollover-admin-token HEX64` freezes the active epoch
//! immutably for PIR pickup and opens the next epoch for new `/post`s.
//!
//! `dragon_dead_drop pickup --replica A [--replica B] --mode dpf|rlwe|xor --ticket FILE --out FILE`

use std::io::Write;
use std::net::{SocketAddr, TcpListener};
use std::process::ExitCode;
use std::sync::Arc;

use dragons_breath_condenser::dead_drop::{os_rng, Board};
use dragons_breath_condenser::dead_drop_net::{
    pickup_dpf_tcp, pickup_rlwe_tcp, pickup_xor_tcp, rollover_replicated_with_admin_token,
    rollover_tcp_with_admin_token, submit, submit_with_credential, unseal, Replica, Ticket,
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

fn admin_token(args: &Args) -> Result<Option<[u8; 32]>, String> {
    let Some(hex) = args.get("--rollover-admin-token") else {
        return Ok(None);
    };
    if hex.len() != 64 {
        return Err("--rollover-admin-token needs exactly 64 hexadecimal characters".into());
    }
    let mut token = [0u8; 32];
    for (i, byte) in token.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)
            .map_err(|_| "--rollover-admin-token is not hexadecimal")?;
    }
    Ok(Some(token))
}

fn run() -> Result<(), String> {
    let mut raw = std::env::args().skip(1);
    let command = raw.next().ok_or("usage: dragon_dead_drop serve|submit|rollover|pickup ...")?;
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
            let replica = match admin_token(&args)? {
                Some(token) => Replica::new(board, log).with_rollover_admin_token(token),
                None => Replica::new(board, log),
            };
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
            for (i, p) in results.iter().enumerate() {
                let result = std::fs::read(p).map_err(|e| io(p, e))?;
                let ticket = match credentials.get(i) {
                    Some(path) => {
                        let credential = std::fs::read(path).map_err(|e| io(path, e))?;
                        submit_with_credential(r, &credential, &result)
                    }
                    None => submit(r, &result),
                }
                .map_err(|e| e.to_string())?;
                let out = dir.join(format!("ticket-{i}"));
                std::fs::write(&out, ticket.to_bytes()).map_err(|e| io(&out.display().to_string(), e))?;
                println!("{}", out.display());
            }
            Ok(())
        }
        "rollover" => {
            let r = args.replicas()?;
            let token = admin_token(&args)?.ok_or("rollover needs --rollover-admin-token")?;
            let meta = match r.as_slice() {
                [a] => rollover_tcp_with_admin_token(*a, &token),
                [a, b] => rollover_replicated_with_admin_token([*a, *b], &token),
                _ => return Err("rollover needs one or two --replica".into()),
            }
            .map_err(|e| e.to_string())?;
            println!("FROZEN {} ACTIVE {} DIGEST {}", meta.frozen_epoch, meta.active_epoch, meta.digest);
            Ok(())
        }
        "pickup" => {
            let r = args.replicas()?;
            let t = args.need("--ticket")?;
            let ticket = Ticket::from_bytes(&std::fs::read(t).map_err(|e| io(t, e))?).ok_or("not a ticket")?;
            let mut rng = os_rng();
            let sealed = match (args.need("--mode")?, r.as_slice()) {
                ("dpf", [a, b]) => pickup_dpf_tcp([*a, *b], &ticket.receipt, &mut rng),
                ("rlwe", [a, ..]) => pickup_rlwe_tcp(*a, &ticket.receipt, &mut rng),
                ("xor", [a, b]) => pickup_xor_tcp([*a, *b], &ticket.receipt, &mut rng),
                _ => return Err("--mode dpf|xor needs two --replica, --mode rlwe one".into()),
            }
            .map_err(|e| e.to_string())?;
            let plain = unseal(&ticket.key, ticket.receipt.epoch, &sealed).map_err(|e| e.to_string())?;
            let out = args.need("--out")?;
            std::fs::write(out, plain).map_err(|e| io(out, e))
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
