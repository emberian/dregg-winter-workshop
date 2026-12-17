//! Compare verified Run10 routes. Lean selects the smallest shared archive.
//! route-compare NATIVE AGENT ELF SELECT [--save NEW_DIR] [--profile PROFILE]
//! route-compare pin [--names credit expire second] [--omitted]
//! route-compare resume DIR PIN [--approved ELF] [--limit BYTES] [--names ...] [--omitted]
//! The caller supplies FROZEN_CERT, BANK_XOF, SELECT and the separately held
//! request pin. Observations grant no publication or payment authority.
//!
//! Each native envelope or per-bank packet counts as one loss unit. The
//! fragment registration is shared. Warm profiles can use an already held
//! ELF until it is lost; cold profiles cannot. Costs exclude local policy,
//! verifier software, and the planning scan. The receiver trusts the local
//! Run10 epoch-zero voter. Omitted-body proofs do not establish privacy.
use checkpoint_relay::{bank, delta, deployment};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use sha3::Keccak256;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::Read,
    path::{Path, PathBuf},
    process::Command,
};
#[path = "route_compare/selection.rs"]
mod selection;
#[cfg(test)]
#[path = "route_compare/tests.rs"]
mod tests;
#[path = "route_compare/verify.rs"]
mod verify;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Names = BTreeSet<&'static str>;
type Inventory = BTreeMap<&'static str, Vec<Vec<u8>>>;
type Records = Vec<bank::Record>;
const ORDER: [&str; 3] = ["credit", "expire", "second"];
const ROOTS: [&str; 3] = [
    "674925089a01f2d22241ba0ba8cf3019888e7391c87b451e05f69b234ed758dc",
    "0d7e18cedc09506232ffa389bb2f57664e8d9f486af791f5a7e620a79a2f9918",
    "86ad098f50823a595902135a96730f75ed175aa69017e0224821b1c6d5077295",
];
const BLOCKS: [&str; 2] = [
    "6c16374ab4d24dcc2ee08f3317d20ee89db54c32c89c11b046ef8e7ec89ef818",
    "6c7f27c5b1971a532d8f5a2a36dacc63012548d6d19468eee7fccc0b2c4d391a",
];
const SCOPE: &str = "3c666f493250e95fc018913b63a08e5544c4aeac38e84545bd7fae2ed9f5c88f";
const REG_DIGEST: &str = "bc8793463504623bef3123d9486498c45b146dc9a24783903ed7ec507ff65124";
const ELF: &str = "approved.so";
const REG: &str = "registration.json";
const NATIVE: [&str; 4] = ["full", "history-full", "compact", "history-compact"];
const PACKETS: [[&str; 2]; 2] = [
    ["public-credit", "proof-credit"],
    ["public-expire", "proof-expire"],
];

fn require(ok: bool, reason: &'static str) -> Result<()> {
    if !ok {
        return Err(reason.into());
    }
    Ok(())
}

#[derive(Clone)]
struct Demand {
    ids: Vec<usize>,
    omitted: bool,
}
impl Demand {
    fn new(labels: &[String], omitted: bool) -> Result<Self> {
        require((1..=64).contains(&labels.len()), "expected 1..64 requests")?;
        let ids = labels
            .iter()
            .map(|s| ORDER.iter().position(|&n| n == s).ok_or("unknown order"))
            .collect::<std::result::Result<_, _>>()?;
        Ok(Self { ids, omitted })
    }
    fn labels(&self) -> Vec<&'static str> {
        self.ids.iter().map(|&i| ORDER[i]).collect()
    }
    fn facts(&self) -> Vec<String> {
        self.ids
            .iter()
            .map(|&i| format!("accepted:{}", ROOTS[i]))
            .collect()
    }
    fn pin(&self) -> String {
        // Preserve the existing spaced JSON encoding on this closed alphabet.
        let scope = json!([
            "Run10/observations/v1", SCOPE, REG_DIGEST,
            {"credit": BLOCKS[0], "expire": BLOCKS[1]},
            self.labels(), self.facts(), self.omitted
        ]);
        let text = scope.to_string().replace(',', ", ").replace("\":", "\": ");
        hex::encode(Sha256::digest(text))
    }
    fn banks(&self) -> Vec<usize> {
        let mut banks = vec![];
        for i in &self.ids {
            let b = usize::from(*i != 0);
            if !banks.contains(&b) {
                banks.push(b)
            }
        }
        banks
    }
}

struct Tools {
    cert: PathBuf,
    xof: PathBuf,
    pins: Value,
}
impl Tools {
    fn load() -> Result<Self> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let cert = env::var_os("FROZEN_CERT")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("agave/target/debug/frozen-cert"));
        let xof = env::var_os("BANK_XOF")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("../panzk/research/bank/target/release/bank-xof"));
        let mut pins: Value =
            serde_json::from_slice(include_bytes!("../../research/deployment/pins.json"))?;
        pins.sort_all_objects();
        require(
            hex::encode(Sha256::digest(serde_json::to_vec(&pins)?)) == SCOPE,
            "receiver policy changed",
        )?;
        Ok(Self { cert, xof, pins })
    }
}

fn layout() -> BTreeMap<&'static str, Vec<String>> {
    let mut paths = BTreeMap::from([(REG, vec![REG.into()]), (ELF, vec![ELF.into()])]);
    for name in NATIVE {
        paths.insert(name, vec![format!("{name}.gz")]);
    }
    for (b, [public, proof]) in PACKETS.iter().copied().enumerate() {
        let bank = ORDER[b];
        paths.insert(
            public,
            vec![format!("public/packets/{bank}/public.json.gz")],
        );
        paths.insert(
            proof,
            vec![
                format!("proof/packets/{bank}/manifest.json"),
                format!("proof/packets/{bank}/proof.bin"),
            ],
        );
    }
    paths
}

fn snapshot(path: &Path) -> Result<Option<Vec<u8>>> {
    let file = match fs::File::open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    let meta = file.metadata()?;
    require(
        meta.is_file() && meta.len() <= 32 << 20,
        "invalid evidence file",
    )?;
    let mut bytes = vec![];
    file.take(meta.len() + 1).read_to_end(&mut bytes)?;
    require(
        bytes.len() as u64 == meta.len(),
        "size changed while reading",
    )?;
    Ok(Some(bytes))
}

fn inventory(native: &Path, agent: &Path, approved: Option<&Path>) -> Result<Inventory> {
    let mut out = Inventory::new();
    for (group, paths) in layout() {
        if group == ELF {
            if let Some(path) = approved {
                if let Some(raw) = snapshot(path)? {
                    out.insert(ELF, vec![raw]);
                }
            }
        } else if group == REG {
            for dir in ["", "public", "proof"] {
                if let Some(raw) = snapshot(&agent.join(dir).join(REG))? {
                    out.insert(REG, vec![raw]);
                    break;
                }
            }
        } else {
            let dir = if NATIVE.contains(&group) {
                native
            } else {
                agent
            };
            let files = paths
                .iter()
                .map(|p| snapshot(&dir.join(p)))
                .collect::<Result<Option<Vec<_>>>>()?;
            if let Some(files) = files {
                out.insert(group, files);
            }
        }
    }
    Ok(out)
}

fn export(dir: &Path, items: &Inventory, kept: &Names) -> Result<()> {
    let paths = layout();
    fs::create_dir(dir)?;
    for &g in kept {
        if g == ELF {
            continue;
        }
        for (rel, raw) in paths[g].iter().zip(&items[g]) {
            let path = dir.join(rel);
            fs::create_dir_all(path.parent().ok_or("archive path")?)?;
            fs::write(path, raw)?;
        }
    }
    Ok(())
}

fn options(args: &[String]) -> Result<(Demand, Option<PathBuf>, usize)> {
    let mut names = ORDER.map(String::from).to_vec();
    let (mut omitted, mut approved, mut limit) = (false, None, usize::MAX);
    let mut input = args.iter().peekable();
    while let Some(arg) = input.next() {
        match arg.as_str() {
            "--omitted" => omitted = true,
            "--approved" => approved = Some(PathBuf::from(input.next().ok_or("missing ELF")?)),
            "--limit" => limit = input.next().ok_or("missing limit")?.parse()?,
            "--names" => {
                names.clear();
                while input.peek().is_some_and(|s| !s.starts_with("--")) {
                    names.push(input.next().unwrap().clone());
                }
            }
            _ => return Err("unknown option".into()),
        }
    }
    Ok((Demand::new(&names, omitted)?, approved, limit))
}

fn run(args: &[String]) -> Result<Value> {
    match args {
        [cmd, dir, pin, rest @ ..] if cmd == "resume" => {
            let (q, approved, limit) = options(rest)?;
            require(q.pin() == *pin, "request changed")?;
            let items = inventory(Path::new(dir), Path::new(dir), approved.as_deref())?;
            selection::resume(&Tools::load()?, &q, &items, limit)
        }
        [native, agent, elf, selector, rest @ ..] => {
            let (mut save, mut profile) = (None, "warm");
            let mut opts = rest.iter();
            while let Some(flag) = opts.next() {
                let value = opts.next().ok_or("missing argument")?;
                match flag.as_str() {
                    "--save" => save = Some(Path::new(value)),
                    "--profile" => profile = value.as_str(),
                    _ => return Err("unknown option".into()),
                }
            }
            let q = Demand::new(&ORDER.map(String::from), false)?;
            let items = inventory(Path::new(native), Path::new(agent), Some(Path::new(elf)))?;
            selection::compare(
                &Tools::load()?,
                &q,
                &items,
                Path::new(selector),
                save,
                profile,
            )
        }
        _ => Err("expected NATIVE AGENT APPROVED_ELF SELECT or resume DIR PIN".into()),
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    if let [cmd, rest @ ..] = args.as_slice() {
        if cmd == "pin" {
            println!("{}", options(rest)?.0.pin());
            return Ok(());
        }
    }
    println!("{}", run(&args)?);
    Ok(())
}
