// SPDX-License-Identifier: AGPL-3.0-or-later
//! The owner's and the buyer's tool for market principals and grants
//! ([`dreggference_node::market_authority`]).
//!
//! ```text
//! market-grant key --out FILE
//!     Write a fresh principal key (a 32-byte ML-DSA-44 seed, mode 0600) and print its pin and
//!     public key.
//! market-grant worker-key --out FILE
//!     Write a fresh operator worker seed (57 bytes, the `Ed448` seed its `ML-DSA-44` receipt and
//!     offer key derives from, mode 0600) and print that key's pin and public key.
//! market-grant show (--key FILE | --worker-key FILE)
//!     Print the pin (64 hex) and public key (2624 hex) of a principal key, or of the ML-DSA-44
//!     receipt key an operator's 57-byte worker seed derives (the key that signs its offers).
//! market-grant serve --root-key FILE (--operator PK_HEX | --worker-key FILE) --program HEX
//!                    --genesis HEX --model-id N --expires UNIX_S --out FILE
//!     Issue the serving root's grant to the operator whose offer key is PK_HEX (or the key its
//!     worker seed FILE derives): SERVE on model N
//!     until UNIX_S, for the deployment of that registry program and cluster genesis.
//! market-grant spend --buyer-key FILE --agent PK_HEX --program HEX --genesis HEX
//!                    [--model-id N] --cap N --expires UNIX_S --out FILE
//!     Issue a buyer's grant to its agent: PURCHASE on model N (every model without it), at most
//!     N base units in all, until UNIX_S.
//! market-grant purchase --agent-key FILE --grant FILE --buyer PIN_HEX --program HEX --genesis HEX
//!                       --seller OWNER_HEX --offer HEX --model-id N --order HEX --amount N --out FILE
//!     Present the agent's spending grant for one purchase: AMOUNT for ORDER under the offer
//!     with digest OFFER, paid to the seller's wallet. The file is what the agent hands the
//!     payer (`market-node release STATE LEAF onward FILE`).
//! ```
//! Program ids and genesis hashes are 64 hex digits or base58. A grant file holds the bytes of a
//! `dregg_authmesh::GrantRecord`.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();

use std::{
    fs,
    io::Write,
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
};

use dregg_authmesh::GrantRecord;
use dreggference_node::market_authority::{pin, present, serve_grant, spend_grant, PublicKey, Purchase};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
use dreggference_wire::service_offer::authority::host_id;
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, String>;

const USAGE: &str = "market-grant key --out FILE | worker-key --out FILE | show (--key FILE | --worker-key FILE) | \
serve --root-key FILE (--operator PK_HEX | --worker-key FILE) --program ID --genesis HASH --model-id N --expires UNIX_S --out FILE | \
spend --buyer-key FILE --agent PK_HEX --program ID --genesis HASH [--model-id N] --cap N --expires UNIX_S --out FILE | \
purchase --agent-key FILE --grant FILE --buyer PIN_HEX --program ID --genesis HASH --seller OWNER_HEX --offer HEX --model-id N --order HEX --amount N --out FILE";

struct Args(Vec<(String, String)>);

impl Args {
    fn parse(rest: &[String]) -> Result<Self> {
        let mut pairs = Vec::new();
        let mut it = rest.iter();
        while let Some(flag) = it.next() {
            let name = flag.strip_prefix("--").ok_or_else(|| format!("unexpected {flag}"))?;
            let value = it.next().ok_or_else(|| format!("{flag} needs a value"))?;
            if pairs.iter().any(|(n, _): &(String, String)| n == name) {
                return Err(format!("{flag} given twice"));
            }
            pairs.push((name.to_owned(), value.clone()));
        }
        Ok(Self(pairs))
    }
    fn opt(&self, name: &str) -> Option<&str> {
        self.0.iter().find(|(n, _)| n == name).map(|(_, v)| v.as_str())
    }
    fn get(&self, name: &str) -> Result<&str> {
        self.opt(name).ok_or_else(|| format!("--{name} is required"))
    }
    fn number(&self, name: &str) -> Result<u64> {
        self.get(name)?.parse().map_err(|_| format!("--{name} is not a number"))
    }
    fn only(&self, allowed: &[&str]) -> Result<()> {
        match self.0.iter().find(|(n, _)| !allowed.contains(&n.as_str())) {
            Some((n, _)) => Err(format!("unknown flag --{n}")),
            None => Ok(()),
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(text: &str) -> Option<Vec<u8>> {
    let text = text.trim();
    if text.len() % 2 != 0 {
        return None;
    }
    (0..text.len()).step_by(2).map(|i| u8::from_str_radix(text.get(i..i + 2)?, 16).ok()).collect()
}

/// A 32-byte id as 64 hex digits or base58.
fn id32(text: &str) -> Result<[u8; 32]> {
    if let Some(bytes) = unhex(text).filter(|b| b.len() == 32) {
        return Ok(bytes.try_into().expect("32 bytes"));
    }
    let bytes = bs58::decode(text).into_vec().map_err(|_| format!("{text} is neither 64 hex digits nor base58"))?;
    bytes.try_into().map_err(|_| format!("{text} is not 32 bytes"))
}

fn public_key(text: &str) -> Result<PublicKey> {
    unhex(text).and_then(|b| b.try_into().ok()).ok_or_else(|| "expected an ML-DSA-44 public key: 2624 hex digits".into())
}

fn read_secret<const N: usize>(path: &Path) -> Result<Zeroizing<[u8; N]>> {
    let bytes = Zeroizing::new(fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?);
    let mut out = Zeroizing::new([0u8; N]);
    if bytes.len() != N {
        return Err(format!("{} is not {N} bytes", path.display()));
    }
    out.copy_from_slice(&bytes);
    Ok(out)
}

fn principal_key(path: &Path) -> Result<ReceiptPqKey> {
    Ok(ReceiptPqKey::from_xi(&*read_secret::<32>(path)?))
}

fn worker_key(path: &Path) -> Result<ReceiptPqKey> {
    Ok(ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(*read_secret::<57>(path)?)))
}

/// Create `path` (which must not exist) with mode 0600 and write `bytes`.
fn write_new(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    f.write_all(bytes).and_then(|_| f.sync_all()).map_err(|e| format!("{}: {e}", path.display()))
}

fn show(key: &PublicKey) {
    println!("pin {}", hex(&pin(key)));
    println!("public_key {}", hex(key));
}

fn run(argv: &[String]) -> Result<()> {
    let (command, rest) = argv.split_first().ok_or(USAGE)?;
    let a = Args::parse(rest)?;
    let out = || a.get("out").map(PathBuf::from);
    let host = || Ok::<_, String>(host_id(&id32(a.get("program")?)?, &id32(a.get("genesis")?)?));
    match command.as_str() {
        "key" => {
            a.only(&["out"])?;
            let seed = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "no OS entropy")?);
            write_new(&out()?, &seed[..])?;
            show(ReceiptPqKey::from_xi(&seed).pk());
        }
        "worker-key" => {
            a.only(&["out"])?;
            let seed = Zeroizing::new(draw_os_bytes::<57>().map_err(|_| "no OS entropy")?);
            write_new(&out()?, &seed[..])?;
            show(ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(*seed)).pk());
        }
        "show" => {
            a.only(&["key", "worker-key"])?;
            let key = match (a.opt("key"), a.opt("worker-key")) {
                (Some(k), None) => principal_key(Path::new(k))?,
                (None, Some(w)) => worker_key(Path::new(w))?,
                _ => return Err("give exactly one of --key and --worker-key".into()),
            };
            show(key.pk());
        }
        "serve" => {
            a.only(&["root-key", "operator", "worker-key", "program", "genesis", "model-id", "expires", "out"])?;
            let root = principal_key(Path::new(a.get("root-key")?))?;
            let operator = match (a.opt("operator"), a.opt("worker-key")) {
                (Some(pk), None) => public_key(pk)?,
                (None, Some(w)) => *worker_key(Path::new(w))?.pk(),
                _ => return Err("give exactly one of --operator and --worker-key".into()),
            };
            let record = serve_grant(&root, &host()?, &operator, a.number("model-id")?, a.number("expires")?)
                .map_err(|e| e.to_string())?;
            write_new(&out()?, &record.to_bytes())?;
            println!("serve_root {}", hex(&pin(root.pk())));
        }
        "spend" => {
            a.only(&["buyer-key", "agent", "program", "genesis", "model-id", "cap", "expires", "out"])?;
            let buyer = principal_key(Path::new(a.get("buyer-key")?))?;
            let model = a.opt("model-id").map(|_| a.number("model-id")).transpose()?;
            let record =
                spend_grant(&buyer, &host()?, &public_key(a.get("agent")?)?, model, a.number("cap")?, a.number("expires")?)
                    .map_err(|e| e.to_string())?;
            write_new(&out()?, &record.to_bytes())?;
            println!("buyer {}", hex(&pin(buyer.pk())));
        }
        "purchase" => {
            a.only(&[
                "agent-key", "grant", "buyer", "program", "genesis", "seller", "offer", "model-id", "order", "amount",
                "out",
            ])?;
            let agent = principal_key(Path::new(a.get("agent-key")?))?;
            let grant = fs::read(a.get("grant")?).map_err(|e| format!("--grant: {e}"))?;
            let record = GrantRecord::from_bytes(&grant).map_err(|e| format!("--grant: {e:?}"))?;
            let purchase = Purchase {
                offer: id32(a.get("offer")?)?,
                model_id: a.number("model-id")?,
                order: id32(a.get("order")?)?,
                amount: a.number("amount")?,
            };
            let tag = present(&agent, &record, &host()?, &purchase).map_err(|e| e.to_string())?;
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_err(|e| e.to_string())?
                .as_secs();
            let file = serde_json::json!({
                "seller": hex(&id32(a.get("seller")?)?),
                "amount": purchase.amount,
                "buyer": hex(&id32(a.get("buyer")?)?),
                "agent": hex(agent.pk()),
                "grant": hex(&grant),
                "offer": hex(&purchase.offer),
                "model_id": purchase.model_id,
                "order": hex(&purchase.order),
                "tag": hex(&tag),
                "now_unix_s": now,
            });
            write_new(&out()?, file.to_string().as_bytes())?;
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = run(&argv) {
        eprintln!("market-grant: {e}");
        std::process::exit(2);
    }
}
