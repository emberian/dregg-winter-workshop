//! Local D12 circulation. The agent gets a single Lair exercise over the
//! exact body. Only the holder constructs the spend, and the ordered host
//! receives no input opening, destination opening or agent debit witness.
use super::{
    close, draw_os_bytes, mandate::circulation as agent, r1_report, sha256, tier, LocalMarket,
    ReceiptPqKey, Result, quote,
};
use dreggference_node::paid_service::compact::circulate::{
    discover, prove, prove_payment, refresh,
};
use dreggference_sdk::dreggfi_router::{
    ledger::onward_change,
    local_market::{
        circulation_binding, circulation_digest, private_payment_binding, CIRCULATION_CONTEXT,
    },
    ChainShieldedPool,
};
use dreggference_wire::{pool5::Pool5SpendPublic, pool5_joinsplit::pool5_joinsplit_memo_hash};
use panzk_passkey_wasm::pool5::{Pool5VaultInput, Pool5WalletDescriptor, WasmPool5Vault};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    fs,
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::Path,
};
use zeroize::Zeroizing;

type Pin = [u8; 32];
const LIMIT: usize = 18 << 20;
fn pin(value: &str) -> Result<Pin> {
    let mut out = [0; 32];
    if bs58::decode(value).onto(&mut out[..])? != 32 {
        return Err("expected 32-byte checkpoint".into());
    }
    Ok(out)
}
fn label(p: Pin) -> String {
    bs58::encode(p).into_string()
}
fn private(dir: &Path) -> Result<()> {
    let m = dir.symlink_metadata()?;
    // SAFETY: geteuid takes no parameters.
    if !m.is_dir() || m.uid() != unsafe { libc::geteuid() } || m.mode() & 0o077 != 0 {
        return Err("use an owner-only wallet directory".into());
    }
    Ok(())
}
fn wallet(dir: &Path) -> Result<(WasmPool5Vault, ReceiptPqKey)> {
    private(dir)?;
    let seed = Zeroizing::new(close::read(&dir.join("custody"), 64)?);
    if seed.len() != 64 {
        return Err("invalid local credential".into());
    }
    Ok((
        WasmPool5Vault::open(seed[..32].try_into()?, None)?,
        ReceiptPqKey::from_xi(seed[32..].try_into()?),
    ))
}
// A paid worker can also receive and reuse change under the same credential.
fn holder(dir: &Path, m: &LocalMarket) -> Result<(WasmPool5Vault, ReceiptPqKey)> {
    private(dir)?;
    if dir.join("retained-note.bin").try_exists()? {
        let (_, owner, seed, _, _) = r1_report::worker_receipt(dir, m)?;
        return Ok((WasmPool5Vault::open(seed, None)?, owner));
    }
    wallet(dir)
}

fn create(dir: &Path) -> Result<Value> {
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    let seed = Zeroizing::new(draw_os_bytes::<64>().map_err(|_| "wallet entropy unavailable")?);
    close::retain(dir, "custody", &seed[..])?;
    let (vault, _) = wallet(dir)?;
    close::retain(dir, "descriptor", &vault.descriptor().encode())?;
    Ok(json!({"owner":label(vault.owner_root())}))
}

// Open one output of an accepted payment against the current head. A note
// its holder has already spent no longer opens.
fn open(ledger: &Path, dir: &Path, paid: Pin, slot: u8) -> Result<Value> {
    let m = LocalMarket::open(ledger)?;
    let (wallet, _) = holder(dir, &m)?;
    let pool = m.pool().ok_or("empty market")?;
    let input = refresh(pool, &wallet, incoming(&m, &wallet, paid, slot)?)?;
    Ok(
        json!({"amount":input.note.amount,"index":input.leaf_idx,"vault":pool.vault_balance(&quote())}),
    )
}

// A pin is only an index into the trusted ordered history. Derive placement
// from the predecessor. Authenticate and decrypt both frames locally.
fn incoming(m: &LocalMarket, v: &WasmPool5Vault, paid: Pin, slot: u8) -> Result<Pool5VaultInput> {
    let prior = m.snapshot(m.predecessor(paid)?.ok_or("missing payment parent")?)?;
    let after = m.snapshot(paid)?;
    let first = prior.tree().len();
    let offset = prior.published_memos().len();
    if after.tree().len() != first + 3
        || after.published_memos().len() != offset + 2
        || prior.vault_balance(&quote()) != after.vault_balance(&quote())
    {
        return Err("not an internal payment".into());
    }
    let frames = &after.published_memos()[offset..];
    let hash = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
    discover(&after, v, first, offset, hash, slot)
}

// One wallet-local journal per ordered predecessor and source nullifier.
// The signed exercise and body survive loss of the commit reply together.
// Amounts and counterparties are supplied by the original private order.
#[derive(Serialize, Deserialize)]
struct Packet {
    dummy: Pin,
    commitments: [Pin; 3],
    proof: Vec<u8>,
    frames: Vec<Vec<u8>>,
    mandate: Vec<u8>,
    signature: Vec<u8>,
}
struct Source {
    wallet: WasmPool5Vault,
    owner: ReceiptPqKey,
    input: Pool5VaultInput,
    channel: Pin,
    ticket: Option<Pin>,
}
impl Source {
    fn from_receipt(worker: &Path, m: &LocalMarket) -> Result<Self> {
        let (terms, owner, seed, note, effect) = r1_report::worker_receipt(worker, m)?;
        let wallet = WasmPool5Vault::open(seed, None)?;
        let (input, _) = note.open(&wallet, terms, effect)?;
        Ok(Self {
            wallet,
            owner,
            input,
            channel: terms.channel,
            ticket: Some(effect),
        })
    }
    fn from_payment(dir: &Path, m: &LocalMarket, paid: Pin, slot: u8) -> Result<Self> {
        let (wallet, owner) = holder(dir, m)?;
        let input = incoming(m, &wallet, paid, slot)?;
        Ok(Self {
            wallet,
            owner,
            input,
            channel: paid,
            ticket: None,
        })
    }
    fn nf(&self, pool: &ChainShieldedPool) -> Pin {
        self.wallet.compute_nullifier(
            &self.input.note.commitment(),
            self.input.leaf_idx,
            &pool.pool_scope(),
        )
    }
}

// `authorize` hands the order to the agent and returns its signed exercise
// with the debit proof. The CLI launches the agent as a separate process.
fn pay(
    ledger: &Path,
    dir: &Path,
    origin: Option<(Pin, u8)>,
    args: &[String],
    authorize: impl FnOnce(&agent::Order, &ReceiptPqKey) -> Result<Vec<u8>>,
) -> Result<Value> {
    let [destination, amount, cap] = args else {
        return Err("expected DESCRIPTOR AMOUNT CAP".into());
    };
    private(dir)?;
    let _lock = close::lock(dir)?;
    let recipient = Pool5WalletDescriptor::decode(&close::read(Path::new(destination), 1728)?)?;
    recipient.verify()?;
    let amount = amount.parse::<u64>()?;
    let cap = cap.parse::<u64>()?;
    let m = LocalMarket::open(ledger)?;
    let source = match origin {
        None => Source::from_receipt(dir, &m)?,
        Some((paid, slot)) => Source::from_payment(dir, &m, paid, slot)?,
    };
    let balance = source.input.note.amount;
    // Dreggference.D12Room.onward64 decides the purchase and gives the change.
    let change = onward_change(balance, amount, cap)
        .ok_or("expected positive payment below balance and within u24 cap")?;
    let nf = source.nf(m.pool().ok_or("empty ledger")?);
    let accepted = m.first_spend(nf)?;
    let base = match accepted {
        Some(p) => m.predecessor(p)?.ok_or("missing spent predecessor")?,
        None => m.pin().ok_or("missing ordered head")?,
    };
    let prior = m.snapshot(base)?;
    drop(m); // Do not serialize unrelated work behind proving.
    let name = format!("payment-{}", label(sha256(&[&base, &nf])));
    let path = dir.join(&name);
    let Source {
        wallet,
        owner,
        input,
        channel,
        ticket,
    } = source;
    let input = refresh(&prior, &wallet, input)?;
    let order = |statement: &Pool5SpendPublic| agent::Order {
        effect: circulation_digest(base, channel, ticket.unwrap_or([0; 32]), statement),
        channel,
        recipient: recipient.owner_root,
        asset: quote(),
        balance,
        amount,
        cap,
    };
    if !path.try_exists()? {
        if accepted.is_some() {
            return Err("receipt used by another decision".into());
        }
        let issue = if ticket.is_some() {
            prove
        } else {
            prove_payment
        };
        let (stmt, proof, frames) = issue(
            input,
            &wallet,
            &recipient,
            amount,
            prior.current_root(),
            tier(),
        )?;
        if stmt.nf0 != nf {
            return Err("source changed during proving".into());
        }
        let intent = order(&stmt);
        let mandate = authorize(&intent, &owner)?;
        if agent::verify(&intent, owner.pk(), &mandate)? != change {
            return Err("wrong authorization remainder".into());
        }
        let signature = if ticket.is_some() {
            owner
                .sign_message(&intent.effect, CIRCULATION_CONTEXT)
                .ok_or("approval unavailable")?
                .to_vec()
        } else {
            vec![]
        };
        let packet = Packet {
            dummy: stmt.nf1,
            commitments: stmt.cm_out,
            proof,
            frames,
            mandate,
            signature,
        };
        close::retain(dir, &name, &bincode::serialize(&packet)?)?;
    }
    let raw = close::read(&path, LIMIT)?;
    let packet: Packet = bincode::deserialize(&raw)?;
    if bincode::serialize(&packet)? != raw {
        return Err("noncanonical payment record".into());
    }
    let frames = &packet.frames;
    let stmt = Pool5SpendPublic {
        pool_scope: prior.pool_scope(),
        pool_root: prior.current_root(),
        nf0: nf,
        nf1: packet.dummy,
        cm_out: packet.commitments,
        pub_asset: [0; 32],
        pub_out: 0,
        binding: if ticket.is_some() {
            circulation_binding(prior.chain(), frames)?
        } else {
            private_payment_binding(prior.chain(), frames)?
        },
    };
    let expected = order(&stmt);
    if agent::verify(&expected, owner.pk(), &packet.mandate)? != change {
        return Err("authorized change differs".into());
    }
    let mut market = LocalMarket::open(ledger)?;
    let settled = market.first_spend(nf)?;
    let terminal = if let Some(effect) = ticket {
        let signature = &packet.signature;
        if settled.is_some() {
            market.recover_circulation(
                base,
                channel,
                effect,
                &stmt,
                frames,
                owner.pk(),
                signature,
            )?
        } else {
            market.commit_circulation(
                base,
                channel,
                effect,
                &stmt,
                &packet.proof,
                tier(),
                frames,
                owner.pk(),
                signature,
            )?
        }
    } else if settled.is_some() {
        market.recover_private_payment(base, &stmt, frames)?
    } else {
        market.commit_private_payment(base, &stmt, &packet.proof, tier(), frames)?
    };
    let received = incoming(&market, &wallet, terminal, 1)?;
    if received.note.amount != change {
        return Err("published change differs".into());
    }
    let after = market.snapshot(terminal)?;
    if !after.is_nullifier_spent(&nf)
        || !after.is_nullifier_spent(&stmt.nf1)
        || (ticket.is_some() && after.has_retained(channel))
    {
        return Err("missing ordered effect".into());
    }
    Ok(
        json!({"pin":label(terminal),"recovered":settled.is_some(),"payment":amount,
        "change":change,"cap":cap,"vault":after.vault_balance(&quote()),"public_out":stmt.pub_out,
        "proof_bytes":packet.proof.len(),"mandate_bytes":packet.mandate.len(),"memo_bytes":frames.iter().map(Vec::len).sum::<usize>()}),
    )
}

pub(super) fn run(args: &[String]) -> Result<()> {
    let report = match args {
        [cmd, dir] if cmd == "--note-wallet" => create(Path::new(dir))?,
        [cmd, ledger, worker, rest @ ..] if cmd == "--r1-pay" => pay(
            Path::new(ledger),
            Path::new(worker),
            None,
            rest,
            agent::issue,
        )?,
        [cmd, ledger, dir, paid, slot, rest @ ..] if cmd == "--note-pay" => pay(
            Path::new(ledger),
            Path::new(dir),
            Some((pin(paid)?, slot.parse()?)),
            rest,
            agent::issue,
        )?,
        [cmd, ledger, dir, paid, slot] if cmd == "--note-open" => {
            open(Path::new(ledger), Path::new(dir), pin(paid)?, slot.parse()?)?
        }
        _ => {
            return Err(
                "expected note-wallet, r1-pay, note-open or note-pay, see market-node --help"
                    .into(),
            )
        }
    };
    println!("{report}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::market::{codec, escrow};
    use dreggference_sdk::dreggfi_router::{
        ledger::SPEND_SHAPE, DreggFiClientWallet, PayWordStatus,
    };
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
    use std::path::PathBuf;

    struct Earned {
        ledger: PathBuf,
        worker: PathBuf,
        claim: Pin,
        channel: Pin,
        refund: u64,
    }

    /// The primary R1 channel (five groups at two units, worker 43) funded
    /// from the workshop auction, with the voucher for four groups retained
    /// by the worker. The voucher is issued here directly and no projection
    /// runs, so this is a settlement-only control. The paid delivery itself
    /// is `earn_and_circulate` in tests/native_r1.rs.
    fn earned(root: &Path) -> Result<Earned> {
        let (pool, delivery) = escrow::auction()?;
        let scope = pool.pool_scope();
        let mut payer = ShieldedPayWordPayer::new(
            [61; 32],
            scope,
            5,
            2,
            500,
            escrow::worker_root()?,
            escrow::buyer_root()?,
        )
        .map_err(|e| format!("{e:?}"))?;
        let terms = *payer.terms();
        let bank = escrow::fund(pool, delivery, terms)?;
        let worker = root.join("worker");
        fs::DirBuilder::new().mode(0o700).create(&worker)?;
        codec::provision(&worker, bank.opening()?, terms)?;
        let frame = payer.issue_tick(4).map_err(|e| format!("{e:?}"))?;
        close::retain(&worker, "earned", &frame.to_wire_bytes())?;
        let mut proof = Vec::new();
        codec::write_claim(bank.opening()?.prove(terms, 4, frame.preimage)?, &mut proof)?;
        close::retain(&worker, "claim.bin", &proof)?;
        close::retain(&worker, "key", &[46; 57])?;
        let opening = bank.opening()?;
        let reserved = terms.registered_amount().map_err(|e| format!("{e:?}"))?;
        let note = terms.channel_note(quote(), reserved, &opening.secret, opening.salt);
        let ledger = root.join("market");
        let mut market = LocalMarket::open(&ledger)?;
        let funded = market.commit(bank.into_funded_pool())?;
        close::retain(&worker, "claim.pin", &funded)?;
        let claim = r1_report::claim_primary(&mut market, &worker)?;
        let settled = market.pool().ok_or("missing claim")?;
        let buyer =
            DreggFiClientWallet::from_webauthn_prf([42; 32], None).map_err(|e| format!("{e:?}"))?;
        let PayWordStatus::Refund {
            ticks: 4,
            output,
            spent: false,
        } = buyer
            .payword_status(
                settled,
                &terms,
                &note,
                opening.index.into(),
                &opening.secret,
            )
            .map_err(|e| format!("{e:?}"))?
        else {
            return Err("missing buyer refund".into());
        };
        let channel = Source::from_receipt(&worker, &market)?.channel;
        Ok(Earned {
            ledger,
            worker,
            claim,
            channel,
            refund: output.note.amount,
        })
    }

    /// One run of ChainShieldedPool and LocalMarket through a route of
    /// Dreggference.R1Onward.route_balance: a worker holding 8 retained
    /// units pays a supplier 5 under a cap of 6, and the supplier pays 4
    /// onward from the note it discovered. The theorem is about
    /// D12Ledger.step, the ordered ledger whose admission this pool links
    /// (D12Room.credit64, debit64, room64) and whose transitions the sdk
    /// test d12_ledger_replays_lean_vectors replays on it; proof
    /// verification, signatures and the files of LocalMarket are outside
    /// it. Each purchase's change is decided by the compiled
    /// D12Room.onward64. The expected change and the per-purchase growth
    /// below come from those exports and from SPEND_SHAPE, which is
    /// printed from the same Lean file.
    ///
    /// Set DREGG_CIRCULATE_KEEP to keep the directory. Its `market`,
    /// `worker`, `supplier` and `downstream` then work with the market-node
    /// `note-open` and `note-pay` commands, which start the agent as a
    /// separate process.
    #[test]
    fn retained_earnings_pay_a_supplier_who_pays_onward() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().canonicalize()?;
        if std::env::var_os("DREGG_CIRCULATE_KEEP").is_some() {
            eprintln!("Retaining private run {}", tmp.keep().display());
        }
        let Earned {
            ledger,
            worker,
            claim,
            channel,
            refund,
        } = earned(&root)?;
        let at = |pin: Pin| -> Result<ChainShieldedPool> {
            Ok(LocalMarket::open(&ledger)?.snapshot(pin)?)
        };
        let start = at(claim)?;
        let held = {
            let market = LocalMarket::open(&ledger)?;
            Source::from_receipt(&worker, &market)?.input.note.amount
        };
        assert_eq!((held, refund, start.vault_balance(&quote())), (8, 2, 250));
        let kept = onward_change(held, 5, 6).ok_or("first purchase refused")?;
        let left = onward_change(5, 4, 4).ok_or("onward purchase refused")?;
        let [leaves, markers, frames] = SPEND_SHAPE;
        assert!(start.has_retained(channel));

        let supplier = root.join("supplier");
        let downstream = root.join("downstream");
        assert_ne!(create(&supplier)?["owner"], create(&downstream)?["owner"]);
        let order = |to: &Path, amount: &str, cap: &str| {
            [
                to.join("descriptor").to_str().unwrap().to_string(),
                amount.to_string(),
                cap.to_string(),
            ]
        };
        let actor = agent::issue_in_process;
        // What onward64 refuses is refused before any proof or record.
        for (amount, cap) in [("6", "5"), ("8", "8"), ("0", "6")] {
            assert_eq!(onward_change(held, amount.parse()?, cap.parse()?), None);
            assert!(pay(
                &ledger,
                &worker,
                None,
                &order(&supplier, amount, cap),
                actor
            )
            .is_err());
        }
        assert_eq!(LocalMarket::open(&ledger)?.pin(), Some(claim));

        let first = order(&supplier, "5", "6");
        let a = pay(&ledger, &worker, None, &first, actor)?;
        assert_eq!(
            (
                &a["payment"],
                &a["change"],
                &a["public_out"],
                &a["recovered"]
            ),
            (&json!(5), &json!(kept), &json!(0), &json!(false))
        );
        let paid = pin(a["pin"].as_str().ok_or("missing pin")?)?;
        let mid = at(paid)?;
        assert!(!mid.has_retained(channel));
        assert_eq!(open(&ledger, &supplier, paid, 0)?["amount"], 5);

        let second = order(&downstream, "4", "4");
        let b = pay(&ledger, &supplier, Some((paid, 0)), &second, actor)?;
        assert_eq!(
            (
                &b["payment"],
                &b["change"],
                &b["public_out"],
                &b["recovered"]
            ),
            (&json!(4), &json!(left), &json!(0), &json!(false))
        );
        let complete = pin(b["pin"].as_str().ok_or("missing pin")?)?;
        let end = at(complete)?;
        for (hops, pool) in [(1, &mid), (2, &end)] {
            assert_eq!(
                pool.tree().len() as usize,
                start.tree().len() as usize + leaves * hops
            );
            assert_eq!(
                pool.spent_nullifier_count(),
                start.spent_nullifier_count() + markers * hops
            );
            assert_eq!(
                pool.published_memos().len(),
                start.published_memos().len() + frames * hops
            );
            assert_eq!(pool.vault_balances(), start.vault_balances());
        }

        // Every holder reopens its own balance, and the change kept along
        // the route plus the last payment is what the worker held.
        assert_eq!(open(&ledger, &worker, paid, 1)?["amount"], kept);
        assert_eq!(open(&ledger, &supplier, complete, 1)?["amount"], left);
        assert_eq!(open(&ledger, &downstream, complete, 0)?["amount"], 4);
        assert_eq!(kept + left + 4, held);
        // The supplier's 5 is spent, and nobody opens another holder's note.
        assert!(open(&ledger, &supplier, paid, 0).is_err());
        assert!(open(&ledger, &downstream, paid, 0).is_err());
        assert!(open(&ledger, &supplier, complete, 0).is_err());

        // Repeating either order finds the accepted payment and appends nothing.
        let again = pay(&ledger, &worker, None, &first, actor)?;
        assert_eq!(
            (&again["recovered"], &again["pin"]),
            (&json!(true), &a["pin"])
        );
        let again = pay(&ledger, &supplier, Some((paid, 0)), &second, actor)?;
        assert_eq!(
            (&again["recovered"], &again["pin"]),
            (&json!(true), &b["pin"])
        );
        // A different order from a spent source is not a second payment.
        assert!(pay(&ledger, &worker, None, &order(&downstream, "2", "2"), actor).is_err());
        let market = LocalMarket::open(&ledger)?;
        assert_eq!(market.pin(), Some(complete));
        assert_eq!(market.predecessor(complete)?, Some(paid));
        assert_eq!(market.predecessor(paid)?, Some(claim));
        eprintln!("retained 8, refund {refund}; first {a}; onward {b}");
        Ok(())
    }
}
