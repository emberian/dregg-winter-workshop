//! The private host chooses full disclosure or compact D12 openings.
//! Only independently replayed transitions enter host history.
#[path = "compact.rs"]
mod compact;
#[path = "redeem.rs"]
mod redeem;
#[path = "retain.rs"]
pub(super) mod retain;
use dreggference_sdk::dreggfi_router::local_market::RetainTerms;
#[derive(Clone, Copy, PartialEq)]
pub(super) enum HostMode {
    Full,
    Compact,
    Retain,
}

use super::{
    close, funding_peer::Observation, operator_claim, payout_apply, payout_rpc, policy_digest,
    LocalMarket, ReceiptPqKey, ReservationRequest, Result, quote,
};
use dreggference_node::paid_service::r1;
use dreggference_sdk::dreggfi_router::{
    ledger::MAX_LEDGER_BYTES, ChainShieldedPool as Pool, WalletPublicDescriptor,
};
use dreggference_wire::pool5_payword::{ShieldedPayWordVerifier, POOL5_PAYWORD_DEFAULT_MAX_STEPS};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use serde::{Deserialize, Serialize};
use std::{
    io::Write,
    path::Path,
    process::{Command, Stdio},
};
type Word = [u8; 32];
const DOMAIN: &[u8] = b"dreggference/worker-payout/v1";
const LIMIT: usize = 1 << 20;

fn decode<'a, T: Deserialize<'a>>(bytes: &'a [u8]) -> Result<T> {
    use bincode::Options;
    Ok(bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .reject_trailing_bytes()
        .deserialize(bytes)?)
}

#[derive(Serialize, Deserialize)]
struct Grant<'a> {
    funding: Word,
    leaf: Word,
    index: u32,
    nf: Word,
    reservation: &'a [u8],
    buyer: &'a [u8],
}
#[derive(Serialize, Deserialize)]
enum Request<'a> {
    Fetch {
        payment: &'a [u8],
    },
    Submit {
        payment: &'a [u8],
        base: Word,
        terminal: Word,
        due: u64,
        claim: &'a [u8],
        spend: &'a [u8],
    },
    CompactFetch {
        payment: &'a [u8],
    },
    CompactSubmit {
        payment: &'a [u8],
        base: Word,
        effect: Word,
        due: u64,
        claim: &'a [u8],
        spend: &'a [u8],
    },
    RedeemFetch {
        payment: &'a [u8],
        nf0: Word,
    },
    RedeemSubmit {
        payment: &'a [u8],
        base: Word,
        effect: Word,
        signature: &'a [u8],
        spend: &'a [u8],
    },
    RetainFetch {
        payment: &'a [u8],
    },
    RetainSubmit {
        payment: &'a [u8],
        base: Word,
        effect: Word,
        signature: &'a [u8],
        claim: &'a [u8],
    },
}
#[derive(Serialize, Deserialize)]
enum Reply<'a> {
    Active {
        index: u32,
        nf: Word,
        reservation: Word,
        head: Word,
        buyer: &'a [u8],
        ledger: &'a [u8],
    },
    Spent {
        index: u32,
        nf: Word,
        reservation: Word,
        terminal: Word,
    },
    Moved,
    Accepted(Word),
    Compact {
        funding: Word,
        index: u32,
        nf: Word,
        reservation: Word,
        head: Word,
        buyer: &'a [u8],
        first: u32,
        root: Word,
        witness: &'a [u8],
    },
    CompactSpent {
        funding: Word,
        index: u32,
        nf: Word,
        reservation: Word,
        receipt: compact::Receipt,
    },
    CompactAccepted(compact::Receipt),
    ExitWitness {
        base: Word,
        root: Word,
        first: u32,
        path: &'a [u8],
        accepted: Option<(Word, Word)>,
    },
    Redeemed {
        terminal: Word,
        root: Word,
    },
    Retained {
        funding: Word,
        index: u32,
        nf: Word,
        reservation: Word,
        receipt: compact::Receipt,
        note: &'a [u8],
    },
}
fn take<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N]> {
    let (word, rest) = bytes
        .split_first_chunk::<N>()
        .ok_or("short payout packet")?;
    *bytes = rest;
    Ok(*word)
}
fn descriptor(mut r: &[u8]) -> Result<WalletPublicDescriptor> {
    let d = WalletPublicDescriptor {
        pk_prf: take(&mut r)?,
        guardian_policy_root: take(&mut r)?,
        owner_root: take(&mut r)?,
        dir_id: take(&mut r)?,
        ek_1024: take(&mut r)?,
    };
    if !r.is_empty() {
        return Err("trailing refund descriptor".into());
    }
    d.verify().map_err(|_| "invalid buyer descriptor")?;
    Ok(d)
}
fn name(leaf: Word) -> String {
    format!("payout-{}", bs58::encode(leaf).into_string())
}

// An orphan grant cannot authorize disclosure without its ordered funding pin.
pub(super) fn register(
    root: &Path,
    q: &Observation,
    r: &ReservationRequest,
    buyer: &WalletPublicDescriptor,
) -> Result<()> {
    buyer.verify().map_err(|_| "invalid buyer descriptor")?;
    if q.leaf != r.leaf
        || q.asset != quote()
        || q.scope != r.plan.request.scope
        || q.amount != r.terms.registered_amount().map_err(|_| "invalid reserve")?
        || buyer.owner_root != r.terms.payer_refund_owner_root
        || q.index >= 1 << 24
        || q.nf == [0; 32]
    {
        return Err("funding differs from reservation".into());
    }
    let grant = Grant {
        funding: q.pin,
        leaf: q.leaf,
        index: q.index as u32,
        nf: q.nf,
        reservation: &r.to_bytes()?,
        buyer: &[
            buyer.pk_prf.as_slice(),
            &buyer.guardian_policy_root,
            &buyer.owner_root,
            &buyer.dir_id,
            &buyer.ek_1024,
        ]
        .concat(),
    };
    close::retain(root, &name(q.leaf), &bincode::serialize(&grant)?)
}

fn signed(key: &ReceiptPqKey, binding: Word, leaf: Word, body: &[u8]) -> Result<Vec<u8>> {
    let digest = sha256(&[DOMAIN, &binding, &leaf, body]);
    let sig = key
        .sign_message(&digest, DOMAIN)
        .ok_or("operator signature unavailable")?;
    Ok([leaf.as_slice(), key.pk(), &sig, body].concat())
}

fn authenticate(
    binding: Word,
    mut packet: &[u8],
) -> Result<(Word, [u8; MLDSA44_PK_LEN], Request<'_>)> {
    let leaf = take::<32>(&mut packet)?;
    let pk = take::<MLDSA44_PK_LEN>(&mut packet)?;
    let sig = take::<MLDSA44_SIG_LEN>(&mut packet)?;
    let digest = sha256(&[DOMAIN, &binding, &leaf, packet]);
    if !mldsa44_verify(&pk, &digest, DOMAIN, &sig) {
        return Err("invalid operator signature".into());
    }
    Ok((leaf, pk, decode(packet)?))
}

pub(super) fn handle(root: &Path, binding: Word, packet: &[u8], mode: HostMode) -> Result<Vec<u8>> {
    let (leaf, pk, request) = authenticate(binding, packet)?;
    let key = sha256(&[&pk]);
    let compact = mode != HostMode::Full;
    let requested = match &request {
        Request::Fetch { .. } | Request::Submit { .. } => HostMode::Full,
        Request::CompactFetch { .. } | Request::CompactSubmit { .. } => HostMode::Compact,
        Request::RetainFetch { .. }
        | Request::RetainSubmit { .. }
        | Request::RedeemFetch { .. }
        | Request::RedeemSubmit { .. } => HostMode::Retain,
    };
    if mode != requested {
        return Err("payout disclosure mode differs from host".into());
    }
    // A funded operator alone has no read access. Require the buyer's
    // cumulative PayWord before disclosing even one private snapshot.
    let payment = match &request {
        Request::Fetch { payment }
        | Request::Submit { payment, .. }
        | Request::CompactFetch { payment }
        | Request::CompactSubmit { payment, .. }
        | Request::RedeemFetch { payment, .. }
        | Request::RedeemSubmit { payment, .. }
        | Request::RetainFetch { payment }
        | Request::RetainSubmit { payment, .. } => *payment,
    };
    // Never reinterpret a registered token as an encrypted group. An R1
    // award names a composite identity, and its buyer separately commits
    // the final cumulative frame before any grant may be exercised.
    let encrypted = r1::grant_path(root, leaf).try_exists()?;
    let raw;
    let encoded;
    let descriptor;
    let (g, r) = if encrypted {
        if !compact
            || root.join(name(leaf)).try_exists()?
            || super::tier() != dsig_solana_wire::pcs::SolanaSecurityTier::Everyday80
        {
            return Err("ambiguous or unsupported encrypted payout".into());
        }
        let issued = r1::load(root, leaf, payment)?;
        if issued.public[57..] != key {
            return Err("wrong encrypted payout signer".into());
        }
        encoded = issued.reservation.to_bytes()?;
        let buyer = issued.buyer;
        descriptor = [
            buyer.pk_prf.as_slice(),
            &buyer.guardian_policy_root,
            &buyer.owner_root,
            &buyer.dir_id,
            &buyer.ek_1024,
        ]
        .concat();
        (
            Grant {
                funding: issued.funding,
                leaf,
                index: issued.index,
                nf: issued.nf,
                reservation: &encoded,
                buyer: &descriptor,
            },
            issued.reservation,
        )
    } else {
        raw = close::read(&root.join(name(leaf)), 4096 + ReservationRequest::MAX_LEN)?;
        let g: Grant = decode(&raw)?;
        let r = ReservationRequest::from_bytes(g.reservation)?;
        if g.leaf != leaf
            || r.leaf != leaf
            || r.operator != key
            || r.plan.request.policy != policy_digest()
        {
            return Err("operator, leaf or tier differs from award".into());
        }
        (g, r)
    };
    let mut verifier = ShieldedPayWordVerifier::new(
        r.terms,
        r.plan.request.scope,
        POOL5_PAYWORD_DEFAULT_MAX_STEPS as u32,
    )
    .map_err(|_| "invalid funded terms")?;
    let tick = verifier
        .verify_wire_tick(payment)
        .map_err(|_| "missing earned payment")?;
    let earned = r
        .terms
        .unit_price
        .checked_mul(u64::from(tick))
        .ok_or("payout overflow")?;
    let reservation = sha256(&[g.reservation]);
    let host = LocalMarket::open(root)?;
    let pool = host.pool().ok_or("empty payout host")?;
    if !host.contains(g.funding)? || pool.leaf_commitment(g.index.into()) != Some(leaf) {
        return Err("payout outside ordered history".into());
    }
    if encrypted {
        let funded = host.snapshot(g.funding)?;
        if funded.pool_scope() != r.plan.request.scope
            || funded.leaf_commitment(g.index.into()) != Some(leaf)
            || funded.is_nullifier_spent(&g.nf)
        {
            return Err("encrypted grant was not live at issuance".into());
        }
    }
    let head = host.pin().ok_or("missing checkpoint")?;
    let amount = r
        .terms
        .registered_amount()
        .map_err(|_| "invalid payout amount")?;
    let terms = |base| RetainTerms {
        base,
        funding: leaf,
        index: g.index,
        reservation,
        channel: g.nf,
        asset: quote(),
        reserved: amount,
        due: earned,
        ticks: tick,
    };
    if !pool.is_nullifier_spent(&g.nf) {
        if mode == HostMode::Retain {
            pool.check_retain_room(earned < amount)?;
        } else {
            pool.check_payout_room(earned < amount)?;
        }
        if pool.vault_balance(&quote()) < earned {
            return Err("insufficient payout reserves".into());
        }
    }
    let reply = |value: Reply<'_>| -> Result<Vec<u8>> { Ok(bincode::serialize(&value)?) };
    match request {
        Request::RedeemFetch { nf0, .. } => redeem::fetch(&host, g.nf, nf0),
        Request::RedeemSubmit {
            base,
            effect,
            signature,
            spend,
            ..
        } => {
            if base != head {
                return reply(Reply::Moved);
            }
            if spend.len() > LIMIT || !pool.has_retained(g.nf) || signature.len() != MLDSA44_SIG_LEN
            {
                return Err("missing ticket or malformed reserved exit".into());
            }
            let prior = pool.clone();
            drop(host);
            let stmt = payout_apply::verified_exit(&prior, earned, spend)?;
            let mut host = LocalMarket::open(root)?;
            if host.pin() != Some(base) {
                return reply(Reply::Moved);
            }
            let terminal =
                host.commit_verified_reserved_exit(base, g.nf, effect, &stmt, &pk, signature)?;
            let root = host.pool().ok_or("missing reserved exit")?.current_root();
            reply(Reply::Redeemed { terminal, root })
        }
        Request::Fetch { .. } => {
            if let Some(terminal) = host.first_spend(g.nf)? {
                return reply(Reply::Spent {
                    index: g.index,
                    nf: g.nf,
                    reservation,
                    terminal,
                });
            }
            let snapshot = pool.clone();
            drop(host);
            let (bytes, pin) = snapshot.export_ledger()?;
            if pin != head {
                return Err("unstable payout checkpoint".into());
            }
            reply(Reply::Active {
                index: g.index,
                nf: g.nf,
                reservation,
                head,
                buyer: g.buyer,
                ledger: &bytes,
            })
        }
        Request::CompactFetch { .. } | Request::RetainFetch { .. } => {
            if let Some(terminal) = host.first_spend(g.nf)? {
                if mode == HostMode::Retain {
                    let base = host
                        .predecessor(terminal)?
                        .ok_or("missing retained predecessor")?;
                    return retain::recover(&host, terminal, terms(base), g.funding);
                }
                let receipt = compact::recover(&host, terminal, g.nf, earned)?;
                return reply(Reply::CompactSpent {
                    funding: g.funding,
                    index: g.index,
                    nf: g.nf,
                    reservation,
                    receipt,
                });
            }
            let witness = super::compact_tree::witness_for_pool(pool, g.index)?;
            reply(Reply::Compact {
                funding: g.funding,
                index: g.index,
                nf: g.nf,
                reservation,
                head,
                buyer: g.buyer,
                root: pool.current_root(),
                first: pool.tree().len(),
                witness: &witness,
            })
        }
        Request::RetainSubmit {
            base,
            effect,
            signature,
            claim,
            ..
        } => {
            if claim.len() > LIMIT
                || signature.len() != MLDSA44_SIG_LEN
                || earned == 0
                || pool.is_nullifier_spent(&g.nf)
                || !mldsa44_verify(
                    &pk,
                    &effect,
                    dreggference_sdk::dreggfi_router::local_market::RETAIN_CONTEXT,
                    signature,
                )
            {
                return Err("invalid retained payment".into());
            }
            if base != head {
                return reply(Reply::Moved);
            }
            let candidate = pool.clone();
            drop(host);
            let candidate = payout_apply::claim_only(candidate, g.nf, earned, r.terms.expiry_slot, claim)?;
            let mut host = LocalMarket::open(root)?;
            if host.pin() != Some(head) {
                return reply(Reply::Moved);
            }
            let t = terms(base);
            if candidate.retained_effect_since(host.pool().ok_or("empty retained ledger")?, t)?
                != effect
            {
                return Err("operator and host disagree on retained payment".into());
            }
            let terminal = host.commit_retained(candidate, t, &pk, signature)?;
            if std::env::var_os("DREGG_CUT_PAYOUT_COMMIT").is_some() {
                std::process::exit(75);
            }
            retain::recover(&host, terminal, t, g.funding)
        }
        Request::Submit {
            base,
            terminal: expected,
            due,
            claim,
            spend,
            ..
        }
        | Request::CompactSubmit {
            base,
            effect: expected,
            due,
            claim,
            spend,
            ..
        } => {
            if claim.len() > LIMIT
                || spend.len() > LIMIT
                || due == 0
                || due != earned
                || pool.is_nullifier_spent(&g.nf)
            {
                return Err("incorrect or spent payout".into());
            }
            if base != head {
                return reply(Reply::Moved);
            }
            // Never hold the directory lock for proof verification or accept an
            // operator-supplied ledger. Compare the head again before committing.
            let candidate = pool.clone();
            drop(host);
            let (candidate, verified_pin) =
                payout_apply::apply(candidate, g.nf, due, r.terms.expiry_slot, claim, spend)?;
            let terminal = verified_pin;
            let mut host = LocalMarket::open(root)?;
            if host.pin() != Some(head) {
                return reply(Reply::Moved);
            }
            let receipt = if compact {
                let prior = host.pool().ok_or("missing payout predecessor")?;
                let effect = candidate.payout_effect_since(prior, base, g.nf, quote(), due)?;
                if expected != effect {
                    return Err("operator and host disagree on transition".into());
                }
                Some(compact::Receipt {
                    base,
                    terminal,
                    effect,
                })
            } else {
                if expected != terminal {
                    return Err("operator and host disagree on terminal".into());
                }
                None
            };
            if host.commit(candidate)? != terminal {
                return Err("wrong committed terminal".into());
            }
            // Exercise actual process death after durable publication and
            // before any application reply. Recovery needs only ordered state.
            if std::env::var_os("DREGG_CUT_PAYOUT_COMMIT").is_some() {
                std::process::exit(75);
            }
            reply(receipt.map_or(Reply::Accepted(terminal), Reply::CompactAccepted))
        }
    }
}

fn ensure(dir: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let path = dir.join(name);
    if !path.try_exists()? {
        return close::retain(dir, name, bytes);
    }
    if close::read(&path, bytes.len())? != bytes {
        return Err("conflicting payout record".into());
    }
    Ok(())
}

// The existing wallet runs inspection, spending and candidate confirmation
// on the operator's copy. It gets no access to the host's ledger directory.
fn withdraw(dir: &Path, authority: &[u8; 72]) -> Result<Word> {
    let mut cmd =
        Command::new(std::env::var_os("EARNED_EXIT").unwrap_or_else(|| "earned_exit".into()));
    cmd.arg("--withdraw")
        .arg(dir)
        .env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .envs(
            ["DREGG_AUCTION_TIER", "DREGG_LOCAL_WORKER", "PATH"]
                .into_iter()
                .filter_map(|k| std::env::var_os(k).map(|v| (k, v))),
        )
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    let mut child = cmd.spawn()?;
    let wrote = child
        .stdin
        .take()
        .ok_or("missing wallet stdin")?
        .write_all(authority);
    let reply = child.wait_with_output()?;
    wrote?;
    if !reply.status.success() {
        return Err("operator wallet refused withdrawal".into());
    }
    Ok(reply
        .stdout
        .try_into()
        .map_err(|_| "wrong wallet pin size")?)
}

pub(super) fn run(args: &[String]) -> Result<()> {
    if let [cmd, listen, state] = args {
        if let Some(mode) = match cmd.as_str() {
            "--payout-host" => Some(HostMode::Full),
            "--compact-payout-host" => Some(HostMode::Compact),
            "--retain-host" => Some(HostMode::Retain),
            _ => None,
        } {
            let root =
                std::env::var_os("DREGG_MARKET_ROOT").ok_or("payout host needs ordered ledger")?;
            return payout_rpc::serve(listen, Path::new(state), Path::new(&root), mode);
        }
    }
    let [cmd, state, id, tick, provider] = args else {
        return Err(
            "expected payout-host LISTEN STATE or payout OPERATOR LEAF TICK PROVIDER".into(),
        );
    };
    let root = Path::new(state);
    let expected: u32 = tick.parse()?;
    let encrypted = matches!(
        cmd.as_str(),
        "--encrypted-payout" | "--encrypted-retain" | "--encrypted-redeem"
    );
    let redeeming = matches!(cmd.as_str(), "--compact-redeem" | "--encrypted-redeem");
    let retaining = matches!(cmd.as_str(), "--compact-retain" | "--encrypted-retain");
    let _owner = if encrypted {
        None
    } else {
        Some(close::lock(root)?)
    };
    let (leaf, job, paid) = if encrypted {
        if id.len() != 64 || !id.is_ascii() {
            return Err("expected 64 hex digits".into());
        }
        let mut leaf = [0; 32];
        for (i, b) in leaf.iter_mut().enumerate() {
            *b = u8::from_str_radix(&id[2 * i..2 * i + 2], 16)?;
        }
        let job = operator_claim::encrypted_job(root, leaf);
        (
            leaf,
            job,
            operator_claim::recover_encrypted(root, leaf, expected)?,
        )
    } else {
        if cmd != "--payout" && cmd != "--compact-payout" && !retaining && !redeeming {
            return Err("invalid payout command".into());
        }
        let leaf: Word = bs58::decode(id)
            .into_vec()?
            .try_into()
            .map_err(|_| "invalid leaf")?;
        let job = root.join("jobs").join(bs58::encode(leaf).into_string());
        (leaf, job, operator_claim::recover(root, leaf, expected)?)
    };
    let key = paid.key();
    let payment = &paid.wire();
    let call = |body: Request<'_>| {
        payout_rpc::call(Path::new(provider), |binding| {
            signed(key, binding, leaf, &bincode::serialize(&body)?)
        })
    };
    if redeeming {
        let approval = retain::Authorization {
            job: &job,
            paid: &paid,
            leaf,
            expected,
        };
        let terminal = redeem::run(&approval, call)?;
        return Ok(std::io::stdout().lock().write_all(&terminal)?);
    }
    if encrypted || retaining || cmd == "--compact-payout" {
        let Some(terminal) = compact::collect(&job, &paid, leaf, expected, retaining, call)? else {
            // Prepared only. No terminal, seat release or success receipt.
            return Ok(());
        };
        if encrypted {
            paid.retire_paid_seat()?;
        }
        return Ok(std::io::stdout().lock().write_all(&terminal)?);
    }
    for _ in 0..3 {
        let reply = call(Request::Fetch { payment })?;
        let (index, nf, reservation, pin, active) = match decode(&reply)? {
            Reply::Active {
                index,
                nf,
                reservation,
                head,
                buyer,
                ledger,
            } => (index, nf, reservation, head, Some((buyer, ledger))),
            Reply::Spent {
                index,
                nf,
                reservation,
                terminal,
            } => (index, nf, reservation, terminal, None),
            _ => return Err("unexpected host response".into()),
        };
        let due = paid.check_host(index, nf, reservation)?;
        // A timeout is also a spend. A lost ACK is recoverable only if the
        // exact terminal matches our own durable, signed wallet candidate.
        let intent = |terminal: Word| {
            let message = sha256(&[
                b"payout-intent/v1",
                &leaf,
                &nf,
                &reservation,
                &expected.to_le_bytes(),
                &due.to_le_bytes(),
                &terminal,
            ]);
            (
                format!("candidate-{}", bs58::encode(terminal).into_string()),
                message,
            )
        };
        let Some((buyer, bytes)) = active else {
            let (name, message) = intent(pin);
            let sig = close::read(&job.join(name), MLDSA44_SIG_LEN)?;
            if !mldsa44_verify(key.pk(), &message, DOMAIN, &sig) {
                return Err("spent channel differs from operator candidate".into());
            }
            return Ok(std::io::stdout().lock().write_all(&pin)?);
        };
        if bytes.len() > MAX_LEDGER_BYTES {
            return Err("oversized payout snapshot".into());
        }
        let pool = Pool::reopen_ledger(bytes, pin)?;
        if pool.leaf_commitment(index.into()) != Some(leaf) || pool.is_nullifier_spent(&nf) {
            return Err("wrong or spent payout leaf".into());
        }
        let attempt = job.join(format!("payout-{}", bs58::encode(pin).into_string()));
        let (authority, claim) =
            operator_claim::prove(&paid, &attempt, &pool, index, descriptor(buyer)?)?;
        if authority[..32] != pin || authority[32..64] != nf || authority[64..] != due.to_le_bytes()
        {
            return Err("worker claim authority changed".into());
        }
        // claim.pin denotes a live shared writer to earned_exit. This
        // local wallet copy is only a candidate against the pinned snapshot.
        ensure(&attempt, "snapshot.pin", &pin)?;
        ensure(&attempt, "ledger.bin", bytes)?;
        let terminal = withdraw(&attempt, &authority)?;
        let spend = close::read(&attempt.join("spend.bin"), LIMIT)?;
        let (name, message) = intent(terminal);
        if !job.join(&name).try_exists()? {
            let sig = key
                .sign_message(&message, DOMAIN)
                .ok_or("candidate signing failed")?;
            close::retain(&job, &name, &sig)?;
        }
        if !mldsa44_verify(
            key.pk(),
            &message,
            DOMAIN,
            &close::read(&job.join(name), MLDSA44_SIG_LEN)?,
        ) {
            return Err("damaged payout intent".into());
        }
        let post = call(Request::Submit {
            payment,
            base: pin,
            terminal,
            due,
            claim: &claim,
            spend: &spend,
        })?;
        match decode(&post)? {
            Reply::Moved => continue,
            Reply::Accepted(committed) if committed == terminal => {
                return Ok(std::io::stdout().lock().write_all(&terminal)?)
            }
            _ => return Err("unexpected payout confirmation".into()),
        }
    }
    Err("ledger advanced during three attempts, retry payout".into())
}

#[test]
fn payout_request_binds_session_channel_and_contents() {
    let key = ReceiptPqKey::from_xi(&[13; 32]);
    let packet = signed(
        &key,
        [1; 32],
        [2; 32],
        &bincode::serialize(&Request::Fetch { payment: &[1; 108] }).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        authenticate([1; 32], &packet),
        Ok((_, _, Request::Fetch { .. }))
    ));
    assert!(authenticate([3; 32], &packet).is_err());
    for i in [0, 32, packet.len() - 1] {
        let mut bad = packet.clone();
        bad[i] ^= 1;
        assert!(authenticate([1; 32], &bad).is_err());
    }
}

#[cfg(test)]
#[path = "payout_test.rs"]
mod tests;
