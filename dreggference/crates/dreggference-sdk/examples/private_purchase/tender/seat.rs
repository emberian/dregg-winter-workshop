//! One operator, one durable capacity promise. All changes happen under
//! Signer::open's exclusive directory lock, in its serial RPC loop.
//! Quoting is non-binding. Only a checked reservation can acquire the seat.
use super::*;

pub(super) const BUSY: &[u8; 8] = b"DRGBUSY1";

#[derive(Debug)]
pub(super) struct Busy;
impl std::fmt::Display for Busy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("operator capacity busy before funding")
    }
}
impl std::error::Error for Busy {}

type Record = [u8; 73];
const MAGIC: &[u8; 8] = b"DRGSEAT1";

fn encode(leaf: Word, digest: Word, compact: bool) -> Record {
    let mut bytes = [0; 73];
    bytes[..8].copy_from_slice(MAGIC);
    bytes[8..40].copy_from_slice(&leaf);
    bytes[40..72].copy_from_slice(&digest);
    bytes[72] = u8::from(compact);
    bytes
}

fn vacant() -> Record {
    encode([0; 32], [0; 32], false)
}

fn state(dir: &Path) -> Result<Record> {
    let bytes: Record = exact(&dir.join("seat"), true)?;
    if &bytes[..8] != MAGIC
        || bytes[72] > 1
        || (bytes != vacant() && (bytes[8..40] == [0; 32] || bytes[40..72] == [0; 32]))
    {
        return Err("invalid capacity record".into());
    }
    Ok(bytes)
}

fn install(dir: &Path, next: &Record) -> Result<()> {
    // Never truncate the authoritative record. A power cut leaves either
    // the old promise or the new one. No acceptance precedes directory sync.
    let tmp = dir.join(".seat-pending");
    let mut f = File::options()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&tmp)?;
    f.write_all(next)?;
    f.sync_all()?;
    fs::rename(tmp, dir.join("seat"))?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

pub(super) fn open(dir: &Path) -> Result<()> {
    if !dir.join("seat").try_exists()? {
        // A missing journal is not proof that a legacy operator is idle.
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            if entry.file_name().as_encoded_bytes().starts_with(b"held-")
                || entry.file_type()?.is_dir()
            {
                return Err("missing capacity record with existing operator history".into());
            }
        }
        install(dir, &vacant())?;
    }
    let current = state(dir)?;
    if current != vacant() {
        let leaf: Word = current[8..40].try_into()?;
        let done = grant(dir, &leaf).join("released");
        if done.try_exists()? {
            if exact::<73>(&done, true)? != current {
                return Err("capacity release differs from current reservation".into());
            }
            // Interrupted after the durable tombstone, before publishing idle.
            install(dir, &vacant())?;
        }
    }
    Ok(())
}

fn record(hold: &ReservationRequest, compact: bool) -> Result<Record> {
    let digest = hold.plan.reservation_digest(0, &hold.reservation(), NOW)?;
    Ok(encode(hold.leaf, digest, compact))
}

pub(super) fn acquire(
    dir: &Path,
    hold: &ReservationRequest,
    digest: Word,
    compact: bool,
) -> Result<()> {
    let next = encode(hold.leaf, digest, compact);
    let done = grant(dir, &hold.leaf).join("released");
    if done.try_exists()? {
        // A stale acceptance could look like a fresh allocation. Recover
        // the final payment receipt separately, never the retired hold.
        return Err("reservation already retired".into());
    }
    let current = state(dir)?;
    if current == next {
        return Ok(());
    }
    if current != vacant() {
        return Err(Busy.into());
    }
    install(dir, &next)
}

pub(super) fn active(dir: &Path, hold: &ReservationRequest, compact: bool) -> Result<()> {
    if state(dir)? != record(hold, compact)?
        || grant(dir, &hold.leaf).join("released").try_exists()?
    {
        return Err("reservation does not hold capacity".into());
    }
    Ok(())
}

pub(super) fn credit(
    dir: &Path,
    hold: &ReservationRequest,
    compact: bool,
    frame: &[u8],
) -> Result<()> {
    let job = grant(dir, &hold.leaf);
    let done = job.join("released");
    if done.try_exists()? {
        if exact::<73>(&done, true)? != record(hold, compact)?
            || exact::<108>(&job.join("earned"), true)? != frame
        {
            return Err("only the recorded final voucher may be replayed".into());
        }
        return Ok(());
    }
    active(dir, hold, compact)
}

pub(super) fn complete(
    dir: &Path,
    hold: &ReservationRequest,
    compact: bool,
    tick: u32,
) -> Result<()> {
    // Five ticks are reserved on a primary but only four can be served.
    // An unconfirmed partial close cannot release the remaining capacity.
    if u64::from(tick) != hold.terms.max_ticks.min(4) {
        return Ok(());
    }
    let job = grant(dir, &hold.leaf);
    let done = job.join("released");
    if !done.try_exists()? {
        active(dir, hold, compact)?;
        store(&done, &record(hold, compact)?)?;
    }
    // Re-open instead of unconditionally clearing. An old final ACK can
    // be retried after a completely different job acquired this seat.
    open(dir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    // Distinct requests deliberately compete at equal price and identical
    // advertised times. A table keyed by request ID alone accepts both.
    fn order(signer: &Signer, order: u8) -> Result<(ReservationRequest, ShieldedPayWordPayer)> {
        let request = Request {
            id: [order; 32],
            model_plan: REGISTERED,
            policy: policy_digest(2),
            scope: ChainDomain::Solana {
                program_id: [1; 32],
                cluster_genesis: [2; 32],
                pool_id: [3; 32],
            }
            .pool_scope(),
            buyer: root(42),
            deadline: 500,
            asset: QUOTE,
        };
        let offer = SignedOffer::from_bytes(&signer.respond(&request.to_bytes())?)?;
        let worker = WorkerPin {
            key_hash: signer.key.pk_hash(),
            payee: root(45),
        };
        let plan = Market::default().award(
            &request,
            &BuyerPolicy {
                ticks: 2,
                cap: 4,
                max_price: 2,
                incumbent: None,
                switch_cost: 0,
            },
            &[worker],
            std::slice::from_ref(&offer),
            NOW,
        )?;
        let payer =
            ShieldedPayWordPayer::new([order; 32], request.scope, 2, 2, 500, root(45), root(42))
                .unwrap();
        let terms = *payer.terms();
        let leaf = terms
            .channel_note(QUOTE, 4, &[order; 32], [order; 24])
            .commitment();
        let r = Reservation {
            operator: identity(&signer.public),
            offer: &offer,
            leaf,
            terms,
            activate_before: NOW + 1,
        };
        Ok((ReservationRequest::new(&plan, 0, r)?, payer))
    }

    fn trace(op: &str, token: &str, outcome: &str) {
        eprintln!(
            r#"{{"case":"one-seat","op":"{op}","token":"{token}","session":"","outcome":"{outcome}"}}"#
        );
    }

    #[test]
    fn one_seat_survives_loss_and_rejects_double_booking() -> Result<()> {
        let dir = env::temp_dir().join(format!(
            "dww-seat-{}",
            Address::new_from_array(draw_os_bytes().unwrap())
        ));
        let signer = Signer::open(dir.clone(), 45, 1)?;
        assert!(Signer::open(dir.clone(), 45, 1).is_err());
        let (first, mut payer) = order(&signer, 11)?;
        let (second, _) = order(&signer, 12)?;
        let a = first.to_bytes()?;
        let b = second.to_bytes()?;

        // Two clients can enqueue independently before the signer decides.
        // In production the exclusive owner processes one request at a time.
        let (mut client_a, server_a) = UnixStream::pair()?;
        let (mut client_b, server_b) = UnixStream::pair()?;
        client_a.write_all(&a)?;
        client_b.write_all(&b)?;
        client_a.shutdown(Shutdown::Write)?;
        client_b.shutdown(Shutdown::Write)?;
        serve(&signer, server_a)?;
        serve(&signer, server_b)?;
        let mut busy = Vec::new();
        client_b.read_to_end(&mut busy)?;
        assert_eq!(busy.as_slice(), BUSY);
        let mut accepted = Vec::new();
        client_a.read_to_end(&mut accepted)?;
        let sig: Acceptance = accepted.as_slice().try_into()?;
        first
            .plan
            .verify_reservations(&[first.reservation()], &[sig], NOW)?;
        assert!(!grant(&dir, &second.leaf).try_exists()?);
        trace("reserve", "A", "reserved");
        trace("reserve", "B", "busy");

        // Simulate lost acceptance. Check the rival FIRST; an implementation
        // that forgot the whole slot can otherwise regenerate the right ACK.
        let occupied = state(&dir)?;
        drop(signer);
        let signer = Signer::open(dir.clone(), 45, 1)?;
        trace("restart", "A", "unchanged");
        assert!(signer.respond(&b).unwrap_err().is::<Busy>());
        trace("reserve", "B", "busy");
        assert_eq!(signer.respond(&a)?, accepted);
        trace("reserve", "A", "recover");
        assert!(signer
            .respond(&[channel::HOLD.as_slice(), &a].concat())
            .is_err());

        let frame = |k: [u8; 108]| [CREDIT.as_slice(), &first.leaf, &k].concat();
        let partial = frame(payer.issue_tick(1).unwrap().to_wire_bytes());
        assert_eq!(signer.respond(&partial)?, [1]);
        assert_eq!(state(&dir)?, occupied);
        assert!(signer.respond(&b).unwrap_err().is::<Busy>());
        trace("reserve", "B", "busy");
        let last = frame(payer.issue_tick(2).unwrap().to_wire_bytes());
        let mut broken = last.clone();
        *broken.last_mut().unwrap() ^= 1;
        assert!(signer.respond(&broken).is_err());
        assert_eq!(state(&dir)?, occupied);
        assert_eq!(signer.respond(&last)?, [2]);
        assert_eq!(state(&dir)?, vacant());
        trace("release", "A", "released");

        // Recreate the only intermediate durable release state. The release
        // tombstone was persisted but the active pointer still names A.
        install(&dir, &occupied)?;
        drop(signer);
        let signer = Signer::open(dir.clone(), 45, 1)?;
        assert_eq!(state(&dir)?, vacant());
        trace("restart", "A", "unchanged");
        let b_sig: Acceptance = signer.respond(&b)?.as_slice().try_into()?;
        second
            .plan
            .verify_reservations(&[second.reservation()], &[b_sig], NOW)?;
        trace("reserve", "B", "reserved");
        assert!(signer.respond(&a).is_err());
        trace("reserve", "A", "refuse");
        assert!(signer.respond(&partial).is_err());
        assert_eq!(signer.respond(&last)?, [2]);
        trace("credit-retry", "A", "recover");
        active(&dir, &second, false)?;
        assert!(active(&dir, &first, false).is_err());
        drop(signer);
        // The directory is test-owned and newly created here.
        fs::remove_file(dir.join("seat"))?;
        assert!(Signer::open(dir.clone(), 45, 1).is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
