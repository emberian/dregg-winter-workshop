//! Private workshop sockets. An endpoint only signs typed SDK messages.
//! Provision pins independently before connecting. Audits are offline.
use super::*;
use dreggference_node::{
    derive_operator_keys,
    paid_service::r1::{self, identity},
};
#[path = "grant.rs"]
mod channel;
#[path = "seat.rs"]
mod seat;
pub(crate) use channel::provision;
pub(super) use channel::record;

pub(super) fn compact() -> Result<bool> {
    match env::var("DREGG_COMPACT_ORDER").as_deref() {
        Ok("1") => Ok(true),
        Err(env::VarError::NotPresent) | Ok("0") => Ok(false),
        _ => Err("expected DREGG_COMPACT_ORDER=1 or 0".into()),
    }
}
use dreggference_sdk::{
    dreggfi_router::ChainDomain,
    provider_market::{Acceptance, ReservationRequest},
};
use solana_address::Address;
use std::{
    fs::File,
    net::Shutdown,
    os::unix::{
        fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt},
        net::{UnixListener, UnixStream},
    },
    time::Duration,
};
use zeroize::Zeroizing;

type Public = [u8; 89];
const TIMEOUT: Duration = Duration::from_secs(5);

fn worker(i: usize) -> u8 {
    43 + 2 * i as u8
}

fn exact<const N: usize>(file: &Path, private: bool) -> Result<[u8; N]> {
    let meta = file.symlink_metadata()?;
    if !meta.is_file()
        || meta.len() != N as u64
        || (private && (meta.mode() & 0o077 != 0 || meta.nlink() != 1))
    {
        return Err("invalid operator record".into());
    }
    let mut bytes = [0; N];
    File::open(file)?.read_exact(&mut bytes)?;
    Ok(bytes)
}

pub(super) struct Peers {
    dir: PathBuf,
    pins: [Public; 2],
}

pub(crate) fn pin(id: u8) -> Result<Option<Public>> {
    let i = match id {
        43 => 0,
        45 => 1,
        _ => return Err("unknown signer identity".into()),
    };
    Ok(Peers::load()?.map(|peers| peers.pins[i]))
}

// Credit advances only on a verifier-accepted cumulative voucher for
// this held leaf. Never infer it from a remote projection counter.
const CREDIT: &[u8; 8] = b"DRGPAY01";
pub(crate) fn credit(dir: &Path, terms: Terms, leaf: Word, frame: &[u8], tick: u32) -> Result<()> {
    if terms.max_ticks == 5 && !compact()? {
        return Ok(());
    }
    let Some(peers) = Peers::load()? else {
        return Ok(());
    };
    let index = if terms.payee_owner_root == root(43) {
        0
    } else if terms.payee_owner_root == root(45) {
        1
    } else {
        return Err("unknown payout".into());
    };
    let tag = if compact()? { channel::PAY } else { CREDIT };
    let packet = [tag.as_slice(), &leaf, frame].concat();
    if compact()? {
        let r = ReservationRequest::from_bytes(&fs::read(dir.join("reservation"))?)?;
        r1::check(
            &r,
            &peers.pins[index],
            &exact(&dir.join("acceptance"), true)?,
        )?;
        if r.leaf != leaf || r.terms != terms || verify(terms, r.plan.request.scope, frame)? != tick
        {
            return Err("credit differs from held lease".into());
        }
        let funding = exact(&dir.join("claim.pin"), true)?;
        let ack: Acceptance = peers.exchange(index, &packet)?;
        r1::check_delivery(&r, funding, frame, &ack)?;
        channel::retain(dir, &format!("ack-{tick}"), &ack)?;
        return Ok(());
    }
    if peers.exchange::<1>(index, &packet)? != [tick as u8] {
        return Err("wrong remote mailbox tick".into());
    }
    Ok(())
}
fn grant(dir: &Path, leaf: &Word) -> PathBuf {
    dir.join(leaf.iter().map(|b| format!("{b:02x}")).collect::<String>())
}

impl Peers {
    pub(super) fn load() -> Result<Option<Self>> {
        let Some(dir) = env::var_os("DREGG_TENDER_DIR").map(PathBuf::from) else {
            if compact()? {
                return Err("compact order requires independently pinned signers".into());
            }
            return Ok(None);
        };
        if !dir.is_absolute()
            || !dir.symlink_metadata()?.is_dir()
            || dir.symlink_metadata()?.mode() & 0o022 != 0
        {
            return Err("expected absolute trusted tender directory".into());
        }
        let pins: [Public; 2] = [
            exact(&dir.join("43.pin"), false)?,
            exact(&dir.join("45.pin"), false)?,
        ];
        if pins
            .iter()
            .any(|p| p[..57] == [0; 57] || p[57..] == [0; 32])
            || pins[0][..57] == pins[1][..57]
            || pins[0][57..] == pins[1][57..]
        {
            return Err("empty or duplicate operator pins".into());
        }
        Ok(Some(Self { dir, pins }))
    }
    pub(super) fn key_hash(&self, i: usize) -> Word {
        self.pins[i][57..].try_into().unwrap()
    }
    pub(super) fn operator(&self, i: usize) -> Word {
        identity(&self.pins[i])
    }
    fn exchange<const N: usize>(&self, i: usize, msg: &[u8]) -> Result<[u8; N]> {
        self.call(i, msg, N)?
            .try_into()
            .map_err(|_| "wrong signer response length".into())
    }
    /// A reply of at most `max` bytes.
    fn call(&self, i: usize, msg: &[u8], max: usize) -> Result<Vec<u8>> {
        let mut socket = UnixStream::connect(self.dir.join(format!("{}.sock", worker(i))))?;
        socket.set_write_timeout(Some(TIMEOUT))?;
        socket.set_read_timeout(Some(TIMEOUT))?;
        socket.write_all(msg)?;
        socket.shutdown(Shutdown::Write)?;
        let mut response = Vec::new();
        socket.take(max as u64 + 1).read_to_end(&mut response)?;
        // Advisory only. No short reply can authorize a spend or a grant.
        if response.as_slice() == seat::BUSY {
            return Err(seat::Busy.into());
        }
        if response.len() > max {
            return Err("signer response too long".into());
        }
        Ok(response)
    }
    pub(super) fn bid(&self, i: usize, req: &Request) -> Result<SignedOffer> {
        let raw = self.call(i, &req.to_bytes(), dreggference_wire::service_offer::SignedServiceOffer::MAX_LEN)?;
        Ok(SignedOffer::from_bytes(&raw)?)
    }
    pub(super) fn reserve(
        &self,
        i: usize,
        plan: &Plan,
        hold: Reservation<'_>,
    ) -> Result<Acceptance> {
        let packet = ReservationRequest::new(plan, 0, hold)?.to_bytes()?;
        if hold.terms.max_ticks == 5 || compact()? {
            return self.exchange(i, &[channel::HOLD.as_slice(), &packet].concat());
        }
        self.exchange(i, &packet)
    }
}

// Called under the signer directory lock. A torn scratch file is not
// an identity or a reservation. Only a synced rename publishes either.
pub(super) fn store(path: &Path, data: &[u8]) -> Result<()> {
    let parent = path.parent().ok_or("missing signer directory")?;
    let temp = parent.join(".signer-pending");
    let mut f = File::options()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&temp)?;
    f.write_all(data)?;
    f.sync_all()?;
    if path.try_exists()? {
        return Err("operator record exists".into());
    }
    fs::rename(temp, path)?;
    File::open(parent)?.sync_all()?;
    Ok(())
}
struct Signer {
    id: u8,
    key: ReceiptPqKey,
    public: Public,
    duration: u64,
    dir: PathBuf,
    lock: File,
}

impl Signer {
    fn open(dir: PathBuf, id: u8, duration: u64) -> Result<Self> {
        if !matches!(id, 43 | 45) || !(1..=16).contains(&duration) {
            return Err("expected signer 43 or 45 and 1..16 slots per group".into());
        }
        if !dir.try_exists()? {
            fs::DirBuilder::new().mode(0o700).create(&dir)?;
        }
        let md = dir.symlink_metadata()?;
        if !md.is_dir() || md.mode() & 0o077 != 0 {
            return Err("expected a private signer directory".into());
        }
        let lock = File::open(&dir)?;
        lock.try_lock()?;
        let path = dir.join("master");
        if !path.try_exists()? {
            if fs::read_dir(&dir)?.any(|x| x.map_or(true, |e| e.file_name() != ".signer-pending")) {
                return Err("missing master in existing signer state".into());
            }
            let seed = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "operator entropy")?);
            let mut record = Zeroizing::new([id; 33]);
            record[1..].copy_from_slice(seed.as_ref());
            store(&path, record.as_ref())?;
            lock.sync_all()?;
        }
        let bytes = Zeroizing::new(exact::<33>(&path, true)?);
        if bytes[0] != id {
            return Err("wrong signer state".into());
        }
        let keys = derive_operator_keys(bytes[1..].try_into()?);
        let keyfile = dir.join("key");
        if !keyfile.try_exists()? {
            store(&keyfile, keys.ed448.as_seed())?;
            lock.sync_all()?;
        }
        let saved = Zeroizing::new(exact::<57>(&keyfile, true)?);
        if &*saved != keys.ed448.as_seed() {
            return Err("worker seed differs from signer".into());
        }
        let mut public = [0; 89];
        public[..57].copy_from_slice(&keys.ed448_verifying_key().0);
        public[57..].copy_from_slice(&keys.mldsa44.pk_hash());
        // Pin the operator's chosen payee independently of the buyer's
        // roster. A missing or substituted public wallet cannot turn an
        // existing signer back into a fixture after restart.
        if escrow::operator_wallet::payee(id).is_some() || dir.join("wallet.pin").try_exists()? {
            channel::retain(&dir, "wallet.pin", &root(id))?;
        }
        seat::open(&dir)?;
        Ok(Self {
            id,
            key: keys.mldsa44,
            public,
            duration,
            dir,
            lock,
        })
    }
    fn offer(&self, request: Request) -> Result<Offer> {
        let domain = ChainDomain::Solana {
            program_id: [1; 32],
            cluster_genesis: [2; 32],
            pool_id: [3; 32],
        };
        let capacity = [1, 2, 3, 5]
            .into_iter()
            .find(|&n| (n != 5 || self.id == 43) && policy_digest(n) == request.policy)
            .ok_or("unexpected successor policy")?;
        if request.scope != domain.pool_scope()
            || request.model_plan != REGISTERED
            || request.buyer != root(42)
            || request.asset != QUOTE
            || request.deadline != 500
        {
            return Err("request outside operator policy".into());
        }
        Ok(Offer {
            request,
            payee: root(self.id),
            unit_price: 2,
            capacity,
            ready_at: NOW,
            slots_per_tick: self.duration,
        })
    }

    fn respond(&self, packet: &[u8]) -> Result<Vec<u8>> {
        if packet.len() == 148 && (packet.starts_with(CREDIT) || packet.starts_with(channel::PAY)) {
            let leaf = packet[8..40].try_into()?;
            let dir = grant(&self.dir, &leaf);
            let hold = ReservationRequest::from_bytes(&fs::read(dir.join("reservation"))?)?;
            if hold.operator != identity(&self.public) || hold.leaf != leaf {
                return Err("not this holder".into());
            }
            if packet.starts_with(channel::PAY)
                || hold.terms.max_ticks == 5
                || dir.join("acceptance").try_exists()?
            {
                if !packet.starts_with(channel::PAY) {
                    return Err("expected compact credit".into());
                }
                channel::check_saved(&dir, &hold, &self.public)?;
            }
            let signed = packet.starts_with(channel::PAY);
            seat::credit(&self.dir, &hold, signed, &packet[40..])?;
            let tick = receive(&dir, hold.terms, hold.plan.request.scope, &packet[40..])?;
            publish(&dir, leaf, tick as u8)?;
            seat::complete(&self.dir, &hold, signed, tick)?;
            if packet.starts_with(channel::PAY) {
                let grant = Zeroizing::new(exact::<92>(&dir.join("channel"), true)?);
                let digest = r1::delivery_digest(&hold, grant[56..88].try_into()?, &packet[40..])?;
                return Ok(self
                    .key
                    .sign_message(&digest, r1::ACK_DOMAIN)
                    .ok_or("delivery signing failed")?
                    .to_vec());
            }
            return Ok(vec![tick as u8]);
        }
        if packet.len() == Request::LEN {
            let offer = self.offer(Request::from_bytes(packet)?)?;
            let standing = super::standing(identity(&self.public), self.public[..57].try_into()?, root(self.id));
            let signed = offer.sign(standing, *self.key.pk(), |m, c| self.key.sign_message(m, c))?;
            return Ok(signed.to_bytes().to_vec());
        }
        let compact = packet.starts_with(channel::HOLD);
        let packet = packet.strip_prefix(channel::HOLD).unwrap_or(packet);
        let hold = ReservationRequest::from_bytes(packet)?;
        if hold.terms.max_ticks == 5
            && (!compact || hold.plan.request.id != channel::primary_id(&hold.leaf))
        {
            return Err("expected direct primary invitation".into());
        }
        let ask = self.offer(hold.plan.request)?;
        if hold.plan.leases.len() != 1
            || hold.index != 0
            || hold.plan.switches != 0
            || hold.operator != identity(&self.public)
            || hold.activate_before != NOW + 1
            || hold.offer.pk() != self.key.pk()
            || hold.offer.offer != ask
            || hold.plan.leases[0].ticks != ask.capacity
            || hold.plan.leases[0].finish_by != NOW + self.duration * u64::from(ask.capacity)
        {
            return Err("hold differs from this operator's quote".into());
        }
        let digest = hold.plan.reservation_digest(0, &hold.reservation(), NOW)?;
        // Check request uniqueness *before* taking the seat. A conflicting
        // retry must not strand an idle signer. Both precede signature release.
        let path = self
            .dir
            .join(format!("held-{}", Address::new_from_array(ask.request.id)));
        if path.try_exists()? && exact::<32>(&path, true)? != digest {
            return Err("conflicting reservation".into());
        }
        seat::acquire(&self.dir, &hold, digest, compact)?;
        if !path.try_exists()? {
            store(&path, &digest)?;
        }
        if exact::<32>(&path, true)? != digest {
            return Err("conflicting reservation".into());
        }
        File::open(&path)?.sync_all()?;
        let dir = grant(&self.dir, &hold.leaf);
        if !dir.try_exists()? {
            fs::DirBuilder::new().mode(0o700).create(&dir)?;
        }
        let saved = dir.join("reservation");
        if !saved.try_exists()? {
            store(&saved, packet)?;
        }
        if fs::read(&saved)? != packet {
            return Err("conflicting held leaf".into());
        }
        let ticks = dir.join("ticks");
        if !ticks.try_exists()? {
            store(&ticks, &[hold.terms.max_ticks as u8])?;
        }
        if exact::<1>(&ticks, true)? != [hold.terms.max_ticks as u8] {
            return Err("wrong capacity".into());
        }
        if !dir.join("credit").try_exists()? {
            if dir.join("earned").try_exists()? {
                return Err("lost active credit".into());
            }
            publish(&dir, hold.leaf, 0)?;
        }
        self.lock.sync_all()?;
        let sig = self
            .key
            .sign_message(&digest, RESERVATION_DOMAIN)
            .ok_or("cannot accept hold")?;
        if compact {
            r1::check(&hold, &self.public, &sig)?;
            record(&dir, &hold, &sig)?;
        }
        Ok(sig.to_vec())
    }
}

fn serve(signer: &Signer, mut socket: UnixStream) -> Result<()> {
    let deadline = Instant::now() + TIMEOUT;
    socket.set_read_timeout(Some(TIMEOUT))?;
    socket.set_write_timeout(Some(TIMEOUT))?;
    let mut tag = [0; 8];
    socket.read_exact(&mut tag)?;
    if &tag == channel::HELLO {
        return channel::accept(signer, socket);
    }
    let mut packet = tag.to_vec();
    loop {
        let left = deadline
            .checked_duration_since(Instant::now())
            .ok_or("operator request deadline")?;
        socket.set_read_timeout(Some(left))?;
        let mut buf = [0u8; 1024];
        let n = socket.read(&mut buf)?;
        if n == 0 {
            break;
        }
        if packet.len() + n > ReservationRequest::MAX_LEN + 8 {
            return Err("oversize operator request".into());
        }
        packet.extend_from_slice(&buf[..n]);
    }
    socket.set_write_timeout(Some(TIMEOUT))?;
    match signer.respond(&packet) {
        Ok(response) => socket.write_all(&response)?,
        Err(e) if e.is::<seat::Busy>() => socket.write_all(seat::BUSY)?,
        Err(e) => return Err(e),
    }
    Ok(())
}

pub(crate) fn signer() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(2).collect();
    let [id, state, socket, slots] = args.as_slice() else {
        return Err("expected signer ID PRIVATE_DIR SOCKET SLOTS".into());
    };
    let signer = Signer::open(
        PathBuf::from(state),
        id.to_str().ok_or("id")?.parse()?,
        slots.to_str().ok_or("slots")?.parse()?,
    )?;
    let listener = UnixListener::bind(socket)?;
    fs::set_permissions(socket, fs::Permissions::from_mode(0o600))?;
    let mut output = std::io::stdout().lock();
    output.write_all(&signer.public)?;
    output.flush()?;
    drop(output);
    for stream in listener.incoming() {
        if let Err(e) = serve(&signer, stream?) {
            eprintln!("declined signer request: {e}");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_keys_and_one_hold_after_missing_reply() -> Result<()> {
        let dir = env::temp_dir().join(format!(
            "private-tender-{}",
            Address::new_from_array(draw_os_bytes().unwrap())
        ));
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        let a = Signer::open(dir.join("a"), 43, 3)?;
        let b = Signer::open(dir.join("b"), 45, 1)?;
        assert_ne!(a.public[..57], b.public[..57]);
        assert_ne!(a.public[57..], b.public[57..]);
        let request = Request {
            id: [1; 32],
            model_plan: REGISTERED,
            policy: policy_digest(2),
            scope: ChainDomain::Solana {
                program_id: [1; 32],
                cluster_genesis: [2; 32],
                pool_id: [3; 32],
            }
            .pool_scope(),
            asset: QUOTE,
            buyer: root(42),
            deadline: 500,
        };
        // A signer serving one service cannot be a generic signing oracle.
        for invalid in [
            Request {
                policy: policy_digest(0),
                ..request
            },
            Request {
                scope: [7; 32],
                ..request
            },
            Request {
                asset: [0; 32],
                ..request
            },
            Request {
                model_plan: [9; 32],
                ..request
            },
            Request {
                buyer: root(44),
                ..request
            },
            Request {
                deadline: 501,
                ..request
            },
        ] {
            assert!(a.respond(&invalid.to_bytes()).is_err());
        }
        let pins = [&a, &b].map(|s| WorkerPin {
            key_hash: s.key.pk_hash(),
            payee: root(s.id),
        });
        let bids = [
            SignedOffer::from_bytes(&a.respond(&request.to_bytes())?)?,
            SignedOffer::from_bytes(&b.respond(&request.to_bytes())?)?,
        ];
        let plan = select(&request, &pins, &bids, 2)?;
        assert_eq!(plan.leases[0].payee, root(45));
        assert!(select(&request, &[pins[1], pins[0]], &bids, 2).is_err());
        let terms = Terms::open_registered(&[77; 32], 2, 2, 500, root(45), root(42)).unwrap();
        let hold = Reservation {
            operator: identity(&b.public),
            offer: &bids[1],
            terms,
            leaf: [88; 32],
            activate_before: NOW + 1,
        };
        let packet = ReservationRequest::new(&plan, 0, hold)?.to_bytes()?;
        assert!(a.respond(&packet).is_err());
        let mut changed_key = b.public;
        changed_key[0] ^= 1;
        let wrong = Reservation {
            operator: identity(&changed_key),
            ..hold
        };
        assert!(b
            .respond(&ReservationRequest::new(&plan, 0, wrong)?.to_bytes()?)
            .is_err());
        let mut altered = packet.clone();
        altered.push(0);
        assert!(b.respond(&altered).is_err());
        let lost = b.respond(&packet)?;
        let old = b.public;
        drop(b);
        assert!(Signer::open(dir.join("b"), 43, 1).is_err());
        let reopened = Signer::open(dir.join("b"), 45, 1)?;
        assert_eq!(reopened.public, old);
        let conflict = Reservation {
            leaf: [89; 32],
            ..hold
        };
        assert!(reopened
            .respond(&ReservationRequest::new(&plan, 0, conflict)?.to_bytes()?)
            .is_err());
        let retry = reopened.respond(&packet)?;
        assert_eq!(lost, retry);
        let recovered: Acceptance = retry.try_into().unwrap();
        drop((a, reopened));
        plan.verify_reservations(&[hold], &[recovered], NOW)?;
        assert!(plan
            .verify_reservations(&[wrong], &[recovered], NOW)
            .is_err());
        assert!(plan
            .verify_reservations(&[hold], &[recovered], NOW + 1)
            .is_err());
        fs::remove_dir_all(&dir)?;
        Ok(())
    }
}
