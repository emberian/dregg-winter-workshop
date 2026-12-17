//! One job per local operator child. Only that process draws an ML-DSA
//! signing key. The buyer trusts the pin on its inherited private pipe.
//! The clock and payment wallets are fixtures. This in-memory hold
//! lasts only for this operator's lifetime. The native queue is separate.
use super::{
    escrow::{self, Opening},
    model, BOOK, QUOTE, TEMP,
};
use dreggference_node::{
    bonsai_engine::meter::model_plan, paid_service::config, receipt_pq::ReceiptPqKey,
};
use dreggference_sdk::{
    dreggfi_router::draw_os_bytes,
    provider_market::{
        Acceptance, Offer, Plan, Request, Reservation, ReservationRequest, SignedOffer, WorkerPin,
        RESERVATION_DOMAIN,
    },
};
use dreggference_wire::{
    dregg_id::ed448::Ed448SigningKey,
    mldsa44::mldsa44_verify,
    operator_endpoint::{kind, push_entry},
    service_offer::{ServiceOffer, Settlement, SignedServiceOffer},
    pool5::{pool5_scope, POOL5_QUAD_DEPTH},
    pool_spend::{quad_path_root, QuadStep},
    receipt::sha256,
};
use std::{
    cell::RefCell,
    env,
    io::{self, Read, Write},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::mpsc,
    thread,
    time::Duration,
};
use zeroize::Zeroizing;

type Word = [u8; 32];
const SLOT: u64 = 400;
const BID: u8 = 1;
const RESERVE: u8 = 2;
const ACTIVATE: u8 = 3;
const OPENING: usize = 32 + 24;
const REFUSED: u8 = 0;

fn read<const N: usize>(input: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

/// The standing offer fixture operator `index` bids under: the fixture deployment (program
/// `[1; 32]`, cluster `[2; 32]`, pool `[3; 32]`), its Ed448 identity `worker_ed448_pk` and its
/// payee, reached over its parent's pipe, which the session endpoint under the reserved
/// `.invalid` domain says.
pub fn standing(index: usize, worker_ed448_pk: [u8; 57], payee: Word) -> ServiceOffer {
    let mut endpoints = Vec::new();
    push_entry(&mut endpoints, kind::SESSION, b"wss://operator.invalid/pipe").expect("one short entry");
    ServiceOffer {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        operator: [80 + index as u8; 32],
        model_id: 1,
        model_root: [0x5b; 32],
        model_sha256: [0x5c; 32],
        endpoints,
        settlement: Settlement::SolanaPool5 { pool: [3; 32], asset: QUOTE },
        payee_owner: payee,
        unit_price: 1,
        max_ticks: 1,
        ticks_per_token: 1,
        worker_ed448_pk,
        issued_unix_s: 1_800_000_000,
        expires_unix_s: 1_800_000_060,
        quote: None,
    }
}

fn payee(index: usize) -> Result<Word, String> {
    match index {
        0 | 1 => escrow::worker(index),
        2 => Ok([77; 32]),
        _ => Err("unknown fixture operator".into()),
    }
}

struct Process(Child);
impl Drop for Process {
    fn drop(&mut self) {
        drop(self.0.stdin.take());
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
impl Process {
    // Give the I/O thread ownership of both pipe ends. A scoped join
    // after timeout can hang if a descendant inherited the other end.
    // A failed exchange permanently retires this handle. At most one
    // detached reader per child waits for outstanding descriptors to close.
    fn transact<T: Send + 'static>(
        &mut self,
        limit: Duration,
        work: impl FnOnce(&mut ChildStdin, &mut ChildStdout) -> io::Result<T> + Send + 'static,
    ) -> Result<T, String> {
        let mut input = self.0.stdin.take().ok_or("operator pipe closed")?;
        let mut output = self.0.stdout.take().ok_or("operator pipe closed")?;
        let (tx, rx) = mpsc::sync_channel(1);
        thread::Builder::new()
            .name("operator-exchange".into())
            .spawn(move || {
                let result = work(&mut input, &mut output);
                let _ = tx.send((input, output, result));
            })
            .map_err(|_| "cannot start operator reader")?;
        match rx.recv_timeout(limit) {
            Ok((input, output, Ok(reply))) => {
                self.0.stdin = Some(input);
                self.0.stdout = Some(output);
                Ok(reply)
            }
            _ => {
                let _ = self.0.kill();
                Err("operator unavailable".into())
            }
        }
    }

    /// A bid: the reply is its length (`u16`) and its `DRGOFFR1` bytes.
    fn call_bid(&mut self, body: &[u8]) -> Result<Vec<u8>, String> {
        let len = u32::try_from(body.len()).map_err(|_| "oversize operator request")?;
        let bytes = body.to_vec();
        self.transact(Duration::from_secs(60), move |input, output| {
            input.write_all(&[BID])?;
            input.write_all(&len.to_le_bytes())?;
            input.write_all(&bytes)?;
            input.flush()?;
            match read::<1>(output)?[0] {
                REFUSED => Ok(None),
                BID => {
                    let n = usize::from(u16::from_le_bytes(read(output)?));
                    if n > SignedServiceOffer::MAX_LEN {
                        return Err(io::ErrorKind::InvalidData.into());
                    }
                    let mut bid = vec![0; n];
                    output.read_exact(&mut bid)?;
                    Ok(Some(bid))
                }
                _ => Err(io::ErrorKind::InvalidData.into()),
            }
        })?
        .ok_or_else(|| "operator refused proposal".to_string())
    }
    fn call<const N: usize>(&mut self, op: u8, body: &[u8]) -> Result<[u8; N], String> {
        let len = u32::try_from(body.len()).map_err(|_| "oversize operator request")?;
        let bytes = Zeroizing::new(body.to_vec());
        self.transact(Duration::from_secs(60), move |input, output| {
            input.write_all(&[op])?;
            input.write_all(&len.to_le_bytes())?;
            input.write_all(&bytes)?;
            drop(bytes);
            input.flush()?;
            match read::<1>(output)?[0] {
                REFUSED => Ok(None),
                reply if reply == op => read(output).map(Some),
                _ => Err(io::ErrorKind::InvalidData.into()),
            }
        })?
        .ok_or_else(|| "operator refused proposal".to_string())
    }
}

pub struct Operator {
    process: RefCell<Process>,
    pin: WorkerPin,
}
impl Operator {
    pub fn spawn(index: usize) -> Result<Self, String> {
        let owner = payee(index)?;
        let mut process = Process(
            Command::new(env::current_exe().map_err(|_| "missing operator executable")?)
                .arg("--operator")
                .env_clear()
                .env("DSIG_THREADS", "2")
                .env("RAYON_NUM_THREADS", "2")
                .envs(env::var_os(model::PATH).map(|p| (model::PATH, p)))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|_| "cannot start operator")?,
        );
        let pin = process.transact(
            Duration::from_secs(if model::real() { 300 } else { 60 }),
            move |tx, rx| {
                tx.write_all(&[index as u8])?;
                tx.flush()?;
                Ok(WorkerPin {
                    key_hash: read(rx)?,
                    payee: read(rx)?,
                })
            },
        )?;
        if pin.key_hash == [0; 32] || pin.payee != owner {
            return Err("wrong operator startup identity".into());
        }
        eprintln!(
            "operator {index} PID {} announced its receipt key",
            process.0.id()
        );
        Ok(Self {
            process: RefCell::new(process),
            pin,
        })
    }
    pub fn operator(&self) -> Word {
        self.pin.key_hash
    }
    pub fn pin(&self) -> WorkerPin {
        self.pin
    }

    pub fn quote(&self, request: &Request) -> Result<SignedOffer, String> {
        let bytes = self
            .process
            .borrow_mut()
            .call_bid(&request.to_bytes())?;
        let offer = SignedOffer::from_bytes(&bytes).map_err(|e| e.to_string())?;
        offer
            .verify(request, self.pin, SLOT)
            .map_err(|e| e.to_string())?;
        Ok(offer)
    }

    pub fn reserve(
        &self,
        plan: &Plan,
        index: usize,
        hold: Reservation<'_>,
        opening: &Opening,
        now: u64,
    ) -> Result<Acceptance, String> {
        if now != SLOT
            || opening.scope != plan.request.scope
            || opening.leaf != hold.leaf
            || opening.terms != hold.terms
        {
            return Err("reservation differs from proposed opening".into());
        }
        let request = ReservationRequest::new(plan, index, hold).map_err(|e| e.to_string())?;
        let encoded = request.to_bytes().map_err(|e| e.to_string())?;
        let mut bytes = Zeroizing::new(Vec::with_capacity(encoded.len() + OPENING));
        bytes.extend_from_slice(&opening.secret);
        bytes.extend_from_slice(&opening.salt);
        bytes.extend_from_slice(&encoded);
        self.process.borrow_mut().call(RESERVE, &bytes)
    }
    pub fn activate(
        &self,
        opening: &Opening,
        slot: u64,
        root: Word,
        path: &[QuadStep],
    ) -> Result<Activation, String> {
        let frame = activation_frame(opening, slot, root, path)?;
        self.process
            .borrow_mut()
            .call(ACTIVATE, &frame)
            .map(Activation)
    }
}

// An activation binds one already accepted order to one physical placement.
// The child checks inclusion against the root observed by the local buyer.
// The buyer remains responsible for host authentication and non-consumption.
const ACT_DOMAIN: &[u8] = b"dreggference/market/activation/v1";
const ACT_BYTES: usize = 32 + 4 + 8 + 32 + POOL5_QUAD_DEPTH * 3 * 32;
fn activation_frame(
    o: &Opening,
    slot: u64,
    root: Word,
    path: &[QuadStep],
) -> Result<Vec<u8>, String> {
    if path.len() != POOL5_QUAD_DEPTH {
        return Err("wrong activation path depth".into());
    }
    let mut frame = Vec::with_capacity(ACT_BYTES);
    frame.extend(o.leaf);
    frame.extend(o.index.to_le_bytes());
    frame.extend(slot.to_le_bytes());
    frame.extend(root);
    for (l, step) in path.iter().enumerate() {
        if step.position as u32 != ((o.index >> (2 * l)) & 3) {
            return Err("wrong activation position".into());
        }
        for sibling in &step.siblings {
            frame.extend(sibling);
        }
    }
    Ok(frame)
}

fn activation_digest(
    offer: &SignedOffer,
    hold: Word,
    leaf: Word,
    index: u32,
    slot: u64,
    root: Word,
) -> Word {
    sha256(&[
        ACT_DOMAIN,
        &offer.to_bytes(),
        &hold,
        &leaf,
        &index.to_le_bytes(),
        &slot.to_le_bytes(),
        &root,
    ])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Activation(pub Acceptance);
impl Activation {
    /// Supply the awarded quote and the independently verified reservation
    /// digest. This statement only acknowledges the observed activation.
    pub fn verify(
        &self,
        offer: &SignedOffer,
        hold_digest: Word,
        opening: &Opening,
        slot: u64,
        root: Word,
    ) -> Result<Word, String> {
        let terms = opening.terms;
        let value = terms
            .max_ticks
            .checked_mul(terms.unit_price)
            .ok_or("lease overflow")?;
        if slot != SLOT
            || opening.index >= 1 << (2 * POOL5_QUAD_DEPTH)
            || root == [0; 32]
            || opening.scope != offer.offer.request.scope
            || terms.payee_owner_root != offer.offer.payee
            || terms
                .channel_note(
                    offer.offer.request.asset,
                    value,
                    &opening.secret,
                    opening.salt,
                )
                .commitment()
                != opening.leaf
        {
            return Err("activation opening mismatch".into());
        }
        let digest = activation_digest(offer, hold_digest, opening.leaf, opening.index, slot, root);
        if !mldsa44_verify(offer.pk(), &digest, ACT_DOMAIN, &self.0) {
            return Err("wrong activation signature".into());
        }
        Ok(digest)
    }
}
struct Held {
    digest: Word,
    sig: Acceptance,
    leaf: Word,
    activate_before: u64,
}

struct Signer {
    index: usize,
    key: ReceiptPqKey,
    ed448: [u8; 57],
    payee: Word,
    plan: Word,
    quoted: Option<SignedOffer>,
    held: Option<Held>,
    activated: Option<(Word, Acceptance)>,
}

impl Signer {
    fn new(index: usize, plan: Word) -> Result<Self, String> {
        let payee = payee(index)?;
        let seed =
            Zeroizing::new(draw_os_bytes::<57>().map_err(|_| "operator entropy unavailable")?);
        let identity = Ed448SigningKey::from_seed(*seed);
        Ok(Self {
            index,
            key: ReceiptPqKey::from_ed448(&identity),
            ed448: identity.verifying_key().0,
            payee,
            plan,
            quoted: None,
            held: None,
            activated: None,
        })
    }

    fn quote(&mut self, r: Request) -> Result<SignedOffer, String> {
        if let Some(prior) = &self.quoted {
            if prior.offer.request == r {
                return Ok(prior.clone());
            }
            return Err("operator already quoted another job".into());
        }
        let policy = sha256(&[b"allow-one-prefix-transfer/v1", &BOOK, &TEMP.to_le_bytes()]);
        if r.model_plan != self.plan
            || r.policy != policy
            || r.deadline != 500
            || r.scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
            || r.asset != QUOTE
            || r.buyer != escrow::buyer()?
        {
            return Err("unexpected buyer, deployment or generation policy".into());
        }
        let offer = Offer {
            request: r,
            payee: self.payee,
            unit_price: if self.index == 2 { 3 } else { 2 },
            capacity: 5,
            ready_at: SLOT + 5 * self.index as u64,
            slots_per_tick: 1,
        };
        let signed = offer
            .sign(standing(self.index, self.ed448, self.payee), *self.key.pk(), |m, c| self.key.sign_message(m, c))
            .map_err(|e| e.to_string())?;
        self.quoted = Some(signed.clone());
        Ok(signed)
    }

    fn reserve(&mut self, bytes: &[u8]) -> Result<Acceptance, String> {
        if bytes.len() <= OPENING {
            return Err("missing reservation".into());
        }
        let secret: &Word = bytes[..32].try_into().unwrap();
        let salt = bytes[32..OPENING].try_into().unwrap();
        let proposal =
            ReservationRequest::from_bytes(&bytes[OPENING..]).map_err(|e| e.to_string())?;
        let hold = proposal.reservation();
        if Some(hold.offer) != self.quoted.as_ref()
            || hold.operator != self.key.pk_hash()
            || hold.terms.payee_owner_root != self.payee
            || hold.activate_before != SLOT + 1
        {
            return Err("unquoted reservation".into());
        }
        let digest = proposal
            .plan
            .reservation_digest(proposal.index, &hold, SLOT)
            .map_err(|e| e.to_string())?;
        let value = hold
            .terms
            .max_ticks
            .checked_mul(hold.terms.unit_price)
            .ok_or("lease overflow")?;
        if hold
            .terms
            .channel_note(QUOTE, value, secret, salt)
            .commitment()
            != hold.leaf
        {
            return Err("wrong proposed commitment".into());
        }
        if let Some(prior) = &self.held {
            if prior.digest == digest {
                return Ok(prior.sig);
            }
            return Err("operator capacity already reserved".into());
        }
        let sig = self
            .key
            .sign_message(&digest, RESERVATION_DOMAIN)
            .ok_or("operator reservation refused")?;
        self.held = Some(Held {
            digest,
            sig,
            leaf: hold.leaf,
            activate_before: hold.activate_before,
        });
        Ok(sig)
    }
    fn activate(&mut self, bytes: &[u8]) -> Result<Acceptance, String> {
        let held = self.held.as_ref().ok_or("no previously accepted hold")?;
        let quote = self.quoted.as_ref().ok_or("no previous signed quote")?;
        if bytes.len() != ACT_BYTES {
            return Err("invalid activation size".into());
        }
        let leaf: Word = bytes[..32].try_into().unwrap();
        let index = u32::from_le_bytes(bytes[32..36].try_into().unwrap());
        let slot = u64::from_le_bytes(bytes[36..44].try_into().unwrap());
        let root: Word = bytes[44..76].try_into().unwrap();
        if slot != SLOT
            || slot >= held.activate_before
            || index >= 1 << (2 * POOL5_QUAD_DEPTH)
            || root == [0; 32]
            || leaf != held.leaf
        {
            return Err("stale hold or different commitment".into());
        }
        let path: [QuadStep; POOL5_QUAD_DEPTH] = std::array::from_fn(|l| QuadStep {
            position: ((index >> (2 * l)) & 3) as u8,
            siblings: std::array::from_fn(|j| {
                let i = 76 + 32 * (3 * l + j);
                bytes[i..i + 32].try_into().unwrap()
            }),
        });
        if quad_path_root(&leaf, &path) != root {
            return Err("activation inclusion mismatch".into());
        }
        let digest = activation_digest(quote, held.digest, leaf, index, slot, root);
        if let Some((prior, sig)) = &self.activated {
            if *prior == digest {
                return Ok(*sig);
            }
            return Err("operator already activated a different placement".into());
        }
        let signature = self
            .key
            .sign_message(&digest, ACT_DOMAIN)
            .ok_or("activation signing failed")?;
        self.activated = Some((digest, signature));
        Ok(signature)
    }
}

/// Invoked by the private operator subprocess. The model plan and
/// service terms are independently reconstructed before signing.
pub fn serve() -> super::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let index = read::<1>(&mut input)?[0] as usize;
    let plan = {
        let weights = model::load()?;
        let registered = super::replay_model(&weights)?;
        model_plan(&registered, &config())
    };
    let mut signer = Signer::new(index, plan)?;
    output.write_all(&signer.key.pk_hash())?;
    output.write_all(&signer.payee)?;
    output.flush()?;
    loop {
        let mut op = [0u8; 1];
        if input.read(&mut op)? == 0 {
            return Ok(());
        }
        let len = u32::from_le_bytes(read(&mut input)?) as usize;
        match op[0] {
            BID if len == Request::LEN => {}
            ACTIVATE if len == ACT_BYTES => {}
            RESERVE if len > OPENING && len <= OPENING + ReservationRequest::MAX_LEN => {}
            _ => return Err("invalid operator frame".into()),
        }
        let mut frame = Zeroizing::new(vec![0; len]);
        input.read_exact(&mut frame)?;
        let answer = match op[0] {
            BID => Request::from_bytes(&frame)
                .map_err(|e| e.to_string())
                .and_then(|r| signer.quote(r))
                .map(|s| {
                    let wire = s.to_bytes();
                    [(wire.len() as u16).to_le_bytes().as_slice(), &wire].concat()
                }),
            RESERVE => signer.reserve(&frame).map(|s| s.to_vec()),
            ACTIVATE => signer.activate(&frame).map(|s| s.to_vec()),
            _ => unreachable!(),
        };
        match answer {
            Ok(bytes) => {
                output.write_all(&op)?;
                output.write_all(&bytes)?;
            }
            Err(_) => output.write_all(&[REFUSED])?,
        }
        output.flush()?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::provider_market::{BuyerPolicy, Market};
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    #[test]
    fn signer_checks_each_job_and_never_reassigns_its_hold() {
        let request = Request {
            id: [5; 32],
            model_plan: [6; 32],
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            policy: sha256(&[b"allow-one-prefix-transfer/v1", &BOOK, &TEMP.to_le_bytes()]),
            buyer: escrow::buyer().unwrap(),
            asset: QUOTE,
            deadline: 500,
        };
        let mut signer = Signer::new(0, request.model_plan).unwrap();
        let mut other = Signer::new(0, request.model_plan).unwrap();
        assert_ne!(signer.key.pk_hash(), other.key.pk_hash());
        for bad in [
            Request {
                model_plan: [8; 32],
                ..request
            },
            Request {
                policy: [8; 32],
                ..request
            },
            Request {
                scope: [8; 32],
                ..request
            },
            Request {
                asset: [8; 32],
                ..request
            },
            Request {
                deadline: 501,
                ..request
            },
            Request {
                buyer: [8; 32],
                ..request
            },
        ] {
            assert!(signer.quote(bad).is_err());
        }
        let offer = signer.quote(request).unwrap();
        assert_eq!(signer.quote(request).unwrap(), offer);
        assert!(signer
            .quote(Request {
                id: [8; 32],
                ..request
            })
            .is_err());
        let pin = WorkerPin {
            key_hash: signer.key.pk_hash(),
            payee: signer.payee,
        };
        let plan = Market::default()
            .award(
                &request,
                &BuyerPolicy {
                    ticks: 2,
                    cap: 4,
                    max_price: 2,
                    incumbent: None,
                    switch_cost: 0,
                },
                &[pin],
                std::slice::from_ref(&offer),
                SLOT,
            )
            .unwrap();
        let terms = *ShieldedPayWordPayer::new(
            [17; 32],
            request.scope,
            2,
            2,
            500,
            pin.payee,
            request.buyer,
        )
        .unwrap()
        .terms();
        let encode = |salt: [u8; 24]| {
            let secret = [18; 32];
            let leaf = terms.channel_note(QUOTE, 4, &secret, salt).commitment();
            let hold = Reservation {
                operator: pin.key_hash,
                offer: &offer,
                terms,
                leaf,
                activate_before: SLOT + 1,
            };
            let encoded = ReservationRequest::new(&plan, 0, hold)
                .unwrap()
                .to_bytes()
                .unwrap();
            let bytes = [secret.as_slice(), salt.as_slice(), encoded.as_slice()].concat();
            (hold, bytes)
        };
        let (hold, valid) = encode([22; 24]);
        let mut altered = valid.clone();
        altered[0] ^= 1;
        assert!(signer.reserve(&altered).is_err());
        assert!(signer.reserve(&valid[..valid.len() - 1]).is_err());
        other.quote(request).unwrap();
        assert!(other.reserve(&valid).is_err());
        let sig = signer.reserve(&valid).unwrap();
        plan.verify_reservations(&[hold], &[sig], SLOT).unwrap();
        let (_, other_leaf) = encode([23; 24]);
        assert!(signer.reserve(&other_leaf).is_err());
        assert_eq!(signer.reserve(&valid).unwrap(), sig);

        let mut host = dreggference_wire::pool5::SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        host.insert([40; 32]).unwrap();
        let (index, root) = host.insert(hold.leaf).unwrap();
        let (path, _) = host.opening(index).unwrap();
        let opened = Opening {
            scope: request.scope,
            leaf: hold.leaf,
            terms,
            secret: [18; 32],
            salt: [22; 24],
            index,
        };
        let hold_id = plan.reservation_digest(0, &hold, SLOT).unwrap();
        let frame = activation_frame(&opened, SLOT, root, &path).unwrap();
        assert_eq!(frame.len(), ACT_BYTES);
        assert!(other.activate(&frame).is_err());
        for offset in [0, 32, 36, 44, 76, ACT_BYTES - 1] {
            let mut changed = frame.clone();
            changed[offset] ^= 1;
            assert!(signer.activate(&changed).is_err());
        }
        let ack = Activation(signer.activate(&frame).unwrap());
        let digest = ack.verify(&offer, hold_id, &opened, SLOT, root).unwrap();
        assert_ne!(digest, hold_id);
        assert!(ack.verify(&offer, [1; 32], &opened, SLOT, root).is_err());
        assert!(ack
            .verify(&offer, hold_id, &opened, SLOT + 1, root)
            .is_err());
        assert_eq!(ack.0, signer.activate(&frame).unwrap());
        // Even another valid path for the same commitment under a newer
        // host root cannot replace the originally acknowledged placement.
        host.insert([41; 32]).unwrap();
        let (later, after) = host.opening(index).unwrap();
        assert!(signer
            .activate(&activation_frame(&opened, SLOT, after, &later).unwrap())
            .is_err());
        assert!(ack.verify(&offer, hold_id, &opened, SLOT, after).is_err());
        assert_eq!(ack.0, signer.activate(&frame).unwrap());
    }
    #[cfg(unix)]
    #[test]
    fn inherited_pipe_does_not_extend_deadline() {
        let mut process = Process(
            Command::new("/bin/sh")
                .args(["-c", "sleep 2 & printf x; wait"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap(),
        );
        let mut ready = [0; 1];
        process
            .0
            .stdout
            .as_mut()
            .unwrap()
            .read_exact(&mut ready)
            .unwrap();
        assert_eq!(ready, *b"x");
        let start = std::time::Instant::now();
        let result = process.transact(Duration::from_millis(50), |_, out| read::<1>(out));
        assert!(result.is_err());
        assert!(start.elapsed() < Duration::from_secs(1));
        assert!(process.0.stdout.is_none());
        assert!(process.0.stdin.is_none());
    }
}
