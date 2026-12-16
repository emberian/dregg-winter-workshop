//! Compact grant over the provisioned private socket (including trusted
//! workshop forwarding). Challenge the selected signer before disclosing
//! the opening. Its second signature acknowledges the synced channel.
use super::*;
use dreggference_wire::mldsa44::mldsa44_verify;

pub(super) const PAY: &[u8; 8] = b"DRGPAY02";
pub(super) const HOLD: &[u8; 8] = b"DRGHLD02";
pub(super) const HELLO: &[u8; 8] = b"DRGGRN01";
const PROVE: &[u8] = b"private-opening/identify/v1";
const ACK: &[u8] = b"private-opening/stored/v1";
type Channel = [u8; 92];

pub(super) fn primary_id(leaf: &Word) -> Word {
    sha256(&[b"bonsai/private-primary/v1", leaf])
}

pub(super) fn retain(dir: &Path, name: &str, data: &[u8]) -> Result<()> {
    let path = dir.join(name);
    if !path.try_exists()? {
        store(&path, data)?
    }
    let meta = path.symlink_metadata()?;
    if !meta.is_file()
        || meta.nlink() != 1
        || meta.mode() & 0o077 != 0
        || meta.len() != data.len() as u64
        || Zeroizing::new(fs::read(&path)?).as_slice() != data
    {
        return Err("conflicting operator record".into());
    }
    File::open(dir)?.sync_all()?;
    Ok(())
}

pub(crate) fn record(dir: &Path, r: &ReservationRequest, sig: &Acceptance) -> Result<()> {
    retain(dir, "reservation", &r.to_bytes()?)?;
    retain(dir, "acceptance", sig)
}

fn primary(peers: &Peers, terms: Terms, leaf: Word) -> Result<(ReservationRequest, Acceptance)> {
    let query = Request {
        id: primary_id(&leaf),
        model_plan: REGISTERED,
        policy: policy_digest(5),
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
    let bid = peers.bid(0, &query)?;
    let pin = WorkerPin {
        key_hash: peers.key_hash(0),
        payee: root(43),
    };
    bid.verify(&query, pin, NOW)?;
    let policy = BuyerPolicy {
        ticks: 5,
        cap: 10,
        max_price: 2,
        incumbent: None,
        switch_cost: 0,
    };
    let plan = Market::default().award(&query, &policy, &[pin], std::slice::from_ref(&bid), NOW)?;
    let hold = Reservation {
        operator: peers.operator(0),
        offer: &bid,
        terms,
        leaf,
        activate_before: NOW + 1,
    };
    let sig = peers.reserve(0, &plan, hold)?;
    plan.verify_reservations(&[hold], &[sig], NOW)?;
    Ok((ReservationRequest::new(&plan, 0, hold)?, sig))
}

fn validate(r: &ReservationRequest, channel: &Channel) -> Result<()> {
    let amount = r
        .terms
        .registered_amount()
        .map_err(|_| "invalid grant amount")?;
    let note = r.terms.channel_note(
        QUOTE,
        amount,
        channel[..32].try_into()?,
        channel[32..56].try_into()?,
    );
    if note.commitment() != r.leaf
        || channel[56..88] == [0; 32]
        || u32::from_le_bytes(channel[88..].try_into()?) >= 1 << 24
    {
        return Err("opening differs from held channel".into());
    }
    Ok(())
}

fn retain_activation(
    dir: &Path,
    r: &ReservationRequest,
    channel: &Channel,
    sig: &Acceptance,
) -> Result<()> {
    let key = Zeroizing::new(sha256(&[
        b"private-link/key/v2",
        &channel[..],
        &r.to_bytes()?,
        sig,
    ]));
    retain(dir, "activation.key", &key[..])
}

pub(super) fn check_saved(dir: &Path, r: &ReservationRequest, pin: &Public) -> Result<()> {
    r1::check(r, pin, &exact(&dir.join("acceptance"), true)?)?;
    validate(r, &Zeroizing::new(exact(&dir.join("channel"), true)?))
}

pub(super) fn accept(signer: &Signer, mut socket: UnixStream) -> Result<()> {
    let mut leaf = [0; 32];
    let mut nonce = [0; 32];
    socket.read_exact(&mut leaf)?;
    socket.read_exact(&mut nonce)?;
    let dir = grant(&signer.dir, &leaf);
    let body = fs::read(dir.join("reservation"))?;
    let r = ReservationRequest::from_bytes(&body)?;
    if r.leaf != leaf || body != r.to_bytes()? {
        return Err("invalid stored grant".into());
    }
    let acceptance = exact(&dir.join("acceptance"), true)?;
    r1::check(&r, &signer.public, &acceptance)?;
    seat::active(&signer.dir, &r, true)?;
    let challenge = sha256(&[PROVE, &nonce, &body]);
    socket.write_all(
        &signer
            .key
            .sign_message(&challenge, PROVE)
            .ok_or("cannot identify signer")?,
    )?;
    let mut channel = Zeroizing::new([0; 92]);
    socket.read_exact(&mut channel[..])?;
    if socket.read(&mut [0])? != 0 {
        return Err("trailing channel bytes".into());
    }
    validate(&r, &channel)?;
    if dir.join("earned").try_exists()? && !dir.join("channel").try_exists()? {
        return Err("lost earned channel".into());
    }
    retain(&dir, "channel", &channel[..])?;
    retain_activation(&dir, &r, &channel, &acceptance)?;
    retain(&dir, "activation.pin", &channel[56..88])?;
    let ack = sha256(&[ACK, &challenge, &channel[..]]);
    socket.write_all(
        &signer
            .key
            .sign_message(&ack, ACK)
            .ok_or("cannot acknowledge channel")?,
    )?;
    Ok(())
}

fn deliver(mut socket: UnixStream, r: &ReservationRequest, channel: &Channel) -> Result<()> {
    let nonce = draw_os_bytes::<32>().map_err(|_| "grant entropy unavailable")?;
    socket.set_read_timeout(Some(TIMEOUT))?;
    socket.set_write_timeout(Some(TIMEOUT))?;
    socket.write_all(&[HELLO.as_slice(), &r.leaf, &nonce].concat())?;
    let challenge = sha256(&[PROVE, &nonce, &r.to_bytes()?]);
    let mut sig: Acceptance = [0; dreggference_wire::mldsa44::MLDSA44_SIG_LEN];
    socket.read_exact(&mut sig)?;
    if !mldsa44_verify(&r.offer.attestation.pk, &challenge, PROVE, &sig) {
        return Err("wrong opening recipient".into());
    }
    socket.write_all(channel)?;
    socket.shutdown(Shutdown::Write)?;
    socket.read_exact(&mut sig)?;
    let ack = sha256(&[ACK, &challenge, channel]);
    if !mldsa44_verify(&r.offer.attestation.pk, &ack, ACK, &sig) || socket.read(&mut [0])? != 0 {
        return Err("invalid opening acknowledgement".into());
    }
    Ok(())
}

pub(crate) fn provision(
    dir: &Path,
    terms: Terms,
    leaf: Word,
    funding: Word,
    index: u32,
    secret: Word,
    salt: [u8; 24],
) -> Result<(ReservationRequest, Acceptance)> {
    if !compact()? {
        return Err("compact provisioning disabled".into());
    }
    let peers = Peers::load()?.ok_or("missing pinned worker roster")?;
    let i = if terms.payee_owner_root == root(43) {
        0
    } else if terms.payee_owner_root == root(45) {
        1
    } else {
        return Err("unknown grant owner".into());
    };
    if peers.pins[i] != exact(&dir.join("operator.pin"), false)? {
        return Err("operator changed before provisioning".into());
    }
    let (r, sig) = if terms.max_ticks == 5 {
        if i != 0 {
            return Err("expected primary worker 43".into());
        }
        primary(&peers, terms, leaf)?
    } else {
        (
            ReservationRequest::from_bytes(&fs::read(dir.join("reservation"))?)?,
            exact(&dir.join("acceptance"), true)?,
        )
    };
    if r.terms != terms || r.leaf != leaf {
        return Err("wrong held grant".into());
    }
    r1::check(&r, &peers.pins[i], &sig)?;
    record(dir, &r, &sig)?;
    let mut channel = Zeroizing::new([0; 92]);
    channel[..32].copy_from_slice(&secret);
    channel[32..56].copy_from_slice(&salt);
    channel[56..88].copy_from_slice(&funding);
    channel[88..].copy_from_slice(&index.to_le_bytes());
    validate(&r, &channel)?;
    deliver(
        UnixStream::connect(peers.dir.join(format!("{}.sock", worker(i))))?,
        &r,
        &channel,
    )?;
    retain_activation(dir, &r, &channel, &sig)?;
    Ok((r, sig))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    fn exchange(s: &Signer, r: &ReservationRequest, c: &Channel) -> Result<()> {
        let (client, host) = UnixStream::pair()?;
        std::thread::scope(|scope| {
            let task = scope.spawn(move || serve(s, host).is_ok());
            let sent = deliver(client, r, c);
            assert_eq!(task.join().unwrap(), sent.is_ok());
            sent
        })
    }

    #[test]
    fn only_the_accepted_primary_can_receive_the_opening_and_credit() -> Result<()> {
        let dir = env::temp_dir().join(format!(
            "primary-{}",
            Address::new_from_array(draw_os_bytes().unwrap())
        ));
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        let a = Signer::open(dir.join("a"), 43, 3)?;
        let b = Signer::open(dir.join("b"), 45, 1)?;
        let peers = Peers {
            dir: dir.clone(),
            pins: [a.public, b.public],
        };
        let terms = Terms::open_registered(&[91; 32], 5, 2, 500, root(43), root(42)).unwrap();
        let leaf = terms
            .channel_note(QUOTE, 10, &[12; 32], [12; 24])
            .commitment();
        let listener = UnixListener::bind(dir.join("43.sock"))?;
        let (r, sig) = std::thread::scope(|scope| {
            scope.spawn(|| {
                for _ in 0..2 {
                    serve(&a, listener.accept().unwrap().0).unwrap();
                }
            });
            primary(&peers, terms, leaf)
        })?;
        let job = grant(&a.dir, &leaf);
        assert_eq!(
            exact::<{ dreggference_wire::mldsa44::MLDSA44_SIG_LEN }>(
                &job.join("acceptance"),
                true
            )?,
            sig
        );
        let mut c = [12; 92];
        c[88..].copy_from_slice(&5u32.to_le_bytes());
        let mut payer = ShieldedPayWordPayer::new(
            [91; 32],
            r.plan.request.scope,
            5,
            2,
            500,
            root(43),
            root(42),
        )
        .unwrap();
        let frame = payer.issue_tick(1).unwrap().to_wire_bytes();
        let pay = [PAY.as_slice(), &leaf, &frame].concat();
        assert!(a.respond(&pay).is_err());
        let (client, mut wrong) = UnixStream::pair()?;
        std::thread::scope(|scope| {
            let task = scope.spawn(|| {
                let mut hello = [0; 72];
                wrong.read_exact(&mut hello).unwrap();
                let challenge = sha256(&[PROVE, &hello[40..], &r.to_bytes().unwrap()]);
                wrong
                    .write_all(&b.key.sign_message(&challenge, PROVE).unwrap())
                    .unwrap();
                assert_eq!(wrong.read(&mut [0]).unwrap(), 0);
            });
            assert!(deliver(client, &r, &c).is_err());
            task.join().unwrap();
        });
        let mut invalid = c;
        invalid[0] ^= 1;
        assert!(exchange(&a, &r, &invalid).is_err());
        assert!(!job.join("channel").try_exists()?);
        exchange(&a, &r, &c)?;
        drop(a);
        let a = Signer::open(dir.join("a"), 43, 3)?;
        exchange(&a, &r, &c)?;
        let mut conflict = c;
        conflict[56] ^= 1;
        assert!(exchange(&a, &r, &conflict).is_err());
        let ack: Acceptance = a.respond(&pay)?.try_into().map_err(|_| "ack length")?;
        r1::check_delivery(&r, c[56..88].try_into()?, &frame, &ack)?;
        assert_eq!(a.respond(&pay)?, ack);
        assert!(r1::check_delivery(&r, [4; 32], &frame, &ack).is_err());
        assert_eq!(fs::read(job.join("earned"))?, frame);
        fs::remove_file(job.join("channel"))?;
        assert!(a.respond(&pay).is_err());
        assert!(exchange(&a, &r, &c).is_err());
        drop((a, b, listener));
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
