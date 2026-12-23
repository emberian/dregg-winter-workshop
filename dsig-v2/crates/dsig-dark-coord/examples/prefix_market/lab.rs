//! Single-host laboratory, real signatures and three socket-linked
//! proving processes. The trusted driver emulates enrollment, knows all
//! test choices and provisions the separate wallet and role channels.
//! This is not a demonstration of network anonymity, external custody,
//! recovery from disk loss or malicious security of the joint prover.
use dsig_dark_coord::{
    Digest,
    committee::{Channels, Role, UnixRing},
    pq_adaptor_sig::PqSecretKey,
    prefix_market::{
        Claim, Leg, Packet, Program, Receipt, Wallet,
        advance::reconcile,
        authority::{Consent, Offer, journal::Journal},
    },
};
use dsig_field::rng::XofRng;
use std::{
    array, env, fs,
    io::{Read, Write},
    os::unix::{
        fs::DirBuilderExt,
        net::{UnixListener, UnixStream},
    },
    path::Path,
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

const DEADLINE: u64 = 10;
const MATURITY: u64 = 20;
const ASSETS: [[u8; 32]; 2] = [[1; 32], [2; 32]];
const INITIAL: [[u64; 2]; 3] = [[128, 0], [0, 64], [0, 0]];
const FLOORS: [[u64; 2]; 3] = [[64, 32], [32, 32], [32, 0]];

// Count outgoing socket data once, across the three peers. UnixRing sends
// one 64-bit length, two payloads and two 32-byte transcript echoes per
// broadcast. Counts exclude the driver, operating system framing and local
// storage. API calls here are not a network round estimate.
struct Metered<'a> {
    ring: UnixRing,
    traffic: &'a mut [u64; 4],
}

impl Channels for Metered<'_> {
    fn rotate(&mut self, send: &[u64], recv: &mut [u64]) -> std::io::Result<()> {
        self.traffic[0] += std::mem::size_of_val(send) as u64;
        self.traffic[1] += 1;
        self.ring.rotate(send, recv)
    }

    fn rotate_back(&mut self, send: &[u64], recv: &mut [u64]) -> std::io::Result<()> {
        self.traffic[0] += std::mem::size_of_val(send) as u64;
        self.traffic[1] += 1;
        self.ring.rotate_back(send, recv)
    }

    fn broadcast(&mut self, send: &[u64]) -> std::io::Result<[Vec<u64>; 3]> {
        self.traffic[2] += 72 + 2 * std::mem::size_of_val(send) as u64;
        self.traffic[3] += 1;
        self.ring.broadcast(send)
    }
}

fn legs() -> [Leg; 3] {
    // For every slot, Alice either pays Carol outright or makes both
    // her payments conditional on Bob's side of the X/Y swap. Bob can
    // independently decline. A swap requires all three payments together.
    [
        Leg {
            payer: 0,
            payee: 2,
            asset: 0,
            selector: 0,
            clauses: [Some(0), Some(4)],
        },
        Leg {
            payer: 0,
            payee: 1,
            asset: 0,
            selector: 0,
            clauses: [None, Some(4)],
        },
        Leg {
            payer: 1,
            payee: 0,
            asset: 1,
            selector: 0,
            clauses: [None, Some(2)],
        },
    ]
}

fn read<const N: usize>(cursor: &mut impl Read) -> [u8; N] {
    let mut b = [0; N];
    cursor.read_exact(&mut b).unwrap();
    b
}

fn role(i: usize, dir: &Path) {
    let path = |j: usize| dir.join(j.to_string());
    let listener = UnixListener::bind(path(i)).unwrap();
    // Child receives no wallet backup, selector in the clear, or signing key.
    // The job wire is the epoch, three transfers of this role's two
    // replicas, then the public roster only after admission is complete.
    let mut job = UnixStream::connect(dir.join("driver")).unwrap();
    job.write_all(&[i as u8]).unwrap();
    let book = Program::compile(read(&mut job), &legs()).unwrap();
    let packets = array::from_fn(|owner| {
        let packet = Packet {
            parts: array::from_fn(|_| array::from_fn(|_| u64::from_le_bytes(read(&mut job)))),
        };
        job.write_all(&[owner as u8]).unwrap();
        packet
    });
    let roots = array::from_fn(|_| read(&mut job));
    let next = UnixStream::connect(path((i + 1) % 3)).unwrap();
    let prev = listener.accept().unwrap().0;
    for socket in [&prev, &next] {
        socket
            .set_read_timeout(Some(Duration::from_secs(300)))
            .unwrap();
        socket
            .set_write_timeout(Some(Duration::from_secs(300)))
            .unwrap();
    }
    let mut traffic = [0; 4];
    let receipt = {
        let transport = Metered {
            ring: UnixRing::new(i, prev, next).unwrap(),
            traffic: &mut traffic,
        };
        let mut peer = Role::new(i, transport).unwrap();
        book.prove(roots, packets, &mut peer).unwrap()
    };
    for n in traffic {
        job.write_all(&n.to_le_bytes()).unwrap();
    }
    job.write_all(&receipt.to_bytes()).unwrap();
}

type Jobs = [(Child, UnixStream); 3];

fn start_roles(dir: &Path, offer: &Offer) -> Jobs {
    fs::DirBuilder::new().mode(0o700).create(dir).unwrap();
    let server = UnixListener::bind(dir.join("driver")).unwrap();
    server.set_nonblocking(true).unwrap();
    let mut jobs = Vec::new();
    // Connect all three roles before permitting any peer-to-peer traffic.
    for i in 0..3 {
        let mut cmd = Command::new(env::current_exe().unwrap());
        #[cfg(test)]
        cmd.args(["--exact", thread::current().name().unwrap()]);
        let mut child = cmd
            .env("DSIG_PREFIX_ROLE", i.to_string())
            .env("DSIG_PREFIX_SOCKETS", dir)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let start = Instant::now();
        let mut socket = loop {
            match server.accept() {
                Ok((socket, _)) => break socket,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    assert!(
                        child.try_wait().unwrap().is_none()
                            && start.elapsed() < Duration::from_secs(30)
                    );
                    thread::sleep(Duration::from_millis(5));
                }
                Err(e) => panic!("{}", e),
            }
        };
        // BSD may inherit O_NONBLOCK from the listening socket.
        socket.set_nonblocking(false).unwrap();
        socket
            .set_read_timeout(Some(Duration::from_secs(300)))
            .unwrap();
        assert_eq!(read::<1>(&mut socket), [i as u8]);
        socket.write_all(&offer.epoch()).unwrap();
        jobs.push((child, socket));
    }
    jobs.try_into().unwrap()
}

// A transport acknowledgement says that an honest role has received its
// packet in memory. It does not imply durable custody or guarantee completion.
fn handoff(jobs: &mut Jobs, owner: u8, packets: [Packet; 3]) {
    for ((_, socket), packet) in jobs.iter_mut().zip(packets) {
        for word in packet.parts.iter().flatten() {
            socket.write_all(&word.to_le_bytes()).unwrap();
        }
        assert_eq!(read::<1>(socket), [owner]);
    }
}

fn publishable(mut jobs: Jobs, roots: [Digest; 3]) -> Receipt {
    for (_, socket) in &mut jobs {
        for h in roots {
            socket.write_all(&h).unwrap();
        }
    }
    let mut answers = Vec::new();
    let mut traffic = [0u64; 4];
    for (mut child, mut socket) in jobs {
        for n in &mut traffic {
            *n += u64::from_le_bytes(read(&mut socket));
        }
        let mut bytes = Vec::new();
        socket
            .take((Receipt::MAX_BYTES + 1) as u64)
            .read_to_end(&mut bytes)
            .unwrap();
        assert!(child.wait().unwrap().success());
        answers.push(Receipt::from_bytes(&bytes).unwrap());
    }
    eprintln!(
        "All role sends {} B = rotations {} B / {} calls, broadcasts {} B / {} calls",
        traffic[0] + traffic[2],
        traffic[0],
        traffic[1],
        traffic[2],
        traffic[3]
    );
    assert!(answers.iter().all(|x| x == &answers[0]));
    // Parent/worker socket bytes in both directions, counting each send
    // once. Index, epoch, three share packets with ACKs, roster, counters,
    // then one complete receipt per role. No filesystem/OS framing.
    let per_role = 1
        + 32
        + 3 * (8 * 2 * 8 + 1)
        + 3 * std::mem::size_of::<Digest>()
        + 4 * 8
        + answers[0].to_bytes().len();
    eprintln!(
        "Driver links {} B, all socket payloads {} B",
        3 * per_role,
        traffic[0] + traffic[2] + 3 * per_role as u64
    );
    answers.pop().unwrap()
}

/// The run's directory, removed when the run ends, by a panic too.
struct Scratch(std::path::PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn run() {
    if let Some(index) = env::var_os("DSIG_PREFIX_ROLE") {
        return role(
            index.to_str().unwrap().parse().unwrap(),
            Path::new(&env::var_os("DSIG_PREFIX_SOCKETS").unwrap()),
        );
    }
    let mut rng = XofRng::from_os().unwrap();
    let base = Scratch(std::path::PathBuf::from(format!("/tmp/dww-prefix-{:016x}", rng.next_u64())));
    fs::DirBuilder::new().mode(0o700).create(&base.0).unwrap();
    let home = base.0.join("ledger");
    let domain = array::from_fn(|_| rng.next_u64() as u8);
    let [(ak, a), (bk, b), (ck, c)] = array::from_fn(|_| PqSecretKey::keygen_default().unwrap());
    let keys = [ak, bk, ck];
    let mut journal = Journal::create(&home, domain, ASSETS, keys.clone(), INITIAL).unwrap();
    let offer = journal
        .ledger()
        .unwrap()
        .offer(DEADLINE, MATURITY, &legs())
        .unwrap();
    let program = offer.program();
    assert_eq!(program.reservations(), INITIAL);
    let quote = program.advance_schedule().price(FLOORS);
    assert_eq!(quote.cover, [64, 32]);
    assert_eq!(quote.separate, [128, 64]);
    eprintln!(
        "Hypothetical floor cover {:?} shared vs {:?} separately. No advance paid.",
        quote.cover, quote.separate
    );
    let start = Instant::now();
    let mut jobs = start_roles(&base.0.join("roles"), &offer);

    // In the low three lanes require a gift, a declined swap and a swap.
    // The remaining 61 lanes use fresh independent choices. The harness
    // retains x and y only for the independent cleartext payout oracle.
    let x = (rng.next_u64() & !7) | 6;
    let (alice, ar, ap) = program.submit(0, [x, 0]).unwrap();
    let av = alice.authorize(&offer, &a, Consent::Own).unwrap();
    let ab = alice.to_local_bytes();
    handoff(&mut jobs, 0, ap);
    drop((alice, a));
    // Bob's choice does not exist when Alice leaves.
    let y = (XofRng::from_os().unwrap().next_u64() & !7) | 4;
    let (bob, br, bp) = program.submit(1, [y, 0]).unwrap();
    let bv = bob.authorize(&offer, &b, Consent::Own).unwrap();
    let bb = bob.to_local_bytes();
    handoff(&mut jobs, 1, bp);
    drop((bob, b));
    // Carol requires a specific pair of previously committed mandates.
    let (carol, cr, cp) = program.submit(2, [0, 0]).unwrap();
    let roots = [ar, br, cr];
    let cv = carol.authorize(&offer, &c, Consent::Roster(roots)).unwrap();
    let cb = carol.to_local_bytes();
    handoff(&mut jobs, 2, cp);
    drop((carol, c));
    let approval_bytes = av.to_bytes().len() + bv.to_bytes().len() + cv.to_bytes().len();
    let id = journal.reserve(1, &offer, [&av, &bv, &cv]).unwrap();
    assert_eq!(id, 0);
    assert_eq!(journal.ledger().unwrap().available(), [[0, 0]; 3]);
    let reservation_pin = journal.pin();
    eprintln!(
        "64 slots, two advance mandates and one frozen roster. Approval bytes {approval_bytes}, offline record {} B/holder, startup + handoffs + admission {:?}",
        ab.len(),
        start.elapsed()
    );

    let start = Instant::now();
    let receipt = publishable(jobs, journal.ledger().unwrap().inputs(id).unwrap());
    eprintln!(
        "Three processes exited. Proof {} B, receipt {} B, evaluation + proof {:?}",
        receipt.proof.len(),
        receipt.to_bytes().len(),
        start.elapsed()
    );
    let start = Instant::now();
    journal.post(DEADLINE - 1, id, &receipt).unwrap();
    eprintln!("Independent verify and durable post {:?}", start.elapsed());
    // Lose the acknowledgement and all live proving state. A cold wallet
    // receives the public roots and receipt through the recovered ledger.
    drop((journal, offer, receipt));
    let open = |pin| Journal::open(&home, domain, ASSETS, keys.clone(), INITIAL, pin).unwrap();
    let start = Instant::now();
    let mut restored = open(reservation_pin);
    assert_eq!(restored.pin().seq, 2);
    eprintln!("Replay after lost publication reply {:?}", start.elapsed());
    let swaps = (x & y).count_ones() as u64;
    let gifts = (!x).count_ones() as u64 + swaps;
    let expected = [
        [128 - gifts - swaps, swaps],
        [swaps, 64 - swaps],
        [gifts, 0],
    ];
    let start = Instant::now();
    let mut deficit = [0u128; 2];
    // No other party's local record is required to recover a particular claim.
    for (i, bytes) in [(2, cb), (0, ab), (1, bb)] {
        let pinned = restored.ledger().unwrap();
        let wallet = Wallet::from_local_bytes(&bytes).unwrap();
        let claim = wallet
            .recover(
                pinned.book(id).unwrap().program(),
                pinned.inputs(id).unwrap(),
                pinned.receipt(id).unwrap(),
            )
            .unwrap();
        assert_eq!(claim.owner(), i);
        assert_eq!(claim.amount(), expected[i]);
        let (remaining, subsidy) = reconcile(FLOORS[i], claim.amount());
        for a in 0..2 {
            assert_eq!(remaining[a] + FLOORS[i][a], claim.amount()[a] + subsidy[a]);
            deficit[a] += u128::from(subsidy[a]);
            assert!(deficit[a] <= quote.cover[a]);
        }
        let wire = claim.to_bytes();
        drop((wallet, claim));
        let claim = Claim::from_bytes(&wire).unwrap();
        restored.collect(MATURITY, id, &claim).unwrap();
        assert_eq!(restored.ledger().unwrap().available()[i], expected[i]);
    }
    eprintln!("Observed hypothetical deficits {deficit:?} within the public cover.");
    let done = restored.pin();
    assert_eq!(done.seq, 5);
    drop(restored);
    let final_session = open(done);
    let ledger = final_session.ledger().unwrap();
    assert_eq!(ledger.available(), expected);
    assert_eq!(ledger.collected(id), Some([true; 3]));
    for a in 0..2 {
        assert_eq!(
            expected.iter().map(|r| r[a]).sum::<u64>(),
            INITIAL.iter().map(|r| r[a]).sum::<u64>()
        );
    }
    eprintln!(
        "Three independent wallet verifications, collection and final replay {:?}. Conserved 128 X and 64 Y.",
        start.elapsed()
    );
    let disk = fs::read_dir(&home)
        .unwrap()
        .map(|entry| entry.unwrap().metadata().unwrap().len())
        .sum::<u64>();
    eprintln!("Origin + five journal records {disk} B.");
    drop(final_session);
}
