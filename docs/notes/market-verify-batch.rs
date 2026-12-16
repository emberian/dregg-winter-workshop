//! Independent, real paid-meter acceptances on deterministic test weights.
//! No RPC. Each journal directory must be new. See market-verify-batch.md.
#[path = "../../dreggference/crates/dreggference-sdk/tests/support/observer.rs"]
mod observer;
use dreggference_node::{
    bonsai_engine::{
        meter::{
            census::ReplayCensus, InferenceMeter, InferencePolicy, VrfServerCommitment,
            WorkerJournal, WorkerMeter,
        },
        stapled_prompt_digest_for_tokens, synth_bonsai_model, BonsaiGgufModel, StapledReplayModel,
        StapledReplayVerifier,
    },
    paid_service::config,
};
use dreggference_wire::{pool5::SparsePool5Tree, receipt::sha256};
use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
use std::{io::Read, path::Path, time::Instant};

const TEMP: u32 = 65536;
const SCOPE: [u8; 32] = [3; 32];
const WORKER: [u8; 32] = [8; 32];
const ASSET: [u8; 32] = [4; 32];

struct Packet {
    bytes: Vec<u8>,
    nonce: [u8; 32],
    offer: VrfServerCommitment,
    prompt: Vec<u32>,
    token: u32,
    after: [u8; 32],
}

fn replay(model: &StapledReplayModel<'_>, packet: &Packet) {
    let mut v = StapledReplayVerifier::new(
        model,
        &config(),
        &packet.prompt,
        stapled_prompt_digest_for_tokens(&packet.prompt),
    )
    .unwrap();
    let r = v
        .verify_next_replay_bytes(packet.bytes.clone(), packet.nonce, packet.offer, 0, TEMP)
        .unwrap();
    assert_eq!(r.selected_token(), packet.token);
    assert_eq!(v.chain().digest(), packet.after);
}

fn median(mut samples: Vec<u128>) -> u128 {
    samples.sort_unstable();
    samples[samples.len() / 2]
}

fn request<'a>(
    model: &'a StapledReplayModel<'a>,
    server: &'a BonsaiGgufModel,
    leaf_book: &mut SparsePool5Tree,
    dir: &Path,
    i: u8,
) -> impl FnOnce() -> Packet + Send + 'a {
    let prompt = prompt_for(i);
    let wallet = [32 + i; 32];
    let custody = [64 + i; 32];
    let secret = [96 + i; 32];
    let salt = [128 + i; 24];
    let root = dir.join(i.to_string());
    std::fs::create_dir(&root).unwrap();
    let cfg = config();
    let mut client = InferenceMeter::new(
        model,
        &cfg,
        &prompt,
        TEMP,
        SCOPE,
        5,
        2,
        500,
        WORKER,
        wallet,
        &root.join("buyer"),
        &custody,
    )
    .unwrap();
    let terms = *client.terms();
    let leaf = terms.channel_note(ASSET, 10, &secret, salt).commitment();
    let (idx, head) = leaf_book.insert(leaf).unwrap();
    assert_eq!(leaf_book.opening(idx).unwrap().1, head);
    let mut worker = WorkerMeter::open(
        SCOPE,
        leaf,
        ASSET,
        WORKER,
        2,
        terms,
        &secret,
        salt,
        WorkerJournal::Create(&root.join("worker")),
    )
    .unwrap();
    let start = Instant::now();
    let mut generation = worker.generation(server, &cfg, &prompt, TEMP).unwrap();
    let prep = start.elapsed().as_micros();
    let mut lair = observer::observer(400);
    let book = [0x47; 50];
    let mut registry = MembraneRegistry::new();
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    let mut portal = AnchorPortalHost::new([0x61; 32], 400, 6, false).unwrap();
    let mut policy = InferencePolicy {
        publication: None,
        portal: &mut portal,
        lair: &mut lair,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
    };
    let start = Instant::now();
    let offer = worker.offer(400).unwrap();
    let call = policy.request(&mut client, offer).unwrap();
    let nonce = call.nonce();
    let request_us = start.elapsed().as_micros();
    let start = Instant::now();
    let (token, bytes) = generation.respond(&mut worker, nonce, 400).unwrap();
    let prove_us = start.elapsed().as_micros();
    drop(policy);
    move || {
        let mut policy = InferencePolicy {
            publication: None,
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: book,
        };
        let start = Instant::now();
        let (accepted, frame) = policy.fulfill(&mut client, &call, bytes.clone()).unwrap();
        let fulfill = start.elapsed().as_micros();
        let (tick, digest) = policy.checkpoint(&call).unwrap();
        let wire = frame.to_wire_bytes();
        assert!(worker.acknowledge_confirmed(&wire, tick, digest).unwrap());
        let durable = start.elapsed().as_micros();
        assert_eq!(digest, sha256(&[&bytes]));
        assert_eq!(tick, 1);
        assert_eq!(token, accepted);
        assert_eq!(client.released(), worker.voucher().tick);
        assert_eq!(client.tokens(), worker.accepted_tokens());
        assert!(client.state().state_bit_eq(generation.state(), false));
        let mut wrong = digest;
        wrong[0] ^= 1;
        assert!(worker.acknowledge_confirmed(&wire, tick, wrong).is_err());
        assert!(!worker.acknowledge_confirmed(&wire, tick, digest).unwrap());
        assert_eq!(client.released(), 1);
        let census = ReplayCensus::from_wire(bytes.clone()).unwrap();
        let after = client.chain().digest();
        let packet = Packet {
            bytes,
            nonce,
            offer,
            prompt,
            token,
            after,
        };
        let a = std::fs::metadata(root.join("buyer")).unwrap().len();
        let b = std::fs::metadata(root.join("worker")).unwrap().len();
        println!("job {i} rows={} projections={} bytes={} akita={} prep={prep} request={request_us} prove={prove_us} fulfill={fulfill} durable={durable} journals={a}+{b}",packet.prompt.len(),census.projections.len(),packet.bytes.len(),census.aggregate.akita);
        packet
    }
}
impl Packet {
    // Temporary local, trusted test inputs only. These bytes carry no payment frames.
    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend(&self.nonce);
        out.extend(&self.offer.0);
        out.extend(&self.after);
        out.extend(self.token.to_le_bytes());
        out.extend((self.prompt.len() as u32).to_le_bytes());
        for t in &self.prompt {
            out.extend(t.to_le_bytes());
        }
        out.extend(&self.bytes);
        out
    }
    // Ordered SHA-256 pins come from the prior producer log, never from a reply.
    fn load(p: &Path, expected: &str) -> Result<Self, String> {
        const LIMIT: u64 = (64 << 20) + 104 + 4 * 7;
        let mut raw = Vec::new();
        std::fs::File::open(p)
            .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut raw))
            .map_err(|e| e.to_string())?;
        if raw.len() <= 104 || raw.len() as u64 > LIMIT {
            return Err("invalid packet length".into());
        }
        if pin(&raw) != expected {
            return Err("packet digest differs from paid run".into());
        }
        let d = |i| raw[i..i + 32].try_into().unwrap();
        let n = u32::from_le_bytes(raw[100..104].try_into().unwrap()) as usize;
        if !(1..8).contains(&n) || raw.len() <= 104 + 4 * n || raw.len() - 104 - 4 * n > 64 << 20 {
            return Err("invalid prompt or missing response".into());
        }
        Ok(Self {
            nonce: d(0),
            offer: VrfServerCommitment(d(32)),
            after: d(64),
            token: u32::from_le_bytes(raw[96..100].try_into().unwrap()),
            prompt: raw[104..104 + 4 * n]
                .chunks_exact(4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
                .collect(),
            bytes: raw[104 + 4 * n..].to_vec(),
        })
    }
}

fn pin(bytes: &[u8]) -> String {
    sha256(&[bytes])
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}
fn restore(dir: &Path, pins: &str) -> Result<Vec<Packet>, String> {
    let expected: Vec<_> = pins.split(',').collect();
    if expected.len() != 8
        || expected
            .iter()
            .any(|s| s.len() != 64 || !s.bytes().all(|b| b.is_ascii_hexdigit()))
    {
        return Err("expected eight ordered packet digests from the paid run".into());
    }
    expected
        .into_iter()
        .enumerate()
        .map(|(i, expected)| {
            let packet = Packet::load(&dir.join(format!("reply-{i}")), expected)
                .map_err(|e| format!("reply-{i}: {e}"))?;
            if packet.prompt != prompt_for(i as u8) {
                return Err(format!("reply-{i}: wrong request order"));
            }
            Ok(packet)
        })
        .collect()
}
fn prompt_for(i: u8) -> Vec<u32> {
    (0..[1, 7, 3, 5][i as usize % 4])
        .map(|j| 1 + i as u32 + j)
        .collect()
}
fn main() -> Result<(), String> {
    let workers = std::env::var("DSIG_THREADS")
        .unwrap()
        .parse::<usize>()
        .unwrap();
    assert!((1..=2).contains(&workers));
    dark_3pc_core::par::set_num_threads(workers);
    println!("workers {workers}");
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let (scratch, checked) = match args.as_slice() {
        [dir] => {
            let p = Path::new(dir);
            std::fs::create_dir(p).map_err(|e| e.to_string())?;
            (p, None)
        }
        [dir, mode, pins] if mode == "--recheck" || mode == "--check-inputs" => {
            let p = Path::new(dir);
            let jobs = restore(p, pins)?;
            println!("checked-pins {pins}");
            if mode == "--check-inputs" {
                println!("matched eight ordered packet digests");
                return Ok(());
            }
            (p, Some(jobs))
        }
        _ => return Err("usage: probe DIR [--recheck|--check-inputs ORDERED-DIGESTS]".into()),
    };
    let start = Instant::now();
    let weights = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let model = StapledReplayModel::commit(&weights).unwrap();
    println!("buyer prep {} us", start.elapsed().as_micros());
    let mut leaves = SparsePool5Tree::new(12).unwrap();
    let root = model.model_commitment();
    let count = model.projection_count();
    let start = Instant::now();
    let model = StapledReplayModel::from_registered_commitment(&weights, root, count).unwrap();
    println!("registry setup {} us", start.elapsed().as_micros());
    let jobs = if let Some(jobs) = checked {
        jobs
    } else {
        let mut jobs = Vec::new();
        let server = synth_bonsai_model(false, &mut 0x57A9_1ED1);

        for i in (0..8).step_by(2) {
            let x = request(&model, &server, &mut leaves, scratch, i);
            let y = request(&model, &server, &mut leaves, scratch, i + 1);
            let start = Instant::now();
            let parallel = i == 2 || i == 4;
            let (a, b) = if parallel {
                std::thread::scope(|s| {
                    let l = s.spawn(x);
                    let b = y();
                    (l.join().unwrap(), b)
                })
            } else {
                (x(), y())
            };
            println!(
                "paid pair {i} parallel={parallel} total={}",
                start.elapsed().as_micros()
            );
            jobs.extend([a, b]);
        }
        println!("accepted={} paid={}", jobs.len(), jobs.len() * 2);
        let mut pins = Vec::new();
        for (i, packet) in jobs.iter().enumerate() {
            let raw = packet.encode();
            pins.push(pin(&raw));
            std::fs::write(scratch.join(format!("reply-{i}")), raw).map_err(|e| e.to_string())?;
        }
        println!("paid-pins {}", pins.join(","));
        jobs
    };
    let mut wrong = StapledReplayVerifier::new(
        &model,
        &config(),
        &jobs[0].prompt,
        stapled_prompt_digest_for_tokens(&jobs[0].prompt),
    )
    .unwrap();
    assert!(wrong
        .verify_next_replay_bytes(jobs[1].bytes.clone(), jobs[0].nonce, jobs[0].offer, 0, TEMP)
        .is_err());
    // All timing repetitions below are read-only. One charged authorization
    // per verified response above, no charge for rechecking the same bytes.
    let mut isolated: Vec<Vec<u128>> = (0..jobs.len()).map(|_| vec![]).collect();
    let mut costs = [vec![], vec![]];
    for round in 0..6 {
        for pass in 0..2 {
            let paired = (round + pass) % 2;
            let start = Instant::now();
            for (i, pair) in jobs.chunks_exact(2).enumerate() {
                if paired == 0 {
                    for (j, job) in pair.iter().enumerate() {
                        let t = Instant::now();
                        replay(&model, job);
                        let dt = t.elapsed().as_micros();
                        if round > 0 {
                            isolated[2 * i + j].push(dt);
                        }
                    }
                } else {
                    std::thread::scope(|s| {
                        let h = s.spawn(|| replay(&model, &pair[0]));
                        replay(&model, &pair[1]);
                        h.join().unwrap();
                    });
                }
            }
            let elapsed = start.elapsed().as_micros();
            if round > 0 {
                costs[paired].push(elapsed);
            }
        }
    }
    println!(
        "bare per-job us {:?}",
        isolated.into_iter().map(median).collect::<Vec<_>>()
    );
    println!("eight serial / four pairs us {costs:?}");
    println!("median us {:?}", costs.map(median));
    Ok(())
}
