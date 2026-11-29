// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Three custodian OS processes run key generation, share encryption and verified partial decryption over
//! Unix sockets (a full mesh between custodians, one link each to a hub that plays client and miner).
//!
//! `--suite` runs the malicious-custodian suite: custodian 1 deviates in one of five ways, once against the
//! strict verifiers and once against verifiers with the one matching check switched off.
//!
//! ```text
//! fhe_active_3proc --suite [--out FILE] [--k 256] [--n 256] [--t 2] [--threads 2]
//! fhe_active_3proc --run [--deviate CLASS] [--weaken CHECK] [--batches B] ...
//! ```

use dark_fhe_active::coheld::{next, prev, PartialDec};
use dark_fhe_active::decrypt::{client_open, client_split, ActivePlan, Release};
use dark_fhe_active::gate::{Policy, Reject};
use dark_fhe_active::party::{a_key_seed, ClientInput, Custodian};
use dark_fhe_active::wf::WfParams;
use dark_fhe_active::wire::{self, Dec, Enc};
use dark_fhe_active::zq;
use dark_pouw::bonsai_ternary_pouw::{mine_and_settle5, primes5, IntWeight, Mlwe5Ct, GROUP};
use dark_pouw::xof::{ds, Digest, Ts};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{channel, Receiver};
use std::time::{Duration, Instant};

const ROOT: u8 = 1;
const COMP: u8 = 2;
const DIGS: u8 = 3;
const KEYSHARE: u8 = 4;
const HALF: u8 = 5;
const READY: u8 = 6;
const INPUT: u8 = 7;
const BODY: u8 = 8;
const BHALF: u8 = 9;
const SETTLE: u8 = 10;
const PARTIAL: u8 = 11;
const DHALF: u8 = 12;
const RELEASE: u8 = 13;
const DONE: u8 = 14;
const REPORT: u8 = 15;
const ABORT: u8 = 16;

const FLOOD: u64 = 1 << 10;
const WAIT: Duration = Duration::from_secs(300);
const DEVIANT: usize = 1;
const TAMPER_ENTRY: usize = 17;

fn tag_name(t: u8) -> &'static str {
    match t {
        ROOT => "root",
        COMP => "key_component",
        DIGS => "component_digests",
        KEYSHARE => "key_share_and_proof",
        HALF => "key_share_half_digest",
        READY => "ready",
        BODY => "body_share",
        BHALF => "body_half",
        PARTIAL => "partial_decryption",
        DHALF => "partial_half",
        RELEASE => "release",
        REPORT => "report",
        ABORT => "abort",
        _ => "other",
    }
}

struct Link {
    tx: UnixStream,
    rx: Receiver<(u8, Vec<u8>)>,
    sent: BTreeMap<u8, u64>,
}

impl Link {
    fn new(s: UnixStream) -> Self {
        let mut rd = s.try_clone().expect("clone socket");
        let (snd, rx) = channel();
        std::thread::spawn(move || loop {
            let mut hdr = [0u8; 5];
            if rd.read_exact(&mut hdr).is_err() {
                return;
            }
            let mut buf = vec![0u8; u32::from_le_bytes(hdr[..4].try_into().unwrap()) as usize];
            if rd.read_exact(&mut buf).is_err() || snd.send((hdr[4], buf)).is_err() {
                return;
            }
        });
        Self { tx: s, rx, sent: BTreeMap::new() }
    }

    fn send(&mut self, tag: u8, payload: &[u8]) {
        let mut hdr = (payload.len() as u32).to_le_bytes().to_vec();
        hdr.push(tag);
        // A peer that already aborted has closed its end; the abort is reported when we next read.
        let _ = self.tx.write_all(&hdr).and_then(|_| self.tx.write_all(payload));
        *self.sent.entry(tag).or_default() += payload.len() as u64 + 5;
    }

    fn recv_any(&mut self) -> Option<(u8, Vec<u8>)> {
        self.rx.recv_timeout(WAIT).ok()
    }

    /// The next frame if it has the expected tag; `None` on abort, disconnect, timeout or any other tag.
    fn recv(&mut self, tag: u8) -> Option<Vec<u8>> {
        self.recv_any().filter(|(t, _)| *t == tag).map(|(_, b)| b)
    }
}

fn h(label: &[u8], a: u64, b: u64) -> Digest {
    let mut t = Ts::new(ds::SEED);
    t.absorb(b"fhe-active-3proc").absorb(label).absorb_u64(a).absorb_u64(b);
    t.digest()
}

fn toy_weight(k: usize, n: usize) -> IntWeight {
    let mut st = zq::stream(&h(b"weight", k as u64, n as u64), b"toy-weight", &[]);
    let codes: Vec<i8> = (0..n * k).map(|_| st.next_mod(3) as i8 - 1).collect();
    let scales: Vec<f32> = (0..n * k / GROUP).map(|_| 0.01 * (0.85 + 0.3 * st.next_mod(1000) as f32 / 1000.0)).collect();
    IntWeight::from_ternary("toy", &codes, &scales, n, k, 6)
}

fn message(batch: u64, len: usize) -> Vec<i64> {
    (0..len).map(|i| ((i as i64 * 7919 + (batch as i64 + 1) * 104729) % 61) - 30).collect()
}

#[derive(Clone)]
struct Args {
    k: usize,
    n: usize,
    t: usize,
    threads: usize,
    batches: u64,
    weaken: String,
    deviate: String,
}

fn policy_of(weaken: &str) -> Policy {
    let mut p = Policy::STRICT;
    match weaken {
        "none" => {}
        "wf" => p.wf = false,
        "coheld" => p.coheld = false,
        "fingerprint" => p.fingerprint = false,
        "freshness" => p.freshness = false,
        other => panic!("unknown --weaken {other}"),
    }
    p
}

// ---------------------------------------------------------------------------------------------------------
// Custodian process
// ---------------------------------------------------------------------------------------------------------

struct Proc {
    me: usize,
    links: [Option<Link>; 3],
    hub: Link,
    ms: BTreeMap<&'static str, f64>,
}

impl Proc {
    fn link(&mut self, c: usize) -> &mut Link {
        self.links[c].as_mut().expect("peer link")
    }

    fn report(&mut self, status: &str, stage: &str, reason: &str) -> ! {
        let mut sent: BTreeMap<u8, u64> = BTreeMap::new();
        for l in self.links.iter().flatten().chain(std::iter::once(&self.hub)) {
            for (&t, &b) in &l.sent {
                *sent.entry(t).or_default() += b;
            }
        }
        let sent = sent.iter().map(|(&t, b)| format!("\"{}\":{b}", tag_name(t))).collect::<Vec<_>>().join(",");
        let ms = self.ms.iter().map(|(k, v)| format!("\"{k}\":{v:.2}")).collect::<Vec<_>>().join(",");
        let json = format!(
            "{{\"custodian\":{},\"status\":\"{status}\",\"stage\":\"{stage}\",\"reason\":\"{reason}\",\"sent_bytes\":{{{sent}}},\"ms\":{{{ms}}}}}",
            self.me
        );
        if status != "ok" {
            for c in [next(self.me), prev(self.me)] {
                self.link(c).send(ABORT, &[]);
            }
        }
        self.hub.send(REPORT, json.as_bytes());
        // Let the frames drain before the sockets close.
        std::thread::sleep(Duration::from_millis(100));
        std::process::exit(0)
    }

    fn check<T>(&mut self, stage: &str, r: Result<T, Reject>) -> T {
        match r {
            Ok(v) => v,
            Err(e) => self.report("reject", stage, &format!("{e:?}")),
        }
    }

    fn from_peer(&mut self, c: usize, tag: u8, stage: &str) -> Vec<u8> {
        match self.link(c).recv(tag) {
            Some(b) => b,
            None => self.report("peer_abort", stage, "a peer aborted or disconnected"),
        }
    }

    fn from_hub(&mut self, stage: &str) -> (u8, Vec<u8>) {
        match self.hub.recv_any() {
            Some((t, b)) if t != ABORT => (t, b),
            _ => self.report("peer_abort", stage, "the hub relayed an abort"),
        }
    }

    fn parse<T>(&mut self, stage: &str, v: Option<T>) -> T {
        self.check(stage, v.ok_or(Reject::Shape))
    }

    fn time<T>(&mut self, key: &'static str, f: impl FnOnce() -> T) -> T {
        let t0 = Instant::now();
        let v = f();
        *self.ms.entry(key).or_default() += t0.elapsed().as_secs_f64() * 1e3;
        v
    }
}

fn connect_retry(path: &Path) -> UnixStream {
    for _ in 0..600 {
        if let Ok(s) = UnixStream::connect(path) {
            return s;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    panic!("cannot connect to {}", path.display());
}

fn custodian_main(me: usize, dir: &Path, a: &Args) {
    dark_pouw::par::set_num_threads(a.threads);
    let listener = UnixListener::bind(dir.join(format!("c{me}.sock"))).expect("bind");
    let mut links: [Option<Link>; 3] = [None, None, None];
    for q in 0..me {
        let mut s = connect_retry(&dir.join(format!("c{q}.sock")));
        s.write_all(&[me as u8]).expect("hello");
        links[q] = Some(Link::new(s));
    }
    for _ in me + 1..3 {
        let (mut s, _) = listener.accept().expect("accept");
        let mut id = [0u8; 1];
        s.read_exact(&mut id).expect("hello");
        links[id[0] as usize] = Some(Link::new(s));
    }
    let mut hub_s = connect_retry(&dir.join("hub.sock"));
    hub_s.write_all(&[me as u8]).expect("hello");
    let mut p = Proc { me, links, hub: Link::new(hub_s), ms: BTreeMap::new() };
    let (nx, pv) = (next(me), prev(me));
    let dev = if me == DEVIANT { a.deviate.as_str() } else { "none" };
    let policy = policy_of(&a.weaken);

    // Pair seeds: in a deployment these come from a key exchange on the pair's channel.
    let seeds: [Digest; 3] = std::array::from_fn(|c| if c == me { dark_pouw::xof::from_os_rng() } else { h(b"pair", me.min(c) as u64, me.max(c) as u64) });
    let params = p.time("wf_setup", || WfParams::setup(a.k, &h(b"crs", 0, 0)).expect("supported K"));
    let mut cu = Custodian::new(me, a.k, seeds, policy);

    // ----- key generation -----
    let (root, mut comp) = p.time("keygen_commit", || cu.keygen_commit(&params));
    match dev {
        "bad-component" => comp.s[5] = zq::add(comp.s[5], 1),
        "malformed-keyshare" => comp.e[3] = zq::add(comp.e[3], 2),
        _ => {}
    }
    for c in [nx, pv] {
        p.link(c).send(ROOT, &root.to_wire_bytes());
    }
    p.link(pv).send(COMP, &wire::component_bytes(&comp));
    drop(comp);
    let mut roots = [root.clone(), root.clone(), root];
    for c in [nx, pv] {
        let b = p.from_peer(c, ROOT, "keygen/root");
        let r = p.parse("keygen/root", Dec::new(&b).commit());
        roots[c] = r;
    }
    let b = p.from_peer(nx, COMP, "keygen/component");
    let explicit = p.parse("keygen/component", wire::component_from(&b));
    let d_nx = p.check("keygen/component", cu.hold_component(nx, Some(explicit)));
    let d_pv = p.check("keygen/component", cu.hold_component(pv, None));
    for c in [nx, pv] {
        let r = roots[c].clone();
        p.check("keygen/root", cu.note_root(c, r));
        let mut e = Enc::default();
        e.digest(&d_nx).digest(&d_pv);
        p.link(c).send(DIGS, &e.0);
    }
    // Each peer sends [digest for its `next`, digest for its `prev`].
    let read2 = |p: &mut Proc, c: usize| {
        let b = p.from_peer(c, DIGS, "keygen/digests");
        let mut d = Dec::new(&b);
        let v = d.digest().zip(d.digest());
        p.parse("keygen/digests", v)
    };
    let (nx_for_pv, nx_for_me) = read2(&mut p, nx);
    let (pv_for_me, pv_for_nx) = read2(&mut p, pv);
    let mut digests = [[[0u8; 32]; 2]; 3];
    digests[me] = [nx_for_me, pv_for_me];
    digests[nx] = [pv_for_nx, d_nx];
    digests[pv] = [d_pv, nx_for_pv];
    let a_seed = a_key_seed(&roots, &digests);
    let (ks, pf) = p.time("keygen_prove", || {
        if dev == "malformed-keyshare" { cu.keygen_publish_malformed(&params, &a_seed, 3, 2) } else { cu.keygen_publish(&params, &a_seed) }
    });
    let mut e = Enc::default();
    e.bytes(&wire::key_share_bytes(&ks)).bytes(&wire::keygen_proof_bytes(&pf));
    for c in [nx, pv] {
        p.link(c).send(KEYSHARE, &e.0);
    }
    p.hub.send(KEYSHARE, &e.0);
    let mut half = [[0u8; 32]; 3];
    for o in [nx, pv] {
        let b = p.from_peer(o, KEYSHARE, "keygen/key-share");
        let mut d = Dec::new(&b);
        let parts = d.bytes().zip(d.bytes());
        let (kb, pb) = p.parse("keygen/key-share", parts);
        let ks_o = p.parse("keygen/key-share", wire::key_share_from(&kb).filter(|k| k.owner == o));
        let pf_o = p.parse("keygen/key-share", wire::keygen_proof_from(&pb));
        let r = p.time("keygen_verify", || cu.check_key_share(&params, &a_seed, ks_o, &pf_o));
        half[o] = p.check("keygen/proof", r);
    }
    // The other co-holder of `nx` is `pv` and vice versa.
    p.link(pv).send(HALF, &half[nx]);
    p.link(nx).send(HALF, &half[pv]);
    for (owner, other) in [(nx, pv), (pv, nx)] {
        let b = p.from_peer(other, HALF, "keygen/halves");
        let d = p.parse("keygen/halves", Dec::new(&b).digest());
        let r = cu.check_key_halves(owner, &d);
        p.check("keygen/components", r);
    }
    let key_id = p.check("keygen/finish", cu.finish_keygen());
    let w = toy_weight(a.k, a.n);
    let r = p.time("fingerprints_and_hint", || cu.load_weight(w, a.t * a.n, FLOOD));
    let fp_bytes = p.check("weight", r);
    p.ms.insert("fingerprint_bytes", fp_bytes as f64);
    p.hub.send(READY, &key_id);

    // ----- batches -----
    let mut saved: Option<PartialDec> = None;
    loop {
        let (tag, b) = p.from_hub("batch/input");
        if tag == DONE {
            break;
        }
        let mut d = Dec::new(&b);
        let hdr = d.u64().zip(d.bytes());
        let (batch, ib) = p.parse("batch/input", hdr);
        let input: ClientInput = p.parse("batch/input", wire::client_input_from(&ib));
        p.check("batch/input", cu.begin_batch(batch, a.t, input).map(|_| ()));
        let r = p.time("body_share", || cu.body());
        let mut body = p.check("batch/body", r);
        if dev == "wrong-body" {
            // One unit of the plaintext entry `(0, 9)`.
            let delta = cu.plan().expect("plan").jr.delta();
            body.body[9] = zq::add(body.body[9], delta);
            cu.deviate_own_body(body.clone());
        }
        let bb = wire::body_bytes(&body);
        for c in [nx, pv] {
            p.link(c).send(BODY, &bb);
        }
        p.hub.send(BODY, &bb);
        let mut msgs = Vec::new();
        for o in [nx, pv] {
            let b = p.from_peer(o, BODY, "batch/body");
            let m = p.parse("batch/body", wire::body_from(&b).filter(|m| m.owner == o));
            let r = p.time("body_half", || cu.body_half(&m));
            let hv = p.check("batch/body", r);
            let mut e = Enc::default();
            e.q5s(&hv);
            p.link(3 - o - me).send(BHALF, &e.0);
            msgs.push((m, hv));
        }
        for (m, mine) in msgs {
            let other = 3 - m.owner - me;
            let b = p.from_peer(other, BHALF, "batch/body");
            let peer = p.parse("batch/body", Dec::new(&b).q5s());
            let r = p.time("body_check", || cu.admit_body(m, &mine, &peer));
            p.check("batch/body-fingerprint", r);
        }
        p.check("batch/ciphertext", cu.ciphertext().map(|_| ()));
        let (tag, b) = p.from_hub("batch/settle");
        let mut d = Dec::new(&b);
        let parts = d.i64s().zip(d.i32s()).zip(d.digest()).filter(|_| tag == SETTLE);
        let ((y5, z), ctx_bind) = p.parse("batch/settle", parts);
        let r = p.time("settle", || cu.settle(&y5, &z, &ctx_bind));
        p.check("batch/settle", r);
        let r = p.time("partial_decryption", || cu.partial());
        let honest = p.check("batch/partial", r);
        let mut published = honest.clone();
        let delta = cu.plan().expect("plan").jr.delta();
        match dev {
            "wrong-partial" => published.d[TAMPER_ENTRY] = zq::add(published.d[TAMPER_ENTRY], 3 * delta),
            "replay-partial" => {
                if let Some(old) = &saved {
                    published = old.clone();
                } else {
                    saved = Some(honest.clone());
                }
            }
            _ => {}
        }
        let pb = wire::partial_bytes(&published);
        for c in [nx, pv] {
            p.link(c).send(PARTIAL, &pb);
        }
        let mut msgs = Vec::new();
        for o in [nx, pv] {
            let b = p.from_peer(o, PARTIAL, "batch/partial");
            let m = p.parse("batch/partial", wire::partial_from(&b).filter(|m| m.owner == o));
            let r = p.time("partial_half", || cu.dec_half(&m));
            let hv = p.check("batch/partial", r);
            let mut e = Enc::default();
            e.q5s(&hv);
            p.link(3 - o - me).send(DHALF, &e.0);
            msgs.push((m, hv));
        }
        for (m, mine) in msgs {
            let other = 3 - m.owner - me;
            let b = p.from_peer(other, DHALF, "batch/partial");
            let peer = p.parse("batch/partial", Dec::new(&b).q5s());
            let r = p.time("partial_check", || cu.admit_partial(m, &mine, &peer));
            p.check("batch/partial-fingerprint", r);
        }
        let mut rel: Release = p.check("batch/release", cu.release());
        // A deviating owner announces the public value that matches what it published.
        for (v, (&was, &now)) in rel.v_pub.iter_mut().zip(honest.d.iter().zip(&published.d)) {
            *v = zq::add(zq::sub(*v, was), now);
        }
        p.hub.send(RELEASE, &wire::release_bytes(&rel));
    }
    p.report("ok", "done", "")
}

// ---------------------------------------------------------------------------------------------------------
// Hub: spawns the custodians, plays client and miner, collects the reports
// ---------------------------------------------------------------------------------------------------------

struct Outcome {
    reports: Vec<String>,
    rejected_by: Vec<usize>,
    reasons: Vec<String>,
    batches_opened: u64,
    max_abs_err: i64,
    key_share_bytes: usize,
    proof_bytes: usize,
    wall_ms: f64,
}

fn run_scenario(exe: &Path, a: &Args) -> Outcome {
    let dir: PathBuf = std::env::temp_dir().join(format!("fhe-active-{}-{:x}", std::process::id(), u64::from_le_bytes(dark_pouw::xof::from_os_rng()[..8].try_into().unwrap())));
    std::fs::create_dir_all(&dir).expect("socket dir");
    let listener = UnixListener::bind(dir.join("hub.sock")).expect("bind hub");
    let t0 = Instant::now();
    let mut children: Vec<std::process::Child> = (0..3)
        .map(|id| {
            std::process::Command::new(exe)
                .args(["--custodian", &id.to_string(), "--dir", dir.to_str().unwrap()])
                .args(["--k", &a.k.to_string(), "--n", &a.n.to_string(), "--t", &a.t.to_string(), "--threads", &a.threads.to_string()])
                .args(["--weaken", &a.weaken, "--deviate", &a.deviate])
                .env("DSIG_THREADS", a.threads.to_string())
                .spawn()
                .expect("spawn custodian")
        })
        .collect();
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (mut s, _) = listener.accept().expect("accept");
        let mut id = [0u8; 1];
        s.read_exact(&mut id).expect("hello");
        links[id[0] as usize] = Some(Link::new(s));
    }
    let mut links: Vec<Link> = links.into_iter().map(|l| l.unwrap()).collect();
    let mut out = Outcome { reports: vec![String::new(); 3], rejected_by: Vec::new(), reasons: Vec::new(), batches_opened: 0, max_abs_err: 0, key_share_bytes: 0, proof_bytes: 0, wall_ms: 0.0 };
    let mut reported = [false; 3];
    // Reads the expected frame from every custodian; a report in its place ends the run.
    let gather = |links: &mut Vec<Link>, tag: u8, out: &mut Outcome, reported: &mut [bool; 3]| -> Option<Vec<Vec<u8>>> {
        let mut frames = Vec::new();
        let mut aborted = false;
        for c in 0..3 {
            if reported[c] {
                continue;
            }
            match links[c].recv_any() {
                Some((t, b)) if t == tag => frames.push(b),
                Some((REPORT, b)) => {
                    out.reports[c] = String::from_utf8_lossy(&b).into_owned();
                    reported[c] = true;
                    aborted = true;
                }
                _ => {
                    out.reports[c] = format!("{{\"custodian\":{c},\"status\":\"lost\"}}");
                    reported[c] = true;
                    aborted = true;
                }
            }
        }
        if aborted || frames.len() != 3 {
            for (c, l) in links.iter_mut().enumerate() {
                if !reported[c] {
                    l.send(ABORT, &[]);
                }
            }
            return None;
        }
        Some(frames)
    };
    let w = toy_weight(a.k, a.n);
    let plan = ActivePlan::for_weight(&w, a.t * a.n, FLOOD).expect("plan");
    let planes = w.residue_planes(&primes5());
    'run: {
        let Some(shares) = gather(&mut links, KEYSHARE, &mut out, &mut reported) else { break 'run };
        let mut d = Dec::new(&shares[0]);
        if let Some((kb, pb)) = d.bytes().zip(d.bytes()) {
            (out.key_share_bytes, out.proof_bytes) = (kb.len(), pb.len());
        }
        let Some(ready) = gather(&mut links, READY, &mut out, &mut reported) else { break 'run };
        assert!(ready[0] == ready[1] && ready[1] == ready[2], "custodians disagree on the key id");
        for batch in 0..a.batches {
            let x = message(batch, a.t * a.k);
            let split = client_split(&x, &dark_pouw::xof::from_os_rng());
            for (c, l) in links.iter_mut().enumerate() {
                let mut e = Enc::default();
                e.u64(batch).bytes(&wire::client_input_bytes(&ClientInput::for_custodian(&split, c)));
                l.send(INPUT, &e.0);
            }
            let Some(bodies) = gather(&mut links, BODY, &mut out, &mut reported) else { break 'run };
            let bodies: Vec<_> = bodies.iter().map(|b| wire::body_from(b).expect("body")).collect();
            let b_body = zq::add_vec(&zq::add_vec(&bodies[0].body, &bodies[1].body), &bodies[2].body);
            let ct = Mlwe5Ct { t_tok: a.t, k: a.k, seed_a: bodies[0].ctx.seed_a, batch, b_body };
            let mined = mine_and_settle5(&ct, &w, &planes, 1);
            let mut e = Enc::default();
            e.i64s(mined.settled.value()).i32s(&mined.z).digest(&mined.header.root);
            for l in links.iter_mut() {
                l.send(SETTLE, &e.0);
            }
            let Some(rels) = gather(&mut links, RELEASE, &mut out, &mut reported) else { break 'run };
            let rels: Vec<Release> = rels.iter().map(|b| wire::release_from(b).expect("release")).collect();
            let rels: [Release; 3] = rels.try_into().expect("three releases");
            match client_open(&plan, a.n, &rels) {
                Ok(opened) => {
                    out.batches_opened += 1;
                    let mut want = vec![0i64; a.t * a.n];
                    for t in 0..a.t {
                        for k in 0..a.k {
                            for n in 0..a.n {
                                want[t * a.n + n] += x[t * a.k + k] * w.w[k * a.n + n] as i64;
                            }
                        }
                    }
                    let err = opened.iter().zip(&want).map(|(&g, &e)| (g - e).abs()).max().unwrap_or(0);
                    out.max_abs_err = out.max_abs_err.max(err);
                }
                Err(e) => out.reasons.push(format!("client: {e:?}")),
            }
        }
        for l in links.iter_mut() {
            l.send(DONE, &[]);
        }
        let _ = gather(&mut links, 0, &mut out, &mut reported);
    }
    for c in 0..3 {
        while !reported[c] {
            match links[c].recv_any() {
                Some((REPORT, b)) => {
                    out.reports[c] = String::from_utf8_lossy(&b).into_owned();
                    reported[c] = true;
                }
                Some(_) => {}
                None => break,
            }
        }
    }
    for ch in children.iter_mut() {
        let _ = ch.wait();
    }
    for (c, r) in out.reports.iter().enumerate() {
        if r.contains("\"status\":\"reject\"") {
            out.rejected_by.push(c);
            let reason = r.split("\"reason\":\"").nth(1).and_then(|s| s.split('"').next()).unwrap_or("");
            let stage = r.split("\"stage\":\"").nth(1).and_then(|s| s.split('"').next()).unwrap_or("");
            out.reasons.push(format!("custodian {c} at {stage}: {reason}"));
        }
    }
    out.wall_ms = t0.elapsed().as_secs_f64() * 1e3;
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn outcome_json(class: &str, weaken: &str, o: &Outcome, a: &Args) -> String {
    format!(
        "{{\"deviation\":\"{class}\",\"weakened_check\":\"{weaken}\",\"batches_requested\":{},\"batches_opened\":{},\"rejected_by\":{:?},\"reasons\":[{}],\"max_abs_output_error\":{},\"key_share_bytes\":{},\"keygen_proof_bytes\":{},\"wall_ms\":{:.0},\"reports\":[{}]}}",
        a.batches,
        o.batches_opened,
        o.rejected_by,
        o.reasons.iter().map(|r| format!("\"{}\"", r.replace('"', "'"))).collect::<Vec<_>>().join(","),
        o.max_abs_err,
        o.key_share_bytes,
        o.proof_bytes,
        o.wall_ms,
        o.reports.iter().filter(|r| !r.is_empty()).cloned().collect::<Vec<_>>().join(","),
    )
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let get = |name: &str| argv.iter().position(|a| a == name).and_then(|i| argv.get(i + 1)).cloned();
    let num = |name: &str, default: usize| get(name).map_or(default, |v| v.parse().expect("number"));
    let mut a = Args {
        k: num("--k", 256),
        n: num("--n", 256),
        t: num("--t", 2),
        threads: num("--threads", 2),
        batches: num("--batches", 2) as u64,
        weaken: get("--weaken").unwrap_or_else(|| "none".into()),
        deviate: get("--deviate").unwrap_or_else(|| "none".into()),
    };
    if let Some(id) = get("--custodian") {
        return custodian_main(id.parse().expect("id"), Path::new(&get("--dir").expect("--dir")), &a);
    }
    dark_pouw::par::set_num_threads(a.threads);
    let exe = std::env::current_exe().expect("exe");
    if argv.iter().any(|x| x == "--run") {
        let o = run_scenario(&exe, &a);
        println!("{}", outcome_json(&a.deviate, &a.weaken, &o, &a));
        return;
    }
    assert!(argv.iter().any(|x| x == "--suite"), "pass --suite, --run or --custodian");
    // (deviation, the check that stops it, batches)
    let classes = [
        ("malformed-keyshare", "wf", 1u64),
        ("bad-component", "coheld", 0),
        ("wrong-body", "fingerprint", 1),
        ("wrong-partial", "fingerprint", 1),
        ("replay-partial", "freshness", 2),
    ];
    let mut rows = Vec::new();
    let mut ok = true;
    a.deviate = "none".into();
    a.weaken = "none".into();
    a.batches = 2;
    let honest = run_scenario(&exe, &a);
    let honest_ok = honest.rejected_by.is_empty() && honest.batches_opened == 2 && honest.max_abs_err == 0;
    eprintln!("honest: opened {} batches, max |error| {}, rejected by {:?}", honest.batches_opened, honest.max_abs_err, honest.rejected_by);
    ok &= honest_ok;
    rows.push(outcome_json("none", "none", &honest, &a));
    for (class, check, batches) in classes {
        a.deviate = class.into();
        a.batches = batches;
        a.weaken = "none".into();
        let strict = run_scenario(&exe, &a);
        a.weaken = check.into();
        let weak = run_scenario(&exe, &a);
        // Strict: both honest custodians reject and nothing of the deviating batch is opened.
        let strict_ok = strict.rejected_by == vec![0, 2] && strict.batches_opened + 1 == batches.max(1);
        // Weakened: nobody rejects.
        let weak_ok = weak.rejected_by.is_empty() && weak.batches_opened == batches;
        eprintln!(
            "{class}: strict rejected by {:?} ({}); without `{check}` rejected by {:?}, opened {}/{batches}, max |error| {}",
            strict.rejected_by,
            strict.reasons.join("; "),
            weak.rejected_by,
            weak.batches_opened,
            weak.max_abs_err
        );
        ok &= strict_ok && weak_ok;
        rows.push(outcome_json(class, "none", &strict, &a));
        rows.push(outcome_json(class, check, &weak, &a));
    }
    let json = format!(
        "{{\"suite\":\"fhe_active_3proc\",\"dims_k_n_t\":[{},{},{}],\"threads_per_process\":{},\"deviating_custodian\":{DEVIANT},\"all_expectations_met\":{ok},\"scenarios\":[\n{}\n]}}\n",
        a.k,
        a.n,
        a.t,
        a.threads,
        rows.join(",\n")
    );
    match get("--out") {
        Some(path) => std::fs::write(&path, json).expect("write --out"),
        None => print!("{json}"),
    }
    if !ok {
        std::process::exit(1);
    }
}
