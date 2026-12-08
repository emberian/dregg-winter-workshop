//! Three `dragon_condenser_shard` OS processes over loopback TCP using fresh ephemeral test-only
//! X.509 PKIs verified through `tee-verify-core`.

mod common;

use std::collections::{BTreeSet, HashMap};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use common::{chi2_top_nibble, Daemon, Scratch};
use dragons_breath_condenser::condenser_net::{
    read_transcript, record, run_session, LocalPool, PkiAttestor, PoisonPool, Record,
    SessionConfig, TEST_BINS,
};
use dragons_breath_condenser::program::{run_clear, IMat, NodeId, Op, TensorProgram, ONE};
use dragons_breath_condenser::tee_triad::{
    sha384, TriadPolicy, TrustAnchors, Vendor, VerifyPolicy, VerifyTime,
};
use dragons_breath_core::field::{fadd, Xof};
use dragons_breath_core::security::SecurityTier;
use tee_verify_core::synthetic;

const VENDORS: [(&str, Vendor); 3] = [
    ("snp", Vendor::AmdSevSnp),
    ("tdx", Vendor::IntelTdx),
    ("nitro", Vendor::AwsNitro),
];

fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64
}

struct TestTriadPki {
    anchors: TrustAnchors,
    root_paths: [String; 3],
    pki_dirs: [String; 3],
}

impl TestTriadPki {
    fn create(scratch: &Scratch) -> Self {
        let mut anchors = TrustAnchors::default();
        let mut root_paths = Vec::with_capacity(3);
        let mut pki_dirs = Vec::with_capacity(3);
        for (name, vendor) in VENDORS {
            let pki = synthetic::vendor_pki(vendor, name);
            let dir = scratch.path(&format!("{name}.pki"));
            pki.write_dir(&dir).unwrap();
            let root = scratch.path(&format!("{name}-root.der"));
            std::fs::write(&root, &pki.root).unwrap();
            anchors.insert(vendor, pki.root);
            root_paths.push(root.to_str().unwrap().to_string());
            pki_dirs.push(dir.to_str().unwrap().to_string());
        }
        Self {
            anchors,
            root_paths: root_paths.try_into().unwrap(),
            pki_dirs: pki_dirs.try_into().unwrap(),
        }
    }

    fn policy(&self, nonce: [u8; 32]) -> TriadPolicy {
        TriadPolicy {
            anchors: self.anchors.clone(),
            verify_policy: VerifyPolicy::chain_only_offline(),
            time: VerifyTime::at(unix_now()),
            allowed_measurements: PkiAttestor::default_test_measurements(),
            session_nonce: nonce,
        }
    }

    fn spawn_shard(&self, idx: usize, scratch: &Scratch, tag: &str) -> Daemon {
        let (vendor_str, _) = VENDORS[idx];
        Daemon::spawn(
            Command::new(env!("CARGO_BIN_EXE_dragon_condenser_shard")).args([
                "--vendor",
                vendor_str,
                "--evidence-pki",
                &self.pki_dirs[idx],
                "--pin-anchor",
                &format!("snp={}", self.root_paths[0]),
                "--pin-anchor",
                &format!("tdx={}", self.root_paths[1]),
                "--pin-anchor",
                &format!("nitro={}", self.root_paths[2]),
                "--sessions",
                "1",
                "--transcript",
                scratch.path(&format!("{tag}-{vendor_str}")).to_str().unwrap(),
                "--pid-file",
                scratch
                    .path(&format!("{tag}-{vendor_str}.pid"))
                    .to_str()
                    .unwrap(),
            ]),
        )
    }
}

fn random(tag: &str, r: usize, c: usize, bound: i64) -> IMat {
    let mut x = Xof::new(&[b"triad-test", tag.as_bytes()]);
    IMat {
        r,
        c,
        d: (0..r * c)
            .map(|_| x.below(2 * bound as u64 + 1) as i64 - bound)
            .collect(),
    }
}

fn two_stage() -> (TensorProgram, HashMap<NodeId, IMat>, [NodeId; 2]) {
    let (b, d, out) = (4, 576, 32);
    let mut p = TensorProgram::new();
    let x = p.add(Op::Input { r: b, c: d, bound: ONE }).unwrap();
    let w1 = p.add(Op::Public { r: d, c: d, bound: 48 }).unwrap();
    let w2 = p.add(Op::Public { r: out, c: d, bound: 48 }).unwrap();
    let a1 = p.add(Op::Contract { a: x, w: w1, trans_w: false }).unwrap();
    let h = p.add(Op::Clip { a: a1, lo: 0, hi: 6 * ONE }).unwrap();
    let s = p.add(Op::Add { a: h, b: x }).unwrap();
    let z = p.add(Op::Clip { a: s, lo: -4 * ONE, hi: 4 * ONE }).unwrap();
    let a2 = p.add(Op::Contract { a: z, w: w2, trans_w: true }).unwrap();
    let y = p.add(Op::Clip { a: a2, lo: 0, hi: 64 * ONE }).unwrap();
    let g = p.add(Op::MatMulPriv { a: z, b: x, ta: false, tb: true }).unwrap();
    let leaves = HashMap::from([
        (x, random("x", b, d, ONE)),
        (w1, random("w1", d, d, 48)),
        (w2, random("w2", out, d, 48)),
    ]);
    (p, leaves, [y, g])
}

fn of_kind<'a>(t: &'a [Record], kind: u8) -> impl Iterator<Item = &'a Record> + 'a {
    t.iter().filter(move |r| r.kind == kind)
}

#[test]
fn two_stage_program_matches_clear_and_shard_views_are_uniform() {
    let (prog, leaves, outputs) = two_stage();
    let y = outputs[0];
    let clear = run_clear(&prog, &leaves).unwrap();
    for node in [4, y] {
        let zeros = clear[node].d.iter().filter(|&&v| v == 0).count();
        assert!(zeros > 0 && zeros < clear[node].d.len(), "node {node}: {zeros} zeros");
    }

    let scratch = Scratch::new("triad");
    let pkis = TestTriadPki::create(&scratch);
    let mut shards: Vec<Daemon> = (0..3).map(|i| pkis.spawn_shard(i, &scratch, "run")).collect();
    let pids: BTreeSet<u32> = shards.iter().map(Daemon::pid).collect();
    assert_eq!(pids.len(), 3);
    assert!(!pids.contains(&std::process::id()));
    let addrs = [shards[0].addr, shards[1].addr, shards[2].addr];
    let cfg = SessionConfig {
        tier: SecurityTier::Everyday80,
        ..SessionConfig::default()
    };
    let got = run_session(
        addrs,
        |nonce| pkis.policy(nonce),
        &prog,
        &leaves,
        &outputs,
        &cfg,
        &mut PoisonPool,
    )
    .unwrap();
    assert_eq!(got.outputs, outputs.map(|o| clear[o].clone()).to_vec());
    assert_eq!(
        got.envelopes.clone().map(|e| e.vendor),
        [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro]
    );
    assert_eq!(got.envelopes[0].measurement_sha384, sha384(TEST_BINS[0]));
    assert!(
        got.rejected >= 2,
        "a poisoned droplet in each stage must be refused, got {}",
        got.rejected
    );
    assert!(shards.iter_mut().all(Daemon::finish));

    let views: Vec<Vec<Record>> = VENDORS
        .iter()
        .map(|(v, _)| {
            read_transcript(&std::fs::read(scratch.path(&format!("run-{v}.0"))).unwrap()).unwrap()
        })
        .collect();

    let private: Vec<NodeId> = (0..prog.ops.len())
        .filter(|&i| !matches!(prog.ops[i], Op::Public { .. }))
        .collect();
    let share = |s: usize, node: NodeId| -> &[u32] {
        &of_kind(&views[s], record::NODE)
            .find(|r| r.node as usize == node)
            .expect("node share recorded")
            .words
    };
    let truth: Vec<u32> = private
        .iter()
        .flat_map(|&n| clear[n].to_field().d)
        .collect();
    let flat: Vec<Vec<u32>> = (0..3)
        .map(|s| {
            private
                .iter()
                .flat_map(|&n| share(s, n).to_vec())
                .collect()
        })
        .collect();
    let sum = |who: &[usize]| -> Vec<u32> {
        (0..truth.len())
            .map(|i| who.iter().fold(0, |a, &s| fadd(a, flat[s][i])))
            .collect()
    };
    assert_eq!(sum(&[0, 1, 2]), truth);
    assert!(chi2_top_nibble(&truth, 27) > 10_000.0);
    for who in [vec![0], vec![1], vec![2], vec![0, 1], vec![0, 2], vec![1, 2]] {
        let v = sum(&who);
        let chi2 = chi2_top_nibble(&v, 27);
        assert!(chi2 < 60.0, "coalition {who:?}: chi2 {chi2} over {} values", v.len());
        let hits = v.iter().zip(&truth).filter(|(a, b)| a == b).count();
        assert!(hits <= 2, "coalition {who:?} matches the clear value in {hits} places");
    }

    for (s, view) in views.iter().enumerate() {
        for (kind, name) in [
            (record::LEAF, "leaf"),
            (record::QUERY, "query"),
            (record::RESPONSE, "response"),
            (record::PEER_ADD, "peer"),
        ] {
            let v: Vec<u32> = of_kind(view, kind).flat_map(|r| r.words.clone()).collect();
            assert!(v.len() > 1000, "shard {s} {name}: only {} values", v.len());
            let chi2 = chi2_top_nibble(&v, 27);
            assert!(chi2 < 60.0, "shard {s} {name}: chi2 {chi2}");
        }
        let v: Vec<u32> = of_kind(view, record::PEER_XOR)
            .flat_map(|r| r.words.clone())
            .collect();
        assert!(v.len() > 1000, "shard {s} peer mpc words: only {} values", v.len());
        let low_words: Vec<u32> = v.iter().step_by(2).copied().collect();
        let chi2 = chi2_top_nibble(&low_words, 0);
        assert!(chi2 < 60.0, "shard {s} peer mpc low nibble: chi2 {chi2}");
        let opened: Vec<u32> = of_kind(view, record::RESIDUAL)
            .flat_map(|r| r.words.clone())
            .collect();
        assert!(opened.iter().filter(|&&w| w != 0).count() < opened.len() / 4);
        assert!(opened.iter().any(|&w| w != 0));
    }
}

#[test]
fn private_training_step_runs_on_the_triad() {
    let demo = dragons_breath_condenser::program::lora_step(6, 24, 4, 6).unwrap();
    let clear = run_clear(&demo.prog, &demo.leaves).unwrap();
    let scratch = Scratch::new("lora");
    let pkis = TestTriadPki::create(&scratch);
    let mut shards: Vec<Daemon> = (0..3).map(|i| pkis.spawn_shard(i, &scratch, "run")).collect();
    let addrs = [shards[0].addr, shards[1].addr, shards[2].addr];
    let cfg = SessionConfig {
        tier: SecurityTier::TestFast,
        ..SessionConfig::default()
    };
    let got = run_session(
        addrs,
        |nonce| pkis.policy(nonce),
        &demo.prog,
        &demo.leaves,
        &demo.outputs,
        &cfg,
        &mut LocalPool,
    )
    .unwrap();
    let want: Vec<IMat> = demo.outputs.iter().map(|&o| clear[o].clone()).collect();
    assert_eq!(got.outputs, want);
    assert_eq!(got.rejected, 0);
    assert!(shards.iter_mut().all(Daemon::finish));
}

/// Two SNP shards and a Nitro shard never form a session. The second SNP shard sits where the
/// client expects the TDX shard, so it refuses the `HELLO` addressed to shard 1 (a `HELLO` binds
/// its shard index) and the client gets no offer from it; the triad check itself
/// (`TriadError::VendorCount`) is covered in `tee_triad`.
#[test]
fn two_shards_of_one_vendor_are_not_a_triad() {
    let (prog, leaves, outputs) = two_stage();
    let scratch = Scratch::new("vendors");
    let pkis = TestTriadPki::create(&scratch);
    let a = pkis.spawn_shard(0, &scratch, "a");
    let b = pkis.spawn_shard(0, &scratch, "b");
    let c = pkis.spawn_shard(2, &scratch, "c");
    let e = run_session(
        [a.addr, b.addr, c.addr],
        |nonce| pkis.policy(nonce),
        &prog,
        &leaves,
        &outputs,
        &SessionConfig::default(),
        &mut LocalPool,
    )
    .unwrap_err();
    let msg = e.to_string();
    assert!(msg.contains("VendorCount") || msg.contains("failed to fill whole buffer"), "{msg}");
}
