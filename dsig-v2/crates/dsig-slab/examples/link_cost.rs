//! What does a pointer-link read into a committed table part cost, per entry of the part and per
//! read, and what does one Keccak sponge instance cost? (`dsig-v2/notes/state-across-proofs.md`,
//! section 4 and stage 2 of its plan.)
//!
//! `link <cols> <w> <k,k,..> <reps>`: a target part of `2^w` entries (`cols = 1`: the indexed
//! one-word arena, `LinkTarget::words`; `cols = 12`: a 12-column record in a 16-word slot,
//! `LinkTarget::records`) read by one host of `k` lanes with one enabled port each. Each rep runs
//! `PointerLinkCo::prove` on the table (no commitment: a prior table is already committed) and
//! prints the phases `DSIG_SLAB_TRACE` reports (`link/access`, `link/entry-table`,
//! `link/index-sumcheck`, `link/part-evals`, `link/target-batches`, `link/row-tables`,
//! `link/row-sumcheck`, `link/row-batches`), then times the lane pass ([`lane_evals`]) of each
//! claim the link returns, which is what the claim batch before the table's opening pays for it:
//! the first claim is the target part's, the others the host's and the pointer segment's. The
//! first rep also verifies the link and checks every returned claim against the table.
//!
//! `sponge <variant> <log2 instances> <reps>`: `KeccakSponge1BlockCo` over `2^n` 64-byte messages
//! (one Merkle node: two 32-byte children), transparent. Each rep commits the table, runs the
//! sponge and opens; the first rep verifies.
//!
//! `digests`: Keccak-256 digests of `PointerLinkCo` and `PointerLinkZkCo` proofs (with their slab
//! openings) on fixed fixtures (an indexed one-word target with a zero-lane host, 12-column
//! records, multi-part indexed and multi-part record targets) at fixed seeds. A prover-only change
//! must leave every line identical.
//!
//! Every rep prints one `REP` line on stdout after its phase lines on stderr; run with `2>&1` and
//! parse. `DSIG_THREADS` sets the worker count. The build profile is printed (`test` has debug
//! assertions, `release` does not).
//!
//! `cargo run --release -p dsig-slab --example link_cost -- link 1 16 16,256,4096,65536 5`

use std::time::Instant;

use dsig_binfield::pcs::lane_evals;
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::keccak::{KeccakCo, KeccakSponge1BlockCo, Variant};
use dsig_slab::zk::{ZkCoProver, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::{
    Bits, Claim, CoProver, CoVerifier, Layout, LinkHost, LinkPort, LinkTarget, PointerLinkCo, PointerLinkZkCo, SegId, SlabProver,
    SlabVerifier, TargetPart,
};

fn profile() -> &'static str {
    if cfg!(debug_assertions) { "test" } else { "release" }
}

fn threads() -> usize {
    dsig_field::par::threads()
}

/// `m~(z)` on the packed table: the 64 lane values of the high point, weighted by `eq(z_lo, .)`.
fn claim_value(words: &[u64], z: &[BinExt]) -> BinExt {
    let lanes = lane_evals(words.len(), |i| words[i], &z[6..]);
    eq_table(&z[..6]).iter().zip(&lanes).fold(BinExt::ZERO, |acc, (&e, &s)| acc ^ (e * s))
}

struct LinkBench {
    layout: Layout,
    co: PointerLinkCo,
    words: Vec<u64>,
}

/// Slot of a 12-column record: 16 words.
const RECORD_SLOT_VARS: usize = 10;

fn link_bench(cols: usize, w: usize, lane_vars: usize, rng: &mut XofRng) -> LinkBench {
    let (slot_vars, stride_vars) = match cols {
        1 => (6, 8),                  // en, addr, val in a 4-word lane
        12 => (RECORD_SLOT_VARS, 10), // en and 12 values in a 16-word lane
        _ => panic!("cols is 1 or 12"),
    };
    let layout = Layout::new(&[("target", w + slot_vars), ("host", lane_vars + stride_vars), ("ptr", lane_vars + 6)]).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let (target, port) = if cols == 1 {
        (LinkTarget::words(id("target"), w), LinkPort::indexed(0, 1, 2))
    } else {
        let part = TargetPart { seg: id("target"), entry_vars: w, slot_vars, columns: (0..cols).map(|c| 64 * c).collect() };
        (LinkTarget::records(vec![part]), LinkPort { en_word: 0, addr_word: None, val_words: (1..=cols).collect() })
    };
    let host = LinkHost { seg: id("host"), lane_vars, stride_vars, ptr_seg: id("ptr"), ports: vec![port.clone()] };
    let co = PointerLinkCo::new(&layout, target, vec![host]).unwrap();

    let mut words = vec![0u64; layout.words()];
    let t_off = layout.word_range(id("target")).start;
    let slot_words = 1usize << (slot_vars - 6);
    for j in 0..1usize << w {
        for c in 0..cols {
            words[t_off + j * slot_words + c] = rng.next_u64();
        }
    }
    let h_off = layout.word_range(id("host")).start;
    let lane_words = 1usize << (stride_vars - 6);
    for lane in 0..1usize << lane_vars {
        let j = (rng.next_u64() as usize) & ((1 << w) - 1);
        let lw = h_off + lane * lane_words;
        words[lw + port.en_word] = 1;
        if let Some(a) = port.addr_word {
            words[lw + a] = j as u64;
        }
        for (c, &v) in port.val_words.iter().enumerate() {
            words[lw + v] = words[t_off + j * slot_words + c];
        }
    }
    co.fill_pointers(&layout, &mut words);
    LinkBench { layout, co, words }
}

fn run_link(cols: usize, w: usize, ks: &[usize], reps: usize) {
    let mut rng = XofRng::from_seed([w as u8; 32]);
    for &k in ks {
        let lane_vars = k.trailing_zeros() as usize;
        assert!(k.is_power_of_two(), "k is a power of two");
        let b = link_bench(cols, w, lane_vars, &mut rng);
        let table = Bits { layout: &b.layout, words: &b.words };
        for rep in 0..reps {
            let mut t = BinTranscript::new(b"link-cost");
            let mut prng = XofRng::from_seed([7; 32]);
            let start = Instant::now();
            let (proof, claims) = b.co.prove(&table, &mut prng, &mut t).expect("prove");
            let prove_ms = start.elapsed().as_secs_f64() * 1e3;
            // The lane pass the claim batch pays per claim, target first.
            let lane_ms: Vec<f64> = claims
                .iter()
                .map(|(z, _)| {
                    let s = Instant::now();
                    std::hint::black_box(lane_evals(b.words.len(), |i| b.words[i], &z[6..]));
                    s.elapsed().as_secs_f64() * 1e3
                })
                .collect();
            if rep == 0 {
                let mut tv = BinTranscript::new(b"link-cost");
                let vclaims: Vec<Claim> = b.co.verify(&b.layout, &proof, &mut tv).expect("verify");
                assert_eq!(vclaims, claims, "verifier derives the prover's claims");
                for (z, v) in &claims {
                    assert_eq!(claim_value(&b.words, z), *v, "every link claim is true of the table");
                }
            }
            println!(
                "REP kind=link profile={} threads={} cols={cols} w={w} k={k} rep={rep} prove_ms={prove_ms:.4} \
                 lane_target_ms={:.4} lane_rest_ms={:.4} table_bits=2^{} proof_bytes={}",
                profile(),
                threads(),
                lane_ms[0],
                lane_ms[1..].iter().sum::<f64>(),
                b.layout.bit_vars(),
                proof.to_bytes().len(),
            );
        }
    }
}

fn run_sponge(variant: Variant, log_n: usize, reps: usize) {
    let n = 1usize << log_n;
    let layout = Layout::new(&[("sponge", KeccakCo::vars(n))]).unwrap();
    let domain = if variant == Variant::TurboShake12 { 0x1F } else { 0x01 };
    let co = KeccakSponge1BlockCo::new(variant, layout.id("sponge").unwrap(), n, 64, domain).unwrap();
    let mut rng = XofRng::from_seed([log_n as u8; 32]);
    let msgs: Vec<Vec<u8>> = (0..n).map(|_| (0..64).map(|_| rng.next_u64() as u8).collect()).collect();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &msgs, &mut words);
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"sponge-cost");
        let s = Instant::now();
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"s", &mut t).unwrap();
        let commit_ms = s.elapsed().as_secs_f64() * 1e3;
        let s = Instant::now();
        let proof = sp.run(&co, &mut XofRng::from_seed([3; 32]), &mut t).expect("sponge");
        let co_ms = s.elapsed().as_secs_f64() * 1e3;
        let s = Instant::now();
        let opening = sp.open(&mut t).expect("open");
        let open_ms = s.elapsed().as_secs_f64() * 1e3;
        if rep == 0 {
            let mut tv = BinTranscript::new(b"sponge-cost");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"s", &mut tv).unwrap();
            sv.run(&co, &proof, &mut tv).expect("verify sponge");
            sv.finish(&opening, &mut tv).expect("verify opening");
        }
        println!(
            "REP kind=sponge profile={} threads={} variant={variant:?} n={n} rep={rep} commit_ms={commit_ms:.4} co_ms={co_ms:.4} \
             open_ms={open_ms:.4} table_bits=2^{} proof_bytes={}",
            profile(),
            threads(),
            layout.bit_vars(),
            proof.to_bytes().len() + opening.byte_len(),
        );
    }
}

/// A digest fixture: target parts `(entry_vars, slot_vars)` with `cols` columns at the low words of
/// a slot, `indexed` or not, and hosts `(lane_vars, ports)`.
struct DigestCase {
    name: &'static str,
    parts: &'static [(usize, usize)],
    cols: usize,
    indexed: bool,
    hosts: &'static [(usize, usize)],
}

const DIGEST_CASES: &[DigestCase] = &[
    DigestCase { name: "words-indexed", parts: &[(8, 6)], cols: 1, indexed: true, hosts: &[(3, 2), (0, 1)] },
    DigestCase { name: "records-12", parts: &[(7, 10)], cols: 12, indexed: false, hosts: &[(4, 1)] },
    DigestCase { name: "multipart-indexed", parts: &[(4, 7), (6, 7), (4, 7)], cols: 2, indexed: true, hosts: &[(3, 2), (2, 1)] },
    DigestCase { name: "multipart-records", parts: &[(5, 6), (3, 6), (5, 6)], cols: 1, indexed: false, hosts: &[(4, 3)] },
];

/// Layout, target, hosts and a filled table (without pointers or blinding) for `case`; `zk` gives
/// every host one more variable (a hiding host's blinding half) and adds the blinding segment.
fn digest_fixture(case: &DigestCase, zk: bool, seed: u8) -> (Layout, LinkTarget, Vec<LinkHost>, Vec<u64>) {
    let max_ports = case.hosts.iter().map(|&(_, np)| np).max().unwrap();
    let stride = 6 + (max_ports * (case.cols + 2)).max(4).next_power_of_two().trailing_zeros() as usize;
    let word_of = |p: &TargetPart, c: usize, j: usize| (p.columns[c] >> 6) + (j << (p.slot_vars - 6));
    let mut names: Vec<(String, usize)> = Vec::new();
    for (i, &(w, s)) in case.parts.iter().enumerate() {
        names.push((format!("t{i}"), w + s));
    }
    for (i, &(lv, np)) in case.hosts.iter().enumerate() {
        names.push((format!("h{i}"), lv + stride + usize::from(zk)));
        let pv = np.max(1).next_power_of_two().trailing_zeros() as usize;
        names.push((format!("p{i}"), lv + 6 + pv));
    }
    let mk_target = |id: &dyn Fn(&str) -> SegId| LinkTarget {
        parts: case
            .parts
            .iter()
            .enumerate()
            .map(|(i, &(w, s))| TargetPart { seg: id(&format!("t{i}")), entry_vars: w, slot_vars: s, columns: (0..case.cols).map(|c| 64 * c).collect() })
            .collect(),
        indexed: case.indexed,
    };
    let mk_hosts = |id: &dyn Fn(&str) -> SegId| -> Vec<LinkHost> {
        case.hosts
            .iter()
            .enumerate()
            .map(|(i, &(lv, np))| LinkHost {
                seg: id(&format!("h{i}")),
                lane_vars: lv,
                stride_vars: stride,
                ptr_seg: id(&format!("p{i}")),
                ports: (0..np)
                    .map(|p| {
                        let base = p * (case.cols + 2);
                        LinkPort {
                            en_word: base,
                            addr_word: case.indexed.then_some(base + 1),
                            val_words: (0..case.cols).map(|c| base + 2 + c).collect(),
                        }
                    })
                    .collect(),
            })
            .collect()
    };
    if zk {
        let probe = mk_target(&|_| SegId(0));
        let bv = PointerLinkZkCo::blind_seg_vars(&probe, &mk_hosts(&|_| SegId(0))).unwrap();
        names.push(("blind".into(), bv));
    }
    let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&specs).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let (target, hosts) = (mk_target(&id), mk_hosts(&id));
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; layout.words()];
    for p in &target.parts {
        let off = layout.word_range(p.seg).start;
        for j in 0..1usize << p.entry_vars {
            for c in 0..p.columns.len() {
                words[off + word_of(p, c, j)] = rng.next_u64();
            }
        }
    }
    let (_, first) = target.placement();
    for h in &hosts {
        let base = layout.word_range(h.seg).start;
        let lane_words = 1usize << (h.stride_vars - 6);
        for lane in 0..1usize << h.lane_vars {
            for (p, port) in h.ports.iter().enumerate() {
                let lw = base + lane * lane_words;
                let enabled = (lane + p) % 3 != 2;
                let k = (rng.next_u64() as usize) % target.parts.len();
                let part = &target.parts[k];
                let j = (rng.next_u64() as usize) & ((1 << part.entry_vars) - 1);
                let off = layout.word_range(part.seg).start;
                words[lw + port.en_word] = u64::from(enabled) | (rng.next_u64() << 1 & 0xF0);
                if let Some(a) = port.addr_word {
                    words[lw + a] = if enabled { (first[k] + j) as u64 } else { rng.next_u64() };
                }
                for (c, &v) in port.val_words.iter().enumerate() {
                    words[lw + v] = if enabled { words[off + word_of(part, c, j)] } else { rng.next_u64() };
                }
            }
        }
        if zk {
            // The host's own blinding half: random words the link never reads.
            let r = layout.word_range(h.seg);
            let half = r.len() / 2;
            for w in &mut words[r.start + half..r.end] {
                *w = rng.next_u64();
            }
        }
    }
    (layout, target, hosts, words)
}

fn hex(d: &[u8]) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}

fn run_digests() {
    for case in DIGEST_CASES {
        let (layout, target, hosts, mut words) = digest_fixture(case, false, 11);
        let co = PointerLinkCo::new(&layout, target, hosts).expect("transparent fixture");
        co.fill_pointers(&layout, &mut words);
        let mut t = BinTranscript::new(b"link-digest");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"d", &mut t).unwrap();
        let proof = sp.run(&co, &mut XofRng::from_seed([5; 32]), &mut t).expect("prove");
        let opening = sp.open(&mut t).unwrap();
        let mut tv = BinTranscript::new(b"link-digest");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"d", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).expect("verify");
        sv.finish(&opening, &mut tv).expect("opening");
        let bytes = [proof.to_bytes(), opening.to_bytes()].concat();
        println!("DIGEST transparent {:<18} {} ({} B)", case.name, hex(&dsig_field::keccak::keccak256(&bytes)), bytes.len());

        let (layout, target, hosts, mut words) = digest_fixture(case, true, 12);
        let blind = layout.id("blind").unwrap();
        let co = PointerLinkZkCo::new(&layout, target, hosts, blind).expect("hiding fixture");
        co.fill_pointers(&layout, &mut words);
        co.fill_blind(&layout, &mut words, &mut XofRng::from_seed([13; 32]));
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut rng = XofRng::from_seed([14; 32]);
        let mut t = BinTranscript::new(b"link-digest-zk");
        let mut zp = ZkSlabProver::commit(layout.clone(), &words, &shapes, b"d", &mut rng, &mut t).unwrap();
        let proof = zp.run(&co, &mut rng, &mut t).expect("prove zk");
        let opening = zp.open(&mut t).unwrap();
        let mut tv = BinTranscript::new(b"link-digest-zk");
        let mut zv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"d", &mut tv).unwrap();
        zv.run(&co, &proof, &mut tv).expect("verify zk");
        zv.finish(&opening, &mut tv).expect("opening zk");
        let text = format!("{proof:?}{opening:?}");
        println!("DIGEST hiding      {:<18} {} ({} B)", case.name, hex(&dsig_field::keccak::keccak256(text.as_bytes())), proof.byte_len());
    }
}

fn main() {
    // The link's phases are reported through the slab's trace hook.
    // SAFETY: set before any thread is spawned or the variable is read.
    unsafe { std::env::set_var("DSIG_SLAB_TRACE", "1") };
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize| -> usize { args[i].parse().expect("number") };
    match args.first().map(String::as_str) {
        Some("link") => {
            let ks: Vec<usize> = args[3].split(',').map(|s| s.parse().expect("k")).collect();
            run_link(num(1), num(2), &ks, num(4));
        }
        Some("sponge") => {
            let variant = match args[1].as_str() {
                "turboshake" => Variant::TurboShake12,
                "keccak" => Variant::Keccak24,
                v => panic!("variant {v}: turboshake or keccak"),
            };
            run_sponge(variant, num(2), num(3));
        }
        Some("digests") => run_digests(),
        _ => eprintln!("usage: link_cost link <1|12> <w> <k,..> <reps> | sponge <turboshake|keccak> <log2 n> <reps> | digests"),
    }
}
