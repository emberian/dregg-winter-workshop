//! Native test of the existing batch receiver over two unmodified Lean D6 descriptors.
//! Use scripts/check-pool5-association-pair. No network, authority or wallet keys.
use dreggference_wire::pool5_joinsplit::POOL5_POI_BUS_SCHEMA_V1;
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::{
    micro_voleith::{MicroVoleithProfile, MicroVoleithProof},
    slab_circuit::{
        SlabBatchItem, SlabBatchProof, SlabCircuitProof, prove_slab_circuit_batch, verify_slab_circuit_batch,
    },
    zk::ZkPcsMode,
};
use std::io::{self, Read, Write};
use std::time::Instant;
#[allow(dead_code)]
#[path = "../../panzk/crates/panzk-zkvm/src/pool5_joinsplit_poi.rs"]
mod poi;
use poi::{BadDepositGapTree, CleanAssociationTree, PoiMode, Pool5PoiPublic, Pool5PoiWitness};

// Host entropy adapter for the original single-proof helper.
fn fresh_zk_seed(domain: &[u8], caller: [u8; 32]) -> io::Result<[u8; 32]> {
    let mut seed = [0; 32];
    XofRng::from_os()?.fill(&mut seed);
    if seed == [0; 32] {
        return Err(io::Error::other("OS entropy unavailable"));
    }
    let mut result = [0; 32];
    XofRng::bound(seed, domain, &[&caller], &[]).fill(&mut result);
    Ok(result)
}

const DEPTH: usize = 6;
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const MODE: ZkPcsMode = ZkPcsMode::Uniform;
const CONTEXT: &[u8] = b"DWW/Pool5/PoI/SLB1/D6/both/standard128/v1";
type Word = [u8; 32];
type Statements = [[u64; 18]; 2];

// Supplied separately by the caller checking the JoinSplit and policy.
// Neither proof bytes nor claimant witnesses supply verifier parameters.
#[derive(Clone, Copy)]
struct Request {
    scope: Word,
    clean: Word,
    gap: Word,
    links: [Word; 2],
}
impl Request {
    fn statements(&self) -> Statements {
        self.links.map(|poi_link_commit| {
            Pool5PoiPublic {
                pool_scope: self.scope,
                bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                poi_link_commit,
                clean_assoc_root: self.clean,
                bad_gap_root: self.gap,
                mode: PoiMode::Both,
            }
            .public_words()
        })
    }
}

fn items(words: &Statements) -> [SlabBatchItem<'_>; 2] {
    let circuit = poi::loaded_poi_circuit(DEPTH).unwrap();
    words.each_ref().map(|pub_io| SlabBatchItem {
        circuit,
        pub_io,
        context: CONTEXT,
    })
}
fn check(request: &Request, bytes: &[u8]) -> bool {
    if request.links[0] == request.links[1] {
        return false;
    }
    let Ok(proof) = SlabBatchProof::from_wire_bytes(bytes) else {
        return false;
    };
    verify_slab_circuit_batch(&items(&request.statements()), PROFILE, MODE, &proof).is_ok()
}
fn prove(request: &Request, witnesses: &[Pool5PoiWitness; 2]) -> Vec<u8> {
    let words = request.statements();
    let traces = witnesses
        .each_ref()
        .map(|w| w.build_statement_and_trace().unwrap());
    assert!(
        traces
            .iter()
            .zip(words)
            .all(|((s, _), expected)| s.public_words() == expected)
    );
    let proof = prove_slab_circuit_batch(
        &items(&words),
        &[&traces[0].1, &traces[1].1],
        PROFILE,
        MODE,
        &mut XofRng::from_os().unwrap(),
    )
    .unwrap();
    proof.to_wire_bytes()
}

fn make(
    scope: Word,
    leaves: &[Word],
    indices: [u64; 2],
    salts: [Word; 2],
    bad: &[u64],
) -> [Pool5PoiWitness; 2] {
    let mut tree = CleanAssociationTree::new(DEPTH).unwrap();
    let mut gaps = BadDepositGapTree::new(DEPTH).unwrap();
    for (i, &cm) in leaves.iter().enumerate() {
        tree.insert_clean(i as u64, cm).unwrap();
    }
    for &i in bad {
        gaps.sanction_deposit(i).unwrap();
    }
    std::array::from_fn(|k| {
        let idx = indices[k];
        let note_cm = leaves[idx as usize];
        let (assoc_leaf_idx, clean_path) = tree.inclusion_proof(idx, note_cm).unwrap();
        let (bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path) = gaps.exclusion_proof(idx).unwrap();
        Pool5PoiWitness {
            depth: DEPTH,
            pool_scope: scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: tree.root(),
            bad_gap_root: gaps.root(),
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm,
            deposit_leaf_idx: idx,
            bus_salt: salts[k],
            assoc_leaf_idx,
            clean_path,
            bad_gap_lo,
            bad_gap_hi,
            gap_slot_idx,
            gap_path,
        }
    })
}

fn benchmark() {
    let leaves: Vec<_> = (1..=6).map(|x| [x; 32]).collect();
    let ws = make([19; 32], &leaves, [2, 4], [[27; 32], [28; 32]], &[3]);
    assert_ne!(ws[0].gap_slot_idx, ws[1].gap_slot_idx);
    let statements = ws.each_ref().map(|w| w.build_statement_and_trace().unwrap().0);
    let req = Request {
        scope: ws[0].pool_scope,
        clean: ws[0].clean_assoc_root,
        gap: ws[0].bad_gap_root,
        links: statements.map(|s| s.poi_link_commit),
    };
    let circuit = poi::loaded_poi_circuit(DEPTH).unwrap();
    let words = circuit.num_words();
    let rows = circuit.word_system().num_rows();
    let pins = circuit.pub_io_len();
    println!(
        "D6 words={words} AND rows={rows} pins={pins} MVH1 driver estimate={:.3} QROM bits",
        MicroVoleithProfile::Qrom128.qrom_bits(words, rows + pins)
    );
    let start = Instant::now();
    let mv = ws.each_ref().map(|w| {
        poi::prove_poi_micro_voleith(w, MicroVoleithProfile::Qrom128)
            .unwrap()
            .1
            .to_bytes()
    });
    let p = start.elapsed();
    for (b, s) in mv.iter().zip(statements) {
        let decoded = MicroVoleithProof::from_bytes(b).unwrap();
        poi::verify_poi_micro_voleith(DEPTH, &s, MicroVoleithProfile::Qrom128, &decoded).unwrap();
    }
    println!(
        "MVH1 bytes={} prove={p:?} verify={:?}",
        mv.iter().map(Vec::len).sum::<usize>(),
        start.elapsed() - p
    );
    let decoded = MicroVoleithProof::from_bytes(&mv[0]).unwrap();
    let corrections: usize = decoded.corrections.iter().map(|v| v.len() * 8).sum();
    println!(
        "MVH1 per input: corrections={corrections}B d_words={}B",
        decoded.d_words.len() * 8
    );
    let start = Instant::now();
    let separate = ws.each_ref().map(|w| {
        poi::prove_poi_uniform(w, PROFILE, [0; 32])
            .unwrap()
            .1
            .to_wire_bytes()
    });
    let p = start.elapsed();
    for (b, s) in separate.iter().zip(statements) {
        let decoded = SlabCircuitProof::from_wire_bytes(b).unwrap();
        poi::verify_poi_uniform(DEPTH, &s, PROFILE, &decoded).unwrap();
    }
    println!(
        "SLP1 bytes={} prove={p:?} verify={:?}",
        separate.iter().map(Vec::len).sum::<usize>(),
        start.elapsed() - p
    );
    let start = Instant::now();
    let batch = prove(&req, &ws);
    let p = start.elapsed();
    assert!(check(&req, &batch));
    println!(
        "SLB1 bytes={} prove={p:?} verify={:?}",
        batch.len(),
        start.elapsed() - p
    );
    let decoded = SlabBatchProof::from_wire_bytes(&batch).unwrap();
    println!(
        "members={:?} opening={}B",
        decoded.members.iter().map(|m| m.byte_len()).collect::<Vec<_>>(),
        decoded.opening.to_bytes().len()
    );
    let ordered = req.statements();
    let mut other = items(&ordered);
    other[1].context = b"other application";
    assert!(verify_slab_circuit_batch(&other, PROFILE, MODE, &decoded).is_err());
    assert!(verify_slab_circuit_batch(&items(&ordered), BinZkProfile::Everyday80, MODE, &decoded).is_err());
    let mut reversed = req;
    reversed.links.swap(0, 1);
    assert!(!check(&reversed, &batch));
    for i in [0, 4, 5, 9, 13, 17] {
        for k in 0..2 {
            let mut wrong = req.statements();
            wrong[k][i] ^= 1;
            assert!(verify_slab_circuit_batch(&items(&wrong), PROFILE, MODE, &decoded).is_err());
        }
    }
    assert!(!check(&req, &batch[1..]));
    let mut wrong = batch.clone();
    *wrong.last_mut().unwrap() ^= 1;
    assert!(!check(&req, &wrong));
    let dummy = Pool5PoiWitness::dummy_for_joinsplit(
        DEPTH,
        req.scope,
        req.clean,
        req.gap,
        PoiMode::Both,
        [45; 32],
        0,
        [55; 32],
    );
    let mut one = req;
    one.links[1] = dummy.build_statement_and_trace().unwrap().0.poi_link_commit;
    let padded = prove(&one, &[ws[0].clone(), dummy]);
    assert!(check(&one, &padded));
    assert!(!check(&req, &padded));
    println!("Context, profile, dummy and ordered policy checks passed.");
}

// Fixed pairs are two adjacent statements. All roots, scope, schema and mode
// come from the same local policy. Only an owner holding all witnesses can
// run this experiment. No relay receives private input data.
fn sweep() {
    let mut rng = XofRng::from_os().unwrap();
    let mut leaves = [[0u8; 32]; 32];
    let mut salts = [[0u8; 32]; 32];
    for word in leaves.iter_mut().chain(salts.iter_mut()) {
        rng.fill(word);
    }
    let ws: Vec<_> = (0..32)
        .step_by(2)
        .flat_map(|i| {
            make(
                [19; 32],
                &leaves,
                [i as u64, i as u64 + 1],
                [salts[i], salts[i + 1]],
                &[33],
            )
        })
        .collect();
    let traces: Vec<_> = ws
        .iter()
        .map(|w| w.build_statement_and_trace().unwrap())
        .collect();
    let words: Vec<_> = traces.iter().map(|(s, _)| s.public_words()).collect();
    let links: std::collections::BTreeSet<_> = traces.iter().map(|(s, _)| s.poi_link_commit).collect();
    assert_eq!(links.len(), 32);
    let witness: Vec<_> = traces.iter().map(|(_, w)| w.as_slice()).collect();
    let circuit = poi::loaded_poi_circuit(DEPTH).unwrap();
    for profile in [PROFILE, BinZkProfile::Qrom148] {
        let context = if profile == PROFILE {
            CONTEXT
        } else {
            b"DWW/Pool5/PoI/SLB1/D6/both/qrom148/v1"
        };
        let all: Vec<_> = words
            .iter()
            .map(|pub_io| SlabBatchItem {
                circuit,
                pub_io,
                context,
            })
            .collect();
        for n in [1, 2, 4, 8, 16] {
            let start = Instant::now();
            let batch =
                prove_slab_circuit_batch(&all[..2 * n], &witness[..2 * n], profile, MODE, &mut rng).unwrap();
            let wire = batch.to_wire_bytes();
            let elapsed = start.elapsed();
            let decoded = SlabBatchProof::from_wire_bytes(&wire).unwrap();
            assert_eq!(decoded.opening.profile(), profile);
            verify_slab_circuit_batch(&all[..2 * n], profile, MODE, &decoded).unwrap();
            println!(
                "profile={profile:?} payments={n} members={} bytes={} opening={} per_pair={:.1} prove={elapsed:?} verify={:?}",
                decoded.members.len(),
                wire.len(),
                decoded.opening.to_bytes().len(),
                wire.len() as f64 / n as f64,
                start.elapsed() - elapsed
            );
            let other = if profile == PROFILE {
                BinZkProfile::Qrom148
            } else {
                PROFILE
            };
            assert!(verify_slab_circuit_batch(&all[..2 * n], other, MODE, &decoded).is_err());
            assert!(verify_slab_circuit_batch(&all[..2 * n - 1], profile, MODE, &decoded).is_err());
        }
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        None => benchmark(),
        Some("--sweep") => sweep(),
        Some(mode @ ("--prove" | "--verify")) => {
            let mut data = Vec::new();
            io::stdin().take(17 << 20).read_to_end(&mut data).unwrap();
            if data.len() < 160 || (mode == "--prove" && data.len() < 240) {
                std::process::exit(1);
            }
            let read = |i: usize| -> Word { data[i..i + 32].try_into().unwrap() };
            let req = Request {
                scope: read(0),
                clean: read(32),
                gap: read(64),
                links: [read(96), read(128)],
            };
            if mode == "--verify" {
                if !check(&req, &data[160..]) {
                    std::process::exit(1);
                }
            } else {
                let indices = [160, 200].map(|i| u64::from_le_bytes(data[i..i + 8].try_into().unwrap()));
                let leaves: Vec<Word> = data[240..]
                    .chunks_exact(32)
                    .map(|b| b.try_into().unwrap())
                    .collect();
                assert_eq!(240 + leaves.len() * 32, data.len());
                let ws = make(req.scope, &leaves, indices, [read(168), read(208)], &[]);
                let batch = prove(&req, &ws);
                io::stdout().write_all(&batch).unwrap();
            }
        }
        _ => panic!("unknown argument"),
    }
}
