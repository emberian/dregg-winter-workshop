//! Test-only recursive subrelation for the TurboSHAKE256 tree of a Small opening, never a spend verifier.
//! Generate the two input files with the evm_joinsplit small_opening test and
//! JSP2_FIXTURES set to the absolute path of dreggference/evm/test/fixtures.
//! cargo test --release -p dreggference-wire --features evm-fixtures --test jspq_recursive_tree -- --ignored --nocapture
#![cfg(feature = "evm-fixtures")]

use dreggference_wire::{
    evm_joinsplit::{verify_with_schedule, Schedule},
    pool5_joinsplit_evm::Pool5JoinSplitEvmPublic,
};
use dsig_binfield::{pcs::verification_trace, BinDigest, BinTarget, BinTranscript};
use dsig_field::{
    keccak::{keccak_p12, DOMAIN_LEAF, DOMAIN_NODE},
    rng::XofRng,
};
use dsig_slab::{
    keccak_in_place::{CheckpointPort, KeccakInPlaceCo, PermHost, PermPort},
    word_ops::{WordAndCo, WordLin, WordSystem},
    zk::ZkUniformOpening,
    Layout, SegId, SlabProver, SlabVerifier,
};
use std::{path::Path, time::Instant};

#[test]
#[ignore = "needs the Small fixture files and runs the recursive prover"]
fn jspq_recursive_tree() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../evm/test/fixtures");
    let proof = std::fs::read(dir.join("jsp1-small-proof.bin")).unwrap();
    let stmt = std::fs::read(dir.join("jsp1-small-statement.bin")).unwrap();
    // Slab statement header (domain, circuit digest and public word count).
    let fields: [[u8; 32]; 11] =
        std::array::from_fn(|i| stmt[104 + i * 32..136 + i * 32].try_into().unwrap());
    let public = Pool5JoinSplitEvmPublic {
        pool_scope: fields[0],
        pool_root: fields[1],
        nf0: fields[2],
        nf1: fields[3],
        cm_out: fields[4..7].try_into().unwrap(),
        pub_asset: fields[7],
        pub_out: u128::from_be_bytes(fields[8][16..].try_into().unwrap()),
        recipient: fields[9][12..].try_into().unwrap(),
        memo_hash: fields[10],
    };
    assert_eq!(fields, public.fields());
    assert_eq!(&stmt[496..], public.vault_spend_digest());
    assert!(verify_with_schedule(&public, &proof, Schedule::Small));
    let v = verification_trace::take().unwrap();
    let opening = ZkUniformOpening::from_bytes(&proof[33_272..]).unwrap();
    // Native verification supplies the challenge-derived query indices and
    // reconstructs omitted reduced-fiber symbols. These are public inputs to
    // this subrelation, not yet derived in the parent circuit.
    let tree = Tree::compile(&v.queries, &v.base_fibers);
    let path = &opening.pcs.openings[0].siblings;
    let root = opening.commitment.root;
    let sys = tree.constraints(&root);
    let mut bad_path = path.clone();
    bad_path[0][0] ^= 1;
    assert!(!sys.eval_check(&tree.witness(&bad_path)));
    let layout = Layout::new(&[("tree", sys.segment_vars())]).unwrap();
    let co = WordAndCo::new(&layout, "tree", &sys).unwrap();
    let perm = tree.permutations(&layout);
    let start = Instant::now();
    let witness = tree.witness(path);
    assert!(sys.eval_check(&witness));
    let mut words = vec![0; layout.words()];
    co.fill(&layout, &witness, &mut words);
    let target = BinTarget::Qrom128;
    let context = public.vault_spend_digest();
    let mut t = BinTranscript::new(DOMAIN);
    let mut rng = XofRng::from_os().unwrap();
    let mut prover = SlabProver::commit(layout.clone(), words, target, dsig_binfield::Destination::Chain, &context, &mut t).unwrap();
    let rows = prover.run(&co, &mut rng, &mut t).unwrap();
    let hashes = prover.run(&perm, &mut rng, &mut t).unwrap();
    let outer = prover.open(&mut t).unwrap();
    let elapsed = start.elapsed();
    let verify = |sys: &WordSystem| {
        let co = WordAndCo::new(&layout, "tree", sys).unwrap();
        let mut t = BinTranscript::new(DOMAIN);
        let mut verifier =
            SlabVerifier::new(layout.clone(), &outer.commitment, target, dsig_binfield::Destination::Chain, &context, &mut t).unwrap();
        verifier.run(&co, &rows, &mut t).is_ok()
            && verifier.run(&perm, &hashes, &mut t).is_ok()
            && verifier.finish(&outer, &mut t).is_ok()
    };
    let start = Instant::now();
    assert!(verify(&sys));
    let verify_time = start.elapsed();
    let row_bytes = rows.to_bytes().len();
    let perm_bytes = hashes.to_bytes().len();
    let opening_bytes = outer.to_bytes().len();
    println!(
        "queries={} siblings={} permutations={} words={} rows={} table_bits=2^{} \
         prove={elapsed:?} verify={verify_time:?} row_bytes={row_bytes} \
         perm_bytes={perm_bytes} opening_bytes={opening_bytes} total_bytes={}",
        v.queries.len(),
        path.len(),
        tree.inputs.len(),
        tree.words(),
        sys.num_rows(),
        layout.bit_vars(),
        row_bytes + perm_bytes + opening_bytes,
    );
    let mut wrong = root;
    wrong[0] ^= 1;
    assert!(!verify(&tree.constraints(&wrong)));
    let mut altered = v.base_fibers;
    altered[0].0 ^= 1;
    assert!(!verify(
        &Tree::compile(&v.queries, &altered).constraints(&root)
    ));
}

const HEIGHT: usize = 17;
const WIDTH: usize = 64;
const DOMAIN: &[u8] = b"DRGPOOL5/JSPQ/tree-subproof/v1";

type State = [WordLin; 25];
type Digest = [WordLin; 6];

/// The verifier needs the recovered queries and fibers, never sibling digests
/// or intermediate hashes. The last words of the table hold path data
/// (the benchmark proof itself is transparent). Each pair of states
/// is joined by Keccak-p[1600,12] on the same committed table as the XOR rows.
#[derive(Default)]
struct Tree {
    siblings: usize,
    inputs: Vec<State>,
    root: Digest,
}

impl Tree {
    fn permute(&mut self, input: State) -> State {
        let out = self.inputs.len() * 50 + 25;
        self.inputs.push(input);
        std::array::from_fn(|i| WordLin::word(out + i))
    }

    fn leaf(&mut self, index: usize, fiber: &[dsig_binfield::GF2_64]) -> Digest {
        let mut blocks = [0u64; 4 * 17];
        for (w, x) in blocks.iter_mut().zip(fiber) {
            *w = x.0;
        }
        blocks[64] = index as u64; // tree 0
        blocks[65] = DOMAIN_LEAF as u64;
        blocks[67] = 1 << 63;
        let mut state = State::default();
        for block in blocks.chunks_exact(17) {
            for (word, x) in state.iter_mut().zip(block) {
                word.constant ^= x;
            }
            state = self.permute(state);
        }
        std::array::from_fn(|i| state[i].clone())
    }

    fn compile(queries: &[usize], fibers: &[dsig_binfield::GF2_64]) -> Self {
        assert!(!queries.is_empty() && queries.windows(2).all(|w| w[0] < w[1]));
        assert!(*queries.last().unwrap() < (1 << HEIGHT));
        assert_eq!(fibers.len(), queries.len() * WIDTH);
        let mut tree = Self::default();
        // Pre-count active internal nodes to allocate a contiguous witness tail
        // for siblings, whose addresses depend only on the sorted queries.
        let nodes: usize = (1..=HEIGHT)
            .map(|h| {
                1 + queries
                    .windows(2)
                    .filter(|w| w[0] >> h != w[1] >> h)
                    .count()
            })
            .sum();
        let tail = (nodes + 4 * queries.len()) * 50;
        let mut level: Vec<_> = queries
            .iter()
            .zip(fibers.chunks_exact(WIDTH))
            .map(|(&index, fiber)| (index, tree.leaf(index, fiber)))
            .collect();
        for height in 1..=HEIGHT {
            let mut next = Vec::new();
            let mut it = level.into_iter().peekable();
            while let Some((index, own)) = it.next() {
                let other = if it.peek().is_some_and(|(j, _)| *j == (index ^ 1)) {
                    it.next().unwrap().1
                } else {
                    let first = tail + 6 * tree.siblings;
                    tree.siblings += 1;
                    std::array::from_fn(|k| WordLin::word(first + k))
                };
                let (left, right) = if index & 1 == 0 {
                    (own, other)
                } else {
                    (other, own)
                };
                let mut state = State::default();
                state[..6].clone_from_slice(&left);
                state[6..12].clone_from_slice(&right);
                state[13].constant = height as u64;
                state[14].constant = (index >> 1) as u64;
                state[15].constant = DOMAIN_NODE as u64;
                state[16].constant = 1 << 63;
                let out = tree.permute(state);
                next.push((index >> 1, std::array::from_fn(|k| out[k].clone())));
            }
            level = next;
        }
        assert_eq!(tail, tree.inputs.len() * 50);
        assert_eq!(level.len(), 1);
        tree.root = level.pop().unwrap().1;
        tree
    }

    fn words(&self) -> usize {
        self.inputs.len() * 50 + 6 * self.siblings
    }

    fn constraints(&self, expected: &BinDigest) -> WordSystem {
        let mut sys = WordSystem::new(self.words());
        let ones = WordLin::from_const(u64::MAX);
        for (i, state) in self.inputs.iter().enumerate() {
            for (j, word) in state.iter().enumerate() {
                sys.push_lin(word, &ones, &WordLin::word(50 * i + j));
            }
        }
        for (w, chunk) in self.root.iter().zip(expected.chunks_exact(8)) {
            sys.push_lin(
                w,
                &ones,
                &WordLin::from_const(u64::from_le_bytes(chunk.try_into().unwrap())),
            );
        }
        sys
    }

    fn witness(&self, path: &[BinDigest]) -> Vec<u64> {
        assert_eq!(path.len(), self.siblings);
        let mut words = vec![0; self.words()];
        for (w, chunk) in words[self.inputs.len() * 50..]
            .iter_mut()
            .zip(path.iter().flat_map(|d| d.chunks_exact(8)))
        {
            *w = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        for (i, input) in self.inputs.iter().enumerate() {
            let mut state = std::array::from_fn(|j| input[j].eval(&words));
            words[50 * i..50 * i + 25].copy_from_slice(&state);
            keccak_p12(&mut state);
            words[50 * i + 25..50 * i + 50].copy_from_slice(&state);
        }
        words
    }

    fn permutations(&self, layout: &Layout) -> KeccakInPlaceCo {
        let ports = (0..self.inputs.len())
            .map(|i| {
                let start = 50 * i;
                CheckpointPort {
                    port: PermPort {
                        in_words: (start..start + 25).collect(),
                        out_words: (start + 25..start + 50).collect(),
                    },
                    midpoint: None,
                }
            })
            .collect();
        KeccakInPlaceCo::checkpointed(
            layout,
            vec![PermHost {
                seg: SegId(0),
                lane_vars: 0,
                stride_vars: layout.bit_vars(),
                ports,
            }],
        )
        .unwrap()
        .with_shared_gather()
        .unwrap()
    }
}
