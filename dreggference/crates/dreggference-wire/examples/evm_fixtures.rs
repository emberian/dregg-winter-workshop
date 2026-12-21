//! Ethereum L1 verifier fixtures for `SolanaKeccakSlab` proofs of the `DRGPOOL5` `2-in / 2-out`
//! gasless `Pool5JoinSplit` and of a one-row smoke circuit, under `Everyday80`, `EvmUnique80`,
//! `EvmJohnson128` and the comparison profile `EvmJohnson106`. Two compiled forms of the same
//! JoinSplit statement: the flat `WPRG` v1 `pool5JoinSplitCircuit d` (argument `d`) and the banked
//! `SLBC` v2 `pool5JoinSplitBankedStd d` lowered to `SLIR` (argument `b<d>`).
//!
//! Every proof is a complete, unbatched proof of the shipped circuit, proved and then verified
//! here by the cranked `#![no_std]` verifier (`verify_crank_step`). Statement and proof tampers
//! (one flipped bit in each proof region, in the outer mask's sum and in its evaluation, a swapped
//! nullifier pair, a changed public amount, a changed pool root, a wrong VK) are each re-verified
//! and must be rejected.
//!
//! ```text
//! cargo run --release -p dreggference-wire --features std --example evm_fixtures -- <out_dir> [2] [12] [16] [b12] [b16]
//! cargo run --release -p dreggference-wire --features opcount --example evm_fixtures -- <out_dir> [2] [12] [16] [b12] [b16]
//! ```
//!
//! Files per `(circuit, tier)` (lower-case hex, no `0x`):
//! * `<circuit>_<tier>.proof.hex`: the `SLAB` proof bytes (format `PROOF_VERSION`);
//! * `<circuit>_<tier>.pubio.hex`: the batched public I/O section (`B = 1`: `num_pub u16 |
//!   (word_idx u16, value u64) * num_pub`), also inside the proof after the header;
//! * `<circuit>_<tier>.json`: digests, parameters, sizes, timings, verifier work counts;
//! * `<circuit>_<tier>.kat.json`: the crank state after every verifier step.
//!
//! `<circuit>.vk.hex` is written for the smoke circuit and `<circuit>.vk.bin` (raw bytes) for the
//! banked circuits; the flat
//! `Pool5JoinSplit` VK payloads are `encode_vk_payload(gunzip(artifacts/pool5_joinsplit_d{2,12,16}.wprg.gz), [], [])`
//! (`1.3`, `2.8` and `3.4 MB`), named in the JSON by path and Keccak-256 digest. A banked VK payload
//! is `encode_slbc_vk_payload(gunzip(artifacts/pool5_joinsplit_banked_d{d}.slbc.gz))`:
//! `[slbc_len u32][SLBC][SLIR]`.
//!
//! With `--features opcount` the JSON also carries `GF(2^64)` products / squarings and
//! `Ext3` products of the honest verification (counters are switched on only around it; the
//! verification time then includes the counting).

use std::fmt::Write as _;
use std::time::Instant;

use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf, DrgPool5Note, SparsePool5Tree};
use dreggference_wire::pool_spend::{quad_node_hash, QuadStep};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_banked_slbc, pool5_joinsplit_vk_in, Pool5JoinSplitForm, Pool5JoinSplitInput,
    Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
};
use dsig_solana_wire::keccak::{host_keccak256, Digest, HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::pcs::{BaseFoldParams, SolanaSecurityTier};
use dsig_solana_wire::prover::{
    encode_vk_payload, extend_slbc_witness, prove_solana_slab_with_tier, LeanWprgBuilder, ProvedSlab,
};
use dsig_solana_wire::field::EXT3_BYTES;
use dsig_solana_wire::slab::{verify_crank_step, EXT3_CRANK_FIELDS, PROOF_HEADER_BYTES, STEP_OUTER};
use dsig_solana_wire::wire::*;
use dsig_solana_wire::wprg::{LeanShiftOp, VkView};

const TIERS: [SolanaSecurityTier; 4] = [
    SolanaSecurityTier::Everyday80,
    SolanaSecurityTier::EvmUnique80,
    SolanaSecurityTier::EvmJohnson128,
    SolanaSecurityTier::EvmJohnson106,
];

/// Keccak-256 oracle counting calls and the `32`-byte words the EVM `KECCAK256` opcode charges.
#[derive(Default)]
struct CountingKeccak {
    calls: std::cell::Cell<u64>,
    words: std::cell::Cell<u64>,
}

impl CountingKeccak {
    fn note(&self, len: usize) {
        self.calls.set(self.calls.get() + 1);
        self.words.set(self.words.get() + len.div_ceil(32) as u64);
    }
}

impl Keccak256Oracle for CountingKeccak {
    fn keccak256(&self, data: &[u8]) -> Digest {
        self.note(data.len());
        HostKeccak256.keccak256(data)
    }
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest {
        self.note(slices.iter().map(|s| s.len()).sum());
        HostKeccak256.keccak256_slices(slices)
    }
}

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(2 * b.len());
    for x in b {
        write!(s, "{x:02x}").unwrap();
    }
    s
}

fn step_name(step: u8) -> &'static str {
    use dsig_solana_wire::slab::*;
    match step {
        STEP_OUTER => "STEP_OUTER",
        STEP_SHOUT_T => "STEP_SHOUT_T",
        STEP_SHOUT_GKR => "STEP_SHOUT_GKR",
        STEP_PUB_AND_INNER => "STEP_PUB_AND_INNER",
        STEP_WPRG_WEIGHTS => "STEP_WPRG_WEIGHTS",
        STEP_INNER_FINAL => "STEP_INNER_FINAL",
        STEP_RING_SWITCH => "STEP_RING_SWITCH",
        STEP_BF_SUMCHECK => "STEP_BF_SUMCHECK",
        STEP_BF_WFINAL => "STEP_BF_WFINAL",
        STEP_TREE0_LEAVES => "STEP_TREE0_LEAVES",
        STEP_TREE0_MERKLE => "STEP_TREE0_MERKLE",
        STEP_INNER_TREES => "STEP_INNER_TREES",
        STEP_FINAL_CHECK => "STEP_FINAL_CHECK",
        STEP_DONE => "STEP_DONE",
        STEP_OUTER_EQ => "STEP_OUTER_EQ",
        STEP_OUTER_CONST => "STEP_OUTER_CONST",
        STEP_INNER_EQ => "STEP_INNER_EQ",
        STEP_WEIGHT_FOLD => "STEP_WEIGHT_FOLD",
        STEP_SLIR_CONST => "STEP_SLIR_CONST",
        STEP_SLIR_WEIGHTS => "STEP_SLIR_WEIGHTS",
        _ => "STEP_UNKNOWN",
    }
}

/// Work done by one verifier phase (consecutive cranks with the same `STAGE_CRANK_STEP`).
#[derive(Default, Clone)]
struct PhaseWork {
    step: u8,
    cranks: u64,
    keccak_calls: u64,
    keccak_words: u64,
    gf64_mul: u64,
    gf64_square: u64,
    ext3_mul: u64,
}

#[cfg(feature = "opcount")]
fn ops() -> (u64, u64, u64) {
    dsig_solana_wire::field::opcount::snapshot()
}
#[cfg(not(feature = "opcount"))]
fn ops() -> (u64, u64, u64) {
    (0, 0, 0)
}

struct Verified {
    phases: Vec<PhaseWork>,
    /// `(step that just finished, proof cursor, named fields)` at every step transition.
    checkpoints: Vec<(u8, u8, u32, Vec<(&'static str, Vec<u8>)>)>,
    verify_ms: f64,
}

fn new_stage(vk: &VkView<'_>, vk_digest: &Digest, root: &Digest, tier: u8, proof: &[u8]) -> Vec<u8> {
    let payload_off = stage_payload_off_for_tier(tier).expect("known tier");
    let tail_len = vk.wprg.scratch_tail_bytes_for_tier(tier);
    let mut stage = vec![0u8; payload_off + proof.len() + tail_len];
    stage[0..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(vk_digest);
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(root);
    stage[STAGE_TIER] = tier;
    stage[STAGE_PHASE] = PHASE_FROZEN;
    stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(proof.len() as u32).to_le_bytes());
    stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&1u16.to_le_bytes());
    stage[STAGE_TAIL_LEN..STAGE_MERKLE_LVL].copy_from_slice(&(tail_len as u32).to_le_bytes());
    stage[payload_off..payload_off + proof.len()].copy_from_slice(proof);
    stage
}

/// Run the cranked verifier to completion; `Err((step, code))` names the step that refused.
fn crank(
    vk_payload: &[u8],
    vk_digest: &Digest,
    root: &Digest,
    tier: u8,
    proof: &[u8],
    record: bool,
) -> Result<Verified, (u8, u32)> {
    let vk = VkView::parse(vk_payload).ok_or((0, ERR_INVALID_VK))?;
    let mut stage = new_stage(&vk, vk_digest, root, tier, proof);
    let h = CountingKeccak::default();
    let mut phases: Vec<PhaseWork> = Vec::new();
    let mut checkpoints = Vec::new();
    #[cfg(feature = "opcount")]
    {
        dsig_solana_wire::field::opcount::reset();
        dsig_solana_wire::field::opcount::enable(record);
    }
    let t0 = Instant::now();
    let mut n = 0usize;
    loop {
        let step = stage[STAGE_CRANK_STEP];
        let (k0, w0, o0) = (h.calls.get(), h.words.get(), ops());
        let done = verify_crank_step(&h, &vk, &mut stage, 0).map_err(|e| (step, e))?;
        if record {
            let o1 = ops();
            if phases.last().map(|p| p.step) != Some(step) {
                phases.push(PhaseWork { step, ..Default::default() });
            }
            let p = phases.last_mut().unwrap();
            p.cranks += 1;
            p.keccak_calls += h.calls.get() - k0;
            p.keccak_words += h.words.get() - w0;
            p.gf64_mul += o1.0 - o0.0;
            p.gf64_square += o1.1 - o0.1;
            p.ext3_mul += o1.2 - o0.2;
            let next = stage[STAGE_CRANK_STEP];
            if next != step || done {
                let fields = EXT3_CRANK_FIELDS
                    .iter()
                    .map(|&(name, off, len)| (name, stage[off..off + len].to_vec()))
                    .collect();
                let cur = u32::from_le_bytes(stage[STAGE_PROOF_CURSOR..STAGE_PROOF_CURSOR + 4].try_into().unwrap());
                checkpoints.push((step, next, cur, fields));
            }
        }
        if done {
            break;
        }
        n += 1;
        assert!(n < 100_000, "verifier did not terminate");
    }
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    #[cfg(feature = "opcount")]
    dsig_solana_wire::field::opcount::enable(false);
    Ok(Verified { phases, checkpoints, verify_ms })
}

/// Stage-0 / inner Merkle node hashes per query bound, and openings layout (for the report).
fn shape_json(p: &BaseFoldParams) -> String {
    format!(
        "{{\"security_tier\":{},\"word_vars\":{},\"code_word_vars\":{},\"pad_vars\":{},\"log_inv_rate\":{},\"final_vars\":{},\"num_trees\":{},\"fold_schedule\":{:?},\"queries\":{},\"pow_bits\":{},\"d0\":{},\"stage0_leaves\":{},\"descriptor\":\"{}\"}}",
        p.security_tier,
        p.word_vars,
        p.code_word_vars,
        p.pad_vars,
        p.log_inv_rate,
        p.final_vars,
        p.num_trees,
        &p.fold_schedule[..p.num_trees],
        p.queries,
        p.pow_bits,
        p.d0(),
        p.stage0_leaves(),
        hex(&p.descriptor()),
    )
}

/// One bit flip inside every proof region a verifier phase consumes, located by the proof cursor
/// the honest verification recorded at each step transition, plus `root0`: `(name, offset)`. The
/// outer step's region opens with the outer mask's hypercube sum and closes with its evaluation at
/// the outer point; each gets a flip of its own beside the region's (which lands in a round).
fn tamper_points(v: &Verified, first: usize) -> Vec<(String, usize)> {
    let mut pts = vec![("root0".to_string(), 12usize)];
    let mut start = first;
    for (step, _, cur, _) in &v.checkpoints {
        let end = *cur as usize;
        if end > start {
            pts.push((format!("{}_bytes_{start}_{end}", step_name(*step)), start + (end - start) / 2));
            if *step == STEP_OUTER {
                pts.push((format!("STEP_OUTER_mask_sum_{start}"), start));
                pts.push((format!("STEP_OUTER_mask_eval_{}", end - EXT3_BYTES), end - 1));
            }
            start = end;
        }
    }
    pts
}

/// Replace public words in the proof's `pub_io` block and return `(proof, statements_root)` of
/// the forged statement, so the attack is a consistent claim of a different statement.
fn forge_pub(proof: &[u8], edits: &[(u16, u64)]) -> (Vec<u8>, Digest) {
    let mut p = proof.to_vec();
    let total = u16::from_le_bytes([p[10], p[11]]) as usize;
    let blk = PROOF_HEADER_BYTES;
    let num_pub = u16::from_le_bytes([p[blk], p[blk + 1]]) as usize;
    for &(widx, val) in edits {
        let slot = (0..num_pub)
            .find(|&k| u16::from_le_bytes([p[blk + 2 + 10 * k], p[blk + 3 + 10 * k]]) == widx)
            .expect("public word present");
        p[blk + 2 + 10 * slot + 2..blk + 2 + 10 * slot + 10].copy_from_slice(&val.to_le_bytes());
    }
    let blk_bytes = &p[blk..blk + total];
    let d = host_keccak256(blk_bytes);
    let mut root_buf = vec![1u8, 0u8];
    root_buf.extend_from_slice(&d);
    let root = host_keccak256(&root_buf);
    (p, root)
}

fn word_of(proof: &[u8], widx: u16) -> u64 {
    let blk = PROOF_HEADER_BYTES;
    let num_pub = u16::from_le_bytes([proof[blk], proof[blk + 1]]) as usize;
    for k in 0..num_pub {
        let at = blk + 2 + 10 * k;
        if u16::from_le_bytes([proof[at], proof[at + 1]]) == widx {
            return u64::from_le_bytes(proof[at + 2..at + 10].try_into().unwrap());
        }
    }
    panic!("public word {widx} absent");
}

struct Circuit {
    name: String,
    vk_payload: Vec<u8>,
    vk_digest: Digest,
    witness: Vec<u64>,
    pub_words: Vec<(u16, u64)>,
    vk_source: String,
    /// Public word indices: (nf0 first word, nf1 first word, withdraw amount, pool root first word).
    joinsplit_words: Option<(u16, u16, u16, u16)>,
    /// A different valid VK of the same tier family for the wrong-VK tamper.
    other_vk: Vec<u8>,
}

fn smoke_circuit() -> Circuit {
    let mut b = LeanWprgBuilder::new(2);
    let w2 = b.alloc_word();
    let _secret = b.alloc_word();
    b.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(1, LeanShiftOp::Id)], 0, vec![(w2, LeanShiftOp::Id)]);
    let (vk_payload, vk_digest) = encode_vk_payload(&b.encode(), &[], &[]);
    let mut b2 = LeanWprgBuilder::new(2);
    let v2 = b2.alloc_word();
    let _ = b2.alloc_word();
    b2.push_row(0, vec![(1, LeanShiftOp::Id)], 0, vec![(0, LeanShiftOp::Id)], 0, vec![(v2, LeanShiftOp::Id)]);
    b2.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(0, LeanShiftOp::Id)], 0, vec![(0, LeanShiftOp::Id)]);
    let (other_vk, _) = encode_vk_payload(&b2.encode(), &[], &[]);
    let (a, c) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_FFFF_0000_1111u64);
    Circuit {
        name: "smoke_and_row".into(),
        vk_payload,
        vk_digest,
        witness: vec![a, c, a & c, 0xDEAD_BEEF_0000_0001],
        pub_words: vec![(2, a & c)],
        vk_source: "smoke_and_row.vk.hex (WPRG v1: 4 words, 1 AND row w0 & w1 = w2, public w2)".into(),
        joinsplit_words: None,
        other_vk,
    }
}

/// Root and authentication paths of the two leaves `0` and `1` of a `depth`-deep 4-ary pool
/// tree holding only `cm0` and `cm1` (empty subtrees are the `[0; 32]`-leaf zero hashes). Built
/// directly so depths beyond the deployed tree (`d = 16`) need no `SparsePool5Tree`.
fn two_note_tree(depth: usize, cm0: [u8; 32], cm1: [u8; 32]) -> ([u8; 32], [Vec<QuadStep>; 2]) {
    let mut zero = [0u8; 32];
    let mut node = quad_node_hash(&[cm0, cm1, zero, zero]);
    let mut paths = [
        vec![QuadStep { position: 0, siblings: [cm1, zero, zero] }],
        vec![QuadStep { position: 1, siblings: [cm0, zero, zero] }],
    ];
    for _ in 1..depth {
        zero = quad_node_hash(&[zero; 4]);
        for p in &mut paths {
            p.push(QuadStep { position: 0, siblings: [zero; 3] });
        }
        node = quad_node_hash(&[node, zero, zero, zero]);
    }
    (node, paths)
}

fn joinsplit_circuit(depth: usize, form: Pool5JoinSplitForm) -> Circuit {
    let sk = [0x41u8; 32];
    let guard = [0x52u8; 32];
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let usdc = [0x07u8; 32];
    let n0 = DrgPool5Note::standard(usdc, 700, owner, [0x11; 24]);
    let n1 = DrgPool5Note::standard(usdc, 500, owner, [0x22; 24]);
    let (pool_root, [path0, path1]) = two_note_tree(depth, n0.commitment(), n1.commitment());
    if let Some(mut tree) = SparsePool5Tree::new(depth) {
        tree.insert(n0.commitment()).unwrap();
        tree.insert(n1.commitment()).unwrap();
        assert_eq!(tree.root(), pool_root, "two-note tree matches the SDK sparse tree");
        assert_eq!(tree.opening(0).unwrap().0, path0);
    }
    let input = |note: DrgPool5Note, idx: u64, path: Vec<QuadStep>, salt: u8| Pool5JoinSplitInput {
        is_dummy: false,
        sk_spend: sk,
        guardian_policy_root: guard,
        note,
        leaf_idx: idx,
        path,
        bus_salt: [salt; 32],
    };
    let wit = Pool5JoinSplitWitness {
        depth,
        pool_root,
        pool_scope: [0xAA; 32],
        tx_asset_id: usdc,
        inputs: [input(n0, 0, path0, 0xA1), input(n1, 1, path1, 0xA2)],
        out_note0: DrgPool5Note::standard(usdc, 1_000, owner, [0x33; 24]),
        out_note1: DrgPool5Note::standard(usdc, 100, owner, [0x44; 24]),
        relayer_terms: Pool5JoinSplitRelayerTerms {
            recipient: [0xDD; 32],
            relayer: [0xCC; 32],
            relayer_fee: 20,
            public_withdraw_amount: 80,
            target_chain_scope: [0xBB; 32],
            memo_hash: [0xEE; 32],
        },
    };
    let (stmt, _notes, trace) = wit.build_statement_and_trace_in(form).expect("valid joinsplit");
    let (vk_payload, vk_digest) = pool5_joinsplit_vk_in(depth, form).expect("embedded VK").clone();
    let other_vk = pool5_joinsplit_vk_in(if depth == 12 { 16 } else { 12 }, form).unwrap().0.clone();
    let pub_words = stmt.public_words().iter().enumerate().map(|(i, &w)| (i as u16, w)).collect();
    let (name, witness, vk_source) = match form {
        Pool5JoinSplitForm::Flat => (
            format!("pool5_joinsplit_d{depth}"),
            trace.to_vec(),
            format!(
                "encode_vk_payload(gunzip(dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_d{depth}.wprg.gz), [], [])"
            ),
        ),
        Pool5JoinSplitForm::Banked => (
            format!("pool5_joinsplit_banked_d{depth}"),
            extend_slbc_witness(pool5_joinsplit_banked_slbc(depth).unwrap(), &trace).expect("SLBC witness"),
            format!(
                "encode_slbc_vk_payload(gunzip(dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_banked_d{depth}.slbc.gz)) = pool5_joinsplit_banked_d{depth}.vk.bin"
            ),
        ),
    };
    Circuit {
        name,
        vk_payload,
        vk_digest,
        witness,
        pub_words,
        vk_source,
        // pool_root(0..4) | pool_scope(4..8) | nf0(8..12) | nf1(12..16) | cm_out0 | cm_out1 |
        // pub_asset(24..28) | public_withdraw_amount(28) | relayer_fee(29) | ...
        joinsplit_words: Some((8, 12, 28, 0)),
        other_vk,
    }
}

fn run(c: &Circuit, out_dir: &std::path::Path, summary: &mut String) {
    if c.name.starts_with("smoke") {
        std::fs::write(out_dir.join(format!("{}.vk.hex", c.name)), hex(&c.vk_payload)).unwrap();
    } else if c.name.contains("banked") {
        std::fs::write(out_dir.join(format!("{}.vk.bin", c.name)), &c.vk_payload).unwrap();
    }
    for tier in TIERS {
        let entropy = {
            let mut e = [0u8; 32];
            e[0] = tier.tag();
            e[1..].copy_from_slice(&host_keccak256(c.name.as_bytes())[..31]);
            e
        };
        let t0 = Instant::now();
        let proved: ProvedSlab = prove_solana_slab_with_tier(&c.vk_payload, &c.witness, &c.pub_words, tier, &entropy);
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(proved.vk_digest, c.vk_digest);
        let t = tier.tag();
        let proof = &proved.proof_bytes;
        let v = crank(&c.vk_payload, &c.vk_digest, &proved.statements_root, t, proof, true)
            .unwrap_or_else(|(s, e)| panic!("{} {}: honest proof rejected at {} (err {e})", c.name, tier.name(), step_name(s)));
        let vk = VkView::parse(&c.vk_payload).unwrap();
        let wv_total = vk.wprg.word_vars_for_tier(t);
        let params = BaseFoldParams::for_tier(tier, wv_total).unwrap();
        let pub_len = u16::from_le_bytes([proof[10], proof[11]]) as usize;
        let pub_io = &proof[PROOF_HEADER_BYTES..PROOF_HEADER_BYTES + pub_len];

        // Negative tests: each must be refused by the verifier.
        let mut rejections = Vec::new();
        assert_eq!(v.checkpoints.last().unwrap().2 as usize, proof.len(), "verifier consumed every proof byte");
        for (what, at) in tamper_points(&v, PROOF_HEADER_BYTES + pub_len) {
            let mut bad = proof.clone();
            bad[at] ^= 0x01;
            let r = crank(&c.vk_payload, &c.vk_digest, &proved.statements_root, t, &bad, false);
            let (s, e) = r.err().unwrap_or_else(|| panic!("{} {}: bit flip at {what} ({at}) accepted", c.name, tier.name()));
            rejections.push(format!("{{\"tamper\":\"bitflip_{what}\",\"offset\":{at},\"rejected_at\":\"{}\",\"err\":{e}}}", step_name(s)));
        }
        let mut statement_tampers: Vec<(&str, Vec<(u16, u64)>)> = Vec::new();
        if let Some((nf0, nf1, amt, root)) = c.joinsplit_words {
            let mut swap = Vec::new();
            for k in 0..4 {
                swap.push((nf0 + k, word_of(proof, nf1 + k)));
                swap.push((nf1 + k, word_of(proof, nf0 + k)));
            }
            statement_tampers.push(("nullifier_swap", swap));
            statement_tampers.push(("withdraw_amount_plus_1", vec![(amt, word_of(proof, amt).wrapping_add(1))]));
            statement_tampers.push(("pool_root_word0_xor_1", vec![(root, word_of(proof, root) ^ 1)]));
        } else {
            statement_tampers.push(("public_word_xor_1", vec![(2, word_of(proof, 2) ^ 1)]));
        }
        for (what, edits) in statement_tampers {
            let (bad, root) = forge_pub(proof, &edits);
            let r = crank(&c.vk_payload, &c.vk_digest, &root, t, &bad, false);
            let (s, e) = r.err().unwrap_or_else(|| panic!("{} {}: forged statement {what} accepted", c.name, tier.name()));
            rejections.push(format!("{{\"tamper\":\"{what}\",\"rejected_at\":\"{}\",\"err\":{e}}}", step_name(s)));
        }
        // Wrong VK: a different circuit's payload (and its digest) against this proof.
        let other_digest = host_keccak256(&c.other_vk);
        let r = crank(&c.other_vk, &other_digest, &proved.statements_root, t, proof, false);
        let (s, e) = r.err().unwrap_or_else(|| panic!("{} {}: wrong VK accepted", c.name, tier.name()));
        rejections.push(format!("{{\"tamper\":\"wrong_vk\",\"rejected_at\":\"{}\",\"err\":{e}}}", step_name(s)));
        // Right VK bytes, wrong pinned digest.
        let mut d = c.vk_digest;
        d[0] ^= 1;
        let (s, e) = crank(&c.vk_payload, &d, &proved.statements_root, t, proof, false)
            .err()
            .unwrap_or_else(|| panic!("{} {}: wrong vk_digest accepted", c.name, tier.name()));
        rejections.push(format!("{{\"tamper\":\"wrong_vk_digest\",\"rejected_at\":\"{}\",\"err\":{e}}}", step_name(s)));

        let base = format!("{}_{}", c.name, tier.name().to_ascii_lowercase());
        std::fs::write(out_dir.join(format!("{base}.proof.hex")), hex(proof)).unwrap();
        std::fs::write(out_dir.join(format!("{base}.pubio.hex")), hex(pub_io)).unwrap();

        let (mut kc, mut kw, mut gm, mut gs, mut em) = (0, 0, 0, 0, 0);
        let mut phase_json = Vec::new();
        for p in &v.phases {
            kc += p.keccak_calls;
            kw += p.keccak_words;
            gm += p.gf64_mul;
            gs += p.gf64_square;
            em += p.ext3_mul;
            phase_json.push(format!(
                "{{\"step\":\"{}\",\"cranks\":{},\"keccak_calls\":{},\"keccak_words\":{},\"gf64_mul\":{},\"gf64_square\":{},\"ext3_mul\":{}}}",
                step_name(p.step), p.cranks, p.keccak_calls, p.keccak_words, p.gf64_mul, p.gf64_square, p.ext3_mul
            ));
        }
        let counted = cfg!(feature = "opcount");
        let json = format!(
            "{{\n  \"circuit\":\"{}\",\n  \"tier\":\"{}\",\n  \"tier_tag\":{},\n  \"vk_digest\":\"{}\",\n  \"statements_root\":\"{}\",\n  \"batch_count\":1,\n  \"vk_source\":\"{}\",\n  \"vk_payload_bytes\":{},\n  \"proof_bytes\":{},\n  \"pub_io_bytes\":{},\n  \"num_words\":{},\n  \"params\":{},\n  \"prove_ms\":{:.1},\n  \"verify_ms\":{:.1},\n  \"op_counts_valid\":{},\n  \"keccak_calls\":{},\n  \"keccak_words\":{},\n  \"gf64_mul\":{},\n  \"gf64_square\":{},\n  \"ext3_mul\":{},\n  \"phases\":[\n    {}\n  ],\n  \"rejections\":[\n    {}\n  ]\n}}\n",
            c.name, tier.name(), t, hex(&c.vk_digest), hex(&proved.statements_root), c.vk_source,
            c.vk_payload.len(), proof.len(), pub_io.len(), c.witness.len(), shape_json(&params),
            prove_ms, v.verify_ms, counted, kc, kw, gm, gs, em,
            phase_json.join(",\n    "), rejections.join(",\n    ")
        );
        std::fs::write(out_dir.join(format!("{base}.json")), &json).unwrap();

        let mut kat = String::from("{\n  \"field_encoding\":\"Ext3 = 24 B little-endian limbs (c0 | c1 | c2), GF(2^64) Wiedemann tower basis; transcript = state[32] | counter u32 LE\",\n  \"checkpoints\":[\n");
        for (i, (step, next, cur, fields)) in v.checkpoints.iter().enumerate() {
            let fs: Vec<String> = fields.iter().map(|(n, b)| format!("\"{n}\":\"{}\"", hex(b))).collect();
            write!(
                kat,
                "    {{\"after\":\"{}\",\"next\":\"{}\",\"proof_cursor\":{},{}}}{}\n",
                step_name(*step), step_name(*next), cur, fs.join(","),
                if i + 1 < v.checkpoints.len() { "," } else { "" }
            )
            .unwrap();
        }
        kat.push_str("  ]\n}\n");
        std::fs::write(out_dir.join(format!("{base}.kat.json")), kat).unwrap();

        writeln!(
            summary,
            "| {} | {} | {} | {} | {:.1} | {:.1} | {} | {} | {} | {} | {} |",
            c.name, tier.name(), params.queries, proof.len(), prove_ms, v.verify_ms, kc, kw,
            if counted { gm.to_string() } else { "-".into() },
            if counted { em.to_string() } else { "-".into() },
            rejections.len()
        )
        .unwrap();
        eprintln!(
            "{} {}: proof {} B, prove {:.1} ms, verify {:.1} ms, keccak {kc} calls / {kw} words, {} tampers rejected",
            c.name, tier.name(), proof.len(), prove_ms, v.verify_ms, rejections.len()
        );
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let out_dir =
        std::path::PathBuf::from(args.next().expect("usage: evm_fixtures <out_dir> [2] [12] [16] [b12] [b16]"));
    let circuits: Vec<(usize, Pool5JoinSplitForm)> = args
        .map(|a| match a.strip_prefix('b') {
            Some(d) => (d.parse().expect("depth"), Pool5JoinSplitForm::Banked),
            None => (a.parse().expect("depth"), Pool5JoinSplitForm::Flat),
        })
        .collect();
    std::fs::create_dir_all(&out_dir).unwrap();
    let mut summary = String::from(
        "| circuit | tier | queries | proof B | prove ms | verify ms | keccak calls | keccak words | gf64 mul | ext3 mul | tampers rejected |\n|---|---|---|---|---|---|---|---|---|---|---|\n",
    );
    run(&smoke_circuit(), &out_dir, &mut summary);
    for (d, form) in circuits {
        run(&joinsplit_circuit(d, form), &out_dir, &mut summary);
    }
    std::fs::write(out_dir.join("SUMMARY.md"), &summary).unwrap();
    print!("{summary}");
}
