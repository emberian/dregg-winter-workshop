//! What it costs a verifier to know a slab circuit's key by a commitment instead of holding it.
//!
//! The key a slab verifier reads is the weight of the circuit's AND rows at its point (`r` over
//! rows, `rho` over table bits). Written per term `k` of the unrolled rows,
//! `W(r, rho) = sum_k alpha_side(k) eq(r_row, row_k) eq(rho_word, word_k) K_op_k(r_bit, rho_bit)`
//! plus the constants (Lean `Dsig.Compiler.SlabKey.committed_child`): a sparse table of `N`
//! entries `(row, side, word, op)` and a constant per row side. These measurements price that
//! table against the circuits the EVM lane emits (the Uniswap v3 swap frame of block 26651203
//! first, then every `.slbc` / `.slcl` under `dreggference/crates/dreggference-sdk/artifacts/evm`,
//! or `KEYCOST_EVM_DIR`); nothing here changes a prover or a verifier.
//!
//! * `key_table_spread`: per circuit, the table's size (one line each).
//! * `key_held_by_verifier`: the verifier of the Uniswap frame today: load, plan, the key's
//!   weight at a random point, and `verify_slab_circuit` split by coprocessor.
//! * `key_committed_opening`: the table packed one entry per 64-bit word (row index, side, word
//!   index and op index side by side, then the constants as `3 rows` dense words), committed
//!   with the transparent `BinPcs` at `Everyday80`'s chain rows (the EVM verifier reads the key),
//!   one opening; then `k` separately committed tables in one `pcs::forest` opening.
//! * `key_book_opening`: `k` tables in ONE commitment (a book), opened once with one claim per
//!   table at the common point (`KEYCOST_BOOK=64,640` by default).
//! * `key_lookup_cost`: the prover's lookups with the crate's own argument ([`PointerLinkCo`] on an indexed arena): `N`
//!   reads into a table of `2^13` and into one of `2^8`, and the degree-3 sum-check over `N`.
//!
//! Run on persvati, one thread under `bench-mode exec --cpu 1` and again at `DSIG_THREADS=16`:
//! `cargo test --release -p dsig-slab --test key_table_cost -- --ignored --nocapture --test-threads=1`.
//! Each line starts `KEYCOST`; times are the least of `KEYCOST_REPS` runs (default 3).

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Instant;

use dsig_binfield::pcs::{self, forest};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinPcsParams, BinProverState, BinTarget, BinTranscript, BinZkProfile, Destination, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{CallCo, CallProof};
use dsig_slab::word_ops::WordSystem;
use dsig_slab::zk::ZkSlabVerifier;
use dsig_slab::{
    Layout, LoadedSlabCircuit, PublicMatrixOracle, SLAB_CIRCUIT_TRANSCRIPT_TAG, LinkHost, LinkPort, LinkTarget, PointerLinkCo,
    SlabProver, SlabVerifier, WordSystemConstOracle, WordSystemWiringOracle, prove_slab_circuit,
    verify_slab_circuit,
};

const UNISWAP: &str = "path_15_0x88e6a0c2";
const CONTEXT: &[u8] = b"evm-uniswap-v3-swap";
const OPEN_TAG: &[u8] = b"keycost/opening";

fn evm_dir() -> PathBuf {
    std::env::var_os("KEYCOST_EVM_DIR").map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../dreggference/crates/dreggference-sdk/artifacts/evm")
    })
}

fn reps() -> usize {
    std::env::var("KEYCOST_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3)
}

fn threads() -> String {
    std::env::var("DSIG_THREADS").unwrap_or_else(|_| "default".into())
}

/// Least wall time in ms over `reps` runs, and the last result.
fn least<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut best = f64::INFINITY;
    let mut out = None;
    for _ in 0..reps.max(1) {
        let t = Instant::now();
        let v = f();
        best = best.min(t.elapsed().as_secs_f64() * 1e3);
        out = Some(v);
    }
    (best, out.expect("one run"))
}

fn ceil_log2(n: usize) -> usize {
    n.max(1).next_power_of_two().trailing_zeros() as usize
}

fn rand_ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn rand_point(rng: &mut XofRng, n: usize) -> Vec<BinExt> {
    (0..n).map(|_| rand_ext(rng)).collect()
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect()
}

fn load(path: &std::path::Path) -> LoadedSlabCircuit {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    match path.extension().and_then(|e| e.to_str()) {
        Some("slbc") => LoadedSlabCircuit::from_slbc_bytes(&bytes),
        _ => LoadedSlabCircuit::from_slcl_bytes(&bytes),
    }
    .unwrap_or_else(|e| panic!("{}: {e:?}", path.display()))
}

fn uniswap() -> (Vec<u8>, Vec<u64>, Vec<u64>) {
    let dir = evm_dir();
    let read = |ext: &str| {
        let p = dir.join(format!("{UNISWAP}.{ext}"));
        std::fs::read(&p).unwrap_or_else(|e| panic!("{} (run scripts/emit-all dregg/evm-path): {e}", p.display()))
    };
    (read("slbc"), le_words(&read("pub")), le_words(&read("wit")))
}

/// The key's sparse term table: the unrolled AND rows' `(row, side, word, op)` entries.
struct KeyTable {
    rows: usize,
    words: usize,
    /// Every term, in row order: `(row, side, word, packed op)`.
    terms: Vec<(u32, u8, u32, u32)>,
    max_per_row: usize,
    ops: Vec<u32>,
    nonzero_consts: usize,
    consts: Vec<[u64; 3]>,
}

impl KeyTable {
    fn of(sys: &WordSystem) -> Self {
        let flat = sys.unrolled();
        let rows = flat.flat_num_rows();
        let mut terms = Vec::with_capacity(flat.num_terms());
        let mut max_per_row = 0;
        let mut ops = BTreeSet::new();
        let mut nonzero_consts = 0;
        for i in 0..rows {
            let mut per_row = 0;
            for s in 0..3 {
                for t in flat.row_terms(i, s) {
                    terms.push((i as u32, s as u8, t.word_idx, t.op));
                    ops.insert(t.op);
                    per_row += 1;
                }
                nonzero_consts += usize::from(flat.consts[i][s] != 0);
            }
            max_per_row = max_per_row.max(per_row);
        }
        KeyTable {
            rows,
            words: flat.word_count,
            terms,
            max_per_row,
            ops: ops.into_iter().collect(),
            nonzero_consts,
            consts: flat.consts.clone(),
        }
    }

    fn n(&self) -> usize {
        self.terms.len()
    }

    /// Bits of the row index, word index and op index of one packed entry (side: 2 bits).
    fn field_bits(&self) -> (usize, usize, usize) {
        (ceil_log2(self.rows), ceil_log2(self.words), ceil_log2(self.ops.len()))
    }

    /// One 64-bit word per entry, `row | side << rb | word << (rb + 2) | op << (rb + 2 + wb)`,
    /// then the constants as `3 rows` dense words, zero-padded to a power of two (at least the
    /// smallest `BinPcs` row, `2^13` bits).
    fn packed(&self) -> Vec<u64> {
        let (rb, wb, ob) = self.field_bits();
        assert!(rb + 2 + wb + ob <= 64, "an entry fits one word: {rb} + 2 + {wb} + {ob}");
        let mut out = Vec::with_capacity(self.n() + 3 * self.rows);
        for &(row, side, word, op) in &self.terms {
            let oi = self.ops.binary_search(&op).expect("listed op") as u64;
            out.push(row as u64 | (side as u64) << rb | (word as u64) << (rb + 2) | oi << (rb + 2 + wb));
        }
        out.extend(self.consts.iter().flatten());
        let len = out.len().next_power_of_two().max(1 << 7);
        out.resize(len, 0);
        out
    }
}

#[test]
#[ignore = "measurement"]
fn key_table_spread() {
    let mut paths: Vec<PathBuf> = std::fs::read_dir(evm_dir())
        .expect("artifacts/evm (run scripts/emit-all)")
        .map(|e| e.expect("entry").path())
        .filter(|p| matches!(p.extension().and_then(|e| e.to_str()), Some("slbc" | "slcl")))
        .collect();
    paths.sort();
    assert!(paths.iter().any(|p| p.file_stem().and_then(|s| s.to_str()) == Some(UNISWAP)), "the Uniswap frame is emitted");
    let (mut all_rows, mut all_n) = (0usize, 0usize);
    for path in &paths {
        let shipped = std::fs::metadata(path).expect("size").len();
        let c = load(path);
        let kt = KeyTable::of(c.word_system());
        let plan = c.build_plan(&vec![0; c.pub_io_len()]).expect("plan");
        let mul_rows: usize = plan.mul_cos.iter().map(|m| m.rows()).sum();
        let mul_row_words: BTreeSet<usize> = plan.mul_cos.iter().flat_map(|m| m.shapes().map(|s| s.row_words())).collect();
        let w = &plan.wiring;
        let wiring = w.equal.len()
            + w.fixed.len()
            + w.word_copies.len()
            + w.fixed_words.len()
            + w.subword_copies.len()
            + w.subword_fixed.len()
            + w.strided_copies.iter().map(|s| s.count).sum::<usize>()
            + w.strided_zeros.iter().map(|s| s.count).sum::<usize>()
            + w.fixed_word_slices.iter().map(|s| s.values.len()).sum::<usize>();
        let (rb, wb, ob) = kt.field_bits();
        all_rows += kt.rows;
        all_n += kt.n();
        eprintln!(
            "KEYCOST table {} | rows {} words {} | N {} terms, per row mean {:.2} max {} | {} distinct ShiftOps | {} nonzero constants of {} | mul rows {} (row words {:?}) | wiring entries {} | shout cos {} arx cos {} call cos {} | entry bits row {rb} side 2 word {wb} op {ob} | shipped {} B, {:.1} B/row",
            path.file_name().and_then(|s| s.to_str()).unwrap_or("?"),
            kt.rows,
            kt.words,
            kt.n(),
            kt.n() as f64 / kt.rows.max(1) as f64,
            kt.max_per_row,
            kt.ops.len(),
            kt.nonzero_consts,
            3 * kt.rows,
            mul_rows,
            mul_row_words,
            wiring,
            plan.shout_cos.len(),
            plan.arx_cos.len(),
            plan.call_cos.len(),
            shipped,
            shipped as f64 / kt.rows.max(1) as f64,
        );
    }
    let per_row = all_n as f64 / all_rows.max(1) as f64;
    eprintln!(
        "KEYCOST table all {} circuits | rows {all_rows} N {all_n} | N/row {per_row:.2} | at 2.13M rows a block: N {:.2}M",
        paths.len(),
        per_row * 2.13
    );
}

#[test]
#[ignore = "measurement"]
fn key_held_by_verifier() {
    let reps = reps();
    let (slbc, pub_io, witness) = uniswap();
    let profile = BinZkProfile::Everyday80;
    let (load_ms, circuit) = least(reps, || LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("loads"));
    let (plan_ms, _) = least(reps, || circuit.build_plan(&pub_io).expect("plan").layout.words());
    let sys = circuit.word_system();
    let mut rng = XofRng::from_seed([0x4b; 32]);
    let (and_id_ms, and_oracle) = least(reps, || WordSystemWiringOracle::new(sys));
    let (const_id_ms, const_oracle) = least(reps, || WordSystemConstOracle::new(sys));
    let pt = rand_point(&mut rng, and_oracle.num_vars());
    let (and_eval_ms, _) = least(reps, || and_oracle.eval(&pt));
    let cpt = rand_point(&mut rng, const_oracle.num_vars());
    let (const_eval_ms, _) = least(reps, || const_oracle.eval(&cpt));
    eprintln!(
        "KEYCOST held uniswap threads {} | SLBC {} B | load {load_ms:.2} ms | build_plan {plan_ms:.2} ms | AND weight at a point {and_eval_ms:.3} ms (matrix digest {and_id_ms:.2} ms) | constants at a point {const_eval_ms:.3} ms (digest {const_id_ms:.2} ms)",
        threads(),
        slbc.len()
    );

    let (prove_ms, proof) = least(1, || {
        prove_slab_circuit(&circuit, &pub_io, &witness, CONTEXT, profile, dsig_binfield::Destination::Chain, &mut XofRng::from_seed([0x5b; 32])).expect("prove")
    });
    let (verify_ms, ()) =
        least(reps, || verify_slab_circuit(&circuit, &pub_io, CONTEXT, profile, dsig_binfield::Destination::Chain, &proof).expect("verify"));

    // `verify_slab_circuit`, step by step, timed.
    let mut best = [f64::INFINITY; 8];
    for _ in 0..reps.max(1) {
        let mut lap = Instant::now();
        let mut split = [0f64; 8];
        let mut mark = |i: usize, lap: &mut Instant| {
            split[i] = lap.elapsed().as_secs_f64() * 1e3;
            *lap = Instant::now();
        };
        let plan = circuit.build_plan(&pub_io).expect("plan");
        let statement = circuit.statement_bytes(&pub_io, CONTEXT);
        mark(0, &mut lap);
        let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
        let mut v = ZkSlabVerifier::new_for_opening(plan.layout.clone(), &plan.shapes(), &proof.opening, &statement, profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain), &mut t)
            .expect("verifier");
        mark(1, &mut lap);
        v.run_hidden(&plan.word_co, &proof.and_proof, &mut t).expect("AND rows");
        mark(2, &mut lap);
        for (co, p) in plan.mul_cos.iter().zip(&proof.mul_proofs) {
            v.run_hidden(co, p, &mut t).expect("multiplier rows");
        }
        mark(3, &mut lap);
        for (co, p) in plan.shout_cos.iter().zip(&proof.shout_proofs) {
            v.run_hidden(co, p, &mut t).expect("lookups");
        }
        for (co, p) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
            v.run_hidden(co, p, &mut t).expect("arx");
        }
        for (co, p) in plan.call_cos.iter().zip(&proof.call_proofs) {
            match (co, p) {
                (CallCo::KeccakF(k), CallProof::KeccakF(p)) => v.run_hidden(k, p, &mut t).expect("keccak"),
                (CallCo::Mem(m), CallProof::Mem(p)) => v.run_hidden(m, p, &mut t).expect("memory"),
                _ => panic!("a call proof of another coprocessor"),
            };
        }
        mark(4, &mut lap);
        v.run_hidden(&plan.wiring, &proof.wiring_proof, &mut t).expect("wiring");
        mark(5, &mut lap);
        v.finish_slab(&proof.opening, &mut t).expect("opening");
        mark(6, &mut lap);
        split[7] = split[..7].iter().sum();
        if split[7] < best[7] {
            best = split;
        }
    }
    eprintln!(
        "KEYCOST held uniswap threads {} | rows {} words {} | proof {} B | prove {prove_ms:.1} ms | verify {verify_ms:.2} ms = plan+statement {:.2} + opening setup {:.2} + AND rows {:.2} + mul rows {:.2} + lookups/arx/calls {:.2} + wiring {:.2} + opening check {:.2} (sum {:.2})",
        threads(),
        sys.num_rows(),
        circuit.num_words(),
        proof.byte_len(),
        best[0],
        best[1],
        best[2],
        best[3],
        best[4],
        best[5],
        best[6],
        best[7],
    );
}

fn params_for(words: usize) -> BinPcsParams {
    BinPcsParams::for_destination(words.trailing_zeros() as usize + 6, BinTarget::Everyday80, Destination::Chain).expect("an Everyday80 row")
}

/// `k` tables in one forest opening at the common point `z`: (open ms, verify ms, bytes).
fn forest_cost(
    params: &BinPcsParams,
    comm: &pcs::BinCommitment,
    state: &BinProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    k: usize,
    reps: usize,
) -> (f64, f64, usize) {
    let states: Vec<&BinProverState> = vec![state; k];
    let all: Vec<&forest::Claims> = vec![claims; k];
    let roots = vec![comm.clone(); k];
    let (open_ms, proof) =
        least(1, || forest::open(params, &states, &all, false, &mut BinTranscript::new(OPEN_TAG)).expect("forest open"));
    let (verify_ms, ()) = least(reps, || {
        forest::verify(params, &roots, &all, &proof, false, &mut BinTranscript::new(OPEN_TAG)).expect("forest verify")
    });
    (open_ms, verify_ms, proof.to_bytes().len())
}

#[test]
#[ignore = "measurement"]
fn key_committed_opening() {
    let reps = reps();
    let (slbc, _, _) = uniswap();
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("loads");
    let kt = KeyTable::of(circuit.word_system());
    let (pack_ms, words) = least(reps, || kt.packed());
    let params = params_for(words.len());
    let (rb, wb, ob) = kt.field_bits();
    let (commit_ms, (comm, state)) = least(reps, || pcs::commit(&params, &words));
    let mut rng = XofRng::from_seed([0x31; 32]);
    let z = rand_point(&mut rng, params.bit_vars);
    let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
    let (open_ms, proof) =
        least(reps, || pcs::open(&params, &state, &claims, &mut BinTranscript::new(OPEN_TAG)).expect("open"));
    let (verify_ms, ()) =
        least(reps, || pcs::verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(OPEN_TAG)).expect("verify"));
    eprintln!(
        "KEYCOST committed uniswap threads {} | N {} + {} constant words, entry = row {rb} | side 2 | word {wb} | op {ob} bits, {} words = 2^{} bits | params rate 1/{} folds {:?} final {} pow {} queries {} | pack {pack_ms:.2} ms | commit {commit_ms:.2} ms | open {open_ms:.2} ms | verify {verify_ms:.3} ms | opening {} B",
        threads(),
        kt.n(),
        3 * kt.rows,
        words.len(),
        params.bit_vars,
        1 << params.log_inv_rate,
        params.fold_schedule,
        params.final_vars,
        params.pow_bits,
        params.queries,
        proof.to_bytes().len(),
    );

    // `k` separate commitments in one shared opening (`pcs::forest`, power of two, 2 ..= 256
    // tables): the same table under `k` roots.
    let mut at = std::collections::BTreeMap::new();
    for k in [2usize, 8, 64, 128, 256] {
        let (o, v, b) = forest_cost(&params, &comm, &state, &claims, k, reps);
        at.insert(k, (o, v, b));
        eprintln!(
            "KEYCOST forest k {k} threads {} | open {o:.1} ms | verify {v:.2} ms ({:.3} ms/table) | {b} B ({:.0} B/table)",
            threads(),
            v / k as f64,
            b as f64 / k as f64
        );
    }
    let (o2, v2, b2) = at[&256];
    let (o1, v1, b1) = at[&128];
    eprintln!(
        "KEYCOST forest k 640 = 256 + 256 + 128 (forest::MAX_TABLES = {}) threads {} | open {:.1} ms | verify {:.2} ms | {} B",
        forest::MAX_TABLES,
        threads(),
        2.0 * o2 + o1,
        2.0 * v2 + v1,
        2 * b2 + b1
    );
}

#[test]
#[ignore = "measurement"]
fn key_book_opening() {
    let reps = reps();
    let (slbc, _, _) = uniswap();
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("loads");
    let kt = KeyTable::of(circuit.word_system());
    let table = kt.packed();
    let tv = table.len().trailing_zeros() as usize + 6;
    let mut rng = XofRng::from_seed([0x32; 32]);
    let z = rand_point(&mut rng, tv);
    let v = mle_eval_bits(&table, &z);
    let books: Vec<usize> = std::env::var("KEYCOST_BOOK")
        .unwrap_or_else(|_| "64,640".into())
        .split(',')
        .map(|s| s.trim().parse().expect("a count"))
        .collect();
    for k in books {
        let slots = k.next_power_of_two();
        let mut words = vec![0u64; slots * table.len()];
        for i in 0..k {
            words[i * table.len()..(i + 1) * table.len()].copy_from_slice(&table);
        }
        let params = params_for(words.len());
        let (commit_ms, (comm, state)) = least(1, || pcs::commit(&params, &words));
        drop(words);
        // Table `i` at the common point: `(z, bits of i)`.
        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
            .map(|i| {
                let mut p = z.clone();
                p.extend((0..slots.trailing_zeros()).map(|b| if (i >> b) & 1 == 1 { BinExt::ONE } else { BinExt::ZERO }));
                (p, v)
            })
            .collect();
        let (open_ms, proof) =
            least(1, || pcs::open(&params, &state, &claims, &mut BinTranscript::new(OPEN_TAG)).expect("book open"));
        // The same values as ONE claim: the book at `(z, r_idx)` for a random index point is
        // `sum_i eq(r_idx, i) v_i`, which a receiver forms from the `k` values it already has.
        let r_idx = rand_point(&mut rng, slots.trailing_zeros() as usize);
        let eq_idx = dsig_binfield::poly::eq_table(&r_idx);
        let one_value = eq_idx[..k].iter().fold(BinExt::ZERO, |acc, &e| acc ^ (e * v));
        let mut one_point = z.clone();
        one_point.extend_from_slice(&r_idx);
        let one = vec![(one_point, one_value)];
        let (open1_ms, proof1) =
            least(1, || pcs::open(&params, &state, &one, &mut BinTranscript::new(OPEN_TAG)).expect("book open, one claim"));
        drop(state);
        let (verify_ms, ()) = least(reps, || {
            pcs::verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(OPEN_TAG)).expect("book verify")
        });
        let (verify1_ms, ()) = least(reps, || {
            pcs::verify(&params, &comm, &one, &proof1, &mut BinTranscript::new(OPEN_TAG)).expect("book verify, one claim")
        });
        eprintln!(
            "KEYCOST book k {k} threads {} | {slots} slots of 2^{tv} bits = 2^{} bits | rate 1/{} queries {} | commit {commit_ms:.0} ms | open ({k} claims) {open_ms:.0} ms | verify {verify_ms:.2} ms | {} B | one claim at (z, r_idx): open {open1_ms:.0} ms | verify {verify1_ms:.2} ms | {} B",
            threads(),
            params.bit_vars,
            1 << params.log_inv_rate,
            params.queries,
            proof.to_bytes().len(),
            proof1.to_bytes().len()
        );
    }
}

/// `2^log_n` reads into an arena of `2^log_k` 64-bit entries with an indexed [`PointerLinkCo`]
/// (one host lane per read: `en`, address, value), transparent: (commit ms, prove ms including
/// commit and opening, verify ms, proof + opening bytes).
fn shout_cost(log_k: usize, log_n: usize, reps: usize) -> (f64, f64, f64, usize) {
    let stride_vars = 8;
    let layout = Layout::new(&[("arena", log_k + 6), ("host", log_n + stride_vars), ("ptr", log_n + 6)]).expect("layout");
    let id = |n: &str| layout.id(n).expect("segment");
    let host = LinkHost { seg: id("host"), lane_vars: log_n, stride_vars, ptr_seg: id("ptr"), ports: vec![LinkPort::indexed(0, 1, 2)] };
    let co = PointerLinkCo::new(&layout, LinkTarget::words(id("arena"), log_k), vec![host]).expect("co");
    let mut rng = XofRng::from_seed([log_k as u8; 32]);
    let arena: Vec<u64> = (0..1usize << log_k).map(|_| rng.next_u64()).collect();
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(id("arena"))].copy_from_slice(&arena);
    let (h0, lw) = (layout.word_range(id("host")).start, 1usize << (stride_vars - 6));
    for u in 0..1usize << log_n {
        let a = (rng.next_u64() as usize) & ((1 << log_k) - 1);
        words[h0 + u * lw..h0 + u * lw + 3].copy_from_slice(&[1, a as u64, arena[a]]);
    }
    co.fill_pointers(&layout, &mut words);
    let (commit_ms, _) = least(reps, || {
        SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"keycost", &mut BinTranscript::new(OPEN_TAG))
            .expect("commit")
            .commitment()
            .clone()
    });
    let (prove_ms, (proof, opening)) = least(reps, || {
        let mut t = BinTranscript::new(OPEN_TAG);
        let mut p =
            SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"keycost", &mut t).expect("commit");
        let proof = p.run(&co, &mut XofRng::from_seed([3; 32]), &mut t).expect("reads");
        (proof, p.open(&mut t).expect("open"))
    });
    let (verify_ms, ()) = least(reps, || {
        let mut t = BinTranscript::new(OPEN_TAG);
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"keycost", &mut t)
            .expect("verifier");
        v.run(&co, &proof, &mut t).expect("reads");
        v.finish(&opening, &mut t).expect("opening");
    });
    (commit_ms, prove_ms, verify_ms, proof.byte_len() + opening.byte_len())
}

#[test]
#[ignore = "measurement"]
fn key_lookup_cost() {
    let reps = reps();
    let (slbc, _, _) = uniswap();
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("loads");
    let kt = KeyTable::of(circuit.word_system());
    let log_n = ceil_log2(kt.n());
    for log_k in [13usize, 8] {
        let (c, p, v, b) = shout_cost(log_k, log_n, reps);
        eprintln!(
            "KEYCOST shout threads {} | 2^{log_n} reads (N {}) into 2^{log_k} entries, indexed pointer link, 64-bit values | commit {c:.1} ms | prove (commit+reads+open) {p:.1} ms | verify {v:.2} ms | {b} B",
            threads(),
            kt.n()
        );
    }
    // The sum-check over the entries: three factors of `2^log_n` (`alpha_side eq(r_row, .)`,
    // `eq(rho_word, .)`, `K_op`), degree 3.
    let mut rng = XofRng::from_seed([0x33; 32]);
    let factors: Vec<Vec<BinExt>> = (0..3).map(|_| (0..1usize << log_n).map(|_| rand_ext(&mut rng)).collect()).collect();
    let (sc_ms, _) = least(reps, || {
        dsig_field::sumcheck::prove_product_with(factors.clone(), |msg: &[BinExt]| msg[0] * msg[1] ^ BinExt::ONE)
    });
    eprintln!(
        "KEYCOST sumcheck threads {} | 3 factors of 2^{log_n}, degree 3 | prove {sc_ms:.2} ms (includes cloning the factors) | {} B",
        threads(),
        log_n * 3 * dsig_binfield::BIN_EXT_BYTES
    );
}
