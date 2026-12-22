//! Native hiding proof of the depth-16 EVM JoinSplit relation.
//! The EVM vault cannot consume this binary-field proof directly.
use crate::pool5_joinsplit_evm::{
    pool5_js_evm_ports, pool5_js_evm_quarter_ports, POOL5_JS_EVM_QUARTER_WORDS, Pool5JoinSplitEvmPublic as Public, Pool5JoinSplitEvmWitness as Witness, POOL5_JS_EVM_PORT_WORDS,
};
use dsig_binfield::BinPcsParams;
use dsig_binfield::{
    wire::{Reader, Writer},
    BinTranscript, BinZkProfile,
};
use dsig_field::{keccak::keccak256, rng::XofRng};
use dsig_slab::{
    hidden::{Coprocessor, HiddenProof},
    keccak_in_place::{CheckpointPort, QuarterPort, KeccakInPlaceCo, KeccakInPlaceProof, PermHost, PermPort},
    slab_circuit::{LoadedSlabCircuit, SlabCircuitPlan},
    wiring::WiringProof,
    word_ops::WordAndProof,
    zk::{PlanChoice, ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening},
    SegId,
};
use zeroize::Zeroizing;

/// Everyday80 is the demo default. Fast, Small and Quarter pin Standard128.
#[derive(Clone, Copy, Debug, Default)]
pub enum Schedule {
    Fast,
    Small,
    /// Same opening as Small, with six-round permutation checkpoints.
    Quarter,
    #[default]
    QuarterEveryday,
}

impl Schedule {
    fn profile(self) -> BinZkProfile {
        if matches!(self, Self::QuarterEveryday) { BinZkProfile::Everyday80 } else { PROFILE }
    }

    fn tag(self) -> &'static [u8] {
        match self {
            Self::Fast | Self::Small => b"JSPF",
            Self::Quarter => b"JSPQ",
            Self::QuarterEveryday => b"JSPE",
        }
    }

    fn params(self) -> Option<BinPcsParams> {
        match self {
            Self::Fast => None,
            Self::Small | Self::Quarter | Self::QuarterEveryday => Some(
                BinPcsParams::new_with_schedule(20, 9, vec![6], 8, dsig_slab::zk::uniform_target(self.profile()), 18)
                    .expect("pinned PCS schedule"),
            ),
        }
    }

    fn wire(self) -> dsig_binfield::pcs::FiberWire {
        match self {
            Self::Fast => dsig_binfield::pcs::FiberWire::Full,
            Self::Small | Self::Quarter | Self::QuarterEveryday => dsig_binfield::pcs::FiberWire::Reduced,
        }
    }

    fn domain(self) -> &'static [u8] {
        match self {
            Self::Fast => DOMAIN,
            Self::Small => b"DRGPOOL5/EVM/PORTS/d16/small/v1",
            Self::Quarter => b"DRGPOOL5/EVM/PORTS/d16/quarter/v1",
            Self::QuarterEveryday => b"DRGPOOL5/EVM/PORTS/d16/quarter/everyday/v1",
        }
    }
}

const DOMAIN: &[u8] = b"DRGPOOL5/EVM/PORTS/d16/v1";
const PROFILE: BinZkProfile = BinZkProfile::Standard128;

struct Relation {
    circuit: LoadedSlabCircuit,
    ports: Vec<QuarterPort>,
    quarter: bool,
    digest: [u8; 32],
}

impl Relation {
    // Verifier-owned Lean artifact. No port addresses come from the proof.
    fn load(schedule: Schedule) -> Self {
        let quarter = matches!(schedule, Schedule::Quarter | Schedule::QuarterEveryday);
        let (raw, magic, words) = if quarter {
            (pool5_js_evm_quarter_ports(), b"JSP2", POOL5_JS_EVM_QUARTER_WORDS)
        } else {
            (pool5_js_evm_ports(), b"JSP1", POOL5_JS_EVM_PORT_WORDS)
        };
        let mut bytes = raw.strip_prefix(magic).expect("Lean port version");
        let mut state = || -> [usize; 25] {
            std::array::from_fn(|_| {
                let (index, rest) = bytes.split_at(4);
                bytes = rest;
                let word = u32::from_le_bytes(index.try_into().unwrap()) as usize;
                assert!(word < words);
                word
            })
        };
        let ports = (0..48)
            .map(|i| {
                let in_words = state().to_vec();
                let segments = (if i < 42 { 2 } else { 1 }) * (if quarter { 2 } else { 1 });
                let checkpoints = (1..segments).map(|_| state()).collect();
                let out_words = state().to_vec();
                QuarterPort {
                    port: PermPort { in_words, out_words },
                    checkpoints,
                }
            })
            .collect();
        let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes).expect("Lean JoinSplit SLBC");
        assert!(circuit.is_word_and_only());
        assert_eq!(circuit.num_words(), words);
        assert!(circuit.pub_io_words().iter().copied().eq(0..44));
        Self {
            circuit,
            ports,
            quarter,
            digest: keccak256(raw),
        }
    }

    fn plan(&self, public: &Public) -> (SlabCircuitPlan<'_>, KeccakInPlaceCo, Vec<u8>) {
        let io = public.public_words();
        let plan = if self.quarter {
            self.circuit.build_tiled_plan(&io)
        } else {
            self.circuit.build_plan(&io)
        }.expect("pinned circuit");
        assert!(plan.mul_cos.is_empty() && plan.shout_cos.is_empty());
        let co = if self.quarter {
            KeccakInPlaceCo::quarter(&plan.layout, vec![PermHost {
                seg: SegId(0), lane_vars: 0, stride_vars: 19, ports: self.ports.clone(),
            }])
        } else {
            let ports = self.ports.iter().map(|p| CheckpointPort {
                port: p.port.clone(), midpoint: p.checkpoints.first().copied(),
            }).collect();
            KeccakInPlaceCo::checkpointed_compact(&plan.layout, vec![PermHost {
                seg: SegId(0), lane_vars: 0, stride_vars: 18, ports,
            }])
        }.expect("pinned port layout");
        let context = [self.digest, public.vault_spend_digest()].concat();
        let statement = self.circuit.statement_bytes(&io, &context);
        (plan, co, statement)
    }
}

/// Build an Everyday80 Quarter proof with fresh OS randomness.
pub fn prove(witness: &Witness) -> Result<(Public, Vec<u8>), String> {
    let mut rng = XofRng::from_os().map_err(|e| e.to_string())?;
    prove_with_rng(witness, Schedule::default(), &mut rng)
}

/// Browser callers supply fresh Web Crypto randomness for each invocation.
pub fn prove_with_entropy(witness: &Witness, schedule: Schedule, seed: [u8; 32]) -> Result<(Public, Vec<u8>), String> {
    prove_with_rng(witness, schedule, &mut XofRng::from_seed(seed))
}

fn prove_with_rng(witness: &Witness, schedule: Schedule, rng: &mut XofRng) -> Result<(Public, Vec<u8>), String> {
    let (public, _, table) = match schedule {
        Schedule::Quarter | Schedule::QuarterEveryday => witness.build_quarter_trace(),
        _ => witness.build_port_trace(),
    }.map_err(|e| format!("{e:?}"))?;
    Ok((public, prove_table(&public, &table, schedule, rng)?))
}

fn prove_table(public: &Public, table: &[u64], schedule: Schedule, rng: &mut XofRng) -> Result<Vec<u8>, String> {
    prove_table_with_params(public, table, Protocol::Uniform(schedule), || schedule.params(), rng)
}

// The caller pins the protocol before decoding. Keep the experimental
// commitment out of the public Schedule, even in builds with row-lab enabled.
#[derive(Clone, Copy)]
enum Protocol {
    Uniform(Schedule),
    #[cfg(feature = "row-lab")]
    RowLab(Schedule, &'static [u8]),
}

impl Protocol {
    fn transcript(self, domain: &[u8]) -> BinTranscript {
        #[cfg(feature = "row-lab")]
        if matches!(self, Self::RowLab(..)) {
            return BinTranscript::new_evm(domain);
        }
        BinTranscript::new(domain)
    }

    fn profile(self) -> BinZkProfile {
        self.envelope().0.profile()
    }

    fn envelope(self) -> (Schedule, &'static [u8], &'static [u8]) {
        match self {
            Self::Uniform(s) => (s, s.tag(), s.domain()),
            #[cfg(feature = "row-lab")]
            Self::RowLab(Schedule::QuarterEveryday, domain) => (Schedule::QuarterEveryday, b"JSPER42", domain),
            #[cfg(feature = "row-lab")]
            Self::RowLab(s, domain) => (s, b"JSPQR56", domain),
        }
    }
}

#[cfg(feature = "row-lab")]
fn row_protocol(schedule: Schedule) -> Option<Protocol> {
    let domain: &[u8] = match schedule {
        Schedule::Quarter => b"DRGPOOL5/EVM/PORTS/d16/quarter/row-lab/novel-456/q56",
        Schedule::QuarterEveryday => b"DRGPOOL5/EVM/PORTS/d16/quarter/row-lab/novel-456/q42",
        _ => return None,
    };
    Some(Protocol::RowLab(schedule, domain))
}

/// Experimental row proof, separately domain-separated and self-checked.
/// Only for local measurements. The vault has no verifier for this format.
#[cfg(feature = "row-lab")]
pub fn prove_row_lab(witness: &Witness, schedule: Schedule, seed: [u8; 32]) -> Result<(Public, Vec<u8>), String> {
    let protocol = row_protocol(schedule).ok_or("Expected a Quarter schedule")?;
    let (public, _, table) = witness.build_quarter_trace().map_err(|e| format!("{e:?}"))?;
    let mut rng = XofRng::from_seed(seed);
    let proof = prove_table_with_params(&public, &table, protocol, || schedule.params(), &mut rng)?;
    verify_with_params(&public, &proof, protocol, || schedule.params()).ok_or("Row self-check failed")?;
    Ok((public, proof))
}

fn prove_table_with_params(
    public: &Public,
    table: &[u64],
    protocol: Protocol,
    params: impl Fn() -> Option<BinPcsParams>,
    rng: &mut XofRng,
) -> Result<Vec<u8>, String> {
    let (schedule, tag, domain) = protocol.envelope();
    let commit = match protocol {
        Protocol::Uniform(_) => ZkSlabProver::commit_uniform,
        #[cfg(feature = "row-lab")]
        Protocol::RowLab(..) => ZkSlabProver::commit_row_lab,
    };
    let relation = Relation::load(schedule);
    relation
        .circuit
        .prover_check(&public.public_words(), table)
        .map_err(|e| format!("{e:?}"))?;
    let (plan, co, statement) = relation.plan(public);
    let mut shapes = plan.shapes();
    shapes.push(co.hidden_shape(&plan.layout).mask_shape());
    let data = Zeroizing::new(
        relation
            .circuit
            .fill_table_words(&plan, table, &statement, rng)
            .map_err(|e| format!("{e:?}"))?,
    );
    for _ in 0..16 {
        let mut t = protocol.transcript(domain);
        let mut p = commit(
            plan.layout.clone(),
            &data,
            &shapes,
            &statement,
            protocol.profile(),
            &PlanChoice::pinned_or(params(), dsig_binfield::Destination::Chain),
            rng,
            &mut t,
        )
        .map_err(|e| format!("commit: {e:?}"))?;
        let rows = p
            .run_hidden(&plan.word_co, rng, &mut t)
            .map_err(|e| format!("rows: {e:?}"))?;
        let wiring = p
            .run_hidden(&plan.wiring, rng, &mut t)
            .map_err(|e| format!("wiring: {e:?}"))?;
        let hash = p
            .run_hidden(&co, rng, &mut t)
            .map_err(|e| format!("permutations: {e:?}"))?;
        let opening = match p.open_uniform_encoded(schedule.wire(), &mut t) {
            Ok(o) => o,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("opening: {e:?}")),
        };
        let mut w = Writer::new();
        w.tag(tag);
        rows.write_with(&mut w, &rows.inner().to_bytes());
        wiring.write_with(&mut w, &wiring.inner().to_bytes());
        hash.write_with(&mut w, &hash.inner().to_bytes());
        w.part(&opening.to_bytes());
        return Ok(w.finish());
    }
    Err("general position retry limit".into())
}

/// Check the complete native relation against an independently supplied statement.
/// The caller is responsible for checking vault state (known root, fresh nullifiers).
pub fn verify(public: &Public, bytes: &[u8]) -> bool {
    verify_with_schedule(public, bytes, Schedule::default())
}

pub fn verify_with_schedule(public: &Public, bytes: &[u8], schedule: Schedule) -> bool {
    // Sizes include the largest merged multiproof for the pinned parameters.
    if bytes.len()
        > match schedule {
            Schedule::Fast => 256 * 1024,
            Schedule::Small => 108_040,
            Schedule::Quarter | Schedule::QuarterEveryday => 96_200,
        }
    {
        return false;
    }
    verify_with_params(public, bytes, Protocol::Uniform(schedule), || schedule.params()).is_some()
}

// Private decoder. Research fixtures can exceed the pinned schedule's wire limit.
fn verify_with_params(
    public: &Public,
    bytes: &[u8],
    protocol: Protocol,
    params: impl FnOnce() -> Option<BinPcsParams>,
) -> Option<()> {
    let (schedule, tag, domain) = protocol.envelope();
    let verifier = match protocol {
        Protocol::Uniform(_) => ZkSlabVerifier::new_uniform,
        #[cfg(feature = "row-lab")]
        Protocol::RowLab(..) => ZkSlabVerifier::new_row_lab,
    };
    let mut r = Reader::new(bytes);
    r.tag(tag)?;
    let rows = HiddenProof::read_with(&mut r, WordAndProof::from_bytes)?;
    let wiring = HiddenProof::read_with(&mut r, WiringProof::from_bytes)?;
    let hash = HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes)?;
    let opening = ZkUniformOpening::from_bytes(r.rest())?;
    let relation = Relation::load(schedule);
    let (plan, co, statement) = relation.plan(public);
    let mut shapes = plan.shapes();
    shapes.push(co.hidden_shape(&plan.layout).mask_shape());
    let mut t = protocol.transcript(domain);
    #[cfg(all(test, feature = "row-lab", feature = "evm-fixtures"))]
    if std::env::var_os("ROW_FIXTURES").is_some() {
        t.start_evm_trace();
    }
    let mut v = verifier(
        plan.layout,
        &shapes,
        &opening,
        &statement,
        protocol.profile(),
        &PlanChoice::pinned_or(params(), dsig_binfield::Destination::Chain),
        &mut t,
    )
    .ok()?;
    v.run_hidden(&plan.word_co, &rows, &mut t).ok()?;
    v.run_hidden(&plan.wiring, &wiring, &mut t).ok()?;
    v.run_hidden(&co, &hash, &mut t).ok()?;
    #[cfg(feature = "row-lab")]
    if matches!(protocol, Protocol::RowLab(..)) {
        v.finish_with_rows(&opening, schedule.wire(), &mut t, |rows| {
            #[cfg(not(test))]
            drop(rows);
            #[cfg(test)]
            if let Some(dir) = std::env::var_os("ROW_FIXTURES") {
                write_row_vectors(std::path::Path::new(&dir), rows, &opening, bytes);
            }
        }).ok()?;
        #[cfg(all(test, feature = "evm-fixtures"))]
        if let Some(frames) = t.take_evm_trace() {
            let dir = std::path::PathBuf::from(std::env::var_os("ROW_FIXTURES").unwrap());
            let mut out = Vec::new();
            for frame in frames {
                if frame.len() >= 142312 { break; }
                out.extend((frame.len() as u32).to_le_bytes());
                out.extend(frame);
            }
            std::fs::write(dir.join("row-trace.bin"), out).unwrap();
            std::fs::write(dir.join("row-statement.bin"), statement).unwrap();
        }
        return Some(());
    }
    v.finish_uniform_encoded(&opening, schedule.wire(), &mut t).ok()?;
    Some(())
}

#[cfg(all(test, feature = "row-lab"))]
fn write_row_vectors(dir: &std::path::Path, row: dsig_binfield::pcs::row_lab::RowOpening, opening: &ZkUniformOpening, proof: &[u8]) {
    use dsig_binfield::BinExt;
    let be = |x: usize| {
        let mut b = [0u8; 32];
        b[24..].copy_from_slice(&(x as u64).to_be_bytes());
        b
    };
    eprintln!("row before eta: {} bytes", row.before_eta.len());
    let mut fs = row.fs;
    assert_eq!(fs.len(), 72);
    for pair in &opening.pcs.sumcheck {
        for value in pair {
            fs.extend(value.to_bytes());
        }
    }
    fs.extend(opening.pcs.pow_nonce.to_le_bytes());
    let mut tree = row.root.to_vec();
    tree.extend(be(row.indices.len()));
    assert_eq!(row.columns.len(), row.indices.len());
    assert_eq!(row.weights.len(), 32);
    assert_eq!(row.projection.len(), 456);
    let mut claims = Vec::new();
    for (i, column) in row.indices.iter().zip(&row.columns) {
        tree.extend(be(*i));
        let mut claim = BinExt::ZERO;
        for (word, weight) in column.iter().zip(&row.weights) {
            tree.extend(word.0.to_le_bytes());
            claim += weight.mul_gf64(*word);
        }
        claims.extend(claim.to_bytes());
    }
    for sibling in row.siblings {
        tree.extend(sibling);
    }
    let encode = |v: Vec<BinExt>| v.into_iter().flat_map(BinExt::to_bytes).collect::<Vec<_>>();
    std::fs::create_dir_all(dir).unwrap();
    let mut scalar = vec![row.scalar_start];
    scalar.extend(row.row_challenges);
    scalar.extend(row.column_weights);
    assert_eq!(scalar.len(), 1 + 5 + 512);
    for (name, data) in [("bind", row.before_eta), ("scalar", encode(scalar)), ("fs", fs), ("tree", tree), ("weights", encode(row.weights)), ("y", encode(row.projection)),
                         ("claims", claims), ("proof", proof.to_vec())] {
        std::fs::write(dir.join(format!("row-{name}.bin")), data).unwrap();
    }
}

#[cfg(test)]
#[path = "quarter_scalar_replay.rs"]
mod no_y_masks;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        pool5::{pool5_owner_root, pool5_pk_prf},
        pool5_joinsplit_evm::{evm_pool_scope, evm_tree_paths, EvmNote, Pool5JoinSplitEvmInput},
    };
    use dsig_slab::zk::{resolve_uniform_plan, uniform_target};
    use std::time::Instant;

    // Pin the statement for both seeded provers without reading an export directory.
    pub(super) fn assert_quarter_statement(statement: &[u8]) {
        let digest = [
            0x19, 0xab, 0xcb, 0xed, 0xb9, 0x60, 0x27, 0x55, 0x26, 0xca, 0xc2, 0x81, 0xf5, 0xe2, 0x01, 0x30,
            0x30, 0x4d, 0xde, 0xac, 0xe2, 0xd0, 0xf7, 0x03, 0x68, 0x43, 0xda, 0xae, 0x0b, 0x50, 0xdf, 0x50,
        ];
        assert_eq!(keccak256(statement), digest);
    }

    pub(super) fn fixture(fee: u128, withdrawal: u128) -> Witness {
        let key = [1; 32];
        let policy = [2; 32];
        let owner = pool5_owner_root(&pool5_pk_prf(&key), &policy);
        let asset = [0; 32];
        let note = |value, to, salt| EvmNote::standard(asset, value, to, [salt; 24]);
        let notes = [note(700, owner, 1), note(500, owner, 2)];
        let (pool_root, paths) = evm_tree_paths(16, &notes.map(|n| n.commitment()));
        Witness {
            depth: 16,
            pool_scope: evm_pool_scope(1, &[7; 20], &[9; 32]),
            pool_root,
            tx_asset: asset,
            inputs: std::array::from_fn(|i| Pool5JoinSplitEvmInput {
                is_dummy: false,
                sk_spend: key,
                guardian_policy_root: policy,
                note: notes[i],
                leaf_idx: i as u64,
                path: paths[i].clone(),
            }),
            outputs: [
                note(900 - fee - withdrawal, [3; 32], 3),
                note(300, owner, 4),
                note(fee, [4; 32], 5),
            ],
            pub_out: withdrawal,
            recipient: if withdrawal == 0 { [0; 20] } else { [5; 20] },
            memo_hash: [6; 32],
        }
    }

    #[test]
    fn private_transfer() {
        let verify = |public: &Public, bytes: &[u8]| verify_with_schedule(public, bytes, Schedule::Fast);
        let witness = fixture(0, 0);
        let start = Instant::now();
        let (public, _, mut table) = witness.build_port_trace().unwrap();
        let mut rng = XofRng::from_seed([23; 32]);
        let mut bytes = prove_table(&public, &table, Schedule::Fast, &mut rng).unwrap();
        let prove_time = start.elapsed();
        let start = Instant::now();
        assert!(verify(&public, &bytes));
        let verify_time = start.elapsed();
        let rel = Relation::load(Schedule::Fast);
        let (plan, co, _) = rel.plan(&public);
        let mut slots: Vec<_> = plan.hidden_shapes().iter().map(|s| s.slots()).collect();
        slots.push(co.hidden_shape(&plan.layout).slots());
        let (uniform, _) = resolve_uniform_plan(&plan.layout, slots.iter().sum(), uniform_target(PROFILE), &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain)).unwrap();
        let mut r = Reader::new(&bytes);
        r.tag(b"JSPF").unwrap();
        HiddenProof::read_with(&mut r, WordAndProof::from_bytes).unwrap();
        let a = bytes.len() - r.remaining();
        HiddenProof::read_with(&mut r, WiringProof::from_bytes).unwrap();
        let b = bytes.len() - r.remaining();
        HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes).unwrap();
        let c = bytes.len() - r.remaining();
        let opening = ZkUniformOpening::from_bytes(r.rest()).unwrap();
        let bill: Vec<_> = opening
            .pcs
            .openings
            .iter()
            .map(|o| {
                (
                    o.base_fibers.len() * 8 + o.ext_fibers.len() * 40,
                    o.siblings.len() * dsig_binfield::BIN_DIGEST_BYTES,
                )
            })
            .collect();
        let tokens: usize = bytes.iter().map(|x| if *x == 0 { 1 } else { 4 }).sum();
        println!("prove={prove_time:?} verify={verify_time:?} proof={} rows+tag={a} wiring={} hash={} opening={} calldata_floor={} slots={slots:?} plan={:?} pcs={bill:?}",
            bytes.len(),b-a,c-b,bytes.len()-c,21000+10*tokens,uniform.params);
        for i in [a - 1, b - 1, c - 1, bytes.len() - 1] {
            bytes[i] ^= 1;
            assert!(!verify(&public, &bytes));
            bytes[i] ^= 1;
        }
        assert!(!verify(&public, &bytes[..c]));
        bytes.push(0);
        assert!(!verify(&public, &bytes));
        bytes.pop();
        for change in 0..4 {
            let mut other = public;
            match change {
                0 => other.memo_hash[0] ^= 1,
                1 => other.pool_root[0] ^= 1,
                2 => other.recipient[0] ^= 1,
                _ => other.cm_out.swap(0, 1),
            }
            assert!(!verify(&other, &bytes));
        }
        // A midpoint is invisible to the ordinary glue rows.
        table[rel.ports[0].checkpoints[0][0]] ^= 1;
        rel.circuit.check_witness(&public.public_words(), &table).unwrap();
        if let Ok(bad) = prove_table(&public, &table, Schedule::Fast, &mut rng) {
            assert!(!verify(&public, &bad));
        }
    }

    #[test]
    fn withdrawal_with_shielded_fee() {
        let (public, proof) = prove(&fixture(5, 895)).unwrap();
        assert!(verify(&public, &proof));
        assert!(proof.starts_with(b"JSPE"));
        assert!(!verify_with_schedule(&public, &proof, Schedule::Quarter));
        assert!(!verify(&Public { pub_out: 896, ..public }, &proof));
    }
    #[test]
    fn small_opening() {
        opening_bill(Schedule::Small, 108_040);
    }

    #[test]
    fn quarter_opening() {
        opening_bill(Schedule::Quarter, 96_200);
    }

    /// Full private transfer on both commitments. The row experiment reuses
    /// Quarter's circuit and allocation with a separate code and query count.
    #[cfg(feature = "row-lab")]
    fn row_schedule() -> Schedule {
        match std::env::var("DREGG_ROW_TIER").as_deref() {
            Ok("Standard128") => Schedule::Quarter,
            Ok("Everyday80") | Err(std::env::VarError::NotPresent) => Schedule::QuarterEveryday,
            _ => panic!("expected Everyday80 or Standard128"),
        }
    }

    // Re-run the full native verifier independently of the proving browser.
    #[cfg(feature = "row-lab")]
    #[test]
    #[ignore = "requires ROW_BROWSER_ENVELOPE and ROW_FIXTURES"]
    fn browser_row_replay() {
        let envelope = std::fs::read(std::env::var_os("ROW_BROWSER_ENVELOPE").unwrap()).unwrap();
        let (fields, proof) = envelope.split_at(352);
        let [pool_scope, pool_root, nf0, nf1, a, b, c, pub_asset, amount, address, memo_hash] =
            *fields.as_chunks::<32>().0.first_chunk::<11>().unwrap();
        let public = Public {
            pool_scope, pool_root, nf0, nf1, cm_out: [a,b,c], pub_asset,
            pub_out: u128::from_be_bytes(amount[16..].try_into().unwrap()),
            recipient: address[12..].try_into().unwrap(), memo_hash,
        };
        assert_eq!(public.fields().concat(), fields);
        let schedule = row_schedule();
        let protocol = row_protocol(schedule).unwrap();
        let check = |p| verify_with_params(p, proof, protocol, || schedule.params()).is_some();
        assert!(check(&public));
        let mut changed = public;
        changed.memo_hash[0] ^= 1;
        assert!(!check(&changed));
        assert!(!verify_with_schedule(&public, proof, schedule));
    }

    #[cfg(feature = "row-lab")]
    #[test]
    fn quarter_row_lab() {
        use dsig_binfield::{BinExt, GF2_64, BIN_DIGEST_BYTES, BIN_EXT_BYTES};

        let quarter = row_schedule();
        let lab = row_protocol(quarter).unwrap();
        println!("profile={:?}", quarter.profile());
        let witness = fixture(0, 0);
        let check = |public: &Public, bytes: &[u8], protocol| {
            verify_with_params(public, bytes, protocol, || quarter.params()).is_some()
        };
        let mut previous = None;
        for seed in [23u8, 24, 25] {
            let measure = |label: &str, protocol| {
                let start = Instant::now();
                let mut rng = XofRng::from_seed([seed; 32]);
                let (public, _, table) = witness.build_quarter_trace().unwrap();
                let bytes = prove_table_with_params(&public, &table, protocol, || quarter.params(), &mut rng).unwrap();
                let prove = start.elapsed();
                let start = Instant::now();
                match protocol {
                    Protocol::Uniform(_) => assert!(verify_with_schedule(&public, &bytes, quarter)),
                    Protocol::RowLab(..) => assert!(check(&public, &bytes, protocol)),
                }
                let verify = start.elapsed();

                let mut r = Reader::new(&bytes);
                r.tag(protocol.envelope().1).unwrap();
                HiddenProof::read_with(&mut r, WordAndProof::from_bytes).unwrap();
                let rows = bytes.len() - r.remaining();
                HiddenProof::read_with(&mut r, WiringProof::from_bytes).unwrap();
                let wiring = bytes.len() - r.remaining();
                HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes).unwrap();
                let prefix = bytes.len() - r.remaining();
                assert_eq!(prefix, 21_672);
                let opening = ZkUniformOpening::from_bytes(r.rest()).unwrap();
                assert_eq!(opening.to_bytes(), &bytes[prefix..]);
                let [tree] = &opening.pcs.openings[..] else { panic!("single tree") };
                assert!(tree.ext_fibers.is_empty() && opening.pcs.canopies.is_empty());
                let paths = tree.siblings.len() * BIN_DIGEST_BYTES;
                let values = tree.base_fibers.len() * 8;
                let tail = opening.pcs.final_coeffs.len() * BIN_EXT_BYTES;
                let size = bytes.len() - prefix;
                let other = size - paths - values - tail;
                println!("quarter {label} seed={seed} bytes={} prefix={prefix} opening={size} paths={paths} \
                    values={values} tail={tail} other={other} prove={prove:?} verify={verify:?}", bytes.len());
                (public, bytes, [rows, wiring, prefix], opening)
            };
            let (public, control, offsets, _) = measure("uniform", Protocol::Uniform(quarter));
            let (row_public, mut bytes, ends, opening) = measure("row-lab", lab);
            assert_eq!(row_public, public);
            assert_eq!(ends, offsets);
            if seed == 23 && matches!(quarter, Schedule::Quarter) {
                assert_eq!(control.len(), 93_656);
            }
            let prefix = ends[2];
            let (_, _, statement) = Relation::load(quarter).plan(&public);
            assert_quarter_statement(&statement);
            assert_eq!(opening.pcs.sumcheck.len(), 5);
            assert_eq!(opening.pcs.final_coeffs.len(), dsig_binfield::pcs::row_lab::SENT);
            let words = opening.pcs.openings[0].base_fibers.len();
            assert_eq!(words % 27, 0);
            let draws = if matches!(quarter, Schedule::QuarterEveryday) {
                dsig_binfield::pcs::row_lab::EVERYDAY_QUERIES
            } else {
                dsig_binfield::pcs::row_lab::QUERIES
            };
            assert!(words / 27 <= draws);
            // At most 680 siblings on 56 paths through an 18-level tree.
            assert!(bytes.len() <= 44_672 + 56 * 27 * 8 + 680 * 48);

            // Cross-protocol wires fail at the tag. Change just the domain
            // while keeping the correct tag, decoder and commitment algorithm.
            assert!(!verify_with_schedule(&public, &bytes, quarter));
            assert!(!check(&public, &control, lab));
            assert!(!check(&public, &bytes, Protocol::RowLab(quarter, quarter.domain())));
            assert!(!check(&public, &bytes[..bytes.len() - 1], lab));
            bytes.push(0);
            assert!(!check(&public, &bytes, lab));
            bytes.pop();
            let mut other = public;
            other.memo_hash[0] ^= 1;
            assert!(!check(&other, &bytes, lab));
            for end in ends {
                bytes[end - 1] ^= 1;
                assert!(!check(&public, &bytes, lab), "hidden proof ending at {end}");
                bytes[end - 1] ^= 1;
            }

            // Splice openings from other valid proofs, then change individual
            // fields without breaking the lab opening's encoding.
            let reject = |field: &str, suffix: &[u8]| {
                let bad = [&bytes[..prefix], suffix].concat();
                assert!(!check(&public, &bad, lab), "accepted changed {field} at seed {seed}");
            };
            reject("ordinary opening", &control[prefix..]);
            if let Some(other) = previous.replace(bytes[prefix..].to_vec()) {
                reject("row opening from previous seed", &other);
            }
            let mutate = |field, change: fn(&mut ZkUniformOpening)| {
                let mut bad = opening.clone();
                change(&mut bad);
                reject(field, &bad.to_bytes());
            };
            mutate("commitment", |o| o.commitment.root[0] ^= 1);
            mutate("batch round", |o| o.batch.rounds[0][0] += BinExt::ONE);
            mutate("batch value", |o| o.batch.value += BinExt::ONE);
            mutate("lane", |o| o.pcs.lane_evals[0][0] += BinExt::ONE);
            mutate("sumcheck", |o| o.pcs.sumcheck[0][0] += BinExt::ONE);
            mutate("terminal", |o| o.pcs.final_coeffs[0] += BinExt::ONE);
            mutate("fiber", |o| o.pcs.openings[0].base_fibers[0] += GF2_64::ONE);
            mutate("sibling", |o| o.pcs.openings[0].siblings[0][0] ^= 1);
            mutate("nonce", |o| o.pcs.pow_nonce ^= 1);
        }
    }

    #[cfg(feature = "evm-fixtures")]
    #[test]
    #[ignore = "compare complete Quarter proofs without changing the production profile"]
    fn quarter_profiles() {
        let witness = fixture(0, 0);
        for schedule in [Schedule::QuarterEveryday, Schedule::Quarter] {
            let protocol = Protocol::Uniform(schedule);
            let target = dsig_slab::zk::uniform_target(protocol.profile());
            let params = || Some(BinPcsParams::new_with_schedule(20, 9, vec![6], 8, target, 18).unwrap());
            for seed in [23u8, 24, 25] {
                let start = Instant::now();
                let (public, _, table) = witness.build_quarter_trace().unwrap();
                let mut bytes = prove_table_with_params(
                    &public, &table, protocol, params, &mut XofRng::from_seed([seed; 32]),
                ).unwrap();
                let prove = start.elapsed();
                let start = Instant::now();
                assert!(verify_with_params(&public, &bytes, protocol, params).is_some());
                let verify = start.elapsed();
                assert_eq!(verify_with_schedule(&public, &bytes, Schedule::Quarter),
                    matches!(schedule, Schedule::Quarter));
                assert_eq!(verify_with_schedule(&public, &bytes, Schedule::QuarterEveryday),
                    matches!(schedule, Schedule::QuarterEveryday));
                println!("{target:?} seed={seed} queries={} bytes={} prove={prove:?} verify={verify:?}", params().unwrap().queries, bytes.len());
                bytes[100] ^= 1;
                assert!(verify_with_params(&public, &bytes, protocol, params).is_none());
            }
        }
    }

    /// Re-run the whole private payment with the same witness and masks, varying
    /// only the expansion. The 2^26-symbol case allocates at least 512 MiB.
    /// No files are written and no new schedule is exposed by the payment API.
    #[cfg(feature = "evm-fixtures")]
    #[test]
    #[ignore = "large Quarter expansion sweep"]
    fn quarter_expansion() {
        use dsig_binfield::BinTarget;
        let schedule = Schedule::Quarter;
        let protocol = Protocol::Uniform(schedule);
        let witness = fixture(0, 0);
        // One lower-grinding control at the existing expansion. See
        // Dsig.ConcreteSecurity.BinPcsPlan.quarterResearchRows.
        for (rate, pow, tighter) in (7..=12).map(|r| (r, 18, false)).chain([(9, 16, false), (10, 18, true)]) {
            let parameters = || {
                if tighter {
                    BinPcsParams::quarter_tighter_fixture().unwrap()
                } else if rate <= 9 {
                    BinPcsParams::new_with_schedule(20, rate, vec![6], 8, BinTarget::Qrom128, pow).unwrap()
                } else {
                    BinPcsParams::quarter_expansion_fixture(rate).unwrap()
                }
            };
            let p = parameters();
            // Match the witnesses and exact query counts checked in Lean.
            if tighter {
                assert_eq!((p.agreement, p.mca_m, p.mca_d, p.queries), (34469, 4711, 1033326, 59));
                assert!(p.rbr_bits >= 296. && p.qrom_bits >= 160.);
            } else if rate >= 9 {
                let expected = [
                    (48729, 4117, 634547, 58), (34469, 4711, 1033326, 52),
                    (24379, 6999, 2181625, 48), (17241, 34947, 15452864, 44),
                ][rate - 9];
                assert_eq!((p.agreement, p.mca_m, p.mca_d, p.queries), expected);
            }
            assert_eq!(p.pow_bits, pow);
            assert_eq!(p.target, BinTarget::Qrom128);
            assert!(p.rbr_bits >= 264. && p.qrom_bits >= 128.);
            assert_eq!(p.canonical().unwrap(), p);
            if rate > 9 {
                assert!(BinPcsParams::new_with_schedule(20, rate, vec![6], 8, p.target, 18).is_err());
                let mut changed = p.clone();
                changed.queries -= 1;
                assert!(changed.canonical().is_err());
            }
            let plan = dsig_binfield::pcs::uniform::UniformPlan::from_params(p.clone(), 16).unwrap();
            println!("rate={rate} pow={pow} q={} c={} m={} D={} rbr={:.3} qrom={:.3} room={}",
                p.queries, p.agreement, p.mca_m, p.mca_d, p.rbr_bits, p.qrom_bits, plan.data_words());
            if rate < 9 {
                // The live trace plus mask bank cannot fit after reserving the larger pads.
                assert!(plan.data_words() < 6176 + 5 * (538 + 40));
                let (public, _, table) = witness.build_quarter_trace().unwrap();
                let err = prove_table_with_params(&public, &table, protocol, || Some(parameters()), &mut XofRng::from_seed([23; 32]))
                    .unwrap_err();
                assert!(err.contains("TableSize"), "{err}");
                continue;
            }
            for seed in [23u8, 24, 25] {
                let start = Instant::now();
                let (public, _, table) = witness.build_quarter_trace().unwrap();
                let mut bytes = prove_table_with_params(
                    &public, &table, protocol, || Some(parameters()), &mut XofRng::from_seed([seed; 32]),
                ).unwrap();
                let elapsed = start.elapsed();
                assert!(bytes.len() <= if tighter { 108_040 } else { 96_200 });
                let check = |b: &[u8]| verify_with_params(&public, b, protocol, || Some(parameters())).is_some();
                let start = Instant::now();
                assert!(check(&bytes));
                let verification = start.elapsed();
                assert_eq!(verify_with_schedule(&public, &bytes, schedule), rate == 9 && pow == 18);
                let prefix = 21_672;
                let opening = ZkUniformOpening::from_bytes(&bytes[prefix..]).unwrap();
                let tree = &opening.pcs.openings[0];
                let paths = 48 * tree.siblings.len();
                let fibers = 8 * tree.base_fibers.len();
                let terminal = 40 * opening.pcs.final_coeffs.len();
                let size = bytes.len() - prefix;
                let rest = size - paths - fibers - terminal;
                assert_eq!((terminal, rest), (10_280, 5_960));
                assert_eq!(fibers % (59 * 8), 0);
                assert!(fibers <= p.queries * 59 * 8);
                if rate == 9 && pow == 18 && seed == 23 {
                    assert_eq!(size, 71_984);
                }
                println!("r={rate} pow={pow} q={} seed={seed} bytes={} opening={size} paths={paths} values={fibers} \
                    tail={terminal} other={rest} prove={elapsed:?} verify={verification:?}", p.queries, bytes.len());
                bytes[prefix + size / 2] ^= 1;
                assert!(!check(&bytes));
            }
        }
    }

    #[test]
    fn quarter_checkpoint_binds_hidden_witness() {
        let (public, _, mut table) = fixture(5, 895).build_quarter_trace().unwrap();
        let rel = Relation::load(Schedule::Quarter);
        let mut rng = XofRng::from_seed([24; 32]);
        for (port, checkpoint) in [(0, 0), (41, 2), (47, 0)] {
            let word = rel.ports[port].checkpoints[checkpoint][0];
            assert!(word >= POOL5_JS_EVM_PORT_WORDS);
            table[word] ^= 1;
            rel.circuit.check_witness(&public.public_words(), &table).unwrap();
            if let Ok(proof) = prove_table(&public, &table, Schedule::Quarter, &mut rng) {
                assert!(!verify_with_schedule(&public, &proof, Schedule::Quarter));
            }
            table[word] ^= 1;
        }
    }

    /// Counterfactual hash cost only. Keep the real path shape, leaf data
    /// and sibling byte strings fixed, and recompute a *different* root.
    #[cfg(feature = "evm-fixtures")]
    fn pair_hash_root<const D: usize>(tree: &[u8]) -> [u8; D] {
        use std::collections::BTreeMap;
        fn hash<const D: usize>(level: u8, index: usize, data: &[u8]) -> [u8; D] {
            let mut preimage = vec![0; 32]; // tree 0
            preimage[22] = level;
            preimage[23..31].copy_from_slice(&(index as u64).to_be_bytes());
            preimage.extend_from_slice(data);
            let mut out = [0; D];
            out[..32].copy_from_slice(&keccak256(&preimage));
            preimage[31] = 1;
            out[32..].copy_from_slice(&keccak256(&preimage)[..D - 32]);
            out
        }
        let count = tree[D + 31] as usize;
        let (records, siblings) = tree[D + 32..].split_at(count * 544);
        let mut siblings = siblings.chunks_exact(D);
        let mut nodes = BTreeMap::new();
        for leaf in records.chunks_exact(544) {
            let index = u64::from_be_bytes(leaf[24..32].try_into().unwrap()) as usize;
            nodes.insert(index, hash::<D>(0, index, &leaf[32..]));
        }
        for level in 1..=17 {
            let mut next = BTreeMap::new();
            while let Some((index, child)) = nodes.pop_first() {
                let sibling = nodes.remove(&(index ^ 1)).unwrap_or_else(|| siblings.next().unwrap().try_into().unwrap());
                let ordered = if index % 2 == 0 { [child, sibling] } else { [sibling, child] };
                next.insert(index / 2, hash::<D>(level, index / 2, &ordered.concat()));
            }
            nodes = next;
        }
        assert!(siblings.next().is_none() && siblings.remainder().is_empty());
        assert_eq!(nodes.len(), 1);
        nodes[&0]
    }

    #[cfg(feature = "evm-fixtures")]
    fn write_vectors(dir: &std::path::Path, bytes: &[u8], statement: &[u8]) {
        let v = dsig_binfield::pcs::verification_trace::take().unwrap();
        let opening = ZkUniformOpening::from_bytes(&bytes[21_672..]).unwrap();
        let pcs = opening.pcs.to_bytes();
        let start = 8 + opening.pcs.lane_evals.len() * 64 * 40;
        let mut terminal = Writer::new();
        for x in v.state { terminal.word(x); }
        terminal.ext(v.sigma);
        terminal.part(&pcs[start..start + 11_912]);
        for x in v.end_state { terminal.word(x); }
        terminal.exts(&[v.claim, v.low_mle]);
        for (alpha, beta) in v.folds { terminal.exts(&[alpha, beta]); }
        terminal.exts(&v.tail);
        assert_eq!(terminal.len(), 13_232);
        let mut tree = Writer::new();
        let uint = |n: usize| { let mut b = [0; 32]; b[24..].copy_from_slice(&(n as u64).to_be_bytes()); b };
        tree.digest(&opening.commitment.root);
        tree.part(&uint(v.queries.len()));
        assert_eq!(v.base_fibers.len(), v.queries.len() * 64);
        for (index, fiber) in v.queries.iter().zip(v.base_fibers.chunks_exact(64)) {
            tree.part(&uint(*index));
            tree.gf64s(fiber);
        }
        tree.digests(&opening.pcs.openings[0].siblings);
        std::fs::create_dir_all(dir.join("binpcs")).unwrap();
        std::fs::write(dir.join("binpcs/jsp2.bin"), terminal.finish()).unwrap();
        let tree = tree.finish();
        std::fs::write(dir.join("jsp2-pair-root.bin"), pair_hash_root::<48>(&tree)).unwrap();
        // Geometry control only. Extend each original sibling by two bytes
        // and recompute the root with the 50-byte compression throughout.
        let split = 80 + 544 * v.queries.len();
        let mut wide = vec![0; 50];
        wide.extend_from_slice(&tree[48..split]);
        for digest in tree[split..].chunks_exact(48) {
            wide.extend_from_slice(digest);
            wide.extend_from_slice(&keccak256(digest)[..2]);
        }
        let root = pair_hash_root::<50>(&wide);
        wide[..50].copy_from_slice(&root);
        std::fs::write(dir.join("jsp2-keccak400.bin"), wide).unwrap();
        std::fs::write(dir.join("jsp2-tree.bin"), tree).unwrap();
        std::fs::write(dir.join("jsp2-proof.bin"), bytes).unwrap();
        std::fs::write(dir.join("jsp2-statement.bin"), statement).unwrap();
    }

    fn opening_bill(schedule: Schedule, expected_max: usize) {
        let witness = fixture(0, 0);
        let mut rng = XofRng::from_seed([23; 32]);
        let start = Instant::now();
        let (public, bytes) = prove_with_rng(&witness, schedule, &mut rng).unwrap();
        let elapsed = start.elapsed();
        let start = Instant::now();
        assert!(verify_with_schedule(&public, &bytes, schedule));
        println!(
            "{schedule:?} proof={} prove={elapsed:?} verify={:?}",
            bytes.len(),
            start.elapsed()
        );
        if matches!(schedule, Schedule::Quarter | Schedule::QuarterEveryday) {
            assert!(!verify_with_schedule(&public, &bytes, Schedule::Small));
            assert!(!verify_with_schedule(&public, &bytes[..bytes.len()-1], schedule));
            let mut other = public;
            other.memo_hash[0] ^= 1;
            assert!(!verify_with_schedule(&other, &bytes, schedule));
            let rel = Relation::load(schedule);
            let (plan, co, statement) = rel.plan(&public);
            assert_quarter_statement(&statement);
            let mut slots: Vec<_> = plan.hidden_shapes().iter().map(|s| s.slots()).collect();
            slots.push(co.hidden_shape(&plan.layout).slots());
            println!("slots={slots:?}");
            assert_eq!(slots, [99, 40, 399]);
            #[cfg(feature = "evm-fixtures")]
            if let Some(dir) = std::env::var_os("JSP2_FIXTURES") {
                write_vectors(std::path::Path::new(&dir), &bytes, &statement);
            }
            assert!(statement.ends_with(&public.vault_spend_digest()));
        }
        let mut r = Reader::new(&bytes);
        r.tag(schedule.tag()).unwrap();
        HiddenProof::read_with(&mut r, WordAndProof::from_bytes).unwrap();
        HiddenProof::read_with(&mut r, WiringProof::from_bytes).unwrap();
        HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes).unwrap();
        let prefix = bytes.len() - r.remaining();
        let o = ZkUniformOpening::from_bytes(r.rest()).unwrap();
        let [tree] = &o.pcs.openings[..] else {
            panic!("single stage")
        };
        assert!(tree.ext_fibers.is_empty() && o.pcs.canopies.is_empty());
        let fixed =
            bytes.len() - prefix - 8 * tree.base_fibers.len() - tree.siblings.len() * dsig_binfield::BIN_DIGEST_BYTES;
        let q = 58;
        // At depth i at most min(2^i, q) occupied nodes have children.
        // Telescoping 2*parents - children counts missing siblings.
        let siblings = 1 + (0..17).map(|i| q.min(1 << i)).sum::<usize>() - q;
        let max = prefix + fixed + 8 * (64 - 5) * q + dsig_binfield::BIN_DIGEST_BYTES * siblings;
        let floor = 21_000 + bytes.iter().map(|b| if *b == 0 { 10 } else { 40 }).sum::<usize>();
        println!("prefix={prefix} fixed={fixed} siblings={siblings} max={max} floor={floor}");
        // Counterfactual calldata only. No EVM verifier accepts this wire yet.
        let mut call = keccak256(b"spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)")[..4].to_vec();
        assert_eq!(call, [0x5d, 0xb4, 0x5e, 0x00]);
        call.extend(public.fields()[1..].concat());
        // JSP2 statement front reconstructs the full transcript from 11
        // repeated words. Keep the historical JSP1 raw wire for comparison.
        let envelope = match schedule {
            Schedule::Quarter | Schedule::QuarterEveryday => [public.fields().concat(), bytes.clone()].concat(),
            _ => bytes.clone(),
        };
        for value in [352, envelope.len()] {
            call.extend([0; 24]);
            call.extend((value as u64).to_be_bytes());
        }
        call.extend_from_slice(&envelope);
        call.resize(388 + envelope.len().next_multiple_of(32), 0);
        let tokens = call.iter().map(|b| if *b == 0 { 1 } else { 4 }).sum::<usize>();
        println!("spendPrivate bytes={} intrinsic={} floor={}", call.len(), 21_000 + 4 * tokens, 21_000 + 10 * tokens);
        assert!(call.len() <= 108_452);
        assert_eq!(max, expected_max);
        assert!(bytes.len() <= max);
        let params = schedule.params().unwrap();
        assert_eq!(
            (params.agreement, params.mca_m, params.mca_d, params.queries),
            (48729, 4117, 634547, 58)
        );
        assert!(!verify(&public, &bytes));
    }
}

#[cfg(all(test, feature = "evm-whir-fixtures"))]
#[path = "jsp2_whir.rs"]
mod jsp2_whir;
