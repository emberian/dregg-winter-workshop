//! Native hiding proof of the depth-16 EVM JoinSplit relation.
//! The EVM vault cannot consume this binary-field proof directly.
use crate::pool5_joinsplit_evm::{
    pool5_js_evm_ports, Pool5JoinSplitEvmPublic as Public, Pool5JoinSplitEvmWitness as Witness, POOL5_JS_EVM_PORT_WORDS,
};
use dsig_binfield::BinPcsParams;
use dsig_binfield::{
    wire::{Reader, Writer},
    BinTranscript, BinZkProfile,
};
use dsig_field::{keccak::keccak256, rng::XofRng};
use dsig_slab::{
    hidden::{Coprocessor, HiddenProof},
    keccak_in_place::{CheckpointPort, KeccakInPlaceCo, KeccakInPlaceProof, PermHost, PermPort},
    slab_circuit::{LoadedSlabCircuit, SlabCircuitPlan},
    wiring::WiringProof,
    word_ops::WordAndProof,
    zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening},
    SegId,
};
use zeroize::Zeroizing;

/// Same Standard128 target and 18-bit grinding as the default. A larger
/// evaluation domain trades prover time and memory for a smaller opening.
#[derive(Clone, Copy, Debug, Default)]
pub enum Schedule {
    #[default]
    Fast,
    Small,
}

impl Schedule {
    fn params(self) -> Option<BinPcsParams> {
        match self {
            Self::Fast => None,
            Self::Small => Some(
                BinPcsParams::new_with_schedule(20, 9, vec![6], 8, dsig_slab::zk::uniform_target(PROFILE), 18)
                    .expect("pinned PCS schedule"),
            ),
        }
    }

    fn wire(self) -> dsig_binfield::pcs::FiberWire {
        match self {
            Self::Fast => dsig_binfield::pcs::FiberWire::Full,
            Self::Small => dsig_binfield::pcs::FiberWire::Reduced,
        }
    }

    fn domain(self) -> &'static [u8] {
        match self {
            Self::Fast => DOMAIN,
            Self::Small => b"DRGPOOL5/EVM/PORTS/d16/small/v1",
        }
    }
}

const DOMAIN: &[u8] = b"DRGPOOL5/EVM/PORTS/d16/v1";
const PROFILE: BinZkProfile = BinZkProfile::Standard128;

struct Relation {
    circuit: LoadedSlabCircuit,
    ports: Vec<CheckpointPort>,
    digest: [u8; 32],
}

impl Relation {
    // Verifier-owned Lean artifact. No port addresses come from the proof.
    fn load() -> Self {
        let raw = pool5_js_evm_ports();
        let mut bytes = raw.strip_prefix(b"JSP1").expect("Lean JSP1");
        let mut state = || -> [usize; 25] {
            std::array::from_fn(|_| {
                let (index, rest) = bytes.split_at(4);
                bytes = rest;
                let word = u32::from_le_bytes(index.try_into().unwrap()) as usize;
                assert!(word < POOL5_JS_EVM_PORT_WORDS);
                word
            })
        };
        let ports = (0..48)
            .map(|i| {
                let in_words = state().to_vec();
                let midpoint = (i < 42).then(&mut state);
                let out_words = state().to_vec();
                CheckpointPort {
                    port: PermPort { in_words, out_words },
                    midpoint,
                }
            })
            .collect();
        let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes).expect("Lean JoinSplit SLBC");
        assert!(circuit.is_word_and_only());
        assert_eq!(circuit.num_words(), POOL5_JS_EVM_PORT_WORDS);
        assert!(circuit.pub_io_words().iter().copied().eq(0..44));
        Self {
            circuit,
            ports,
            digest: keccak256(raw),
        }
    }

    fn plan(&self, public: &Public) -> (SlabCircuitPlan<'_>, KeccakInPlaceCo, Vec<u8>) {
        let io = public.public_words();
        let plan = self.circuit.build_plan(&io).expect("pinned circuit");
        assert!(plan.mul_co.is_none() && plan.shout_cos.is_empty());
        let host = PermHost {
            seg: SegId(0),
            lane_vars: 0,
            stride_vars: 18,
            ports: self.ports.clone(),
        };
        let co = KeccakInPlaceCo::checkpointed_compact(&plan.layout, vec![host]).expect("pinned port layout");
        let context = [self.digest, public.vault_spend_digest()].concat();
        let statement = self.circuit.statement_bytes(&io, &context);
        (plan, co, statement)
    }
}

/// Build a native Standard128 proof with fresh OS randomness (fast schedule).
pub fn prove(witness: &Witness) -> Result<(Public, Vec<u8>), String> {
    let mut rng = XofRng::from_os().map_err(|e| e.to_string())?;
    prove_with_rng(witness, Schedule::Fast, &mut rng)
}

/// Browser callers supply fresh Web Crypto randomness for each invocation.
pub fn prove_with_entropy(witness: &Witness, schedule: Schedule, seed: [u8; 32]) -> Result<(Public, Vec<u8>), String> {
    prove_with_rng(witness, schedule, &mut XofRng::from_seed(seed))
}

fn prove_with_rng(witness: &Witness, schedule: Schedule, rng: &mut XofRng) -> Result<(Public, Vec<u8>), String> {
    let (public, _, table) = witness.build_port_trace().map_err(|e| format!("{e:?}"))?;
    Ok((public, prove_table(&public, &table, schedule, rng)?))
}

fn prove_table(public: &Public, table: &[u64], schedule: Schedule, rng: &mut XofRng) -> Result<Vec<u8>, String> {
    let relation = Relation::load();
    relation
        .circuit
        .check_witness(&public.public_words(), table)
        .map_err(|e| format!("{e:?}"))?;
    let (plan, co, statement) = relation.plan(public);
    let mut shapes = plan.shapes();
    shapes.push(co.hidden_shape(&plan.layout).mask_shape());
    let data = Zeroizing::new(relation.circuit.fill_table_words(&plan, table, &statement, rng));
    for _ in 0..16 {
        let mut t = BinTranscript::new(schedule.domain());
        let mut p = ZkSlabProver::commit_uniform_with_params(
            plan.layout.clone(),
            &data,
            &shapes,
            &statement,
            PROFILE,
            schedule.params(),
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
        w.tag(b"JSPF");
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
    verify_with_schedule(public, bytes, Schedule::Fast)
}

pub fn verify_with_schedule(public: &Public, bytes: &[u8], schedule: Schedule) -> bool {
    verify_inner(public, bytes, schedule).is_some()
}

fn verify_inner(public: &Public, bytes: &[u8], schedule: Schedule) -> Option<()> {
    // Sizes include the largest merged multiproof for the pinned parameters.
    if bytes.len()
        > match schedule {
            Schedule::Fast => 256 * 1024,
            Schedule::Small => 108_040,
        }
    {
        return None;
    }
    let mut r = Reader::new(bytes);
    r.tag(b"JSPF")?;
    let rows = HiddenProof::read_with(&mut r, WordAndProof::from_bytes)?;
    let wiring = HiddenProof::read_with(&mut r, WiringProof::from_bytes)?;
    let hash = HiddenProof::read_with(&mut r, KeccakInPlaceProof::from_bytes)?;
    let opening = ZkUniformOpening::from_bytes(r.rest())?;
    let relation = Relation::load();
    let (plan, co, statement) = relation.plan(public);
    let mut shapes = plan.shapes();
    shapes.push(co.hidden_shape(&plan.layout).mask_shape());
    let mut t = BinTranscript::new(schedule.domain());
    let mut v = ZkSlabVerifier::new_uniform_with_params(
        plan.layout,
        &shapes,
        &opening,
        &statement,
        PROFILE,
        schedule.params(),
        &mut t,
    )
    .ok()?;
    v.run_hidden(&plan.word_co, &rows, &mut t).ok()?;
    v.run_hidden(&plan.wiring, &wiring, &mut t).ok()?;
    v.run_hidden(&co, &hash, &mut t).ok()?;
    v.finish_uniform_encoded(&opening, schedule.wire(), &mut t).ok()?;
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        pool5::{pool5_owner_root, pool5_pk_prf},
        pool5_joinsplit_evm::{evm_pool_scope, evm_tree_paths, EvmNote, Pool5JoinSplitEvmInput},
    };
    use dsig_slab::zk::{resolve_uniform_plan, uniform_target};
    use std::time::Instant;

    fn fixture(fee: u128, withdrawal: u128) -> Witness {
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
        let witness = fixture(0, 0);
        let start = Instant::now();
        let (public, _, mut table) = witness.build_port_trace().unwrap();
        let mut rng = XofRng::from_seed([23; 32]);
        let mut bytes = prove_table(&public, &table, Schedule::Fast, &mut rng).unwrap();
        let prove_time = start.elapsed();
        let start = Instant::now();
        assert!(verify(&public, &bytes));
        let verify_time = start.elapsed();
        let rel = Relation::load();
        let (plan, co, _) = rel.plan(&public);
        let mut slots: Vec<_> = plan.hidden_shapes().iter().map(|s| s.slots()).collect();
        slots.push(co.hidden_shape(&plan.layout).slots());
        let (uniform, _) = resolve_uniform_plan(&plan.layout, slots.iter().sum(), uniform_target(PROFILE)).unwrap();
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
        table[rel.ports[0].midpoint.unwrap()[0]] ^= 1;
        rel.circuit.check_witness(&public.public_words(), &table).unwrap();
        if let Ok(bad) = prove_table(&public, &table, Schedule::Fast, &mut rng) {
            assert!(!verify(&public, &bad));
        }
    }

    #[test]
    fn withdrawal_with_shielded_fee() {
        let (public, proof) = prove(&fixture(5, 895)).unwrap();
        assert!(verify(&public, &proof));
        assert!(!verify(&Public { pub_out: 896, ..public }, &proof));
    }
    #[test]
    fn small_opening() {
        let witness = fixture(0, 0);
        let mut rng = XofRng::from_seed([23; 32]);
        let start = Instant::now();
        let (public, bytes) = prove_with_rng(&witness, Schedule::Small, &mut rng).unwrap();
        let elapsed = start.elapsed();
        let start = Instant::now();
        assert!(verify_with_schedule(&public, &bytes, Schedule::Small));
        println!(
            "small proof={} prove={elapsed:?} verify={:?}",
            bytes.len(),
            start.elapsed()
        );
        let mut r = Reader::new(&bytes);
        r.tag(b"JSPF").unwrap();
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
        for value in [352, bytes.len()] {
            call.extend([0; 24]);
            call.extend((value as u64).to_be_bytes());
        }
        call.extend_from_slice(&bytes);
        call.resize(388 + bytes.len().next_multiple_of(32), 0);
        let tokens = call.iter().map(|b| if *b == 0 { 1 } else { 4 }).sum::<usize>();
        println!("spendPrivate bytes={} intrinsic={} floor={}", call.len(), 21_000 + 4 * tokens, 21_000 + 10 * tokens);
        assert!(call.len() <= 108_452);
        assert_eq!(max, 108_040);
        assert!(bytes.len() <= max);
        let params = Schedule::Small.params().unwrap();
        assert_eq!(
            (params.agreement, params.mca_m, params.mca_d, params.queries),
            (48729, 4117, 634547, 58)
        );
        assert!(!verify(&public, &bytes));
    }
}
