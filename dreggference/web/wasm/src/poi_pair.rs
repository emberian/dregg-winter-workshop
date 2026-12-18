//! Experimental pair under a separate, fixed association profile, beside the wallet's
//! `dw_prove_association_sbf` batch that opcode 121 checks on chain.
use super::{
    Fields, POOL5_POI_BUS_SCHEMA_V1, PoiMode, pack, poi_witness,
    pool5_joinsplit_poi::{Pool5PoiPublic, loaded_poi_circuit}, request, respond,
};
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::{
    slab_circuit::{SlabBatchItem, SlabBatchProof, prove_slab_circuit_batch, verify_slab_circuit_batch},
};
use zeroize::Zeroizing;

const CONTEXT: &[u8] = b"DWW/Pool5/PoI/SLB1/D6/both/qrom148/v1";
const DEPTH: usize = 6;
const PROFILE: BinZkProfile = BinZkProfile::Qrom148;
type Word = [u8; 32];

struct Policy {
    scope: Word,
    clean: Word,
    gap: Word,
}

impl Policy {
    fn read(fields: &mut Fields<'_>) -> Result<Self, String> {
        Ok(Self {
            scope: fields.array("Pool scope")?,
            clean: fields.array("Clean root")?,
            gap: fields.array("Bad-gap root")?,
        })
    }

    fn words(&self, links: [Word; 2]) -> Result<[[u64; 18]; 2], String> {
        if links[0] == links[1] {
            return Err("Expected two distinct association links".into());
        }
        Ok(links.map(|link| {
            Pool5PoiPublic {
                pool_scope: self.scope,
                bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                poi_link_commit: link,
                clean_assoc_root: self.clean,
                bad_gap_root: self.gap,
                mode: PoiMode::Both,
            }
            .public_words()
        }))
    }
}

fn items(words: &[[u64; 18]; 2]) -> Result<[SlabBatchItem<'_>; 2], String> {
    let circuit = loaded_poi_circuit(DEPTH).map_err(|e| format!("{e:?}"))?;
    Ok(words.each_ref().map(|pub_io| SlabBatchItem {
        circuit,
        pub_io,
        context: CONTEXT,
    }))
}

fn verify(words: &[[u64; 18]; 2], bytes: &[u8]) -> Result<(), String> {
    let proof = SlabBatchProof::from_wire_bytes(bytes).map_err(|e| format!("Invalid SLB1: {e:?}"))?;
    verify_slab_circuit_batch(&items(words)?, PROFILE, dsig_binfield::Destination::Offchain, &proof)
        .map_err(|e| format!("Pair verification failed: {e:?}"))
}

/// Same input as dw_prove_poi, restricted to D6, Both and fresh independent
/// entropy. Returns pack(scope, cleanRoot, gapRoot, link0, link1, SLB1).
///
/// # Safety
/// ptr..ptr+len must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_prove_poi_pair(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        if fields.next()? != [6] {
            return Err("Pair requires depth 6".into());
        }
        let policy = Policy::read(&mut fields)?;
        if fields.next()? != [2] {
            return Err("Pair requires Both mode".into());
        }
        let mut read_one = || {
            let mut witness = poi_witness(
                &mut fields,
                DEPTH,
                policy.scope,
                policy.clean,
                policy.gap,
                PoiMode::Both,
            )?;
            let result = witness.build_statement_and_trace();
            witness.bus_salt.fill(0);
            let (stmt, trace) = result.map_err(|e| format!("Pair trace failed: {e:?}"))?;
            let trace = Zeroizing::new(trace);
            let entropy = Zeroizing::new(fields.array::<32>("PoI entropy")?);
            Ok::<_, String>((stmt.poi_link_commit, trace, entropy))
        };
        let (link0, trace0, seed0) = read_one()?;
        let (link1, trace1, seed1) = read_one()?;
        fields.finish()?;
        if *seed0 == [0; 32] || *seed1 == [0; 32] || *seed0 == *seed1 {
            return Err("Provide two fresh entropy blocks".into());
        }
        let words = policy.words([link0, link1])?;
        let mut rng = XofRng::bound(*seed0, CONTEXT, &[seed1.as_slice()], &[]);
        let proof = prove_slab_circuit_batch(&items(&words)?, &[&trace0, &trace1], PROFILE, dsig_binfield::Destination::Offchain, &mut rng)
            .map_err(|e| format!("Pair proof failed: {e:?}"))?;
        let wire = proof.to_wire_bytes();
        verify(&words, &wire)?;
        Ok(pack(&[
            &policy.scope,
            &policy.clean,
            &policy.gap,
            &link0,
            &link1,
            &wire,
        ]))
    })
}

/// Receives the six fields emitted by dw_prove_poi_pair. The caller must use
/// its own approved policy and the verified JoinSplit's ordered links for
/// the first five fields. This check alone authorizes no payment.
///
/// # Safety
/// ptr..ptr+len must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_verify_poi_pair(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let policy = Policy::read(&mut fields)?;
        let words = policy.words([fields.array("First link")?, fields.array("Second link")?])?;
        let bytes = fields.next()?;
        fields.finish()?;
        verify(&words, bytes)?;
        Ok(Vec::new())
    })
}
