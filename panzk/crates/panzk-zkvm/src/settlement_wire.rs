//! Canonical settlement codecs for co-receipts, checkpoint blocks, and zkTLS transcripts.

use core::convert::Infallible;

use dark_pouw::chain::{
    BlockTemplate, DpwtCheckpointBlock, DpwtProofPayload, DpwtTicketKind, LpnBlock, Ptq1Block,
    WeightRegistryProof, MLDSA44_PK_LEN, MLDSA44_SIG_LEN,
};
use dark_pouw::field::{Prime, is_prime_u32};
use dark_pouw::lpn_pouw::LpnWinningTileProof;
use dark_pouw::pouw::{DigestMode, Dims};
use dark_pouw::proof_freivalds::WinningTileProof;
use dark_pouw::weight_binding::{Ptq1WeightOpening, RegisteredPtq1Weight};
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_compress::{
    SecurityTier, SlabCircuitSlbzProof, slab_circuit_slbz_params,
};
use dsig_dark_coord::dark_fba::{Manifest, OrderOpening, Outcome, PublicBatch};
use dsig_slab::channel::ChannelProof;
use dsig_slab::keccak::SpongeProof;
use dsig_slab::slab_circuit::{
    SlabCircuitProof, decode_coprocessor_proofs, encode_coprocessor_proofs,
};
use dsig_slab::wiring::WiringProof;
use dsig_slab::word_ops::{SimdWordAndProof, WordAndProof};
use dsig_slab::zk::{ZkSlabOpening, ZkUniformOpening};
use dsig_slab::SlabOpening;

use crate::bundle::{WordBundleStatement, WordBundleZkProof};
use crate::bushel_host::{AssetDelta, AuthGrant, GrantScope, ThirdPartyCaveat};
use crate::co_receipt::{
    AssembledCoReceipt, BatchCoReceipt, BatchEdge, CapHandoff, CoReceipt, CounterpartyFill,
    HolePredicate, MatcherFeeClaim, SemBusPredicateDischarge, SemBusPredicatePin,
    MAX_BATCH_HALF_TURNS,
};
use crate::dark_batch::{DarkAuction, DarkFbaSettlement, DarkFillOpening, DarkSettlementTerms};
use crate::layerless_spine::{
    BushelTabTurnProof, CheckpointBlock, ConservationK4Leg, ConservationK4Proof, EnvelopeBucket,
    EphemeralLink, MortalBucketBatchProof, NftBatchProof, PaywordTabTurnProof, PermutedConservationK4Claim,
    PermutedConservationK4Proof, PermutedConservationK4SlbzProof, PermutedRawLeg, TurnEnvelope,
    TurnProof, pinned_permuted_conservation_k4_circuit,
};
use crate::residual_membrane::MembraneFillStatement;
use crate::sorted_gap_nft::{
    BatchInsertProof, BatchInsertStatement, BatchInsertWitness, GapLeaf, GapNftCoProofs, GapRun,
    SlotUpdateWitness,
};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};
use crate::zktls_oracle::{
    PqTlsnOracleTranscript, ZkTlsDischargeTranscript, ZkTlsSessionTranscript, ZkTlsTranscript,
};

const MAX_WORDS: usize = MAX_WIRE_BYTES / 8;
const MAX_DIGESTS: usize = 131_072;
const MAX_CALL_BLOB: usize = MAX_WIRE_BYTES;
const MAX_CO_RECEIPT_DELTAS: usize = 4096;
const MAX_CLEARING_WORDS: usize = 4096;
const MAX_CHECKPOINT_TURNS: usize = 4096;
const MAX_EPHEMERAL_LINKS: usize = 65_536;
const MAX_NFT_RUNS: usize = 65_536;
const MAX_DARK_ORDERS: usize = 65_536;
const MAX_DPWT_PATH: usize = 4096;
const ED448_PUBLIC_KEY_BYTES: usize = 57;
const ED448_SIGNATURE_BYTES: usize = 114;

fn invalid<T>(what: &'static str) -> Result<T, WireError> {
    Err(WireError::Invalid(what))
}

fn put_words(out: &mut WireWriter, words: &[u64]) {
    out.u32(u32::try_from(words.len()).expect("word vector fits u32"));
    out.words(words);
}

fn get_words(r: &mut WireReader<'_>, cap: usize) -> Result<Vec<u64>, WireError> {
    let n = r.count(8, cap)?;
    r.words(n)
}

fn put_usizes(out: &mut WireWriter, values: &[usize]) {
    out.u32(u32::try_from(values.len()).expect("index vector fits u32"));
    for &value in values {
        out.usize(value);
    }
}

fn get_usizes(r: &mut WireReader<'_>, cap: usize) -> Result<Vec<usize>, WireError> {
    let n = r.count(8, cap)?;
    let mut values = Vec::with_capacity(n);
    for _ in 0..n {
        values.push(r.usize()?);
    }
    Ok(values)
}

fn put_digests<const N: usize>(out: &mut WireWriter, digests: &[[u8; N]]) {
    out.u32(u32::try_from(digests.len()).expect("digest vector fits u32"));
    for digest in digests {
        out.raw(digest);
    }
}

fn get_digests<const N: usize>(r: &mut WireReader<'_>, cap: usize) -> Result<Vec<[u8; N]>, WireError> {
    let n = r.count(N, cap)?;
    let mut digests = Vec::with_capacity(n);
    for _ in 0..n {
        digests.push(r.arr()?);
    }
    Ok(digests)
}

fn put_option_digest(out: &mut WireWriter, digest: &Option<[u8; 50]>) {
    out.flag(digest.is_some());
    if let Some(digest) = digest {
        out.raw(digest);
    }
}

fn get_option_digest(r: &mut WireReader<'_>) -> Result<Option<[u8; 50]>, WireError> {
    if r.flag()? { Ok(Some(r.arr()?)) } else { Ok(None) }
}

fn put_option_u64(out: &mut WireWriter, value: Option<u64>) {
    out.flag(value.is_some());
    if let Some(value) = value {
        out.u64(value);
    }
}

fn get_option_u64(r: &mut WireReader<'_>) -> Result<Option<u64>, WireError> {
    if r.flag()? { Ok(Some(r.u64()?)) } else { Ok(None) }
}

fn put_profile(out: &mut WireWriter, profile: BinZkProfile) {
    out.u8(profile.id());
}

fn get_profile(r: &mut WireReader<'_>) -> Result<BinZkProfile, WireError> {
    BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("proof profile"))
}

fn put_opening_tag(out: &mut WireWriter) {
    out.u8(dsig_slab::zk::UNIFORM_OPENING_WIRE_TAG);
}

fn check_opening_tag(r: &mut WireReader<'_>) -> Result<(), WireError> {
    if r.u8()? != dsig_slab::zk::UNIFORM_OPENING_WIRE_TAG {
        return invalid("PCS mode");
    }
    Ok(())
}

fn put_slab_proof(out: &mut WireWriter, proof: &SlabCircuitProof) {
    out.blob(&proof.to_wire_bytes());
}

fn get_slab_proof(r: &mut WireReader<'_>) -> Result<SlabCircuitProof, WireError> {
    SlabCircuitProof::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?).map_err(WireError::nested)
}

fn get_primitive<T>(
    r: &mut WireReader<'_>,
    what: &'static str,
    decode: impl FnOnce(&[u8]) -> Option<T>,
) -> Result<T, WireError> {
    decode(r.blob(MAX_WIRE_BYTES)?).ok_or(WireError::Invalid(what))
}

fn put_deltas(out: &mut WireWriter, deltas: &[AssetDelta]) {
    out.u32(u32::try_from(deltas.len()).expect("delta vector fits u32"));
    for delta in deltas {
        out.u64(delta.asset);
        out.u64(delta.delta);
    }
}

fn get_deltas(r: &mut WireReader<'_>) -> Result<Vec<AssetDelta>, WireError> {
    let n = r.count(16, MAX_CO_RECEIPT_DELTAS)?;
    let mut deltas = Vec::with_capacity(n);
    for _ in 0..n {
        deltas.push(AssetDelta { asset: r.u64()?, delta: r.u64()? });
    }
    Ok(deltas)
}

fn put_scope(out: &mut WireWriter, scope: &GrantScope) {
    match scope {
        GrantScope::Any => out.u8(0),
        GrantScope::Bushel(bushel) => {
            out.u8(1);
            out.u64(*bushel);
        }
        GrantScope::Object(bushel, instance) => {
            out.u8(2);
            out.u64(*bushel);
            out.u64(*instance);
        }
    }
}

fn get_scope(r: &mut WireReader<'_>) -> Result<GrantScope, WireError> {
    match r.u8()? {
        0 => Ok(GrantScope::Any),
        1 => Ok(GrantScope::Bushel(r.u64()?)),
        2 => Ok(GrantScope::Object(r.u64()?, r.u64()?)),
        _ => invalid("grant scope"),
    }
}

fn put_grant(out: &mut WireWriter, grant: &AuthGrant) {
    out.u64(grant.root);
    out.u64(grant.holder);
    put_scope(out, &grant.scope);
    out.u64(grant.ops_mask);
    out.u64(grant.offset);
    out.u64(grant.cap);
    out.u64(grant.expiry_era);
    out.u32(u32::try_from(grant.caveats.len()).expect("caveat vector fits u32"));
    for caveat in &grant.caveats {
        out.u64(caveat.verifier);
        out.u64(caveat.caveat_id);
    }
}

fn get_grant(r: &mut WireReader<'_>) -> Result<AuthGrant, WireError> {
    let root = r.u64()?;
    let holder = r.u64()?;
    let scope = get_scope(r)?;
    let ops_mask = r.u64()?;
    let offset = r.u64()?;
    let cap = r.u64()?;
    let expiry_era = r.u64()?;
    let n = r.count(16, 4096)?;
    let mut caveats = Vec::with_capacity(n);
    for _ in 0..n {
        caveats.push(ThirdPartyCaveat { verifier: r.u64()?, caveat_id: r.u64()? });
    }
    Ok(AuthGrant { root, holder, scope, ops_mask, offset, cap, expiry_era, caveats })
}

fn put_hole_predicate(out: &mut WireWriter, predicate: &HolePredicate) {
    out.u64(predicate.require_accept_word);
    put_option_u64(out, predicate.max_secondary_output);
    out.flag(predicate.port_amount_hole_idx.is_some());
    if let Some(index) = predicate.port_amount_hole_idx {
        out.usize(index);
    }
}

fn get_hole_predicate(r: &mut WireReader<'_>) -> Result<HolePredicate, WireError> {
    let require_accept_word = r.u64()?;
    let max_secondary_output = get_option_u64(r)?;
    let port_amount_hole_idx = if r.flag()? { Some(r.usize()?) } else { None };
    Ok(HolePredicate { require_accept_word, max_secondary_output, port_amount_hole_idx })
}

fn put_cap_handoff(out: &mut WireWriter, handoff: &CapHandoff) {
    out.u32(handoff.cap_slot);
    out.u32(handoff.via_slot);
    put_grant(out, &handoff.child);
    out.u32(handoff.dst_slot);
    out.u64(handoff.cap_turn_seq);
    out.blob(&handoff.cap_turn_tag);
}

fn get_cap_handoff(r: &mut WireReader<'_>) -> Result<CapHandoff, WireError> {
    Ok(CapHandoff {
        cap_slot: r.u32()?,
        via_slot: r.u32()?,
        child: get_grant(r)?,
        dst_slot: r.u32()?,
        cap_turn_seq: r.u64()?,
        cap_turn_tag: r.blob(4096)?.to_vec(),
    })
}

fn put_co_receipt(out: &mut WireWriter, co: &CoReceipt) {
    out.u64(co.owner_a);
    out.u64(co.bushel_id);
    out.u64(co.instance_id);
    out.raw(&co.pre_commit_a);
    out.raw(&co.post_commit_a);
    put_deltas(out, &co.delta_a);
    out.raw(&co.port_ticket.anchor);
    out.usize(co.port_ticket.port_words);
    out.raw(&co.leg_a_vk);
    put_words(out, &co.leg_a_inner_pub_io);
    put_slab_proof(out, &co.leg_a_proof);
    out.blob(&co.membrane_vk.to_wire_bytes());
    put_option_digest(out, &co.required_c_membrane);
    put_hole_predicate(out, &co.hole_predicate);
    put_option_u64(out, co.expiry_era);
    out.flag(co.cap_handoff.is_some());
    if let Some(handoff) = &co.cap_handoff {
        put_cap_handoff(out, handoff);
    }
    out.flag(co.sem_bus_pin.is_some());
    if let Some(pin) = &co.sem_bus_pin {
        out.blob(&pin.to_wire_bytes());
    }
    put_profile(out, co.profile);
    put_opening_tag(out);
}

fn get_co_receipt(r: &mut WireReader<'_>) -> Result<CoReceipt, WireError> {
    let owner_a = r.u64()?;
    let bushel_id = r.u64()?;
    let instance_id = r.u64()?;
    let pre_commit_a = r.arr()?;
    let post_commit_a = r.arr()?;
    let delta_a = get_deltas(r)?;
    let anchor = r.arr()?;
    let port_words = r.usize()?;
    let leg_a_vk = r.arr()?;
    let leg_a_inner_pub_io = get_words(r, MAX_WORDS)?;
    let leg_a_proof = get_slab_proof(r)?;
    let membrane_vk = crate::residual_membrane::ResidualCircuitVk::from_wire_bytes(
        r.blob(MAX_WIRE_BYTES)?,
    )?;
    let required_c_membrane = get_option_digest(r)?;
    let hole_predicate = get_hole_predicate(r)?;
    let expiry_era = get_option_u64(r)?;
    let cap_handoff = if r.flag()? { Some(get_cap_handoff(r)?) } else { None };
    let sem_bus_pin = if r.flag()? {
        Some(SemBusPredicatePin::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?)
    } else {
        None
    };
    let profile = get_profile(r)?;
    check_opening_tag(r)?;
    Ok(CoReceipt {
        owner_a,
        bushel_id,
        instance_id,
        pre_commit_a,
        post_commit_a,
        delta_a,
        port_ticket: dsig_slab::blinded_port::PortAnchorTicket { anchor, port_words },
        leg_a_vk,
        leg_a_inner_pub_io,
        leg_a_proof,
        membrane_vk,
        required_c_membrane,
        hole_predicate,
        expiry_era,
        cap_handoff,
        sem_bus_pin,
        profile,
    })
}

fn put_fill_statement(out: &mut WireWriter, statement: &MembraneFillStatement) {
    out.raw(&statement.vk_digest);
    out.raw(&statement.c_membrane);
    put_words(out, &statement.counterparty_holes);
    put_words(out, &statement.outputs);
}

fn get_fill_statement(r: &mut WireReader<'_>) -> Result<MembraneFillStatement, WireError> {
    Ok(MembraneFillStatement {
        vk_digest: r.arr()?,
        c_membrane: r.arr()?,
        counterparty_holes: get_words(r, MAX_CLEARING_WORDS)?,
        outputs: get_words(r, 4096)?,
    })
}

fn put_fill(out: &mut WireWriter, fill: &CounterpartyFill) {
    out.u64(fill.owner_b);
    out.raw(&fill.pre_commit_b);
    out.raw(&fill.post_commit_b);
    put_deltas(out, &fill.delta_b);
    out.raw(&fill.leg_b_vk);
    put_words(out, &fill.leg_b_inner_pub_io);
    put_slab_proof(out, &fill.leg_b_proof);
    put_fill_statement(out, &fill.fill_stmt);
    put_slab_proof(out, &fill.fill_proof);
    out.flag(fill.sem_bus_discharge.is_some());
    if let Some(dis) = &fill.sem_bus_discharge {
        out.blob(&dis.to_wire_bytes());
    }
    out.u32(u32::try_from(fill.issuer_hook_discharges.len()).expect("hook discharges fit u32"));
    for h in &fill.issuer_hook_discharges {
        out.blob(&h.to_wire_bytes());
    }
}

fn get_fill(r: &mut WireReader<'_>) -> Result<CounterpartyFill, WireError> {
    Ok(CounterpartyFill {
        owner_b: r.u64()?,
        pre_commit_b: r.arr()?,
        post_commit_b: r.arr()?,
        delta_b: get_deltas(r)?,
        leg_b_vk: r.arr()?,
        leg_b_inner_pub_io: get_words(r, MAX_WORDS)?,
        leg_b_proof: get_slab_proof(r)?,
        fill_stmt: get_fill_statement(r)?,
        fill_proof: get_slab_proof(r)?,
        sem_bus_discharge: if r.flag()? {
            Some(SemBusPredicateDischarge::from_wire_bytes(
                r.blob(MAX_WIRE_BYTES)?,
            )?)
        } else {
            None
        },
        issuer_hook_discharges: {
            let n = r.count(4, 32)?;
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                out.push(crate::co_receipt::IssuerHookDischarge::from_wire_bytes(
                    r.blob(MAX_WIRE_BYTES)?,
                )?);
            }
            out
        },
    })
}

impl ConservationK4Proof {
    /// Canonical bounded `CK41` encoding, including its word, wiring, and opening proofs.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"CK41");
        out.raw(&self.anchor_tct_root);
        out.u64(self.native_asset);
        out.u64(self.fee);
        for leg in &self.legs {
            out.u64(leg.asset);
            out.u64(leg.amount);
            out.flag(leg.is_output);
            out.flag(leg.same_next);
        }
        out.blob(&self.opening.to_bytes());
        let mut coprocessors = Vec::new();
        encode_coprocessor_proofs(&self.word_proof, &[], &[], &self.wiring_proof, &mut coprocessors);
        out.blob(&coprocessors);
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"CK41" {
            return invalid("conservation proof magic");
        }
        let anchor_tct_root = r.arr()?;
        let native_asset = r.u64()?;
        let fee = r.u64()?;
        let mut legs = [ConservationK4Leg { asset: 0, amount: 0, is_output: false, same_next: false }; 4];
        for leg in &mut legs {
            *leg = ConservationK4Leg {
                asset: r.u64()?,
                amount: r.u64()?,
                is_output: r.flag()?,
                same_next: r.flag()?,
            };
        }
        let opening: ZkSlabOpening = get_primitive(&mut r, "conservation opening", ZkSlabOpening::from_bytes)?;
        let encoded = r.blob(MAX_WIRE_BYTES)?;
        r.end()?;
        let (word_proof, mul_proofs, shout_proofs, wiring_proof, rest) =
            decode_coprocessor_proofs(encoded).ok_or(WireError::Invalid("conservation coprocessor proofs"))?;
        if !rest.is_empty() || !mul_proofs.is_empty() || !shout_proofs.is_empty() {
            return invalid("conservation proof carries extra coprocessors");
        }
        let decoded = Self {
            anchor_tct_root,
            native_asset,
            fee,
            legs,
            word_proof,
            wiring_proof,
            opening,
        };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical conservation proof");
        }
        Ok(decoded)
    }
}

fn put_permuted_proof(out: &mut WireWriter, proof: &PermutedConservationK4Proof) {
    out.raw(&proof.anchor_tct_root);
    out.words(&proof.target);
    for leg in &proof.unsorted_legs {
        out.u64(leg.asset);
        out.u64(leg.amount);
        out.flag(leg.is_output);
    }
    put_slab_proof(out, &proof.slab_proof);
}

fn get_permuted_proof(r: &mut WireReader<'_>) -> Result<PermutedConservationK4Proof, WireError> {
    let anchor_tct_root = r.arr()?;
    let target = [r.u64()?, r.u64()?, r.u64()?];
    let mut unsorted_legs = [PermutedRawLeg { asset: 0, amount: 0, is_output: false }; 8];
    for leg in &mut unsorted_legs {
        *leg = PermutedRawLeg { asset: r.u64()?, amount: r.u64()?, is_output: r.flag()? };
    }
    Ok(PermutedConservationK4Proof {
        anchor_tct_root,
        target,
        unsorted_legs,
        slab_proof: get_slab_proof(r)?,
    })
}

impl AssembledCoReceipt {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"ACR1");
        put_co_receipt(&mut out, &self.co_receipt);
        put_fill(&mut out, &self.fill);
        out.blob(&self.conservation.to_wire_bytes());
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"ACR1" {
            return invalid("assembled co-receipt magic");
        }
        let co_receipt = get_co_receipt(&mut r)?;
        let fill = get_fill(&mut r)?;
        let conservation = ConservationK4Proof::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
        r.end()?;
        let decoded = Self { co_receipt, fill, conservation };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical assembled co-receipt");
        }
        Ok(decoded)
    }
}

fn put_dark_settlement(out: &mut WireWriter, settlement: &DarkFbaSettlement) {
    let auction = &settlement.auction;
    out.words(&auction.epoch);
    out.u64(auction.terms.good_asset);
    out.u64(auction.terms.quote_asset);
    out.u64(auction.terms.lot_size);
    out.u64(auction.terms.tick_base);
    out.u64(auction.terms.tick_step);
    out.u32(u32::try_from(auction.manifest.len()).expect("auction manifest fits u32"));
    for row in &auction.manifest {
        out.raw(&row.order);
        for packet in &row.packets {
            out.raw(packet);
        }
    }
    put_words(out, &auction.owners);
    out.raw(&settlement.public.input_root);
    out.words(&settlement.public.epoch);
    out.u8(settlement.public.outcome.tick);
    out.u64(settlement.public.outcome.volume);
    put_words(out, &settlement.public.notes);
    out.blob(&settlement.proof);
    out.u32(u32::try_from(settlement.openings.len()).expect("auction openings fit u32"));
    for opening in &settlement.openings {
        out.u32(opening.slot);
        out.words(&opening.opening.0);
    }
}

fn get_dark_settlement(r: &mut WireReader<'_>) -> Result<DarkFbaSettlement, WireError> {
    let epoch = [r.u64()?, r.u64()?];
    let terms = DarkSettlementTerms {
        good_asset: r.u64()?,
        quote_asset: r.u64()?,
        lot_size: r.u64()?,
        tick_base: r.u64()?,
        tick_step: r.u64()?,
    };
    let n_manifest = r.count(128, MAX_DARK_ORDERS)?;
    let mut manifest = Vec::with_capacity(n_manifest);
    for _ in 0..n_manifest {
        manifest.push(Manifest { order: r.arr()?, packets: [r.arr()?, r.arr()?, r.arr()?] });
    }
    let owners = get_words(r, MAX_DARK_ORDERS)?;
    if owners.len() != manifest.len() {
        return invalid("auction owner count");
    }
    let input_root = r.arr()?;
    let public_epoch = [r.u64()?, r.u64()?];
    let outcome = Outcome { tick: r.u8()?, volume: r.u64()? };
    let notes = get_words(r, MAX_DARK_ORDERS)?;
    let proof = r.blob(MAX_WIRE_BYTES)?.to_vec();
    let n_openings = r.count(52, MAX_DARK_ORDERS)?;
    let mut openings = Vec::with_capacity(n_openings);
    for _ in 0..n_openings {
        openings.push(DarkFillOpening {
            slot: r.u32()?,
            opening: OrderOpening([r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?]),
        });
    }
    Ok(DarkFbaSettlement {
        auction: DarkAuction { epoch, terms, manifest, owners },
        public: PublicBatch { input_root, epoch: public_epoch, outcome, notes },
        proof,
        openings,
    })
}

impl BatchCoReceipt {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"BCR1");
        out.u32(u32::try_from(self.edges.len()).expect("batch edge count fits u32"));
        for edge in &self.edges {
            put_co_receipt(&mut out, &edge.co_receipt);
            put_fill(&mut out, &edge.fill);
        }
        put_words(&mut out, &self.clearing);
        put_permuted_proof(&mut out, &self.conservation);
        out.flag(self.dark_fba.is_some());
        if let Some(dark) = &self.dark_fba {
            put_dark_settlement(&mut out, dark);
        }
        out.flag(self.matcher_fee.is_some());
        if let Some(claim) = &self.matcher_fee {
            out.u64(claim.asset);
            out.u64(claim.amount);
            out.raw(&claim.recipient_cm);
        }
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"BCR1" {
            return invalid("batch co-receipt magic");
        }
        let n_edges = r.count(1, MAX_BATCH_HALF_TURNS / 2)?;
        if n_edges == 0 {
            return invalid("empty batch co-receipt");
        }
        let mut edges = Vec::with_capacity(n_edges);
        for _ in 0..n_edges {
            edges.push(BatchEdge { co_receipt: get_co_receipt(&mut r)?, fill: get_fill(&mut r)? });
        }
        let clearing = get_words(&mut r, MAX_CLEARING_WORDS)?;
        let conservation = get_permuted_proof(&mut r)?;
        let dark_fba = if r.flag()? { Some(Box::new(get_dark_settlement(&mut r)?)) } else { None };
        let matcher_fee = if r.flag()? {
            Some(MatcherFeeClaim { asset: r.u64()?, amount: r.u64()?, recipient_cm: r.arr()? })
        } else {
            None
        };
        r.end()?;
        let decoded = Self { edges, clearing, conservation, dark_fba, matcher_fee };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical batch co-receipt");
        }
        Ok(decoded)
    }
}

impl ZkTlsTranscript {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let attestation = &self.notarized.attestation;
        let mut out = WireWriter::new();
        out.raw(b"ZTL3");
        out.raw(&self.request_nonce);
        out.blob(&self.request_ciphertext);
        out.raw(&self.request_tag);
        out.raw(&self.response_nonce);
        out.blob(&self.response_ciphertext);
        out.raw(&self.response_tag);
        out.blob(&attestation.proxy_public_key);
        out.blob(&attestation.sni_hostname);
        out.u64(attestation.timestamp_unix_s);
        out.u64(attestation.request_record_seq);
        out.u64(attestation.response_record_seq);
        out.blob(&attestation.signature);
        out.blob(&self.notarized.request_header_window);
        out.u32(u32::try_from(self.notarized.request_redacted_values.len()).expect("redaction vector fits u32"));
        for range in &self.notarized.request_redacted_values {
            out.usize(range.start);
            out.usize(range.end);
        }
        out.blob(&self.notarized.response_header_window);
        out.blob(&self.notarized.request_receipt.to_bytes());
        out.blob(&self.notarized.response_receipt.to_bytes());
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"ZTL3" {
            return invalid("zkTLS exchange transcript magic");
        }
        let request_nonce = r.arr()?;
        let request_ciphertext = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let request_tag = r.arr()?;
        let response_nonce = r.arr()?;
        let response_ciphertext = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let response_tag = r.arr()?;
        let attestation = panzk_zktls::ProxyExchangeAttestation {
            proxy_public_key: r.blob(MLDSA44_PK_LEN)?.to_vec(),
            sni_hostname: r.blob(panzk_zktls::provenance::MAX_SNI_LEN)?.to_vec(),
            timestamp_unix_s: r.u64()?,
            request_record_seq: r.u64()?,
            response_record_seq: r.u64()?,
            signature: r.blob(MLDSA44_SIG_LEN)?.to_vec(),
        };
        let request_header_window = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let n_redactions = r.count(16, 65_536)?;
        let mut request_redacted_values = Vec::with_capacity(n_redactions);
        for _ in 0..n_redactions {
            let start = r.usize()?;
            let end = r.usize()?;
            if start >= end {
                return invalid("empty or reversed request redaction range");
            }
            request_redacted_values.push(start..end);
        }
        let response_header_window = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let request_receipt = panzk_zktls::WordChaChaPolyReceipt::from_bytes(r.blob(MAX_WIRE_BYTES)?)
            .map_err(WireError::nested)?;
        let response_receipt = panzk_zktls::WordChaChaPolyReceipt::from_bytes(r.blob(MAX_WIRE_BYTES)?)
            .map_err(WireError::nested)?;
        r.end()?;
        let notarized = panzk_zktls::NotarizedHttpExchangeReceipt {
            attestation,
            request_header_window,
            request_redacted_values,
            response_header_window,
            request_receipt,
            response_receipt,
        };
        let decoded = Self {
            request_nonce,
            request_ciphertext,
            request_tag,
            response_nonce,
            response_ciphertext,
            response_tag,
            notarized,
        };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical zkTLS exchange transcript");
        }
        Ok(decoded)
    }
}

fn put_zktls_ranges(out: &mut WireWriter, ranges: &[core::ops::Range<usize>]) {
    out.u32(u32::try_from(ranges.len()).expect("zkTLS redaction vector fits u32"));
    for range in ranges {
        out.usize(range.start);
        out.usize(range.end);
    }
}

fn get_zktls_ranges(r: &mut WireReader<'_>) -> Result<Vec<core::ops::Range<usize>>, WireError> {
    let n = r.count(16, 65_536)?;
    let mut ranges = Vec::with_capacity(n);
    for _ in 0..n {
        let start = r.usize()?;
        let end = r.usize()?;
        if start >= end {
            return invalid("empty or reversed zkTLS redaction range");
        }
        ranges.push(start..end);
    }
    Ok(ranges)
}

impl ZkTlsSessionTranscript {
    /// Canonical `ZTS1` encoding of both wire records and the key-committed threshold receipt.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"ZTS1");
        out.u64(self.wire.request_seq);
        out.blob(&self.wire.request.ciphertext);
        out.raw(&self.wire.request.tag);
        out.u64(self.wire.response_seq);
        out.blob(&self.wire.response.ciphertext);
        out.raw(&self.wire.response.tag);

        let attestation = &self.receipt.attestation;
        let transcript = &attestation.transcript;
        out.usize(transcript.threshold);
        out.usize(transcript.committee_size);
        out.raw(&transcript.committee_digest);
        put_digests(&mut out, &transcript.share_commitments);
        out.blob(&transcript.sni_hostname);
        out.u64(transcript.timestamp_unix_s);
        out.raw(&transcript.hello_hash);
        out.raw(&transcript.handshake_hash);
        out.raw(&transcript.server_handshake_traffic_secret);
        out.u64(transcript.request_seq);
        out.raw(&transcript.request_digest);
        out.u64(transcript.response_seq);
        out.raw(&transcript.response_digest);
        out.u32(u32::try_from(attestation.signatures.len()).expect("notary signature vector fits u32"));
        for signature in &attestation.signatures {
            out.usize(signature.member);
            out.blob(&signature.public_key);
            out.blob(&signature.signature);
        }

        out.blob(&self.receipt.request_header_template);
        put_zktls_ranges(&mut out, &self.receipt.request_hidden_values);
        out.flag(self.receipt.request_body_reveal.is_some());
        if let Some((offset, bytes)) = &self.receipt.request_body_reveal {
            out.usize(*offset);
            out.blob(bytes);
        }
        out.blob(&self.receipt.response_template);
        put_zktls_ranges(&mut out, &self.receipt.response_hidden_header_values);
        put_zktls_ranges(&mut out, &self.receipt.response_hidden_json_strings);
        out.blob(&self.receipt.request_receipt.to_bytes());
        out.blob(&self.receipt.response_receipt.to_bytes());
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"ZTS1" {
            return invalid("key-committed zkTLS transcript magic");
        }
        let request_seq = r.u64()?;
        let request = panzk_zktls::WireRecord {
            ciphertext: r.blob(MAX_WIRE_BYTES)?.to_vec(),
            tag: r.arr()?,
        };
        let response_seq = r.u64()?;
        let response = panzk_zktls::WireRecord {
            ciphertext: r.blob(MAX_WIRE_BYTES)?.to_vec(),
            tag: r.arr()?,
        };
        let wire = panzk_zktls::ExchangeWire { request_seq, request, response_seq, response };

        let transcript = panzk_zktls::SessionExchangeTranscript {
            threshold: r.usize()?,
            committee_size: r.usize()?,
            committee_digest: r.arr()?,
            share_commitments: get_digests(&mut r, 255)?,
            sni_hostname: r.blob(panzk_zktls::provenance::MAX_SNI_LEN)?.to_vec(),
            timestamp_unix_s: r.u64()?,
            hello_hash: r.arr()?,
            handshake_hash: r.arr()?,
            server_handshake_traffic_secret: r.arr()?,
            request_seq: r.u64()?,
            request_digest: r.arr()?,
            response_seq: r.u64()?,
            response_digest: r.arr()?,
        };
        let n_signatures = r.count(1, 255)?;
        let mut signatures = Vec::with_capacity(n_signatures);
        for _ in 0..n_signatures {
            signatures.push(panzk_zktls::NotarySignature {
                member: r.usize()?,
                public_key: r.blob(MLDSA44_PK_LEN)?.to_vec(),
                signature: r.blob(MLDSA44_SIG_LEN)?.to_vec(),
            });
        }
        let attestation = panzk_zktls::ThresholdSessionAttestation { transcript, signatures };
        let request_header_template = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let request_hidden_values = get_zktls_ranges(&mut r)?;
        let request_body_reveal = if r.flag()? {
            Some((r.usize()?, r.blob(MAX_WIRE_BYTES)?.to_vec()))
        } else {
            None
        };
        let response_template = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let response_hidden_header_values = get_zktls_ranges(&mut r)?;
        let response_hidden_json_strings = get_zktls_ranges(&mut r)?;
        let request_receipt = panzk_zktls::WordChaChaPolyReceipt::from_bytes(r.blob(MAX_WIRE_BYTES)?)
            .map_err(WireError::nested)?;
        let response_receipt = panzk_zktls::WordChaChaPolyReceipt::from_bytes(r.blob(MAX_WIRE_BYTES)?)
            .map_err(WireError::nested)?;
        r.end()?;
        let receipt = panzk_zktls::SessionHttpExchangeReceipt {
            attestation,
            request_header_template,
            request_hidden_values,
            request_body_reveal,
            response_template,
            response_hidden_header_values,
            response_hidden_json_strings,
            request_receipt,
            response_receipt,
        };
        let decoded = Self { wire, receipt };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical key-committed zkTLS transcript");
        }
        Ok(decoded)
    }
}

impl PqTlsnOracleTranscript {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"ZTP1");
        out.u64(self.wire.request_seq);
        out.blob(&self.wire.request.ciphertext);
        out.raw(&self.wire.request.tag);
        out.u64(self.wire.response_seq);
        out.blob(&self.wire.response.ciphertext);
        out.raw(&self.wire.response.tag);

        let attestation = &self.receipt.attestation;
        let t = &attestation.transcript;
        out.usize(t.threshold);
        out.usize(t.committee_size);
        out.raw(&t.committee_digest);
        put_digests(&mut out, &t.share_commitments);
        out.raw(&t.session_id);
        out.raw(&t.context);
        out.u8(t.engine);
        out.blob(&t.sni_hostname);
        out.u64(t.timestamp_unix_s);
        out.u16(t.named_group);
        out.u16(t.cipher_suite);
        out.raw(&t.hello_hash);
        out.raw(&t.handshake_hash);
        out.raw(&t.opened_shts);
        out.u64(t.request_seq);
        out.raw(&t.req_record_digest);
        out.u64(t.response_seq);
        out.raw(&t.resp_record_digest);
        match t.release_binding {
            panzk_zktls::PqTlsnReleaseBinding::Relayed { sats_commit, resp_merkle_commit } => {
                out.u8(1);
                out.raw(&sats_commit);
                out.raw(&resp_merkle_commit);
            }
            panzk_zktls::PqTlsnReleaseBinding::Deferred { sats_commit, pad_commit, release_lock } => {
                out.u8(2);
                out.raw(&sats_commit);
                out.raw(&pad_commit);
                out.raw(&release_lock);
            }
            panzk_zktls::PqTlsnReleaseBinding::Sealed { sats_commit, masked_commit, release_lock } => {
                out.u8(4);
                out.raw(&sats_commit);
                out.raw(&masked_commit);
                out.raw(&release_lock);
            }
        }
        out.u32(
            u32::try_from(attestation.endorsements.len())
                .expect("pqtlsn endorsement vector fits u32"),
        );
        for e in &attestation.endorsements {
            out.usize(e.seat);
            out.raw(&e.scheme.tag_bytes());
            out.blob(&e.public_key);
            out.blob(&e.signature);
        }

        out.blob(&self.receipt.request_header_template);
        put_zktls_ranges(&mut out, &self.receipt.request_hidden_values);
        out.flag(self.receipt.request_body_reveal.is_some());
        if let Some((offset, bytes)) = &self.receipt.request_body_reveal {
            out.usize(*offset);
            out.blob(bytes);
        }
        out.blob(&self.receipt.response_template);
        put_zktls_ranges(&mut out, &self.receipt.response_hidden_header_values);
        put_zktls_ranges(&mut out, &self.receipt.response_hidden_json_strings);
        out.blob(&self.receipt.request_receipt.to_bytes());
        out.blob(&self.receipt.response_receipt.to_bytes());
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"ZTP1" {
            return invalid("pqtlsn zkTLS transcript magic");
        }
        let request_seq = r.u64()?;
        let request = panzk_zktls::WireRecord {
            ciphertext: r.blob(MAX_WIRE_BYTES)?.to_vec(),
            tag: r.arr()?,
        };
        let response_seq = r.u64()?;
        let response = panzk_zktls::WireRecord {
            ciphertext: r.blob(MAX_WIRE_BYTES)?.to_vec(),
            tag: r.arr()?,
        };
        let wire = panzk_zktls::ExchangeWire { request_seq, request, response_seq, response };

        let threshold = r.usize()?;
        let committee_size = r.usize()?;
        let committee_digest = r.arr()?;
        let share_commitments = get_digests(&mut r, 255)?;
        let session_id = r.arr()?;
        let context = r.arr()?;
        let engine = r.u8()?;
        let sni_hostname = r.blob(panzk_zktls::provenance::MAX_SNI_LEN)?.to_vec();
        let timestamp_unix_s = r.u64()?;
        let named_group = r.u16()?;
        let cipher_suite = r.u16()?;
        let hello_hash = r.arr()?;
        let handshake_hash = r.arr()?;
        let opened_shts = r.arr()?;
        let t_req_seq = r.u64()?;
        let req_record_digest = r.arr()?;
        let t_resp_seq = r.u64()?;
        let resp_record_digest = r.arr()?;
        let release_binding = match r.u8()? {
            1 => panzk_zktls::PqTlsnReleaseBinding::Relayed {
                sats_commit: r.arr()?,
                resp_merkle_commit: r.arr()?,
            },
            2 => panzk_zktls::PqTlsnReleaseBinding::Deferred {
                sats_commit: r.arr()?,
                pad_commit: r.arr()?,
                release_lock: r.arr()?,
            },
            4 => panzk_zktls::PqTlsnReleaseBinding::Sealed {
                sats_commit: r.arr()?,
                masked_commit: r.arr()?,
                release_lock: r.arr()?,
            },
            _ => return invalid("pqtlsn release binding tag"),
        };
        let transcript = panzk_zktls::PqTlsnDeferredTranscript {
            threshold,
            committee_size,
            committee_digest,
            share_commitments,
            session_id,
            context,
            engine,
            sni_hostname,
            timestamp_unix_s,
            named_group,
            cipher_suite,
            hello_hash,
            handshake_hash,
            opened_shts,
            request_seq: t_req_seq,
            req_record_digest,
            response_seq: t_resp_seq,
            resp_record_digest,
            release_binding,
        };
        let n_endorsements = r.count(1, 255)?;
        let mut endorsements = Vec::with_capacity(n_endorsements);
        for _ in 0..n_endorsements {
            let seat = r.usize()?;
            let tag_bytes: [u8; 2] = r.arr()?;
            let scheme = panzk_zktls::PqSeatScheme::from_tag_bytes(tag_bytes)
                .ok_or_else(|| WireError::Invalid("pqtlsn seat scheme tag"))?;
            let public_key = r.blob(scheme.public_key_len())?.to_vec();
            let signature = r.blob(scheme.signature_len())?.to_vec();
            endorsements.push(panzk_zktls::PqTlsnSeatEndorsement {
                seat,
                scheme,
                public_key,
                signature,
            });
        }
        let attestation = panzk_zktls::PqTlsnQuorumAttestation { transcript, endorsements };
        let request_header_template = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let request_hidden_values = get_zktls_ranges(&mut r)?;
        let request_body_reveal = if r.flag()? {
            Some((r.usize()?, r.blob(MAX_WIRE_BYTES)?.to_vec()))
        } else {
            None
        };
        let response_template = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let response_hidden_header_values = get_zktls_ranges(&mut r)?;
        let response_hidden_json_strings = get_zktls_ranges(&mut r)?;
        let request_receipt = panzk_zktls::WordChaChaPolyReceipt::from_bytes(r.blob(MAX_WIRE_BYTES)?)
            .map_err(WireError::nested)?;
        let response_receipt = panzk_zktls::WordChaChaPolyReceipt::from_bytes(r.blob(MAX_WIRE_BYTES)?)
            .map_err(WireError::nested)?;
        r.end()?;
        let receipt = panzk_zktls::PqTlsnSessionExchangeReceipt {
            attestation,
            request_header_template,
            request_hidden_values,
            request_body_reveal,
            response_template,
            response_hidden_header_values,
            response_hidden_json_strings,
            request_receipt,
            response_receipt,
        };
        let decoded = Self { wire, receipt };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical pqtlsn zkTLS transcript");
        }
        Ok(decoded)
    }
}

impl ZkTlsDischargeTranscript {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        match self {
            Self::Legacy(transcript) => transcript.to_wire_bytes(),
            Self::Session(transcript) => transcript.to_wire_bytes(),
            Self::PqTlsn(transcript) => transcript.to_wire_bytes(),
        }
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        if bytes.starts_with(b"ZTL3") {
            ZkTlsTranscript::from_wire_bytes(bytes).map(Self::Legacy)
        } else if bytes.starts_with(b"ZTS1") {
            ZkTlsSessionTranscript::from_wire_bytes(bytes).map(Self::Session)
        } else if bytes.starts_with(b"ZTP1") {
            PqTlsnOracleTranscript::from_wire_bytes(bytes).map(Self::PqTlsn)
        } else {
            invalid("zkTLS discharge transcript magic")
        }
    }
}

fn put_gap_leaf(out: &mut WireWriter, leaf: &GapLeaf) {
    out.raw(&leaf.lo);
    out.raw(&leaf.hi);
}

fn get_gap_leaf(r: &mut WireReader<'_>) -> Result<GapLeaf, WireError> {
    Ok(GapLeaf { lo: r.arr()?, hi: r.arr()? })
}

fn put_nft_witness(out: &mut WireWriter, witness: &BatchInsertWitness) {
    let statement = &witness.statement;
    out.usize(statement.depth);
    out.raw(&statement.pre_state_digest);
    out.raw(&statement.post_state_digest);
    put_digests(out, &statement.nullifiers);
    out.raw(&witness.pre_root);
    out.raw(&witness.post_root);
    out.u64(witness.pre_next_free_idx);
    out.u64(witness.post_next_free_idx);
    out.u32(u32::try_from(witness.runs.len()).expect("NFT run count fits u32"));
    for run in &witness.runs {
        out.u64(run.slot);
        put_gap_leaf(out, &run.pre_leaf);
        put_digests(out, &run.nullifiers);
    }
    out.u32(u32::try_from(witness.updates.len()).expect("NFT update count fits u32"));
    for update in &witness.updates {
        out.u64(update.idx);
        put_gap_leaf(out, &update.old_leaf);
        put_gap_leaf(out, &update.new_leaf);
        put_digests(out, &update.siblings);
        out.raw(&update.old_root);
        out.raw(&update.new_root);
    }
}

fn get_nft_witness(r: &mut WireReader<'_>) -> Result<BatchInsertWitness, WireError> {
    let depth = r.usize()?;
    let pre_state_digest = r.arr()?;
    let post_state_digest = r.arr()?;
    let nullifiers = get_digests(r, MAX_DIGESTS)?;
    let pre_root = r.arr()?;
    let post_root = r.arr()?;
    let pre_next_free_idx = r.u64()?;
    let post_next_free_idx = r.u64()?;
    let n_runs = r.count(112, MAX_NFT_RUNS)?;
    let mut runs = Vec::with_capacity(n_runs);
    for _ in 0..n_runs {
        runs.push(GapRun {
            slot: r.u64()?,
            pre_leaf: get_gap_leaf(r)?,
            nullifiers: get_digests(r, MAX_DIGESTS)?,
        });
    }
    let n_updates = r.count(312, MAX_NFT_RUNS)?;
    let mut updates = Vec::with_capacity(n_updates);
    for _ in 0..n_updates {
        updates.push(SlotUpdateWitness {
            idx: r.u64()?,
            old_leaf: get_gap_leaf(r)?,
            new_leaf: get_gap_leaf(r)?,
            siblings: get_digests(r, 40)?,
            old_root: r.arr()?,
            new_root: r.arr()?,
        });
    }
    Ok(BatchInsertWitness {
        statement: BatchInsertStatement { depth, pre_state_digest, post_state_digest, nullifiers },
        pre_root,
        post_root,
        pre_next_free_idx,
        post_next_free_idx,
        runs,
        updates,
    })
}

fn put_nft_slab_proof(out: &mut WireWriter, proof: &BatchInsertProof) {
    put_usizes(out, &proof.run_lengths);
    out.blob(&proof.opening.to_bytes());
    for bytes in [
        proof.co.frame.to_bytes(),
        proof.co.lanes.to_bytes(),
        proof.co.leaf_keccak.to_bytes(),
        proof.co.leaf_bridge.to_bytes(),
        proof.co.node_keccak.to_bytes(),
        proof.co.node_bridge.to_bytes(),
        proof.co.state_keccak.to_bytes(),
        proof.co.hash_chan.to_bytes(),
        proof.wiring.to_bytes(),
    ] {
        out.blob(&bytes);
    }
}

fn get_nft_slab_proof(r: &mut WireReader<'_>) -> Result<BatchInsertProof, WireError> {
    let run_lengths = get_usizes(r, MAX_DIGESTS)?;
    let opening = get_primitive(r, "NFT opening", SlabOpening::from_bytes)?;
    let frame = get_primitive(r, "NFT frame proof", WordAndProof::from_bytes)?;
    let lanes = get_primitive(r, "NFT lanes proof", SimdWordAndProof::from_bytes)?;
    let leaf_keccak = get_primitive(r, "NFT leaf hash proof", SpongeProof::from_bytes)?;
    let leaf_bridge = get_primitive(r, "NFT leaf bridge proof", SimdWordAndProof::from_bytes)?;
    let node_keccak = get_primitive(r, "NFT node hash proof", SpongeProof::from_bytes)?;
    let node_bridge = get_primitive(r, "NFT node bridge proof", SimdWordAndProof::from_bytes)?;
    let state_keccak = get_primitive(r, "NFT state hash proof", SpongeProof::from_bytes)?;
    let hash_chan = get_primitive(r, "NFT hash channel proof", ChannelProof::from_bytes)?;
    let wiring = get_primitive(r, "NFT wiring proof", WiringProof::from_bytes)?;
    Ok(BatchInsertProof {
        run_lengths,
        opening,
        co: GapNftCoProofs {
            frame,
            lanes,
            leaf_keccak,
            leaf_bridge,
            node_keccak,
            node_bridge,
            state_keccak,
            hash_chan,
        },
        wiring,
    })
}

fn put_nft_proof(out: &mut WireWriter, proof: &NftBatchProof) {
    match proof {
        NftBatchProof::Empty => out.u8(0),
        NftBatchProof::MerkleWitness(witness) => {
            out.u8(1);
            put_nft_witness(out, witness);
        }
        NftBatchProof::SlabProof { post_nft_root, proof, target } => {
            out.u8(2);
            out.raw(post_nft_root);
            put_nft_slab_proof(out, proof);
            // Only the security targets have a wire code; any other target (the comparison-only
            // parameters) is written as a byte the decoder refuses.
            out.u8(match target {
                BinTarget::Qrom128 => 0,
                BinTarget::Classical128 => 1,
                _ => 0xFF,
            });
        }
    }
}

fn get_nft_proof(r: &mut WireReader<'_>) -> Result<NftBatchProof, WireError> {
    match r.u8()? {
        0 => Ok(NftBatchProof::Empty),
        1 => Ok(NftBatchProof::MerkleWitness(get_nft_witness(r)?)),
        2 => {
            let post_nft_root = r.arr()?;
            let proof = Box::new(get_nft_slab_proof(r)?);
            let target = match r.u8()? {
                0 => BinTarget::Qrom128,
                1 => BinTarget::Classical128,
                _ => return invalid("NFT proof target"),
            };
            Ok(NftBatchProof::SlabProof { post_nft_root, proof, target })
        }
        _ => invalid("NFT batch proof tag"),
    }
}

fn put_block_template(out: &mut WireWriter, template: &BlockTemplate) {
    out.raw(&template.prev_hash);
    out.u64(template.height);
    out.u64(template.target);
    out.raw(&template.coinbase);
    out.raw(&template.tx_root);
}

fn get_block_template(r: &mut WireReader<'_>) -> Result<BlockTemplate, WireError> {
    Ok(BlockTemplate {
        prev_hash: r.arr()?,
        height: r.u64()?,
        target: r.u64()?,
        coinbase: r.arr()?,
        tx_root: r.arr()?,
    })
}

fn put_weight_opening(out: &mut WireWriter, opening: &Ptq1WeightOpening) {
    out.blob(&opening.blocks);
    out.u32(u32::try_from(opening.q.len()).expect("weight opening code count fits u32"));
    for &code in &opening.q {
        out.u8(code as u8);
    }
    put_digests(out, &opening.path);
}

fn get_weight_opening(r: &mut WireReader<'_>) -> Result<Ptq1WeightOpening, WireError> {
    let blocks = r.blob(MAX_WIRE_BYTES)?.to_vec();
    let n_codes = r.count(1, MAX_WIRE_BYTES)?;
    let mut q = Vec::with_capacity(n_codes);
    for _ in 0..n_codes {
        q.push(r.u8()? as i8);
    }
    Ok(Ptq1WeightOpening { blocks, q, path: get_digests(r, MAX_DPWT_PATH)? })
}

fn put_winning_tile(out: &mut WireWriter, proof: &WinningTileProof) {
    out.u16(proof.t);
    out.u16(proof.i);
    out.u16(proof.l);
    out.u16(proof.j);
    out.u8(proof.su);
    out.u8(proof.sv);
    out.raw(&proof.m_sub);
    out.blob(&proof.a_strip);
    out.blob(&proof.b_strip);
    put_digests(out, &proof.a_path);
    put_digests(out, &proof.b_path);
}

fn get_winning_tile(r: &mut WireReader<'_>) -> Result<WinningTileProof, WireError> {
    Ok(WinningTileProof {
        t: r.u16()?,
        i: r.u16()?,
        l: r.u16()?,
        j: r.u16()?,
        su: r.u8()?,
        sv: r.u8()?,
        m_sub: r.arr()?,
        a_strip: r.blob(MAX_WIRE_BYTES)?.to_vec(),
        b_strip: r.blob(MAX_WIRE_BYTES)?.to_vec(),
        a_path: get_digests(r, MAX_DPWT_PATH)?,
        b_path: get_digests(r, MAX_DPWT_PATH)?,
    })
}

fn put_lpn_winning_tile(out: &mut WireWriter, proof: &LpnWinningTileProof) {
    out.u16(proof.i);
    out.u16(proof.l);
    out.u16(proof.j);
    out.u8(proof.su);
    out.u8(proof.sv);
    out.raw(&proof.a_root);
    for value in proof.m_sub {
        out.u32(value);
    }
    out.u32(u32::try_from(proof.a_strip.len()).expect("LPN strip length fits u32"));
    for &value in &proof.a_strip {
        out.u32(value);
    }
    put_digests(out, &proof.a_path);
    put_weight_opening(out, &proof.w_opening);
}

fn get_lpn_winning_tile(r: &mut WireReader<'_>) -> Result<LpnWinningTileProof, WireError> {
    let i = r.u16()?;
    let l = r.u16()?;
    let j = r.u16()?;
    let su = r.u8()?;
    let sv = r.u8()?;
    let a_root = r.arr()?;
    let mut m_sub = [0u32; 256];
    for value in &mut m_sub {
        *value = r.u32()?;
    }
    let n_strip = r.count(4, MAX_WIRE_BYTES / 4)?;
    let mut a_strip = Vec::with_capacity(n_strip);
    for _ in 0..n_strip {
        a_strip.push(r.u32()?);
    }
    Ok(LpnWinningTileProof {
        i,
        l,
        j,
        su,
        sv,
        a_root,
        m_sub,
        a_strip,
        a_path: get_digests(r, MAX_DPWT_PATH)?,
        w_opening: get_weight_opening(r)?,
    })
}

fn put_dims(out: &mut WireWriter, dims: &Dims) {
    out.usize(dims.m);
    out.usize(dims.k);
    out.usize(dims.n);
    out.usize(dims.r);
}

fn get_dims(r: &mut WireReader<'_>) -> Result<Dims, WireError> {
    Ok(Dims { m: r.usize()?, k: r.usize()?, n: r.usize()?, r: r.usize()? })
}

fn put_digest_mode(out: &mut WireWriter, mode: DigestMode) {
    out.u8(mode as u8);
}

fn get_digest_mode(r: &mut WireReader<'_>) -> Result<DigestMode, WireError> {
    match r.u8()? {
        0 => Ok(DigestMode::TurboShake256),
        1 => Ok(DigestMode::ArxFold),
        2 => Ok(DigestMode::NhUniversalTurboShake),
        _ => invalid("DPWT digest mode"),
    }
}

fn put_dpwt(out: &mut WireWriter, checkpoint: &DpwtCheckpointBlock) {
    match &checkpoint.kind {
        DpwtTicketKind::IdleAudit { miner_pk } => {
            out.u8(0);
            out.raw(miner_pk);
        }
        DpwtTicketKind::UsefulBounty { job_id, payload_digest, miner_pk } => {
            out.u8(1);
            out.u64(*job_id);
            out.raw(payload_digest);
            out.raw(miner_pk);
        }
    }
    match &checkpoint.payload {
        DpwtProofPayload::LpnM31 { block, dims, dm } => {
            out.u8(0);
            put_block_template(out, &block.template);
            out.u64(block.timestamp_ms);
            out.u64(block.eta);
            out.raw(&block.root);
            put_lpn_winning_tile(out, &block.proof);
            put_dims(out, dims);
            put_digest_mode(out, *dm);
        }
        DpwtProofPayload::MlwePtq1 { block, dims, primes, dm } => {
            out.u8(1);
            put_block_template(out, &block.template);
            out.u64(block.timestamp_ms);
            out.u64(block.eta);
            out.raw(&block.root);
            put_winning_tile(out, &block.proof);
            put_weight_opening(out, &block.opening);
            put_dims(out, dims);
            out.u32(u32::try_from(primes.len()).expect("DPWT prime count fits u32"));
            for prime in primes {
                out.u32(prime.p);
            }
            put_digest_mode(out, *dm);
        }
    }
    out.usize(checkpoint.weight.k);
    out.usize(checkpoint.weight.n);
    out.raw(&checkpoint.weight.root);
    out.usize(checkpoint.weight_proof.leaf_index);
    out.usize(checkpoint.weight_proof.total_weights);
    put_digests(out, &checkpoint.weight_proof.path);
    out.raw(&checkpoint.signature);
    out.raw(&checkpoint.mldsa44_pk);
    out.raw(&checkpoint.mldsa44_signature);
}

fn get_dpwt(r: &mut WireReader<'_>) -> Result<DpwtCheckpointBlock, WireError> {
    let kind = match r.u8()? {
        0 => DpwtTicketKind::IdleAudit { miner_pk: r.arr::<ED448_PUBLIC_KEY_BYTES>()? },
        1 => DpwtTicketKind::UsefulBounty {
            job_id: r.u64()?,
            payload_digest: r.arr()?,
            miner_pk: r.arr::<ED448_PUBLIC_KEY_BYTES>()?,
        },
        _ => return invalid("DPWT ticket kind"),
    };
    let payload = match r.u8()? {
        0 => {
            let template = get_block_template(r)?;
            let timestamp_ms = r.u64()?;
            let eta = r.u64()?;
            let root = r.arr()?;
            let proof = get_lpn_winning_tile(r)?;
            let dims = get_dims(r)?;
            let dm = get_digest_mode(r)?;
            DpwtProofPayload::LpnM31 {
                block: LpnBlock { template, timestamp_ms, eta, root, proof },
                dims,
                dm,
            }
        }
        1 => {
            let template = get_block_template(r)?;
            let timestamp_ms = r.u64()?;
            let eta = r.u64()?;
            let root = r.arr()?;
            let proof = get_winning_tile(r)?;
            let opening = get_weight_opening(r)?;
            let dims = get_dims(r)?;
            let n_primes = r.count(4, 64)?;
            let mut primes: Vec<Prime> = Vec::with_capacity(n_primes);
            for _ in 0..n_primes {
                let p = r.u32()?;
                if p > 255 || !is_prime_u32(p) {
                    return invalid("DPWT prime modulus");
                }
                primes.push(Prime::new(p));
            }
            let dm = get_digest_mode(r)?;
            DpwtProofPayload::MlwePtq1 {
                block: Ptq1Block { template, timestamp_ms, eta, root, proof, opening },
                dims,
                primes,
                dm,
            }
        }
        _ => return invalid("DPWT payload tag"),
    };
    let weight = RegisteredPtq1Weight { k: r.usize()?, n: r.usize()?, root: r.arr()? };
    let weight_proof = WeightRegistryProof {
        leaf_index: r.usize()?,
        total_weights: r.usize()?,
        path: get_digests(r, MAX_DPWT_PATH)?,
    };
    let signature = r.arr::<ED448_SIGNATURE_BYTES>()?;
    let mldsa44_pk = r.take(MLDSA44_PK_LEN)?.to_vec();
    let mldsa44_signature = r.take(MLDSA44_SIG_LEN)?.to_vec();
    Ok(DpwtCheckpointBlock {
        kind,
        payload,
        weight,
        weight_proof,
        signature,
        mldsa44_pk,
        mldsa44_signature,
    })
}

fn put_word_bundle_proof(out: &mut WireWriter, proof: &WordBundleZkProof) {
    out.blob(&proof.opening.to_bytes());
    let mut coprocessors = Vec::new();
    encode_coprocessor_proofs(&proof.word, proof.intmul.as_slice(), &[], &proof.wiring, &mut coprocessors);
    out.blob(&coprocessors);
}

fn get_word_bundle_proof(r: &mut WireReader<'_>) -> Result<WordBundleZkProof, WireError> {
    let opening: ZkUniformOpening = get_primitive(r, "tab opening", ZkUniformOpening::from_bytes)?;
    let encoded = r.blob(MAX_WIRE_BYTES)?;
    let (word, mut intmul, shout, wiring, rest) =
        decode_coprocessor_proofs(encoded).ok_or(WireError::Invalid("tab coprocessor proofs"))?;
    if !rest.is_empty() || !shout.is_empty() || intmul.len() > 1 {
        return invalid("tab coprocessor proof shape");
    }
    Ok(WordBundleZkProof { opening, word, intmul: intmul.pop(), wiring })
}

fn put_word_bundle_statement(out: &mut WireWriter, statement: &WordBundleStatement) {
    put_words(out, &statement.pub_inputs);
    put_words(out, &statement.pub_outputs);
}

fn get_word_bundle_statement(r: &mut WireReader<'_>) -> Result<WordBundleStatement, WireError> {
    Ok(WordBundleStatement {
        pub_inputs: get_words(r, MAX_WORDS)?,
        pub_outputs: get_words(r, MAX_WORDS)?,
    })
}

fn put_claim(out: &mut WireWriter, claim: &PermutedConservationK4Claim) {
    out.raw(&claim.anchor_tct_root);
    out.words(&claim.target);
    for leg in &claim.unsorted_legs {
        out.u64(leg.asset);
        out.u64(leg.amount);
        out.flag(leg.is_output);
    }
}

fn get_claim(r: &mut WireReader<'_>) -> Result<PermutedConservationK4Claim, WireError> {
    let anchor_tct_root = r.arr()?;
    let target = [r.u64()?, r.u64()?, r.u64()?];
    let mut unsorted_legs = [PermutedRawLeg { asset: 0, amount: 0, is_output: false }; 8];
    for leg in &mut unsorted_legs {
        *leg = PermutedRawLeg { asset: r.u64()?, amount: r.u64()?, is_output: r.flag()? };
    }
    Ok(PermutedConservationK4Claim { anchor_tct_root, target, unsorted_legs })
}

fn put_slbz_proof(out: &mut WireWriter, proof: &PermutedConservationK4SlbzProof) {
    out.raw(&proof.anchor_tct_root);
    out.words(&proof.target);
    for leg in &proof.unsorted_legs {
        out.u64(leg.asset);
        out.u64(leg.amount);
        out.flag(leg.is_output);
    }
    let pub_io = PermutedConservationK4Proof::pub_io(proof.target, &proof.unsorted_legs);
    let circuit = pinned_permuted_conservation_k4_circuit().expect("pinned permuted conservation circuit");
    let params = slab_circuit_slbz_params(circuit, &pub_io, proof.slab_proof.tier)
        .expect("pinned SLBZ parameters");
    out.blob(&proof.slab_proof.to_bytes(&params));
}

fn get_slbz_proof(r: &mut WireReader<'_>) -> Result<PermutedConservationK4SlbzProof, WireError> {
    let anchor_tct_root = r.arr()?;
    let target = [r.u64()?, r.u64()?, r.u64()?];
    let mut unsorted_legs = [PermutedRawLeg { asset: 0, amount: 0, is_output: false }; 8];
    for leg in &mut unsorted_legs {
        *leg = PermutedRawLeg { asset: r.u64()?, amount: r.u64()?, is_output: r.flag()? };
    }
    let encoded = r.blob(MAX_WIRE_BYTES)?;
    let tier = SecurityTier::from_u8(*encoded.get(4).ok_or(WireError::Truncated)?)
        .ok_or(WireError::Invalid("SLBZ security tier"))?;
    let pub_io = PermutedConservationK4Proof::pub_io(target, &unsorted_legs);
    let circuit = pinned_permuted_conservation_k4_circuit().map_err(WireError::nested)?;
    let params = slab_circuit_slbz_params(circuit, &pub_io, tier).map_err(WireError::nested)?;
    let slab_proof = SlabCircuitSlbzProof::from_bytes(&params, encoded)
        .ok_or(WireError::Invalid("SLBZ circuit proof"))?;
    Ok(PermutedConservationK4SlbzProof { anchor_tct_root, target, unsorted_legs, slab_proof })
}

fn put_turn(out: &mut WireWriter, turn: &TurnEnvelope<Infallible>) {
    put_digests(out, &turn.nfs);
    put_digests(out, &turn.cms);
    out.u8(turn.era_idx);
    out.u8(match turn.bucket {
        EnvelopeBucket::Small => 0,
        EnvelopeBucket::Large => 1,
    });
    put_option_u64(out, turn.expiry_era);
    match &turn.proof {
        TurnProof::ConservationK4(proof) => {
            out.u8(0);
            out.blob(&proof.to_wire_bytes());
        }
        TurnProof::PermutedConservationK4(proof) => {
            out.u8(1);
            put_permuted_proof(out, proof);
        }
        TurnProof::BushelTab(proof) => {
            out.u8(2);
            put_bushel_tab(out, proof);
        }
        TurnProof::PaywordTab(proof) => {
            out.u8(3);
            put_payword_tab(out, proof);
        }
        TurnProof::CoReceipt(proof) => {
            out.u8(4);
            out.blob(&proof.to_wire_bytes());
        }
        TurnProof::BatchCoReceipt(proof) => {
            out.u8(5);
            out.blob(&proof.to_wire_bytes());
        }
        TurnProof::PureHashSlabBatch(claim) => {
            out.u8(6);
            put_claim(out, claim);
        }
        TurnProof::PermutedConservationK4Slbz(proof) => {
            out.u8(7);
            put_slbz_proof(out, proof);
        }
    }
}

fn put_bushel_tab(out: &mut WireWriter, proof: &BushelTabTurnProof<Infallible>) {
    out.raw(&proof.anchor_tct_root);
    let call = crate::spined::encode_signed_call(&proof.call).expect("signed call has a canonical wire form");
    out.blob(&call);
    out.words(&proof.tab_state_before.cells());
    put_word_bundle_statement(out, &proof.tab_stmt);
    put_word_bundle_proof(out, &proof.tab_proof);
    out.blob(&proof.conservation.to_wire_bytes());
}

fn get_bushel_tab(r: &mut WireReader<'_>) -> Result<BushelTabTurnProof<Infallible>, WireError> {
    let anchor_tct_root = r.arr()?;
    let call = crate::spined::decode_signed_call(r.blob(MAX_CALL_BLOB)?).map_err(WireError::nested)?;
    let cells = r.words(8)?;
    let tab_state_before = crate::bushel_host::TabState {
        asset: cells[0],
        budget: cells[1],
        grace: cells[2],
        expiry: cells[3],
        settled: cells[4],
        closed: cells[5],
        payer: cells[6],
        payee: cells[7],
    };
    let tab_stmt = get_word_bundle_statement(r)?;
    let tab_proof = get_word_bundle_proof(r)?;
    let conservation = ConservationK4Proof::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
    Ok(BushelTabTurnProof {
        anchor_tct_root,
        call,
        tab_state_before,
        tab_stmt,
        tab_proof,
        conservation,
    })
}

fn put_payword_tab(out: &mut WireWriter, proof: &PaywordTabTurnProof) {
    out.raw(&proof.anchor_tct_root);
    out.u64(proof.bushel_id);
    out.u64(proof.instance_id);
    out.raw(&proof.voucher_bytes);
    out.blob(&proof.worker_tag);
    out.blob(&proof.conservation.to_wire_bytes());
}

fn get_payword_tab(r: &mut WireReader<'_>) -> Result<PaywordTabTurnProof, WireError> {
    Ok(PaywordTabTurnProof {
        anchor_tct_root: r.arr()?,
        bushel_id: r.u64()?,
        instance_id: r.u64()?,
        voucher_bytes: r.arr()?,
        worker_tag: r.blob(MAX_PAYOUT_TAG_BYTES)?.to_vec(),
        conservation: ConservationK4Proof::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?,
    })
}

/// Longest worker tag of a PayWord settlement turn a decoder reads.
const MAX_PAYOUT_TAG_BYTES: usize = 8192;

fn get_turn(r: &mut WireReader<'_>) -> Result<TurnEnvelope<Infallible>, WireError> {
    let nfs = get_digests(r, 8)?;
    let cms = get_digests(r, 8)?;
    let era_idx = r.u8()?;
    let bucket = match r.u8()? {
        0 => EnvelopeBucket::Small,
        1 => EnvelopeBucket::Large,
        _ => return invalid("turn bucket"),
    };
    if nfs.len() != bucket.k() || cms.len() != bucket.k() {
        return invalid("turn bucket shape");
    }
    let expiry_era = get_option_u64(r)?;
    let proof = match r.u8()? {
        0 => TurnProof::ConservationK4(Box::new(ConservationK4Proof::from_wire_bytes(
            r.blob(MAX_WIRE_BYTES)?,
        )?)),
        1 => TurnProof::PermutedConservationK4(Box::new(get_permuted_proof(r)?)),
        2 => TurnProof::BushelTab(Box::new(get_bushel_tab(r)?)),
        3 => TurnProof::PaywordTab(Box::new(get_payword_tab(r)?)),
        4 => TurnProof::CoReceipt(Box::new(AssembledCoReceipt::from_wire_bytes(
            r.blob(MAX_WIRE_BYTES)?,
        )?)),
        5 => TurnProof::BatchCoReceipt(Box::new(BatchCoReceipt::from_wire_bytes(
            r.blob(MAX_WIRE_BYTES)?,
        )?)),
        6 => TurnProof::PureHashSlabBatch(Box::new(get_claim(r)?)),
        7 => TurnProof::PermutedConservationK4Slbz(Box::new(get_slbz_proof(r)?)),
        _ => return invalid("turn proof tag"),
    };
    Ok(TurnEnvelope { nfs, cms, era_idx, bucket, expiry_era, proof })
}

impl CheckpointBlock<Infallible> {
    /// Canonical bounded `SPB1` encoding of a complete daemon checkpoint block.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"SPB1");
        out.u32(u32::try_from(self.turns.len()).expect("checkpoint turn count fits u32"));
        for turn in &self.turns {
            put_turn(&mut out, turn);
        }
        put_nft_proof(&mut out, &self.nft_proof);
        out.u32(u32::try_from(self.mortal_proofs.len()).expect("mortal proof count fits u32"));
        for proof in &self.mortal_proofs {
            out.u64(proof.expiry_era);
            put_nft_proof(&mut out, &proof.nft_proof);
        }
        out.u32(u32::try_from(self.ephemeral_links.len()).expect("ephemeral link count fits u32"));
        for link in &self.ephemeral_links {
            out.usize(link.producer_turn);
            out.usize(link.producer_out_slot);
            out.usize(link.consumer_turn);
            out.usize(link.consumer_in_slot);
            out.raw(&link.cm);
            out.raw(&link.nf);
            out.u64(link.asset);
            out.u64(link.amount);
            out.raw(&link.salt);
        }
        put_dpwt(&mut out, &self.dpwt);
        out.u64(self.now_ms);
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"SPB1" {
            return invalid("checkpoint block magic");
        }
        let n_turns = r.count(4, MAX_CHECKPOINT_TURNS)?;
        let mut turns = Vec::with_capacity(n_turns);
        for _ in 0..n_turns {
            turns.push(get_turn(&mut r)?);
        }
        let nft_proof = get_nft_proof(&mut r)?;
        let n_mortal = r.count(9, 4096)?;
        let mut mortal_proofs = Vec::with_capacity(n_mortal);
        for _ in 0..n_mortal {
            mortal_proofs.push(MortalBucketBatchProof {
                expiry_era: r.u64()?,
                nft_proof: get_nft_proof(&mut r)?,
            });
        }
        let n_links = r.count(180, MAX_EPHEMERAL_LINKS)?;
        let mut ephemeral_links = Vec::with_capacity(n_links);
        for _ in 0..n_links {
            ephemeral_links.push(EphemeralLink {
                producer_turn: r.usize()?,
                producer_out_slot: r.usize()?,
                consumer_turn: r.usize()?,
                consumer_in_slot: r.usize()?,
                cm: r.arr()?,
                nf: r.arr()?,
                asset: r.u64()?,
                amount: r.u64()?,
                salt: r.arr()?,
            });
        }
        let dpwt = get_dpwt(&mut r)?;
        let now_ms = r.u64()?;
        r.end()?;
        let decoded = Self { turns, nft_proof, mortal_proofs, ephemeral_links, dpwt, now_ms };
        if decoded.to_wire_bytes() != bytes {
            return invalid("non-canonical checkpoint block");
        }
        Ok(decoded)
    }
}
