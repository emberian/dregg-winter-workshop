//! ML-DSA-44 presentations and folded Bushel calls. A frame carries neither the host
//! identity nor the verifier's policy. Decoding never enrolls a principal or pins a root.

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};

use super::{
    BinZkProfile, IssuerRootAttestation, PqSignature, PqVerifierKey, SlabCircuitProof, UNIFORM_VC_ATTRS,
    UniformBlindVcPresentation, UniformBlindVcStatement,
};
use crate::bushel_host::{CallAuthority, SignedCall};
use crate::spined::{Dec, get_evidence, get_op, put_evidence, put_op};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};

const MAGIC: &[u8; 4] = b"UVP1";
const FOLDED: u8 = 1;

fn put_signature(w: &mut WireWriter, vk: &PqVerifierKey, sig: &PqSignature) -> Result<(), WireError> {
    let (PqVerifierKey::MlDsa44 { public_key }, PqSignature::MlDsa44(signature)) = (vk, sig) else {
        return Err(WireError::Invalid("UVP1 requires ML-DSA-44"));
    };
    if public_key.len() != MLDSA44_PK_LEN || signature.len() != MLDSA44_SIG_LEN {
        return Err(WireError::Invalid("ML-DSA-44 key or signature length"));
    }
    w.raw(public_key);
    w.raw(signature);
    Ok(())
}

fn get_signature(r: &mut WireReader<'_>) -> Result<(PqVerifierKey, PqSignature), WireError> {
    let vk = PqVerifierKey::MlDsa44 { public_key: r.take(MLDSA44_PK_LEN)?.to_vec() };
    let sig = PqSignature::MlDsa44(r.take(MLDSA44_SIG_LEN)?.to_vec());
    Ok((vk, sig))
}

// Inverse of UniformBlindVcStatement::pub_io in the Lean circuit's public wire order.
fn get_statement(r: &mut WireReader<'_>) -> Result<UniformBlindVcStatement, WireError> {
    Ok(UniformBlindVcStatement {
        cred_root: r.arr()?,
        issuer_pk_digest: r.arr()?,
        schema_id: r.u64()?,
        issuer_epoch: r.u64()?,
        disclose_mask: r.u64()?,
        disclosed_attrs: r.words(UNIFORM_VC_ATTRS)?.try_into().expect("fixed attribute count"),
        range_lo: r.u64()?,
        range_hi: r.u64()?,
        scope: r.arr()?,
        scope_tag: r.arr()?,
        cap_root_digest: r.arr()?,
        reg_root: r.arr()?,
        leaf_holder: r.arr()?,
        eff_offset: r.u64()?,
        eff_budget: r.u64()?,
        eff_expiry: r.u64()?,
        eff_ops: r.u64()?,
        bus_port_commit: r.arr()?,
    })
}

fn finish(w: WireWriter) -> Result<Vec<u8>, WireError> {
    if w.bytes.len() > MAX_WIRE_BYTES {
        return Err(WireError::Limit("object bytes"));
    }
    Ok(w.finish())
}

impl UniformBlindVcPresentation {
    /// `UVP1` carries the profile id, 47 public words, issuer and holder key/signature
    /// pairs and a length-prefixed canonical `SLP1` proof. Epoch and root occur once.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, WireError> {
        let att = &self.issuer_attestation;
        if att.issuer_epoch != self.statement.issuer_epoch || att.cred_root != self.statement.cred_root {
            return Err(WireError::Invalid("attestation and statement disagree"));
        }
        let mut w = WireWriter::new();
        w.raw(MAGIC);
        w.u8(self.profile.id());
        w.words(&self.statement.pub_io());
        put_signature(&mut w, &att.issuer_vk, &att.signature)?;
        put_signature(&mut w, &self.holder_vk, &self.holder_signature)?;
        let proof = self.proof.to_wire_bytes();
        if proof.len() > SlabCircuitProof::MAX_WIRE_BYTES {
            return Err(WireError::Limit("SLP1 proof"));
        }
        w.blob(&proof);
        finish(w)
    }

    /// Decode one untrusted presentation. Verify it with the recipient's own
    /// [policy](super::VerificationPolicy) before acting on any public field.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(MAGIC.len())? != MAGIC {
            return Err(WireError::Invalid("UVP1 magic"));
        }
        let profile = BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("proof profile"))?;
        let statement = get_statement(&mut r)?;
        let (issuer_vk, signature) = get_signature(&mut r)?;
        let (holder_vk, holder_signature) = get_signature(&mut r)?;
        let proof_bytes = r.blob(SlabCircuitProof::MAX_WIRE_BYTES)?;
        r.end()?;
        let proof = SlabCircuitProof::from_wire_bytes(proof_bytes).map_err(WireError::nested)?;
        let issuer_attestation = IssuerRootAttestation {
            issuer_vk,
            issuer_epoch: statement.issuer_epoch,
            cred_root: statement.cred_root,
            signature,
        };
        Ok(Self { profile, statement, proof, issuer_attestation, holder_vk, holder_signature })
    }
}

/// Bushel call fields in [spined](crate::spined::encode_signed_call) order with
/// authority tag 1 and a length-prefixed `UVP1` presentation. The chain/slot-only
/// daemon rejects this tag. The receiver must have a folded-call authenticator.
pub fn encode_folded_call(call: &SignedCall<UniformBlindVcPresentation>) -> Result<Vec<u8>, WireError> {
    let CallAuthority::Folded(presentation) = &call.authority else {
        return Err(WireError::Invalid("expected folded authority"));
    };
    if call.tag.len() != MLDSA44_SIG_LEN {
        return Err(WireError::Invalid("folded call tag length"));
    }
    let mut w = WireWriter::new();
    w.u64(call.caller);
    w.u64(call.root);
    w.u8(FOLDED);
    w.blob(&presentation.to_wire_bytes()?);
    put_evidence(&mut w.bytes, &call.evidence).map_err(WireError::nested)?;
    w.u64(call.bushel_id);
    w.u64(call.instance_id);
    w.u64(call.seq);
    put_op(&mut w.bytes, &call.op);
    w.blob(&call.tag);
    finish(w)
}

/// Decode exactly one untrusted folded call, including its discharge evidence.
/// Submit it to a [host](crate::bushel_host::BushelHost) configured with its own
/// deployment id, enrolled principals, proof profile, clock and pinned roots.
pub fn decode_folded_call(bytes: &[u8]) -> Result<SignedCall<UniformBlindVcPresentation>, WireError> {
    if bytes.len() > MAX_WIRE_BYTES {
        return Err(WireError::Limit("object bytes"));
    }
    let mut d = Dec(bytes);
    let caller = d.u64().map_err(WireError::nested)?;
    let root = d.u64().map_err(WireError::nested)?;
    if d.u8().map_err(WireError::nested)? != FOLDED {
        return Err(WireError::Invalid("expected folded authority"));
    }
    let n = d.u32().map_err(WireError::nested)? as usize;
    let presentation = d.take(n).map_err(WireError::nested)?;
    let evidence = get_evidence(&mut d).map_err(WireError::nested)?;
    let bushel_id = d.u64().map_err(WireError::nested)?;
    let instance_id = d.u64().map_err(WireError::nested)?;
    let seq = d.u64().map_err(WireError::nested)?;
    let op = get_op(&mut d).map_err(WireError::nested)?;
    if d.u32().map_err(WireError::nested)? as usize != MLDSA44_SIG_LEN {
        return Err(WireError::Invalid("folded call tag length"));
    }
    let tag = d.take(MLDSA44_SIG_LEN).map_err(WireError::nested)?.to_vec();
    d.end().map_err(WireError::nested)?;
    let authority = CallAuthority::Folded(UniformBlindVcPresentation::from_wire_bytes(presentation)?);
    Ok(SignedCall { caller, root, authority, evidence, bushel_id, instance_id, seq, op, tag })
}
