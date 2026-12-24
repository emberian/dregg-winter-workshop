//! Folded Bushel calls. A frame carries neither the host identity nor the verifier's policy. Decoding
//! never enrolls a principal or pins a root.

use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;

use super::UniformBlindVcPresentation;
use super::presentation::finish;
use crate::bushel_host::{CallAuthority, SignedCall};
use crate::spined::{Dec, get_evidence, get_op, put_evidence, put_op};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireWriter};

const FOLDED: u8 = 1;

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
