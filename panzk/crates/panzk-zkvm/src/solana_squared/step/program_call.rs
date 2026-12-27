// SPDX-License-Identifier: AGPL-3.0-or-later
//! A transparent program proof brought by a caller. The wire (`SSQPRG01`) carries
//! the verifier's main block, including the descriptor, transcript and registers.
//! For a block that cannot fit literally, SSQPRG02 omits the zero fourth
//! limb of each three-word register. Its exact decoded length is bounded
//! by the verifier room. No descriptor instructions run during decoding.
//! The receiver never loads the caller's VM code or interprets its descriptor as a
//! host allocation plan. The same verifier reads the same relative block alone at
//! admission and again inside the closing proof.
//!
//! Two account key kinds are supported:
//! - Unbound `ProvenKey::vk()` (`StateAbi { nargs: 4, nouts: 3 }`, closing lane 14):
//!   state-only user programs; nonzero custody gains are refused here.
//! - Bound `ProvenKey::bound_vk()` (`StateAbi { nargs: 4, nouts: 17 }`, closing lane 18):
//!   custody-port and context-bound programs whose outputs `[3..17)` match the leg's
//!   exact `(tx, nonce, slot, account, instance)` (`Place::outs`).

use std::sync::Arc;

use super::*;
use super::super::super::venue_circuit::general::RIGHTS_MARK;
use super::super::fold::root_room;

/// Installed alongside the root descriptors. Embedding the verifier in
/// this crate would make recording the verifier's inputs depend on itself.
pub(crate) const VERIFIER_BOOK: &str = "verifier/verifier.sembook";

const MAGIC: &[u8; 8] = b"SSQPRG01";
const PACKED: &[u8; 8] = b"SSQPRG02";
const OUTS_AT: usize = 19;
const UNBOUND_OUTS: usize = 3;
const BOUND_OUTS: usize = 17;

#[derive(Clone, Debug)]
pub struct ProgramCall {
    block: Arc<[u64]>,
    // Only immutable proof data is cached. Always check the actual claim and instance.
    verified: Arc<OnceLock<Result<(), String>>>,
}

impl ProvenLeg {
    /// Encode a single-shape program proof for wire transport. Works for
    /// both unbound `<4, 3>` (`ProvenKey::vk`) and bound `<4, 17>` (`ProvenKey::bound_vk`)
    /// registrations. The descriptor name and terms are recovered from the checked out record;
    /// the asset comes from the account's leg.
    pub fn node_bytes(&self) -> Result<Vec<u8>, StepError> {
        let name = self.shape.digest();
        let single = self.key.shapes == [name];
        let rights = self.key.shapes == [name, RIGHTS_MARK] && self.proof.statement.outs.len() == BOUND_OUTS;
        if !(single || rights) || self.key.terms != self.proof.statement.args.as_slice() {
            return Err(StepError::Shape("program registration"));
        }
        let block = self.shape.main_block(&self.proof.streams()?)?;
        if block.len() > ProgramCall::MAX_WORDS {
            let file = register_file(&block, block.len()).ok_or(StepError::Shape("program proof too large"))?;
            if block[file..].chunks_exact(4).any(|r| r[3] != 0) {
                return Err(StepError::Shape("program register padding"));
            }
        }
        Ok(encode(&block))
    }
}

// Only fixed offsets FILE and STOP are consulted. Bound the expansion
// before allocating. Every four decoded words cost at least three on wire.
fn register_file(head: &[u64], n: usize) -> Option<usize> {
    let file = usize::try_from(*head.get(8)?).ok()?.checked_mul(2)?;
    if n <= ProgramCall::MAX_WORDS || n > root_room().arena_words || file < 32 || file > n
        || !file.is_multiple_of(4) || !n.is_multiple_of(4) || n - (n - file) / 4 > ProgramCall::MAX_WORDS
    {
        return None;
    }
    Some(file)
}

fn encode(block: &[u64]) -> Vec<u8> {
    let packed = block.len() > ProgramCall::MAX_WORDS;
    let file = if packed { 2 * block[8] as usize } else { block.len() };
    let mut b = Vec::with_capacity(8 + 8 * (block.len() - (block.len() - file) / 4));
    b.extend(if packed { PACKED } else { MAGIC });
    for x in block[..file].iter().chain(block[file..].chunks_exact(4).flat_map(|r| &r[..3])) {
        b.extend(x.to_le_bytes());
    }
    b
}

impl ProgramCall {
    // Leave space in a 16 MiB hex request for the other legs and framing.
    const MAX_WORDS: usize = (1 << 20) - 8192;
    pub const MAX_BYTES: usize = 8 + 8 * Self::MAX_WORDS;

    pub fn from_node_bytes(bytes: &[u8]) -> Result<Self, String> {
        let (tag, raw) = bytes.split_at_checked(8).ok_or("program proof format")?;
        if bytes.len() > Self::MAX_BYTES || raw.len() < 32 * 8 || !raw.len().is_multiple_of(8) {
            return Err("program proof length".into());
        }
        let mut words = raw.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()));
        let block: Arc<[u64]> = if tag == PACKED {
            let head: [u64; 32] = std::array::from_fn(|_| words.next().unwrap());
            let n = usize::try_from(head[17]).ok().and_then(|v| v.checked_mul(2)).ok_or("program proof length")?;
            let file = register_file(&head, n).ok_or("program register file bounds")?;
            if raw.len() / 8 != n - (n - file) / 4 {
                return Err("program register file length".into());
            }
            let mut out = Vec::with_capacity(n);
            out.extend(head);
            out.extend(words.by_ref().take(file - head.len()));
            for r in raw[8 * file..].chunks_exact(24) {
                out.extend(r.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())));
                out.push(0);
            }
            out.into()
        } else if tag == MAGIC && raw.len().is_multiple_of(16) {
            words.collect()
        } else {
            return Err("program proof format".into());
        };
        // Descriptor.head STOP, in cells. No trailing arena, including zeros.
        if block[17] != (block.len() / 2) as u64 {
            return Err("program proof block length".into());
        }
        let call = Self { block, verified: Default::default() };
        call.record()?;
        Ok(call)
    }

    pub fn node_bytes(&self) -> Vec<u8> {
        encode(&self.block)
    }

    fn record(&self) -> Result<&[u64], String> {
        // Descriptor.head OUT (word 9) through FILE (word 8), both in cells.
        // Four descriptor-name words followed by the statement words (at least through outs[2]).
        let out = usize::try_from(self.block[9]).ok().and_then(|p| p.checked_mul(2))
            .ok_or_else(|| "program statement offset overflow".to_string())?;
        let file = usize::try_from(self.block[8]).ok().and_then(|p| p.checked_mul(2))
            .ok_or_else(|| "program register file offset overflow".to_string())?;
        if out >= file || file > self.block.len() || file - out < 4 + OUTS_AT + UNBOUND_OUTS {
            return Err("program statement outside block".into());
        }
        Ok(&self.block[out..file])
    }

    fn verify(&self) -> Result<(), String> {
        static BOOK: OnceLock<Result<SemVmProgram, String>> = OnceLock::new();
        let vm = BOOK.get_or_init(|| {
            let rooms = std::env::var_os("SSQ_L1_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
                std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/solana_squared_l1"));
            let file = rooms.parent().ok_or("missing verifier directory")?.join(VERIFIER_BOOK);
            let b = std::fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            SemVmProgram::from_lean_book_bytes(&b).map_err(|e| format!("{}: {e:?}", file.display()))
        }).as_ref().map_err(Clone::clone)?;
        // The verifier's nine regions cost one unit per activation. Reserve
        // the other half of the verifier lanes for the batch or prior closing.
        let room = root_room();
        let lanes = &room.activations[..9];
        let exec = vm.execute(0, 0, 0, lanes.iter().sum::<usize>() as u64, ZERO, self.block.to_vec())
            .map_err(|e| format!("program verifier: {e:?}"))?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.ret0 != self.block[9]
            || exec.activation_counts.len() != lanes.len()
            || exec.activation_counts.iter().zip(lanes).any(|(n, cap)| n > cap)
        {
            return Err("program proof refused or too large for a closing".into());
        }
        Ok(())
    }

    fn registration(&self, inst: &Root, claim: &Claim) -> Result<(ProvenKey, bool), String> {
        let Claim::Leg { tx, key: acct, commitment, moves, before, vk, nonce, slot } = claim else {
            return Err("a program only proves a leg".into());
        };
        let (name, s) = self.record()?.split_at(4);
        let mut pkey = ProvenKey { shapes: vec![name.try_into().unwrap()], terms: s[15..19].try_into().unwrap(), asset: moves.asset };
        // A marked key has exactly one descriptor and the rights marker.
        // The ledger selects the form, never a flag supplied by the caller.
        if pkey.bound_vk() != *vk && pkey.vk() != *vk {
            pkey.shapes.push(RIGHTS_MARK);
            if pkey.bound_vk() != *vk { return Err("unregistered bound program".into()); }
        }
        let cash = moves.lamports as u64;
        let amount = moves.amount as u64;
        if &s[4..8] != before || &s[11..15] != commitment || s[OUTS_AT + 1] != cash || s[OUTS_AT + 2] != amount {
            return Err("program proof does not authorize this leg".into());
        }
        let bound = if pkey.bound_vk() == *vk {
            if s.len() < OUTS_AT + BOUND_OUTS {
                return Err("bound program proof missing place outputs".into());
            }
            let place = Place { tx: *tx, nonce: *nonce, slot: *slot, key: *acct, inst: *inst };
            if &s[OUTS_AT + 3..OUTS_AT + BOUND_OUTS] != place.outs().as_slice() {
                return Err("bound program proof place mismatch".into());
            }
            if (moves.asset == 0 && amount != 0)
                || [cash, amount].iter().any(|x| x.wrapping_add(LIMIT) >= 2 * LIMIT)
            {
                return Err("bound program proof invalid custody gains".into());
            }
            true
        } else if pkey.vk() == *vk {
            if moves.lamports != 0 || moves.amount != 0 {
                return Err("unbound program proof cannot move custody value".into());
            }
            false
        } else {
            return Err("program proof does not authorize this leg".into());
        };
        self.verified.get_or_init(|| self.verify()).clone()?;
        Ok((pkey, bound))
    }

    /// Check that this transmitted proof authorizes `claim` on ledger `inst`.
    pub fn check_node(&self, inst: &Root, claim: &Claim) -> Result<(), String> {
        self.registration(inst, claim).map(|_| ())
    }

    pub(super) fn append(&self, inst: &Root, heap: &mut Vec<u64>, claim: &Claim) -> Result<(u64, [Root; 9]), StepError> {
        let (k, bound) = self.registration(inst, claim).map_err(|_| StepError::Refused)?;
        let Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. } = claim else {
            return Err(StepError::Refused);
        };
        let base = put(heap, self.block.iter().copied());
        let at = put(heap, k.shapes.iter().flatten().copied());
        let tag = if bound { BOUND } else { PROVED };
        Ok((tag, [*tx, *key, *commitment, moves.words(), *before, [*nonce, *slot, 0, 0],
            chain(&k.shapes), k.terms, [base, 0, at, k.shapes.len() as u64]]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn program_call_wire_framing_and_bounds() {
        assert!(ProgramCall::from_node_bytes(b"WRONGMAG").is_err());
        let mut block = vec![0u64; 64];
        block[9] = 16; // OUT = cell 16 (word 32)
        block[8] = 30; // FILE = cell 30 (word 60) -> 28 words >= 26
        block[17] = 32; // STOP = 32 cells = 64 words
        let bytes = encode(&block);
        let call = ProgramCall::from_node_bytes(&bytes).unwrap();
        assert_eq!(call.node_bytes(), bytes);
        assert_eq!(call.record().unwrap().len(), 28);
        // Trailing bytes / truncated bytes refused.
        assert!(ProgramCall::from_node_bytes(&bytes[..bytes.len() - 1]).is_err());
        assert!(ProgramCall::from_node_bytes(&[&bytes[..], &[0; 16]].concat()).is_err());
        // OUT..FILE too short or inverted refused.
        let mut bad = block.clone();
        bad[8] = 20; // 8 words < 26
        assert!(ProgramCall::from_node_bytes(&encode(&bad)).is_err());
        bad[8] = 16; // OUT == FILE
        assert!(ProgramCall::from_node_bytes(&encode(&bad)).is_err());
        bad[8] = 33; // FILE > STOP
        assert!(ProgramCall::from_node_bytes(&encode(&bad)).is_err());

        let mut big = vec![0; ProgramCall::MAX_WORDS + 4];
        big[..32].copy_from_slice(&block[..32]);
        big[8] = 32;
        big[17] = (big.len() / 2) as u64;
        big[64..68].copy_from_slice(&[4, 2, 7, 0]);
        let wire = encode(&big);
        assert_eq!(&wire[..8], PACKED);
        let restored = ProgramCall::from_node_bytes(&wire).unwrap();
        assert_eq!(&*restored.block, &big);
        assert_eq!(restored.node_bytes(), wire);
        assert!(ProgramCall::from_node_bytes(&wire[..wire.len() - 8]).is_err());
        for (index, value) in [(8, 0), (8, 33), (8, u64::MAX), (17, 32), (17, u64::MAX)] {
            let mut broken = wire.clone();
            broken[8 + index * 8..16 + index * 8].copy_from_slice(&value.to_le_bytes());
            assert!(ProgramCall::from_node_bytes(&broken).is_err());
        }
    }
}
