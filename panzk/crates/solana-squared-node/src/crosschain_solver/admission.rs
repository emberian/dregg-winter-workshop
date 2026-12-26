// SPDX-License-Identifier: AGPL-3.0-or-later
//! KeccakSlabVerifierJ128 and WhirOrderGate. The authority registers the
//! anchor independently. The solver proves against that exact anchor, using
//! the immutable records.wprg of the deployment, then asks the verifier for
//! the hand-off words by eth_call before sending either transaction.

use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{encode_vk_payload, os_entropy, prove_solana_slab_with_tier, solve_lean_wprg_trace, verify_solana_slab_host};
use dsig_solana_wire::wprg::WprgView;

use super::Word;

/// Gas and size limits for an ordinary type-2 call with an empty access
/// list. Even allowing 32 bytes for every integer and the RLP lengths,
/// the signed envelope adds less than 512 bytes.
pub const GAS_LIMIT: u64 = (1 << 24) - 1;
const MAX_DATA: usize = 131_072 - 512;
const HEADER: usize = 44;
const STATE: usize = 64 * 32;
const VERDICT: u16 = 918;

#[derive(Clone, Copy)]
pub struct Batch {
    pub seq: u64,
    pub root: Word,
    pub anchor: Word,
    pub bank_hash: Word,
}

pub(super) fn word(n: u64) -> Word {
    let mut w = [0; 32];
    w[24..].copy_from_slice(&n.to_be_bytes());
    w
}

pub(super) fn call(signature: &str, words: &[Word]) -> Vec<u8> {
    [&H.keccak256(signature.as_bytes())[..4], words.as_flattened()].concat()
}

fn dynamic(mut head: Vec<u8>, data: &[u8]) -> Vec<u8> {
    head.extend(word(data.len() as u64));
    head.extend(data);
    head.resize(head.len() + (32 - data.len() % 32) % 32, 0);
    head
}

fn limbs(bytes: &Word) -> impl Iterator<Item = u64> + '_ {
    bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap()))
}

impl Batch {
    // SolanaRecordsWprg.recordsWitnessInputs. The statement hashes ABI words,
    // while the verifier's public block contains little-endian u64s.
    fn witness(&self, program: &Word, genesis: &Word) -> Vec<u64> {
        let statement = H.keccak256_slices(&[b"DRGXC/RECORDS/v1", &[0; 16], program, genesis, &word(self.seq), &self.root, &self.anchor]);
        let mut inputs: Vec<_> = limbs(&statement).chain(limbs(program)).chain(limbs(genesis)).collect();
        inputs.push(self.seq);
        inputs.extend(limbs(&self.root).chain(limbs(&self.anchor)).chain(limbs(&self.bank_hash)));
        inputs
    }

    /// The verification key is a local deployment pin, never supplied by an order.
    pub fn prove(&self, program: &Word, genesis: &Word, wprg: &[u8], pin: Word) -> Result<Admission, String> {
        if self.seq == 0 || self.seq >= 1 << 63 || self.anchor == [0; 32] || self.bank_hash == [0; 32] {
            return Err("missing batch sequence, bank or anchor".into());
        }
        let (vk, digest) = encode_vk_payload(wprg, &[], &[]);
        if digest != pin {
            return Err("records key differs from the gate's pin".into());
        }
        let circuit = WprgView::parse(wprg).ok_or("invalid records circuit")?;
        let trace = solve_lean_wprg_trace(&circuit, &self.witness(program, genesis)).ok_or("invalid records witness")?;
        if trace.get(VERDICT as usize) != Some(&1) {
            return Err("the anchor does not authenticate this batch".into());
        }
        let public: Vec<_> = (0..21).chain([VERDICT]).map(|i| (i, trace[i as usize])).collect();
        let entropy = os_entropy().map_err(|e| e.to_string())?;
        let proved = prove_solana_slab_with_tier(&vk, &trace, &public, SolanaSecurityTier::EvmJohnson128, &entropy);
        verify_solana_slab_host(&vk, &proved).map_err(|e| format!("records proof refused locally ({e})"))?;
        Admission::split(*self, digest, proved.statements_root, &vk, &proved.proof_bytes)
    }
}

pub struct Admission {
    batch: Batch,
    preview: Vec<u8>,
    opening: Vec<u8>,
}

impl Admission {
    fn split(batch: Batch, key: Word, statements: Word, vk: &[u8], proof: &[u8]) -> Result<Self, String> {
        if proof.len() < HEADER || proof[4] != 3 {
            return Err("expected a format-3 proof".into());
        }
        let outer = 5 + 3 * (7 + usize::from(proof[7]));
        let inner = 3 + 2 * (7 + usize::from(proof[6]));
        let cursor = HEADER + usize::from(u16::from_le_bytes([proof[10], proof[11]])) + 24 * (outer + inner);
        if cursor >= proof.len() || vk.len() > MAX_DATA || proof.len() > MAX_DATA {
            return Err("missing or oversized commitment opening".into());
        }
        let front = [&(vk.len() as u32).to_be_bytes()[..], vk, &proof[..cursor]].concat();
        let preview = dynamic(call("stageFront(bytes32,bytes32,bytes,bytes32)", &[key, statements, word(128), word(0)]), &front);
        if preview.len() >= MAX_DATA {
            return Err("stageFront exceeds the transaction limit".into());
        }
        Ok(Self { batch, preview, opening: [&proof[..HEADER], &proof[cursor..]].concat() })
    }

    /// Simulate at the verifier. This call has a zero digest and is never broadcast.
    pub fn preview(&self) -> &[u8] {
        &self.preview
    }

    /// Return the two calls, respectively to the verifier and the gate.
    pub fn transactions(self, state: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
        if state.len() != STATE || state[STATE - 32..] != word(HEADER as u64) {
            return Err("invalid stageFront hand-off or cursor".into());
        }
        let mut head = call("pcsVerify(uint256[64],bytes)", &[]);
        head.extend(state);
        head.extend(word((STATE + 32) as u64));
        let packet = dynamic(head, &self.opening);
        let mut front = self.preview;
        front[100..132].copy_from_slice(&H.keccak256(&packet));
        let b = self.batch;
        let admit = dynamic(call("admitBatch(bytes32,uint64,bytes32,bytes)", &[b.root, word(b.seq), b.anchor, word(128)]), &packet);
        if admit.len() >= MAX_DATA {
            return Err("admitBatch exceeds the transaction limit".into());
        }
        Ok((front, admit))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage_commits_to_the_exact_rebased_call() {
        let batch = Batch { seq: 42, root: [1; 32], anchor: [2; 32], bank_hash: [3; 32] };
        let mut proof = vec![0; 3000];
        proof[4] = 3;
        proof[12..44].fill(7);
        let cursor = HEADER + 24 * (5 + 21 + 3 + 14);
        proof[cursor..].fill(9);
        let make = || Admission::split(batch, [4; 32], [5; 32], &[6; 20], &proof).unwrap();
        let mut state = [0; STATE];
        assert!(make().transactions(&state).is_err());
        state[STATE - 1] = 44;
        let (front, admit) = make().transactions(&state).unwrap();
        assert_eq!(front[132..164], word((24 + cursor) as u64));
        assert_eq!(admit[4..36], batch.root);
        assert_eq!(admit[68..100], batch.anchor);
        // The enclosing bytes argument pads the PCS call by 28 bytes.
        let len = u64::from_be_bytes(admit[156..164].try_into().unwrap()) as usize;
        let packet = &admit[164..164 + len];
        assert_eq!(admit[164 + len..], [0; 28]);
        assert_eq!(front[100..132], H.keccak256(packet));
        assert_eq!(packet[4..4 + STATE], state);
        let opening = &packet[4 + STATE + 64..];
        assert_eq!(opening[..HEADER], proof[..HEADER]);
        assert_eq!(opening[HEADER..HEADER + proof.len() - cursor], proof[cursor..]);
        assert!(Admission::split(batch, [0; 32], [0; 32], &[], &proof[..cursor]).is_err());
    }
}
