// SPDX-License-Identifier: AGPL-3.0-or-later
//! Std128Jorts signatures in the wired Symphony tick. Every input except
//! chain openings and Merkle siblings is public or copied from a digest.
//! The holder of a CutTheHash quorum produces the same signature format.
use std::cell::{Cell, RefCell};

use dregg_belt::jorts_keccak::{self, Keccak256, Profile, Role, address};
use dsig_field::keccak::{Fips202Sponge, State, keccak_f};

use crate::wiring::{Call, Seg};

const P: Profile = Profile::Std128Jorts;
/// Two message blocks, one grind, chains, multi-block leaf, path.
pub const PERMUTATIONS: usize = 3 + P.verify_steps() + (48 + 32 * P.chains()) / 136 + 1 + P.height();

/// The verifier names a specific leaf. The ledger still has to advance
/// its nonce across ticks. A tick rejects duplicate (seed, root, leaf).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub seed: [u8; 32],
    pub root: [u8; 32],
    pub leaf: u32,
    pub message: [u8; 32],
}

impl Claim {
    pub(crate) fn encode(&self, bytes: &mut Vec<u8>) {
        bytes.extend_from_slice(&self.seed);
        bytes.extend_from_slice(&self.root);
        bytes.extend_from_slice(&self.leaf.to_le_bytes());
        bytes.extend_from_slice(&self.message);
    }
}

/// The encoding fixes every step count. The graph requires the grind
/// call's output to equal these bytes, including all leading zeros.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hint {
    pub counter: u32,
    pub salt: [u8; 32],
    pub encoding: [u8; 32],
}

impl Hint {
    pub const BYTES: usize = 68;

    pub(crate) fn encode(&self, bytes: &mut Vec<u8>) {
        bytes.extend_from_slice(&self.counter.to_le_bytes());
        bytes.extend_from_slice(&self.salt);
        bytes.extend_from_slice(&self.encoding);
    }

    pub fn of(claim: &Claim, wire: &[u8]) -> Option<Self> {
        if wire.len() != P.wire_bytes() || wire[..4] != claim.leaf.to_le_bytes() {
            return None;
        }
        let counter = u32::from_le_bytes(wire[4..8].try_into().ok()?);
        let salt: [u8; 32] = wire[8..40].try_into().ok()?;
        if counter >= P.grind_limit() || claim.leaf as usize >= P.capacity() {
            return None;
        }
        // Obtain the encoding with the receiver's own message binding.
        #[derive(Default)]
        struct Last(Cell<[u8; 32]>);
        impl Keccak256 for Last {
            fn keccak256(&self, data: &[u8]) -> [u8; 32] {
                self.0.set(jorts_keccak::keccak256(data));
                self.0.get()
            }
        }
        let last = Last::default();
        jorts_keccak::codeword(&last, P, &claim.seed, &claim.root, claim.leaf, &salt, counter, &claim.message)?;
        Some(Self { counter, salt, encoding: last.0.get() })
    }
}

struct Trace(RefCell<Vec<State>>);

impl Keccak256 for Trace {
    fn keccak256(&self, data: &[u8]) -> [u8; 32] {
        let mut states = self.0.borrow_mut();
        let mut record = |s: &mut State| {
            states.push(*s);
            keccak_f(s);
        };
        let mut out = [0; 32];
        let mut h = Fips202Sponge::<136>::new();
        h.absorb_with(data, &mut record);
        h.squeeze_with(0x01, &mut out, record);
        out
    }
}

pub(crate) fn trace(c: &Claim, wire: &[u8]) -> Option<Vec<State>> {
    let t = Trace(RefCell::new(Vec::with_capacity(PERMUTATIONS)));
    let leaf = jorts_keccak::verify_wire_with(&t, P, &c.seed, &c.root, &c.message, wire)?;
    let inputs = t.0.into_inner();
    (leaf == c.leaf && inputs.len() == PERMUTATIONS).then_some(inputs)
}

pub(crate) fn append(calls: &mut Vec<Call>, c: &Claim, h: &Hint) -> Option<()> {
    let (digits, sum) = jorts_keccak::digits_of(P, &h.encoding);
    if sum != P.target_sum() || c.leaf as usize >= P.capacity() || h.counter >= P.grind_limit() {
        return None;
    }
    let prefix = |role, leaf, i, j| Seg::Const([&address(P, role, leaf, i, j)[..], &c.seed].concat());
    let mut emit = |data, expect| {
        let i = calls.len();
        calls.push(Call { data, expect });
        Seg::Digest(i, 32)
    };
    let binding = emit(vec![
        prefix(Role::MsgBind, c.leaf, 0, 0), Seg::Const(c.root.to_vec()),
        Seg::Const(h.salt.to_vec()), Seg::Const(c.message.to_vec()),
    ], None);
    emit(vec![prefix(Role::Grind, c.leaf, 0, h.counter), binding], Some(h.encoding.to_vec()));
    let mut tips = vec![prefix(Role::TipFold, c.leaf, 0, 0)];
    for (i, &d) in digits.iter().take(P.chains()).enumerate() {
        let mut node = Seg::Free(32);
        for step in usize::from(d)..P.w() - 1 {
            node = emit(vec![prefix(Role::ChainStep, c.leaf, i as u32, step as u32), node], None);
        }
        tips.push(node);
    }
    let mut node = emit(tips, None);
    for level in 0..P.height() {
        let idx = c.leaf >> level;
        let mut data = vec![prefix(Role::Tree, 0, level as u32, idx >> 1)];
        let sibling = Seg::Free(32);
        data.extend(if idx & 1 == 0 { [node, sibling] } else { [sibling, node] });
        node = emit(data, (level + 1 == P.height()).then(|| c.root.to_vec()));
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symphony_tick::*;
    use crate::wiring::{check_direct, total_permutations};
    use dregg_belt::{BeltLatchState, jorts_keccak::Signer};
    use dsig_keccak_gkr::stacked_boundary_words;
    use std::time::Instant;

    fn fixture() -> (Vec<Claim>, Vec<Vec<u8>>) {
        let mut signer = Signer::new(P, &[37; 32], 2, BeltLatchState::default()).unwrap();
        let seed = signer.key().public.seed.as_slice().try_into().unwrap();
        let root = signer.key().public.root.as_slice().try_into().unwrap();
        [[9; 32], [10; 32]].into_iter().map(|message| {
            let s = signer.sign(&message).unwrap();
            (Claim { seed, root, leaf: s.leaf, message }, s.wire)
        }).unzip()
    }

    #[test]
    fn jorts_tick_graph() {
        let (claims, signatures) = fixture();
        let stmt = TickStatement { anchor: [3; 50], members: vec![TickMember::Jorts(claims.clone())] };
        let hints: Vec<_> = claims.iter().zip(&signatures).map(|(c, s)| TickHint::Jorts(Hint::of(c, s).unwrap())).collect();
        let calls = wired_calls(&stmt, &hints).unwrap();
        let inputs = trace_tick(&stmt, &[TickWitness::Jorts(&signatures)]).unwrap();
        let mut outputs = inputs.clone();
        outputs.iter_mut().for_each(keccak_f);
        let table = stacked_boundary_words(&inputs, &outputs);
        assert_eq!(total_permutations(&calls), 858);
        assert_eq!(inputs.len(), 1024);
        check_direct(&calls, &table, inputs.len()).unwrap();
        let mut moved = claims.clone();
        moved[1].message[0] ^= 1;
        let other = TickStatement { members: vec![TickMember::Jorts(moved)], ..stmt.clone() };
        assert!(check_direct(&wired_calls(&other, &hints).unwrap(), &table, inputs.len()).is_err());
        let twice = TickStatement { members: vec![TickMember::Jorts(vec![claims[0].clone()]); 2], ..stmt.clone() };
        assert!(wired_calls(&twice, &[hints[0].clone(), hints[0].clone()]).is_err());
        // Tampered claim seed or leaf must fail graph verification against the honest trace.
        let mut bad_seed = claims.clone();
        bad_seed[0].seed[0] ^= 1;
        let other = TickStatement { members: vec![TickMember::Jorts(bad_seed)], ..stmt.clone() };
        assert!(check_direct(&wired_calls(&other, &hints).unwrap(), &table, inputs.len()).is_err());
        let mut bad_leaf = claims.clone();
        bad_leaf[0].leaf ^= 1;
        let other = TickStatement { members: vec![TickMember::Jorts(bad_leaf)], ..stmt.clone() };
        assert!(wired_calls(&other, &hints).is_err());
        // Forged Hint encoding (wrong target sum) and out-of-range grind counter must be rejected.
        let TickHint::Jorts(mut bad_hint) = hints[0].clone() else { unreachable!() };
        bad_hint.encoding = [0; 32];
        assert!(wired_calls(&stmt, &[TickHint::Jorts(bad_hint), hints[1].clone()]).is_err());
        let TickHint::Jorts(mut bad_ctr) = hints[0].clone() else { unreachable!() };
        bad_ctr.counter = P.grind_limit();
        assert!(wired_calls(&stmt, &[TickHint::Jorts(bad_ctr), hints[1].clone()]).is_err());
        // Tampered wire bytes (chain opening, Merkle sibling, wrong leaf, truncated wire) must be rejected.
        let mut flipped_chain = signatures[0].clone();
        flipped_chain[40] ^= 1;
        assert!(trace(&claims[0], &flipped_chain).is_none());
        let mut flipped_sib = signatures[0].clone();
        *flipped_sib.last_mut().unwrap() ^= 1;
        assert!(trace(&claims[0], &flipped_sib).is_none());
        let mut wrong_leaf_claim = claims[0].clone();
        wrong_leaf_claim.leaf ^= 1;
        assert!(Hint::of(&wrong_leaf_claim, &signatures[0]).is_none());
        assert!(Hint::of(&claims[0], &signatures[0][..signatures[0].len() - 1]).is_none());
    }

    #[test]
    fn jorts_tick_proof() {
        let (claims, signatures) = fixture();
        for n in [1, 2] {
            let stmt = TickStatement { anchor: [3; 50], members: vec![TickMember::Jorts(claims[..n].to_vec())] };
            let cells = TickCells::of(&stmt);
            let start = Instant::now();
            let proof = prove_wired_tick(&stmt, &[TickWitness::Jorts(&signatures[..n])]).unwrap();
            let proving = start.elapsed();
            let start = Instant::now();
            verify_wired_tick(&stmt, &proof).unwrap();
            let verify = start.elapsed();
            println!("Jorts n={n} {cells:?} proof_bytes={} prove={proving:?} verify={verify:?}", proof.byte_len());
            let mut wrong = stmt.clone();
            wrong.anchor[0] ^= 1;
            assert!(verify_wired_tick(&wrong, &proof).is_err());
            let mut changed = claims[..n].to_vec();
            changed[0].root[0] ^= 1;
            wrong = TickStatement { members: vec![TickMember::Jorts(changed)], ..stmt.clone() };
            assert!(verify_wired_tick(&wrong, &proof).is_err());
            let mut changed = claims[..n].to_vec();
            changed[0].seed[0] ^= 1;
            wrong = TickStatement { members: vec![TickMember::Jorts(changed)], ..stmt.clone() };
            assert!(verify_wired_tick(&wrong, &proof).is_err());
            let mut changed = claims[..n].to_vec();
            changed[0].message[0] ^= 1;
            wrong = TickStatement { members: vec![TickMember::Jorts(changed)], ..stmt.clone() };
            assert!(verify_wired_tick(&wrong, &proof).is_err());
            let mut changed = claims[..n].to_vec();
            changed[0].leaf ^= 1;
            wrong = TickStatement { members: vec![TickMember::Jorts(changed)], ..stmt };
            assert!(verify_wired_tick(&wrong, &proof).is_err());
        }
    }
}
