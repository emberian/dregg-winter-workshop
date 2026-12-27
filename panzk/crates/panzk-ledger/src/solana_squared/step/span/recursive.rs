// SPDX-License-Identifier: AGPL-3.0-or-later
//! Streaming binary spans. The registered fold book checks transparent
//! children, including earlier folds. The final one-child book pins the
//! registry. Its proof authenticates the public tables used by the host
//! Π_GBF2 decider. Neither a bare table nor a bare SSQBDEC1 receipt proves
//! that a ledger ran.

#[path = "mosaic.rs"]
pub mod mosaic;

use super::super::{
    FUEL, ProvingTape, Root, StepError, chain, flows,
    claims::Claim,
    closing::{BelowLeg, OrdersLegs, ProvenLeg, RightsLegs, Shown, closing_book},
    fold::{Child, FoldBook, Keys, Told, fold_book},
    l1::{L1Proof, Opening1},
};
use crate::sem_vm::{SemOutcome, SemVmStatement};
use dsig_binfield::{
    BinExt192 as E, BinTranscript, GF2_64,
    mosaic_gbf2::{
        DeferredAccState, Gbf2BatchFoldProof, MosaicSubcubeDesc, OuterAccClaim,
        prove_gbf2_batch_fold, verify_gbf2_batch_fold,
    },
    poly::mle_eval,
    tower::gf64_to_wiedemann64,
};
use dsig_slab::mosaic_vk::{MosaicVkArtifact, derive_mosaic_vk};
use dsig_solana_wire::{
    bridge_vault::RootPublicFrame,
    field::Ext3 as Wire,
    ssqbdec1::{self, Circuit, Frame},
};
use sha2::{Digest, Sha256};

type Result<T> = std::result::Result<T, StepError>;

/// At most one complete subtree per height. Closing from low to high
/// joins the older prefix on the left of the accumulated suffix.
fn dyadic<T>(
    leaves: impl IntoIterator<Item = Result<T>>,
    mut join: impl FnMut(T, T) -> Result<T>,
) -> Result<T> {
    let mut frontier: Vec<Option<T>> = Vec::new();
    for leaf in leaves {
        let mut carry = leaf?;
        let mut h = 0;
        while h < frontier.len() {
            let Some(left) = frontier[h].take() else {
                break;
            };
            carry = join(left, carry)?;
            h += 1;
        }
        if h == frontier.len() {
            frontier.push(None);
        }
        frontier[h] = Some(carry);
    }
    let mut suffix = None;
    for older in frontier.into_iter().flatten() {
        suffix = Some(match suffix {
            Some(right) => join(older, right)?,
            None => older,
        });
    }
    suffix.ok_or(StepError::Shape("empty recursive span"))
}

fn sha(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}
fn bytes(v: &[u64]) -> Vec<u8> {
    v.iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn wire(v: E) -> Wire {
    Wire(v.0.map(|x| gf64_to_wiedemann64(x).0))
}

/// A fixed-size statement and a descriptor digest. Both are taken from
/// the book or locally derived from the agreed public frame.
struct Boundary {
    words: Vec<u64>,
    shape: Root,
}

/// Fixed public input to the receiver. The action count and the three
/// ordered digests are the fold book's outputs. Exit count and total must
/// come from the receiver's own accounting of the exit list. The book
/// authenticates the digest of that list, not these two aggregates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootStatement {
    pub inst: Root,
    pub pre: Root,
    pub post: Root,
    pub acts: u64,
    pub claims: Root,
    pub inputs: Root,
    pub exits: Root,
    pub exits_count: u64,
    pub exits_total: u64,
}

impl RootStatement {
    /// Form once when recording the ordered lists. A caller still has to
    /// discharge the claims named by the claims digest.
    pub fn from_told(t: &Told) -> Result<Self> {
        Ok(Self {
            inst: t.inst,
            pre: t.pre,
            post: t.post,
            acts: t.acts,
            claims: chain(&t.claims),
            inputs: flows(1, &t.deposits),
            exits: flows(2, &t.exits),
            exits_count: t.exits.len() as u64,
            exits_total: t
                .exits
                .iter()
                .try_fold(0u64, |a, x| a.checked_add(x.lamports()))
                .ok_or(StepError::Refused)?,
        })
    }

    fn outputs(&self) -> Vec<u64> {
        [&[self.acts][..], &self.claims, &self.inputs, &self.exits].concat()
    }

    fn boundary(&self, shape: Root) -> Boundary {
        Boundary {
            words: [self.inst.as_slice(), &self.pre, &self.post, &self.outputs()].concat(),
            shape,
        }
    }
}

struct Pair {
    tr: BinTranscript,
    claims: Vec<OuterAccClaim<E>>,
    eval: Vec<Vec<E>>,
    structure: Vec<Vec<E>>,
}

impl Pair {
    fn new(pair: [Boundary; 2]) -> Self {
        let mut tr = BinTranscript::new(b"SSQ/span/pair/v1");
        let mut claims = Vec::new();
        let mut eval = Vec::new();
        let mut structure = Vec::new();
        let table = |v: &[u64]| {
            let mut t: Vec<_> = v.iter().map(|&x| E::from_gf64(GF2_64(x))).collect();
            t.resize(256, E::ZERO);
            t
        };
        for b in &pair {
            tr.absorb_count(b"size", b.words.len());
            tr.absorb_words(b"statement", &b.words);
            tr.absorb_words(b"shape", &b.shape);
        }
        for b in pair {
            let t = table(&b.words);
            let s = table(&b.shape);
            let x = tr.challenge_fields(8);
            let y = tr.challenge_fields(8);
            claims.push(OuterAccClaim {
                word_root: sha(&bytes(&b.words)),
                vk_digest: sha(&bytes(&b.shape)),
                eval_target: mle_eval(&t, &x),
                gbf_struct_target: mle_eval(&s, &y),
                eval_point: x,
                struct_point: y,
                step_rbr_charge: 0,
            });
            eval.push(t);
            structure.push(s);
        }
        Self {
            tr,
            claims,
            eval,
            structure,
        }
    }

    fn prove(&self) -> Result<Gbf2BatchFoldProof<E>> {
        prove_gbf2_batch_fold(
            &mut self.tr.clone(),
            &self.claims,
            &self.eval,
            &self.structure,
        )
        .map(|p| p.0)
        .map_err(|_| StepError::Refused)
    }

    // The two public tables of each child are available in full. Open the
    // actual subcubes at the verifier's x points, even at internal nodes.
    fn check(
        self,
        proof: &Gbf2BatchFoldProof<E>,
        state: &mut DeferredAccState<E>,
    ) -> Result<[Wire; 8]> {
        let mut tr = self.tr;
        verify_gbf2_batch_fold(&mut tr, state, &self.claims, proof)
            .map_err(|_| StepError::Refused)?;
        let [ob] = state.pending_reduced.as_slice() else {
            return Err(StepError::Refused);
        };
        if ob.batch_len != 2 || ob.r_eval_k.len() != 1 || ob.r_struct_k.len() != 1 {
            return Err(StepError::Refused);
        }
        let desc = MosaicSubcubeDesc::pack_layout(&[(0, 8), (1, 8)]);
        let (mut e, mut s) = ([E::ZERO; 2], [E::ZERO; 2]);
        for k in 0..2 {
            let g = desc
                .assemble_table(&[(0, &self.eval[k]), (1, &self.structure[k])])
                .map_err(|_| StepError::Refused)?;
            e[k] = desc
                .eval_subcube(&g, 0, &ob.r_eval_x)
                .map_err(|_| StepError::Refused)?;
            s[k] = desc
                .eval_subcube(&g, 1, &ob.r_struct_x)
                .map_err(|_| StepError::Refused)?;
        }
        let w = [
            e[0],
            e[1],
            ob.r_eval_k[0],
            ob.claimed_eval_val,
            s[0],
            s[1],
            ob.r_struct_k[0],
            ob.claimed_struct_val,
        ];
        state
            .discharge_next_reduced_fold(&e, &s)
            .map_err(|_| StepError::Refused)?;
        if !state.decider_checks_pass() {
            return Err(StepError::Refused);
        }
        Ok(w.map(wire))
    }

    // A single decision promotes all accumulated child claims. At the
    // receiver LastProof already authenticates the folded statement,
    // so only its final pair needs to be replayed.
    fn finish(
        self,
        proof: &Gbf2BatchFoldProof<E>,
        state: &mut DeferredAccState<E>,
    ) -> Result<[Wire; 8]> {
        let w = self.check(proof, state)?;
        if !state.decide_root_flush() || !state.is_flushed() {
            return Err(StepError::Refused);
        }
        Ok(w)
    }
}

/// For each reduced pair check (v0 + v1) r = claim + v0. Rows
/// two and three check the two halves of the public frame. The host
/// independently checks the entire witness commitment below.
fn circuit() -> Circuit {
    let mut m = [[Wire::ZERO; 256]; 4];
    for i in 0..2 {
        let j = 4 * i;
        for k in [j, j + 1] {
            m[0][8 * k + i] = Wire::ONE;
        }
        m[1][8 * (j + 2) + i] = Wire::ONE;
        for k in [j, j + 3] {
            m[2][8 * k + i] = Wire::ONE;
        }
        for k in 16 * i..16 * i + 16 {
            m[2][8 * k + 4 + i + 2] = Wire::ONE;
        }
        m[2][8 * (8 + i) + i + 2] = Wire::ONE;
    }
    Circuit(m)
}

/// The .mosvk container here carries the encoded matrix root of this
/// particular four-row relation. This registration is fixed across spans.
pub fn registration() -> MosaicVkArtifact {
    let raw = circuit().registration(sha);
    let desc = MosaicSubcubeDesc::decode_bytes(&raw[..80]).expect("four aligned matrix subcubes");
    let gbf_structure_root = raw[80..].try_into().expect("32-byte root");
    let vk = derive_mosaic_vk(&desc, &gbf_structure_root);
    MosaicVkArtifact {
        desc,
        gbf_structure_root,
        vk,
    }
}

/// 32-byte `SSQBMOS2` `decider_key_id` of the 4-row (`gateVars = 2`) `circuit()` above.
/// Because every 256-byte frame admits a trivial witness (F1), this key MUST never be used
/// to authorize a live or custody network vault.
pub fn four_row_demo_key_id() -> [u8; 32] {
    circuit().key_id(sha)
}

/// The expected frame comes from the receiver. Check every ledger field
/// against the proved statement and the ordered lists it names.
fn root_pair(t: &RootStatement, registry: Root, frame: &Frame) -> Result<Pair> {
    let words: [u64; 32] =
        std::array::from_fn(|i| u64::from_le_bytes(frame[8 * i..8 * i + 8].try_into().unwrap()));
    let (inst, f, _, _) = RootPublicFrame::from_decider_words(&words);
    if inst != t.inst
        || f.pre_root != t.pre
        || f.post_root != t.post
        || f.inputs_chain != t.inputs
        || f.exits_root != t.exits
        || f.exits_count != t.exits_count
        || f.exits_total != t.exits_total
    {
        return Err(StepError::Refused);
    }
    Ok(Pair::new([
        t.boundary(registry),
        Boundary {
            words: words.to_vec(),
            shape: f.roster_or_qax_root,
        },
    ]))
}

fn assignment(frame: &Frame, values: [Wire; 8]) -> [Wire; 32] {
    let mut w = [Wire::ZERO; 32];
    w[..8].copy_from_slice(&values);
    for (i, chunk) in frame.chunks_exact(8).enumerate() {
        w[8 + i / 16] += Wire([u64::from_le_bytes(chunk.try_into().unwrap()), 0, 0]);
    }
    w
}

pub struct Reduction {
    pub fold: Gbf2BatchFoldProof<E>,
    pub payload: Vec<u8>,
}

impl Reduction {
    fn prove(
        t: &RootStatement,
        registry: Root,
        frame: &Frame,
        state: &mut DeferredAccState<E>,
    ) -> Result<Self> {
        let pair = root_pair(t, registry, frame)?;
        let fold = pair.prove()?;
        let w = assignment(frame, pair.finish(&fold, state)?);
        let c = circuit();
        let payload = c
            .prove(sha, c.key_id(sha), frame, &w)
            .map_err(|_| StepError::Refused)?;
        Ok(Self { fold, payload })
    }

    fn check(&self, t: &RootStatement, registry: Root, frame: &Frame, mosvk: &[u8]) -> Result<()> {
        if MosaicVkArtifact::from_mosvk_bytes(mosvk) != Some(registration()) {
            return Err(StepError::Refused);
        }
        let w = assignment(
            frame,
            root_pair(t, registry, frame)?.finish(&self.fold, &mut DeferredAccState::new())?,
        );
        let opened = ssqbdec1::verify(sha, circuit().key_id(sha), frame, &self.payload)
            .map_err(|_| StepError::Refused)?;
        if opened.witness_root != ssqbdec1::witness_root(sha, &w) {
            return Err(StepError::Refused);
        }
        Ok(())
    }
}

struct Node<T> {
    told: Told,
    shape: Root,
    proof: T,
}

fn merge<T>(
    state: &mut DeferredAccState<E>,
    l: Node<T>,
    r: Node<T>,
    prove: impl FnOnce(&Told, T, T) -> Result<(Root, T)>,
) -> Result<Node<T>> {
    let told = l
        .told
        .then(&r.told)
        .ok_or(StepError::Shape("discontinuous or oversized span"))?;
    let pair = Pair::new([
        RootStatement::from_told(&l.told)?.boundary(l.shape),
        RootStatement::from_told(&r.told)?.boundary(r.shape),
    ]);
    let fold = pair.prove()?;
    pair.check(&fold, state)?;
    let (shape, proof) = prove(&told, l.proof, r.proof)?;
    Ok(Node { told, shape, proof })
}

/// Evidence in claim order. A program is a proof under the descriptor
/// named by the account's ProvenKey. It is not a native verifier result.
/// Orders consume the signed orders and the following program leg together.
#[derive(Clone, Copy, Debug)]
pub enum Discharge<'a> {
    Program(&'a ProvenLeg),
    /// The same of an account whose proofs say where the leg is (`ProvenKey::bound_vk`).
    Bound(&'a ProvenLeg),
    Orders(&'a OrdersLegs, &'a ProvenLeg),
    /// A transaction of bearer rights: the legs of its programs, which know of rights, and the proof of its other claims. One closing takes them together.
    Rights(&'a [ProvenLeg], &'a RightsLegs),
    Ledger(&'a BelowLeg),
}

impl<'a> Discharge<'a> {
    /// What shows the next claims, in their order, and leave the claims after them.
    fn take(self, claims: &mut &'a [Claim]) -> Result<Vec<Shown<'a>>> {
        if let Self::Rights(programs, rights) = self {
            let mut shown = Vec::new();
            for p in programs {
                shown.push(Self::Bound(p).one(claims)?);
            }
            *claims = claims.get(rights.claims..).ok_or(StepError::Shape("missing claims of a transaction of rights"))?;
            shown.push(Shown::Rights(rights));
            return Ok(shown);
        }
        Ok(vec![self.one(claims)?])
    }

    fn one(self, claims: &mut &'a [Claim]) -> Result<Shown<'a>> {
        let missing = StepError::Shape("missing leg for a closing");
        let n = match self {
            Self::Orders(orders, _) => orders.proof.statement.outs.first().copied()
                .and_then(|n| usize::try_from(n).ok()).filter(|n| *n > 0)
                .ok_or(StepError::Shape("missing order count"))?,
            _ => 0,
        };
        let (claim, rest) = claims.get(n..).and_then(|s| s.split_first()).ok_or(missing)?;
        let Claim::Leg { vk, moves, .. } = claim else {
            return Err(StepError::Shape("a closing needs a leg"));
        };
        *claims = rest;
        match self {
            Self::Program(p) | Self::Orders(_, p)
                if p.key.asset != moves.asset || p.key.vk() != *vk || !p.key.shapes.contains(&p.shape.digest()) =>
                    Err(StepError::Shape("program outside the leg's registered key")),
            Self::Bound(p) if p.key.asset != moves.asset || p.key.bound_vk() != *vk || !p.key.shapes.contains(&p.shape.digest()) =>
                Err(StepError::Shape("program outside the leg's registered key")),
            Self::Program(p) => Ok(Shown::Proven(claim, p)),
            Self::Bound(p) => Ok(Shown::Bound(claim, p)),
            Self::Orders(orders, p) => Ok(Shown::Traded(orders, claim, p)),
            Self::Rights(..) => Err(StepError::Shape("a transaction of rights is not one claim")),
            Self::Ledger(p) => Ok(Shown::Below(claim, p)),
        }
    }
}

impl ProvingTape {
    /// Prove a leaf whose claims are all taken into the proof. A closing
    /// consumes the head of the remaining list. Thus even a long list of
    /// different programs uses only the registered closing room. Each
    /// orders proof must start at the empty prefix of that remaining list.
    pub fn prove_closed_child(
        &self,
        name: &str,
        keys: &Keys,
        evidence: &[Discharge<'_>],
        mut entropy: impl FnMut() -> [u8; 32],
    ) -> Result<Child> {
        let mut claims = self.claims.as_slice();
        let mut steps = Vec::new();
        for &proof in evidence {
            let shown = proof.take(&mut claims)?;
            steps.push((shown, claims.len()));
        }
        if !claims.is_empty() {
            return Err(StepError::Shape("unproved claims in a closed span"));
        }
        let mut child = self.prove_child(name, entropy())?;
        for (head, rest) in steps {
            let mut shown = head;
            shown.resize(shown.len() + rest, Shown::Left);
            child = closing_book().prove_child(&self.inst, keys, &child, &shown, entropy())?;
        }
        if !child.claims.is_empty() {
            return Err(StepError::Refused);
        }
        Ok(child)
    }
}

pub struct Settlement {
    pub last: L1Proof,
    pub reduction: Reduction,
}

impl Settlement {
    /// Use a fresh seed on each invocation of entropy. Each leaf chooses
    /// its own registered room. A pair always yields another fold child.
    pub fn prove<'a>(
        root: &'static FoldBook,
        keys: &Keys,
        opening: Opening1,
        frame: &Frame,
        leaves: impl IntoIterator<Item = (&'a ProvingTape, &'a str)>,
        entropy: impl FnMut() -> [u8; 32],
    ) -> Result<(Self, Told)> {
        Self::assemble(root, keys, opening, frame,
            leaves.into_iter().map(|(t, name)| (t, name, None)), entropy)
    }

    /// Discharge every claim inside each leaf before reducing the public
    /// boundaries. Unlike `prove`, this refuses a missing claim proof.
    pub fn prove_closed<'a>(
        root: &'static FoldBook,
        keys: &Keys,
        opening: Opening1,
        frame: &Frame,
        leaves: impl IntoIterator<Item = (&'a ProvingTape, &'a str, &'a [Discharge<'a>])>,
        entropy: impl FnMut() -> [u8; 32],
    ) -> Result<(Self, Told)> {
        Self::assemble(root, keys, opening, frame,
            leaves.into_iter().map(|(t, name, proofs)| (t, name, Some(proofs))), entropy)
    }

    fn assemble<'a>(
        root: &'static FoldBook,
        keys: &Keys,
        opening: Opening1,
        frame: &Frame,
        leaves: impl Iterator<Item = (&'a ProvingTape, &'a str, Option<&'a [Discharge<'a>]>)>,
        mut entropy: impl FnMut() -> [u8; 32],
    ) -> Result<(Self, Told)> {
        if root.root_registry() != Some(keys.digest()) {
            return Err(StepError::Refused);
        }
        let seed = std::cell::RefCell::new(&mut entropy);
        let leaves = leaves.map(|(t, name, evidence)| {
            let mut told = t.told()?;
            let proof = match evidence {
                None => t.prove_child(name, seed.borrow_mut()())?,
                Some(legs) => t.prove_closed_child(name, keys, legs, || seed.borrow_mut()())?,
            };
            // The last closing, not the original tape, names the residual claims.
            told.claims.clone_from(&proof.claims);
            let shape = keys.get(proof.key).ok_or(StepError::Refused)?.digest();
            Ok(Node { told, shape, proof })
        });
        let mut state = DeferredAccState::new();
        let tree = dyadic(leaves, |l, r| {
            merge(&mut state, l, r, |t, a, b| {
                let proof =
                    fold_book().prove_child(&t.inst, keys, &[&a, &b], seed.borrow_mut()())?;
                Ok((
                    keys.get(proof.key).ok_or(StepError::Refused)?.digest(),
                    proof,
                ))
            })
        })?;
        let told = tree.told;
        let last = root.prove_l1(&told.inst, keys, &tree.proof, opening, entropy())?;
        let statement = RootStatement::from_told(&told)?;
        let reduction = Reduction::prove(&statement, keys.digest(), frame, &mut state)?;
        Ok((Self { last, reduction }, told))
    }

    /// Only the pinned one-child program, its opening policy, the public
    /// settlement and one fixed-size reduction are used at the receiver.
    pub fn verify(
        &self,
        root: &FoldBook,
        keys: &Keys,
        opening: Opening1,
        t: &Told,
        frame: &Frame,
        mosvk: &[u8],
    ) -> Result<()> {
        let statement = RootStatement::from_told(t)?;
        self.verify_root(root, keys, opening, &statement, frame, mosvk)
    }

    /// Receive a span without any external claim checks. Pin the empty
    /// chain independently of the statement supplied by the prover.
    pub fn verify_closed(
        &self,
        root: &FoldBook,
        keys: &Keys,
        opening: Opening1,
        t: &RootStatement,
        frame: &Frame,
        mosvk: &[u8],
    ) -> Result<()> {
        if t.claims != chain(&[]) {
            return Err(StepError::Refused);
        }
        self.verify_root(root, keys, opening, t, frame, mosvk)
    }

    /// Verify against the receiver's own fixed-size statement and frame.
    /// This path has no access to the list of batches, claims, deposits,
    /// exits or the prover's accumulator.
    pub fn verify_root(
        &self,
        root: &FoldBook,
        keys: &Keys,
        opening: Opening1,
        t: &RootStatement,
        frame: &Frame,
        mosvk: &[u8],
    ) -> Result<()> {
        let s = &self.last.statement;
        let expected = SemVmStatement {
            entry_region: 9,
            arg0: 0,
            arg1: 0,
            fuel_limit: FUEL,
            pre_root: t.pre,
            ret0: s.ret0,
            fuel_out: s.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: t.post,
            args: t.inst.to_vec(),
            outs: t.outputs(),
        };
        if expected != *s
            || self.last.opening != opening
            || root.root_registry() != Some(keys.digest())
        {
            return Err(StepError::Refused);
        }
        root.program()
            .verify(s, &self.last.proof, &self.last.policy())?;
        self.reduction.check(t, keys.digest(), frame, mosvk)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        sem_vm::SemTileCounts,
        solana_squared::step::{Batch, Ledger},
    };

    #[test]
    fn dyadic_order_and_depth() {
        for n in [1usize, 3, 5, 7, 13, 17, 1024] {
            let mut merges = 0;
            let tree = dyadic((0..n).map(|i| Ok((i, i + 1, 0u32))), |l, r| {
                assert_eq!(l.1, r.0);
                merges += 1;
                Ok((l.0, r.1, l.2.max(r.2) + 1))
            })
            .unwrap();
            assert_eq!(tree, (0, n, n.next_power_of_two().ilog2()));
            assert_eq!(merges, n - 1);
        }
        assert!(dyadic(Vec::<Result<()>>::new(), |_, _| Ok(())).is_err());
    }

    /// Exercise real batch executions and the public reductions independently
    /// of the large transparent child prover.
    #[test]
    fn three_shapes_five_batches() {
        let mut at = Ledger::genesis(vec![], &[]).unwrap();
        let inst = [9, 2, 3, 7];
        let pre = at.root();
        let mut shapes = std::collections::BTreeSet::new();
        let mut nodes = vec![];
        for count in [1, 2, 3, 2, 1] {
            let mut b = Batch::new(inst, &at);
            for _ in 0..count {
                b.tick();
            }
            at = b.ledger().clone();
            let tape = b.proving_tape();
            let exec = tape.run().unwrap();
            let t = tape.told().unwrap();
            assert_eq!(
                (exec.statement.pre_root, exec.statement.settled_root),
                (t.pre, t.post)
            );
            let c = SemTileCounts::of(&exec);
            let words: Vec<_> = c
                .activations
                .into_iter()
                .chain([c.arena_words, c.hash_ops])
                .map(|x| x as u64)
                .collect();
            let d = sha(&bytes(&words));
            let shape: Root = std::array::from_fn(|i| {
                u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap())
            });
            shapes.insert(shape);
            nodes.push(Ok(Node {
                told: t,
                shape,
                proof: 0u32,
            }));
        }
        assert_eq!(shapes.len(), 3);
        let start = std::time::Instant::now();
        let registry = chain(&shapes.into_iter().collect::<Vec<_>>());
        let mut state = DeferredAccState::new();
        let tree = dyadic(nodes, |l, r| {
            merge(&mut state, l, r, |_, a, b| Ok((registry, a.max(b) + 1)))
        })
        .unwrap();
        assert_eq!(tree.proof, 3);
        assert_eq!(state.claims_root.len(), 8);
        assert!(state.pending_reduced.is_empty());
        assert!(state.decided.is_empty());
        assert_eq!(state.last_decider_verdict, None);
        let t = RootStatement::from_told(&tree.told).unwrap();
        assert_eq!((t.pre, t.post), (pre, at.root()));
        let mut wrong = t;
        wrong.pre[0] ^= 1;
        let mut discontinuous = tree.told;
        discontinuous.pre = wrong.pre;
        assert!(discontinuous.then(&discontinuous).is_none());
        let frame: Frame = bytes(
            &RootPublicFrame {
                pre_root: pre,
                post_root: at.root(),
                ..Default::default()
            }
            .to_decider_words(inst, 0, [0; 6]),
        )
        .try_into()
        .unwrap();
        let mut p = Reduction::prove(&t, registry, &frame, &mut state).unwrap();
        assert!(state.is_flushed());
        assert_eq!(state.last_decider_verdict, Some(true));
        assert_eq!(state.decided.len(), 10);
        assert_eq!(state.phase_count, 10);
        let elapsed = start.elapsed();
        let mut key = registration().to_mosvk_bytes();
        let started = std::time::Instant::now();
        p.check(&t, registry, &frame, &key).unwrap();
        eprintln!(
            "5 executions, depth 3, public folds + SSQBDEC1 {:?}, check {:?}, payload {} B",
            elapsed,
            started.elapsed(),
            p.payload.len()
        );
        assert!(p.check(&wrong, registry, &frame, &key).is_err());
        let mut other = frame;
        other[255] ^= 1;
        assert!(p.check(&t, registry, &other, &key).is_err());
        key[90] ^= 1;
        assert!(p.check(&t, registry, &frame, &key).is_err());
        key[90] ^= 1;
        p.fold.final_struct_val += E::ONE;
        assert!(p.check(&t, registry, &frame, &key).is_err());
        p.fold.final_struct_val += E::ONE;
        p.fold.final_eval_val += E::ONE;
        assert!(p.check(&t, registry, &frame, &key).is_err());
    }

    /// The registered four-row circuit has a witness for every frame: rows 0
    /// and 1 hold at zero and rows 2 and 3 restate the frame, so SSQBDEC1
    /// under `circuit().key_id` accepts a proof for 256 bytes that no ledger
    /// produced. A receipt of that verifier under this key is therefore no
    /// evidence of a settlement: the fold that `Reduction::check` replays to
    /// recompute the witness, and the last proof, are.
    #[test]
    fn a_receipt_under_this_key_binds_no_ledger() {
        let at = Ledger::genesis(vec![], &[]).unwrap();
        let inst = [9, 2, 3, 7];
        let mut b = Batch::new(inst, &at);
        b.tick();
        let t = RootStatement::from_told(&b.proving_tape().told().unwrap()).unwrap();
        let frame: Frame = bytes(
            &RootPublicFrame {
                pre_root: t.pre,
                post_root: t.post,
                ..Default::default()
            }
            .to_decider_words(inst, 0, [0; 6]),
        )
        .try_into()
        .unwrap();
        let registry = [5, 6, 7, 8];
        let mosvk = registration().to_mosvk_bytes();
        let mut r = Reduction::prove(&t, registry, &frame, &mut DeferredAccState::new()).unwrap();
        r.check(&t, registry, &frame, &mosvk).unwrap();
        let honest = std::mem::take(&mut r.payload);

        // What anybody can make for a frame: no fold, no ledger, no last proof.
        let c = circuit();
        let id = c.key_id(sha);
        let bare = |frame: &Frame| {
            let w = assignment(frame, [Wire::ZERO; 8]);
            let payload = c.prove(sha, id, frame, &w).unwrap();
            let opened = ssqbdec1::verify(sha, id, frame, &payload).unwrap();
            assert_eq!(opened.witness_root, ssqbdec1::witness_root(sha, &w));
            (payload, opened.witness_root)
        };
        let unrelated: Frame = std::array::from_fn(|i| (i * 29 + 7) as u8);
        let (forged, _) = bare(&unrelated);
        let (hollow, zero) = bare(&frame);
        let real = ssqbdec1::verify(sha, id, &frame, &honest).unwrap();
        assert_ne!(real.witness_root, zero);

        // The receiver of a settlement takes neither: the first is of a frame
        // the statement does not have, the second of a witness the fold does
        // not give.
        r.payload = forged;
        assert!(r.check(&t, registry, &unrelated, &mosvk).is_err());
        assert!(r.check(&t, registry, &frame, &mosvk).is_err());
        r.payload = hollow;
        assert!(r.check(&t, registry, &frame, &mosvk).is_err());
        r.payload = honest;
        r.check(&t, registry, &frame, &mosvk).unwrap();
    }

    // Run the exact root payload of this span through the emitted program.
    // The frame and registry are already checked by Settlement::verify.
    fn crank_root(payload: &[u8], frame: &Frame) {
        use litesvm::LiteSVM;
        use solana_account::Account;
        use solana_address::Address;
        use solana_instruction::{AccountMeta, Instruction};
        use solana_keypair::Keypair;
        use solana_signer::Signer;
        use solana_transaction::Transaction;

        let [program, proof, state] = [174, 175, 176].map(|b| Address::new_from_array([b; 32]));
        let budget = Address::from_str_const("ComputeBudget111111111111111111111111111111");
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        svm.add_program_from_file(
            program,
            concat!(
                env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
                "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/decider.so"
            ),
        )
        .unwrap();
        let account = |owner, data| Account {
            lamports: 4_000_000_000,
            owner,
            data,
            ..Account::default()
        };
        svm.set_account(state, account(program, vec![0; 448]))
            .unwrap();
        svm.set_account(
            proof,
            account(
                Address::default(),
                [&[0; ssqbdec1::PROOF_PREFIX][..], payload].concat(),
            ),
        )
        .unwrap();
        let mut cu = Vec::new();
        let mut sizes = Vec::new();
        for (i, status) in [3u64, 4, 5, 2].into_iter().enumerate() {
            let mut accounts = vec![
                AccountMeta::new_readonly(proof, false),
                AccountMeta::new(state, false),
            ];
            if i == 0 {
                accounts.push(AccountMeta::new_readonly(payer.pubkey(), true));
            }
            let ixs = [
                Instruction {
                    program_id: budget,
                    accounts: vec![],
                    data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
                },
                Instruction {
                    program_id: program,
                    accounts,
                    data: vec![if i == 0 { 1 } else { 3 }],
                },
            ];
            svm.expire_blockhash();
            let tx = Transaction::new_signed_with_payer(
                &ixs,
                Some(&payer.pubkey()),
                &[&payer],
                svm.latest_blockhash(),
            );
            // One single-byte short_vec count, one signature and the message.
            assert_eq!(tx.signatures.len(), 1);
            sizes.push(65 + tx.message_data().len());
            cu.push(svm.send_transaction(tx).unwrap().compute_units_consumed);
            let data = svm.get_account(&state).unwrap().data;
            assert_eq!(data[..8], status.to_le_bytes());
            assert_eq!(data[8..40], circuit().key_id(sha));
            assert_eq!(data[72..104], sha(&payload[..ssqbdec1::HEADER]));
            if status == 2 {
                assert_eq!(data[136..392], *frame);
                assert_eq!(data[392..], [0; 56]);
            }
        }
        assert!(sizes.iter().all(|&n| n <= 4096));
        eprintln!(
            "recursive root crank CU {cu:?}, total {}, signed transaction bytes {sizes:?}",
            cu.iter().sum::<u64>()
        );
    }

    /// The full fixed-room path. Five proofs, four joins and one L1 proof.
    #[test]
    fn mixed_rooms_to_one_last_proof() {
        let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm");
        let keys = Keys::read(&dir.join("verifier")).unwrap();
        let root = FoldBook::read_root(&dir, &keys).unwrap();
        let mut at = Ledger::genesis(vec![], &[]).unwrap();
        let inst = [9, 2, 3, 7];
        let pre = at.root();
        let mut tapes = Vec::new();
        for count in [1, 2, 3, 2, 1] {
            let mut b = Batch::new(inst, &at);
            for _ in 0..count {
                b.tick();
            }
            at = b.ledger().clone();
            tapes.push((b.proving_tape(), if count == 1 { "small" } else { "open" }));
        }
        let frame: Frame = bytes(
            &RootPublicFrame {
                pre_root: pre,
                post_root: at.root(),
                ..Default::default()
            }
            .to_decider_words(inst, 0, [0; 6]),
        )
        .try_into()
        .unwrap();
        let opening = Opening1::EVERYDAY;
        let start = std::time::Instant::now();
        let mut i = 0u8;
        let (mut receipt, t) = Settlement::prove(
            root,
            &keys,
            opening,
            &frame,
            tapes.iter().map(|(t, name)| (t, *name)),
            || {
                i += 1;
                [i; 32]
            },
        )
        .unwrap();
        let prove = start.elapsed();
        assert_eq!(i, 10);
        assert_eq!((t.pre, t.post, t.acts), (pre, at.root(), 9));
        let key = registration().to_mosvk_bytes();
        let start = std::time::Instant::now();
        receipt
            .verify(root, &keys, opening, &t, &frame, &key)
            .unwrap();
        eprintln!(
            "five children, four folds, LastProof + SSQBDEC1: prove {:?}, verify {:?}, LastProof {} B",
            prove,
            start.elapsed(),
            receipt.last.proof.to_bytes().len()
        );
        let mut compact = RootStatement::from_told(&t).unwrap();
        let start = std::time::Instant::now();
        receipt
            .verify_root(root, &keys, opening, &compact, &frame, &key)
            .unwrap();
        eprintln!("fixed statement check {:?}", start.elapsed());
        compact.claims[0] ^= 1;
        assert!(
            receipt
                .verify_root(root, &keys, opening, &compact, &frame, &key)
                .is_err()
        );
        crank_root(&receipt.reduction.payload, &frame);
        receipt.last.statement.outs[0] ^= 1;
        assert!(
            receipt
                .verify(root, &keys, opening, &t, &frame, &key)
                .is_err()
        );
    }
}
