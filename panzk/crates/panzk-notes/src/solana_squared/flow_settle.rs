// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proof that a batch of a flow curve is paid as it cleared (Lean `PanZk.Pool.FlowKeeperSettle.settleKey`).
//!
//! Public are the venue, the two assets, what the batch cleared at, the grains the venue gave and took, and of each order three commitments:
//! its escrow note's, and those of the two notes it is paid by. The proof says that the notes are what the rule makes of the escrows
//! ([`super::flow_keeper::KeeperFillCap::mint`]) and that they come to no more than the escrows and the venue gave (Lean `SettleOk.conserves`).
//! Which orders were filled, their sides, sizes, limits and owners are in the witness alone.
//!
//! Nothing here is taken from the orders' ciphertexts. Whoever checks a batch also compares its grains with the sums the ciphertexts open to
//! ([`super::flow_keeper::FlowClear::bought`]): an order whose ciphertext says something else than its escrow fails that, and makes no money.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit};
use dsig_solana_wire::claim_run::shielded as on_l1;
use dsig_solana_wire::prover::{encode_slbc_vk_payload_for_sbf, extend_slbc_witness, prove_solana_slab_batch_for_sbf};
use zeroize::Zeroizing;

use super::flow_curve::{FLOW_ESCROW_APP_TAG_DOMAIN, FlowSide};
use super::flow_keeper::{CLEARING_FEE, FlowClear, GRAINS, KeeperFillCap, KeeperMint, TERMS_TAG};
use super::shielded_note::{FLOW_KEY_SBF, Hash, bytes, seal_flow_amount, words};
use super::shielded_spend::{Proven, tier};
use super::tape::Tape;
use crate::checked;

/// The orders that each of the two circuits settles at most.
pub const SIZES: [usize; 2] = [4, 16];
/// The orders that the L1 slab verifier circuit (`flow_charged.slbc`) settles at most.
pub const L1_SIZE: usize = SIZES[0];
pub const NOTE_TAG: &[u8] = b"DRGPN5\x01";

const L1_FLOW: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_charged.slbc");

/// `FlowKeeperSettle.chargedKey` as the verifier on Solana has it, and the digest it is sealed under there.
pub fn l1_flow_key() -> (&'static [u8], [u8; 32]) {
    static K: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();
    let k = K.get_or_init(|| encode_slbc_vk_payload_for_sbf(L1_FLOW).expect("the flow settlement circuit lowers to the verifier on Solana"));
    assert_eq!(k.1, FLOW_KEY_SBF, "FLOW_KEY_SBF mismatch: got {:02x?}", k.1);
    assert_eq!(k.1, on_l1::FLOW_KEY_SBF, "on_l1::FLOW_KEY_SBF mismatch: got {:02x?}", k.1);
    (&k.0, k.1)
}

/// A circuit, and for each of its words the word of Lean `settleCircuit` it is.
struct Key {
    circuit: LoadedSlabCircuit,
    kept: Vec<usize>,
}

fn charged_key() -> &'static Key {
    static K: OnceLock<Key> = OnceLock::new();
    K.get_or_init(|| {
        let kept = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_charged.kept");
        Key {
            circuit: LoadedSlabCircuit::from_slbc_bytes(L1_FLOW).expect("the charged settlement circuit loads"),
            kept: kept.as_chunks::<4>().0.iter().map(|k| u32::from_le_bytes(*k) as usize).collect(),
        }
    })
}

fn keys() -> &'static [Key; 2] {
    static K: OnceLock<[Key; 2]> = OnceLock::new();
    K.get_or_init(|| {
        let all: [(&[u8], &[u8]); 2] = [
            (include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_settle_4.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_settle_4.kept")),
            (include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_settle_16.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_settle_16.kept")),
        ];
        all.map(|(c, kept)| Key {
            circuit: LoadedSlabCircuit::from_slbc_bytes(c).expect("the settlement's circuit loads"),
            kept: kept.as_chunks::<4>().0.iter().map(|k| u32::from_le_bytes(*k) as usize).collect(),
        })
    })
}

const L1_SELF: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_self_settle.slbc");

/// The existing FlowSelfSettle circuit under the slab verifier on Solana.
pub fn l1_self_key() -> (&'static [u8], [u8; 32]) {
    static K: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();
    let k = K.get_or_init(|| encode_slbc_vk_payload_for_sbf(L1_SELF).expect("the owner settlement lowers to the slab verifier"));
    (&k.0, k.1)
}

/// `PanZk.Pool.FlowSelfSettle.selfWordKey`: the same circuit in word rows alone, for the verifier that runs as a program.
pub fn self_circuit() -> &'static LoadedSlabCircuit {
    &self_word_key().circuit
}

fn self_word_key() -> &'static Key {
    static K: OnceLock<Key> = OnceLock::new();
    K.get_or_init(|| {
        let kept = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_self_settle_words.kept");
        Key {
            circuit: LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_self_settle_words.slbc"))
                .expect("the self-settlement in word rows loads"),
            kept: kept.as_chunks::<4>().0.iter().map(|k| u32::from_le_bytes(*k) as usize).collect(),
        }
    })
}

fn self_key() -> &'static Key {
    static K: OnceLock<Key> = OnceLock::new();
    K.get_or_init(|| {
        let c = L1_SELF;
        let kept = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/flow_self_settle.kept");
        Key {
            circuit: LoadedSlabCircuit::from_slbc_bytes(c).expect("the self-settlement circuit loads"),
            kept: kept.as_chunks::<4>().0.iter().map(|k| u32::from_le_bytes(*k) as usize).collect(),
        }
    })
}

/// The commitments of an order: its escrow note, its money note and its goods note.
pub type Settled = [Hash; 3];

/// Run the exact private SSQSELF1 job emitted by the wallet. Only the
/// commitments, sealed amounts and proof leave the device. Bit 7 selects
/// the per-leg Solana verifier. The receiver chooses independently from
/// the account key and supplies the clearing from its own pending table.
pub fn prove_self_job(job: &[u8]) -> Result<(Settled, [[u8; 24]; 2], Proven), String> {
    run_self_job(job, false)
}

/// A separate selector for the Common128 child. It cannot be combined
/// with the per-leg bit or accepted by the ordinary wallet worker.
pub const MACHINE_SELF_PROFILE: u8 = 0x40;

/// Produce and check the recursive child for the closing book only.
pub fn prove_machine_self_job(job: &[u8]) -> Result<(Settled, [[u8; 24]; 2], Proven), String> {
    run_self_job(job, true)
}

fn run_self_job(job: &[u8], machine: bool) -> Result<(Settled, [[u8; 24]; 2], Proven), String> {
    let bytes = job.strip_prefix(super::flow_keeper::FLOW_SELF_SETTLE_JOB).ok_or("Expected SSQSELF1.")?;
    let mut r = crate::wire::WireReader::new(bytes).map_err(|e| e.to_string())?;
    let [prof_idx] = r.arr::<1>().map_err(|e| e.to_string())?;
    if machine != (prof_idx == MACHINE_SELF_PROFILE) {
        return Err("Wrong self-settlement proof selector.".into());
    }
    let seed = zeroize::Zeroizing::new(r.arr::<32>().map_err(|e| e.to_string())?);
    if *seed == [0; 32] { return Err("Missing self-settlement randomness.".into()); }
    let scope: Hash = r.arr().map_err(|e| e.to_string())?;
    let money: Hash = r.arr().map_err(|e| e.to_string())?;
    let goods: Hash = r.arr().map_err(|e| e.to_string())?;
    let clear_bytes: [u8; 33] = r.arr().map_err(|e| e.to_string())?;
    let clear = FlowClear::from_bytes(&clear_bytes).ok_or("Invalid clearing parameters.")?;
    let cap = KeeperFillCap::from_bytes(r.take(KeeperFillCap::WIRE_BYTES).map_err(|e| e.to_string())?)
        .map_err(|e| format!("Invalid self-settlement capability: {e:?}"))?;
    r.end().map_err(|e| e.to_string())?;

    let terms = SelfTerms { venue: cap.venue_id, money, goods, clear };
    let binding = super::shielded_note::flow_self_settle_binding(&scope);
    if machine {
        let (settled, amounts, proof) = terms.prove_machine(&cap, &binding, *seed)?;
        terms.check_machine(&settled, &binding, &proof)?;
        return Ok((settled, amounts, proof));
    }
    let on_l1 = prof_idx & 0x80 != 0;
    let profile = *super::shielded_note::PROFILES.get((prof_idx & 0x7f) as usize).ok_or("Unknown proof profile.")?;
    let (settled, amounts, proof) = terms.prove_for(&cap, &binding, profile, *seed, on_l1)?;
    terms.check_for(&settled, &binding, profile, &proof, on_l1)?;
    Ok((settled, amounts, proof))
}

/// What a keeperless owner self-settlement is of (Lean `PanZk.Pool.FlowSelfSettle.selfPublics`):
/// the venue, the two assets, and what the batch cleared at — zero order grains in public IO.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelfTerms {
    pub venue: Hash,
    pub money: Hash,
    pub goods: Hash,
    pub clear: FlowClear,
}

impl SelfTerms {
    /// The 29 public words of Lean `FlowSelfSettle.selfPublics`:
    /// `venue(4) + money(4) + goods(4) + [tick, price, size, kBuy, kSell] + escrow(4) + toMoney(4) + toGoods(4)`.
    pub fn public_words(&self, settled: &Settled) -> Option<Vec<u64>> {
        if !self.clear.well_formed() || self.money == self.goods || settled.iter().any(|h| *h == [0; 32]) {
            return None;
        }
        let c = &self.clear;
        let mut p = Vec::with_capacity(29);
        p.extend([&self.venue, &self.money, &self.goods].into_iter().flat_map(words));
        p.extend([c.tick.into(), c.price, c.size, c.k_buy, c.k_sell]);
        p.extend(settled.iter().flat_map(words));
        Some(p)
    }

    /// Check that `settled = [escrow_cm, money_cm, goods_cm]` settles that escrow at `self.clear`
    /// under `PanZk.Pool.FlowSelfSettle.selfKey`.
    pub fn check(&self, settled: &Settled, binding: &[u8], profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        let public = self.public_words(settled).ok_or("no self-settlement")?;
        checked::slab(&self_key().circuit, &public, binding, profile, proof).map_err(|e| format!("the self-settlement: {e}"))
    }

    /// Verify a recursive machine proof (`Proven::Machine`) of `PanZk.Pool.FlowSelfSettle.selfKey`
    /// for `ClosingBook` lane 18 (`Pool5FlowCollect`).
    pub fn check_machine(&self, settled: &Settled, binding: &[u8], proof: &Proven) -> Result<(), String> {
        let Proven::Machine(p) = proof else {
            return Err("expected a recursive self-settlement".into());
        };
        let public = self.public_words(settled).ok_or("no self-settlement")?;
        dsig_slab::slab_circuit::machine::record(self_circuit(), &public, binding, p)
            .map(|_| ())
            .map_err(|e| format!("recursive self-settlement: {e:?}"))
    }

    /// Prove keeperless owner self-settlement for `cap` in recursive machine form (`Proven::Machine`),
    /// ready for `ClosingBook` lane 18 (`Pool5FlowCollect`).
    pub fn prove_machine(
        &self,
        cap: &KeeperFillCap,
        binding: &[u8],
        seed: [u8; 32],
    ) -> Result<(Settled, [[u8; 24]; 2], Proven), String> {
        if cap.venue_id != self.venue {
            return Err("the escrow belongs to another venue".into());
        }
        let paid = cap.mint(&self.clear, &self.money, &self.goods).ok_or("an escrow that does not cover its order")?;
        let settled: Settled = [cap.escrow(&self.money, &self.goods).commitment(), paid.money.commitment(), paid.goods.commitment()];
        let public = self.public_words(&settled).ok_or("no self-settlement")?;
        let w = self.word_witness(cap, &paid, &public).ok_or("order that these clearing terms do not settle")?;
        let key = self_word_key();
        let w = Zeroizing::new(key.kept.iter().map(|k| w[*k]).collect::<Vec<_>>());
        let mut rng = XofRng::bound(seed, b"solana-squared/recursive-flow-self-settle/v1", &[binding], &[&w]);
        let proof = dsig_slab::slab_circuit::machine::prove(&key.circuit, &public, &w, binding, &mut rng)
            .map(Proven::Machine)
            .map_err(|e| format!("the recursive self-settlement: {e:?}"))?;
        let amounts = [seal_flow_amount(&paid.money)?, seal_flow_amount(&paid.goods)?];
        Ok((settled, amounts, proof))
    }

    /// The account selects the proof format. The Solana statement has
    /// exactly the 29 public words. Its escrow must also be consumed from
    /// the authenticated pending table of the account.
    pub fn check_for(&self, settled: &Settled, binding: &[u8], profile: BinZkProfile, proof: &Proven, l1: bool) -> Result<(), String> {
        match (proof, l1) {
            (Proven::Here(p), false) => self.check(settled, binding, profile, p),
            (Proven::OnL1(_), true) => {
                let public = self.public_words(settled).ok_or("no self-settlement")?;
                proof.check_l1(l1_self_key(), &public, profile)
            }
            _ => Err("the owner proof is in the wrong format for this account".into()),
        }
    }

    /// Prove keeperless owner self-settlement for `cap`, returning `(settled, sealed_amounts, proof)`.
    pub fn prove(
        &self,
        cap: &KeeperFillCap,
        binding: &[u8],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(Settled, [[u8; 24]; 2], SlabCircuitProof), String> {
        let (paid, amounts, proof) = self.prove_for(cap, binding, profile, seed, false)?;
        let Proven::Here(p) = proof else { unreachable!() };
        Ok((paid, amounts, p))
    }

    /// Produce the proof for the verifier named by the account. As with
    /// keeper proofs, on Solana the binding contributes to prover entropy
    /// and the reader constructs the statement from the account and leg.
    pub fn prove_for(
        &self, cap: &KeeperFillCap, binding: &[u8], profile: BinZkProfile, seed: [u8; 32], l1: bool,
    ) -> Result<(Settled, [[u8; 24]; 2], Proven), String> {
        if cap.venue_id != self.venue {
            return Err("the escrow belongs to another venue".into());
        }
        let paid = cap.mint(&self.clear, &self.money, &self.goods).ok_or("an escrow that does not cover its order")?;
        let settled: Settled = [cap.escrow(&self.money, &self.goods).commitment(), paid.money.commitment(), paid.goods.commitment()];
        let public = self.public_words(&settled).ok_or("no self-settlement")?;
        let w = self.witness(cap, &paid, &public).ok_or("order that these clearing terms do not settle")?;
        let key = self_key();
        let w = Zeroizing::new(key.kept.iter().map(|k| w[*k]).collect::<Vec<_>>());
        let mut rng = XofRng::bound(seed, b"solana-squared/flow-self-settle/v1", &[binding], &[&w]);
        let proof = if l1 {
            let w = Zeroizing::new(extend_slbc_witness(L1_SELF, &w).map_err(|e| format!("the self-settlement: {e:?}"))?);
            let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
            let entropy = Zeroizing::new(bytes(&std::array::from_fn(|_| rng.next_u64())));
            Proven::OnL1(prove_solana_slab_batch_for_sbf(l1_self_key().0, &[&w], &[&placed], tier(profile), &entropy).proof_bytes)
        } else {
            Proven::Here(prove_slab_circuit(&key.circuit, &public, &w, binding, profile, Destination::Offchain, &mut rng)
                .map_err(|e| format!("the self-settlement: {e:?}"))?)
        };
        let amounts = [seal_flow_amount(&paid.money)?, seal_flow_amount(&paid.goods)?];
        Ok((settled, amounts, proof))
    }

    /// The words of Lean `SlabMulWords.expand selfCircuit`: those of `selfM`, then those of its three products in the order of their rows.
    fn word_witness(&self, cap: &KeeperFillCap, paid: &KeeperMint, public: &[u64]) -> Option<Zeroizing<Vec<u64>>> {
        const PRODUCT: usize = 3 + 3 * 64;
        let base = self.witness(cap, paid, public)?;
        let c = &self.clear;
        let (gives, gets) = if cap.spec.side == FlowSide::Sell { (c.size, c.price) } else { (c.price, c.size) };
        let mut t = Tape(Vec::with_capacity(base.len() + 3 * PRODUCT));
        t.0.extend_from_slice(&base);
        let fill = t.product_words(cap.spec.lot_qty, c.share(cap.spec.side, cap.spec.limit_tick))?;
        t.product_words(fill, gives)?;
        t.product_words(fill, gets)?;
        Some(Zeroizing::new(t.0))
    }

    /// The words that Lean `FlowSelfSettle.selfM` allocates: 29 public words, then private `(into, out)`, then `bodyM`.
    fn witness(&self, cap: &KeeperFillCap, paid: &KeeperMint, public: &[u64]) -> Option<Zeroizing<Vec<u64>>> {
        let fill = cap.fill(&self.clear)?.0;
        let (into, out) = if cap.spec.side == FlowSide::Sell { (0, fill) } else { (fill, 0) };
        // Private `(into, out)` allocated at the end of `allocSelf`.
        let mut t = settlement_tape(public, &[into, out], 1);
        body_witness(self.venue, self.money, self.goods, &self.clear, into, out, core::slice::from_ref(cap), core::slice::from_ref(paid), 1, &mut t)?;
        Some(Zeroizing::new(t.0))
    }
}

/// Convenience wrapper matching `SelfTerms::prove`.
pub fn prove_self_settle(
    terms: &SelfTerms,
    cap: &KeeperFillCap,
    binding: &[u8],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(Settled, [[u8; 24]; 2], SlabCircuitProof), String> {
    terms.prove(cap, binding, profile, seed)
}

/// Convenience wrapper matching `SelfTerms::check`.
pub fn check_self_settle(
    terms: &SelfTerms,
    settled: &Settled,
    binding: &[u8],
    profile: BinZkProfile,
    proof: &SlabCircuitProof,
) -> Result<(), String> {
    terms.check(settled, binding, profile, proof)
}

/// What a settlement is of (Lean `Market`, `Clear`, `Border`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    pub venue: Hash,
    pub money: Hash,
    pub goods: Hash,
    pub clear: FlowClear,
    /// Grains the venue gave to the orders, and took of them.
    pub into: u64,
    pub out: u64,
}

impl Terms {
    /// The least circuit with room for the orders (or the L1-sized 4-order circuit when `l1`), and the public words (Lean `publics`).
    fn statement_for(&self, orders: &[Settled], fees: Option<(&[Hash], u64)>) -> Option<(&'static Key, usize, Vec<u64>)> {
        let at = if fees.is_some() {
            (orders.len() <= L1_SIZE).then_some(0)?
        } else {
            SIZES.iter().position(|n| orders.len() <= *n)?
        };
        // A slot of zeros is an empty one, and the rations are the verifier's to bound.
        if orders.is_empty() || !self.clear.well_formed() || self.money == self.goods || orders.iter().flatten().any(|h| *h == [0; 32]) {
            return None;
        }
        let c = &self.clear;
        let mut p = Vec::with_capacity(19 + 12 * SIZES[at]);
        p.extend([&self.venue, &self.money, &self.goods].into_iter().flat_map(words));
        p.extend([c.tick.into(), c.price, c.size, c.k_buy, c.k_sell, self.into, self.out]);
        p.extend(orders.iter().flatten().flat_map(words));
        p.resize(p.len() + 12 * (SIZES[at] - orders.len()), 0);
        if let Some((cms, total)) = fees {
            if cms.len() != orders.len() || cms.contains(&[0; 32]) { return None }
            p.extend(cms.iter().flat_map(words));
            p.resize(p.len() + 4 * (L1_SIZE - cms.len()), 0);
            p.push(total);
            Some((charged_key(), L1_SIZE, p))
        } else {
            Some((&keys()[at], SIZES[at], p))
        }
    }

    #[cfg(test)]
    fn statement(&self, orders: &[Settled]) -> Option<(&'static Key, usize, Vec<u64>)> {
        self.statement_for(orders, None)
    }

    /// Public words of the statement (Lean `publics`), for off-chain or L1 slab verification.
    pub fn public_words(&self, orders: &[Settled], fees: Option<(&[Hash], u64)>) -> Option<Vec<u64>> {
        self.statement_for(orders, fees).map(|(_, _, p)| p)
    }

    /// Check that `orders` were paid by these terms. `binding` is what the proof is good for.
    pub fn check(&self, orders: &[Settled], binding: &[u8], profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        let (key, _, public) = self.statement_for(orders, None).ok_or("no settlement")?;
        checked::slab(&key.circuit, &public, binding, profile, proof).map_err(|e| format!("the settlement: {e}"))
    }

    /// Check in either off-chain or L1 slab form (`l1` says which form the account's key asks for).
    pub fn check_for(&self, orders: &[Settled], binding: &[u8], profile: BinZkProfile, proof: &Proven, fees: Option<(&[Hash], u64)>) -> Result<(), String> {
        let (key, _, public) = self.statement_for(orders, fees).ok_or("no settlement")?;
        match (proof, fees.is_some()) {
            (Proven::Here(p), false) => checked::slab(&key.circuit, &public, binding, profile, p),
            (p @ Proven::OnL1(_), true) => p.check_l1(l1_flow_key(), &public, profile),
            _ => Err("a settlement in another form than the account's key asks for".into()),
        }
        .map_err(|e| format!("the settlement: {e}"))
    }

    /// Settle the orders of `caps`: the commitments, in their order, and the off-chain proof.
    pub fn prove(&self, caps: &[KeeperFillCap], binding: &[u8], profile: BinZkProfile, seed: [u8; 32]) -> Result<(Vec<Settled>, SlabCircuitProof), String> {
        let (orders, proof) = self.prove_for(caps, binding, profile, seed, false)?;
        let Proven::Here(p) = proof else { unreachable!("off-chain proof") };
        Ok((orders, p))
    }

    /// Settle the orders of `caps`, proving for the slab verifier on Solana when `l1` is set.
    pub fn prove_for(&self, caps: &[KeeperFillCap], binding: &[u8], profile: BinZkProfile, seed: [u8; 32], l1: bool) -> Result<(Vec<Settled>, Proven), String> {
        let paid = caps.iter().map(|c| c.mint(&self.clear, &self.money, &self.goods)).collect::<Option<Vec<_>>>().ok_or("an escrow that does not cover its order")?;
        let orders: Vec<Settled> = caps
            .iter()
            .zip(&paid)
            .map(|(c, m)| [c.escrow(&self.money, &self.goods).commitment(), m.money.commitment(), m.goods.commitment()])
            .collect();
        let mut fees = Vec::new();
        let mut due = 0u64;
        if l1 {
            for cap in caps {
                let f = cap.fee_note(&cap.escrow(&self.money, &self.goods)).ok_or("fee overflow")?;
                due = due.checked_add(f.amount).ok_or("fee overflow")?;
                fees.push(f.commitment());
            }
        }
        let (key, size, public) = self.statement_for(&orders, l1.then_some((&fees[..], due))).ok_or("no settlement")?;
        let w = self.witness(caps, &paid, size, &public).ok_or("orders that these terms do not settle")?;
        let w = Zeroizing::new(key.kept.iter().map(|k| w[*k]).collect::<Vec<_>>());
        let mut rng = XofRng::bound(seed, b"solana-squared/flow-settle/v1", &[binding], &[&w]);
        let proof = if l1 {
            let w = Zeroizing::new(extend_slbc_witness(L1_FLOW, &w).map_err(|e| format!("the settlement: {e:?}"))?);
            let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
            let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
            Proven::OnL1(prove_solana_slab_batch_for_sbf(l1_flow_key().0, &[&w], &[&placed], tier(profile), &entropy).proof_bytes)
        } else {
            Proven::Here(prove_slab_circuit(&key.circuit, &public, &w, binding, profile, Destination::Offchain, &mut rng).map_err(|e| format!("the settlement: {e:?}"))?)
        };
        Ok((orders, proof))
    }

    /// The words that Lean `settleM` allocates.
    fn witness(&self, caps: &[KeeperFillCap], paid: &[KeeperMint], size: usize, public: &[u64]) -> Option<Zeroizing<Vec<u64>>> {
        let mut t = settlement_tape(public, &[], size);
        let charged = public.len() == 19 + 16 * L1_SIZE + 1;
        trace(self.venue, self.money, self.goods, &self.clear, self.into, self.out, caps, paid, size, &mut t, charged)?;
        Some(Zeroizing::new(t.0))
    }
}

/// Reserve the entire unpruned tape before writing any private words.
pub fn settlement_tape(public: &[u64], private: &[u64], size: usize) -> Tape {
    // asksM, order fields, arithmetic and selects, up to six 13-state sponges, running sums.
    const SLOT: usize = 19 + 21 + 10 + 6 * 13 * 25 + 8;
    let mut t = Tape(Vec::with_capacity(public.len() + private.len() + 8 + size * SLOT + 1));
    t.0.extend_from_slice(public);
    t.0.extend_from_slice(private);
    t
}

/// The words that Lean `FlowKeeperSettle.bodyM` allocates for `size` slots, appended to `t`.
#[allow(clippy::too_many_arguments)]
pub fn body_witness(
    venue_h: Hash,
    money_h: Hash,
    goods_h: Hash,
    c: &FlowClear,
    into: u64,
    out: u64,
    caps: &[KeeperFillCap],
    paid: &[KeeperMint],
    size: usize,
    t: &mut Tape,
) -> Option<()> {
    trace(venue_h, money_h, goods_h, c, into, out, caps, paid, size, t, false)
}

#[allow(clippy::too_many_arguments)]
fn trace(
    venue_h: Hash,
    money_h: Hash,
    goods_h: Hash,
    c: &FlowClear,
    into: u64,
    out: u64,
    caps: &[KeeperFillCap],
    paid: &[KeeperMint],
    size: usize,
    t: &mut Tape,
    charged: bool,
) -> Option<()> {
    let mask = |b: bool| if b { u64::MAX } else { 0 };
    let salt = |s: &[u8; 24]| -> [u64; 3] { std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes"))) };
    let (venue, money, goods) = (words(&venue_h), words(&money_h), words(&goods_h));
    // `constsM`.
    t.words([0, 1, GRAINS]);
    let none = t.words([0; 4]);
    if charged { t.word(CLEARING_FEE); }
    let (mut bought, mut sold, mut total) = (0, 0, 0);
    for i in 0..size {
        let cap = caps.get(i);
        let live = cap.is_some();
        let sell = cap.is_some_and(|k| k.spec.side == FlowSide::Sell);
        let (qty, limit) = cap.map_or((0, 0), |k| (k.spec.lot_qty, u64::from(k.spec.limit_tick)));
        // `asksM`.
        let tick = u64::from(c.tick);
        let (far, near) = if sell { (tick, limit) } else { (limit, tick) };
        let (inside, margin) = (live && near < far, live && near == far);
        t.words([mask(live), mask(sell), mask(inside), mask(margin), mask(live && !inside && !margin), qty, limit, far, near, far + 1, near + 1]);
        t.at_most(near + 1, far);
        t.at_most(near, far);
        t.at_most(far, near);
        t.at_most(far + 1, near);
        let [ration] = t.select(sell, [c.k_sell], [c.k_buy]);
        let [some] = t.select(margin, [ration], [0]);
        let [share] = t.select(inside, [GRAINS], [some]);
        let fill = t.word(qty.checked_mul(share)?);
        // `slotM`.
        let amount = cap.map_or(0, |k| k.amount);
        let (gives, gets) = if sell { (c.size, c.price) } else { (c.price, c.size) };
        let (spent, got) = (fill.checked_mul(gives)?, fill.checked_mul(gets)?);
        let left = amount.checked_sub(spent)?;
        let collateral = cap.map_or(0, |k| k.collateral_per_lot);
        t.words([amount, collateral, left]);
        let owner = t.words(cap.map_or([0; 4], |k| words(&k.owner)));
        let salt_in = t.words(cap.map_or([0; 3], |k| salt(&k.salt)));
        let to_money = t.words(cap.map_or([0; 4], |k| words(&k.to.money_owner)));
        let to_goods = t.words(cap.map_or([0; 4], |k| words(&k.to.goods_owner)));
        let salt_out = t.words(cap.map_or([0; 3], |k| salt(&k.to.salt)));
        t.words([gives, gets, spent, got]);
        let [m] = t.select(sell, [got], [left]);
        let [g] = t.select(sell, [left], [got]);
        if let Some(p) = paid.get(i) && (p.money.amount, p.goods.amount) != (m, g) {
            return None;
        }
        let asset = t.select(sell, goods, money);
        let terms = t.sponge_parts(TERMS_TAG, &[&to_money, &to_goods, &salt_out, &[mask(sell), limit, qty]]);
        let tag = t.sponge_parts(FLOW_ESCROW_APP_TAG_DOMAIN, &[&venue, &terms, &[collateral]]);
        let escrow = t.sponge_parts(NOTE_TAG, &[&asset, &[amount], &owner, &tag, &salt_in]);
        t.sponge_parts(NOTE_TAG, &[&money, &[m], &to_money, &none, &salt_out]);
        t.sponge_parts(NOTE_TAG, &[&goods, &[g], &to_goods, &none, &salt_out]);
        let [b] = t.select(sell, [0], [fill]);
        let [o] = t.select(sell, [fill], [0]);
        bought = t.add(bought, b)?;
        sold = t.add(sold, o)?;
        if charged {
            let [buy] = t.select(sell, [0], [qty]);
            let [lots] = t.select(live, [buy], [0]);
            let fee = t.word(lots.checked_mul(CLEARING_FEE)?);
            let tag = if live { escrow } else { [0; 4] };
            t.sponge_parts(NOTE_TAG, &[&asset, &[fee], &owner, &tag, &salt_in]);
            total = t.add(total, fee)?;
        }
    }
    let all = t.add(bought, out)?;
    (sold.checked_add(into)? == all).then_some(())
}

#[cfg(test)]
mod tests {
    use super::super::flow_curve::FlowOrderSpec;
    use super::super::flow_keeper::{FlowLadder, FlowPayee};
    use super::*;

    const LADDER: FlowLadder = FlowLadder { base: 10, step: 1, size: 7 };

    fn cap(side: FlowSide, lot_qty: u64, limit_tick: u8, n: u8) -> KeeperFillCap {
        let collateral_per_lot = LADDER.collateral(side, limit_tick).unwrap();
        KeeperFillCap {
            venue_id: [9; 32],
            spec: FlowOrderSpec { side, lot_qty, limit_tick },
            collateral_per_lot,
            amount: lot_qty * collateral_per_lot + 5,
            owner: [n; 32],
            salt: [n; 24],
            to: FlowPayee { money_owner: [n ^ 0x40; 32], goods_owner: [n ^ 0x41; 32], salt: [n ^ 0x42; 24] },
        }
    }

    #[test]
    fn segmented_sponge_matches_the_full_one_block_trace() {
        use dsig_field::keccak::{RC12, State, round, turboshake256};
        let check = |tag: &[u8], parts: &[&[u64]]| {
            let mut block = tag.to_vec();
            block.extend(parts.concat().iter().flat_map(|w| w.to_le_bytes()));
            let mut digest = [0; 32];
            turboshake256(&block, 0x1f, &mut digest);
            block.push(0x1f);
            block.resize(200, 0);
            block[135] ^= 0x80;
            let mut st: State = std::array::from_fn(|i| u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap()));
            let mut tape = Tape(Vec::with_capacity(13 * 25));
            assert_eq!(tape.sponge_parts(tag, parts), words(&digest));
            assert_eq!(&tape.0[..25], &st);
            for (i, rc) in RC12.into_iter().enumerate() {
                round(&mut st, rc);
                assert_eq!(&tape.0[25 * (i + 1)..25 * (i + 2)], &st);
            }
        };
        let w: [u64; 16] = std::array::from_fn(|i| 0xfedc_ba98_7654_3210 ^ i as u64);
        check(TERMS_TAG, &[&w[..4], &w[4..8], &w[8..11], &w[11..14]]);
        check(FLOW_ESCROW_APP_TAG_DOMAIN, &[&w[..4], &w[4..8], &w[8..9]]);
        check(NOTE_TAG, &[&w[..4], &w[4..5], &w[5..9], &w[9..13], &w[13..]]);
        for n in 0..=135 {
            check(&NOTE_TAG[..n % 8], &[&[], &w[..n / 8], &[]]);
        }
    }

    /// Buyers of 1 lot at 70, 2 at 60 and 1 at 40, sellers of 2 at 50: at 60 the second buyer has half of what it asked for.
    fn batch() -> (Terms, Vec<KeeperFillCap>) {
        let caps = vec![cap(FlowSide::Buy, 1, 70, 1), cap(FlowSide::Buy, 2, 60, 2), cap(FlowSide::Sell, 2, 50, 3), cap(FlowSide::Buy, 1, 40, 4)];
        let clear = FlowClear::new(&LADDER, 60, 128, GRAINS).unwrap();
        (Terms { venue: [9; 32], money: [1; 32], goods: [2; 32], clear, into: 0, out: 0 }, caps)
    }

    /// The tape is a witness of the circuit Lean wrote, by the compiled Lean check, for both circuits; and one with an amount moved from an owner to another
    /// is not.
    #[test]
    fn the_witness_is_one_by_the_lean_check() {
        let (terms, caps) = batch();
        let paid: Vec<_> = caps.iter().map(|c| c.mint(&terms.clear, &terms.money, &terms.goods).unwrap()).collect();
        let orders: Vec<Settled> =
            caps.iter().zip(&paid).map(|(c, m)| [c.escrow(&terms.money, &terms.goods).commitment(), m.money.commitment(), m.goods.commitment()]).collect();
        for (at, size) in SIZES.into_iter().enumerate() {
            let mut public = terms.statement(&orders).unwrap().2;
            public.resize(19 + 12 * size, 0);
            let key = &keys()[at];
            let of = |w: &[u64]| key.kept.iter().map(|k| w[*k]).collect::<Vec<_>>();
            let full = terms.witness(&caps, &paid, size, &public).unwrap();
            assert_eq!(full.len(), public.len() + 8 + size * 1_679);
            let w = of(&full);
            assert!(key.circuit.lean_check(&public, &w), "{size}");
            // The first buyer's money note is said to be of the second's: another commitment than the witness has.
            let mut stolen = public.clone();
            stolen.copy_within(19 + 12 + 4..19 + 12 + 8, 19 + 4);
            let mut v = w.clone();
            v[..stolen.len()].copy_from_slice(&stolen);
            assert!(!key.circuit.lean_check(&stolen, &v), "{size}");
        }
        // Terms by which the venue gives what it does not.
        assert!(Terms { into: 1, ..terms }.witness(&caps, &paid, 4, &terms.statement(&orders).unwrap().2).is_none());
    }

    #[test]
    fn a_settlement_is_proved_and_no_other_is() {
        let (terms, caps) = batch();
        let (orders, proof) = terms.prove(&caps, b"leg", BinZkProfile::Everyday80, [7; 32]).unwrap();
        let check = |t: &Terms, o: &[Settled], b: &[u8]| t.check(o, b, BinZkProfile::Everyday80, &proof);
        check(&terms, &orders, b"leg").unwrap();
        assert!(check(&terms, &orders, b"another leg").is_err());
        // Every order has two notes, also the one that got nothing, and no two notes are the same.
        let mut all: Vec<Hash> = orders.concat();
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len(), 3 * caps.len());
        // Notes in another's place, an order left out, another price, another ration.
        let mut swapped = orders.clone();
        (swapped[0][1], swapped[1][1]) = (orders[1][1], orders[0][1]);
        assert!(check(&terms, &swapped, b"leg").is_err());
        assert!(check(&terms, &orders[..3], b"leg").is_err());
        assert!(check(&Terms { clear: FlowClear { price: terms.clear.price + 1, ..terms.clear }, ..terms }, &orders, b"leg").is_err());
        assert!(check(&Terms { clear: FlowClear { k_buy: 129, ..terms.clear }, ..terms }, &orders, b"leg").is_err());
        // Two rations by which the venue would have to give or take what it does not.
        let more = Terms { clear: FlowClear { k_buy: 200, ..terms.clear }, ..terms };
        assert!(more.prove(&caps, b"leg", BinZkProfile::Everyday80, [7; 32]).is_err());
        let into = 2 * (200 - 128);
        let (o, p) = Terms { into, ..more }.prove(&caps, b"leg", BinZkProfile::Everyday80, [7; 32]).unwrap();
        Terms { into, ..more }.check(&o, b"leg", BinZkProfile::Everyday80, &p).unwrap();
    }

    #[test]
    fn an_l1_settlement_is_proved_for_the_verifier_on_solana() {
        let (terms, caps) = batch();
        let (orders, proof) = terms.prove_for(&caps, b"leg", BinZkProfile::Everyday80, [9; 32], true).unwrap();
        assert!(matches!(proof, Proven::OnL1(_)));
        let notes = caps.iter().map(|c| c.fee_note(&c.escrow(&terms.money, &terms.goods)).unwrap()).collect::<Vec<_>>();
        let cms = notes.iter().map(|n| n.commitment()).collect::<Vec<_>>();
        let total = notes.iter().map(|n| n.amount).sum::<u64>();
        let fees = Some((&cms[..], total));
        assert_ne!(total, 0);
        let check = |cs: &[Hash], n| terms.check_for(&orders, b"leg", BinZkProfile::Everyday80, &proof, Some((cs, n)));
        assert!(check(&cms, 0).is_err());
        assert!(check(&cms, total + 1).is_err());
        let mut changed = cms.clone();
        changed[0][0] ^= 1;
        assert!(check(&changed, total).is_err());
        terms.check_for(&orders, b"leg", BinZkProfile::Everyday80, &proof, fees).unwrap();
        assert!(terms.check_for(&orders, b"leg", BinZkProfile::Everyday80, &proof, None).is_err());
        let mut swapped = orders.clone();
        (swapped[0][1], swapped[1][1]) = (orders[1][1], orders[0][1]);
        assert!(terms.check_for(&swapped, b"leg", BinZkProfile::Everyday80, &proof, fees).is_err());
        assert!(Terms { clear: FlowClear { price: terms.clear.price + 1, ..terms.clear }, ..terms }.check_for(&orders, b"leg", BinZkProfile::Everyday80, &proof, fees).is_err());
    }

    #[test]
    fn an_owner_proves_the_two_notes_under_the_solana_key() {
        let (terms, caps) = batch();
        let st = SelfTerms { venue: terms.venue, money: terms.money, goods: terms.goods, clear: terms.clear };
        let prof = BinZkProfile::Everyday80;
        let (settled, amounts, proof) = st.prove_for(&caps[1], b"owner", prof, [7; 32], true).unwrap();
        let paid = caps[1].mint(&st.clear, &st.money, &st.goods).unwrap();
        assert_eq!(settled[1..], [paid.money.commitment(), paid.goods.commitment()]);
        assert_eq!(amounts, [seal_flow_amount(&paid.money).unwrap(), seal_flow_amount(&paid.goods).unwrap()]);
        let proof = Proven::from_bytes(&proof.to_bytes()).unwrap();
        assert!(matches!(proof, Proven::OnL1(_)));
        let check = |s: &SelfTerms, order: &Settled| s.check_for(order, b"owner", prof, &proof, true);
        check(&st, &settled).unwrap();
        assert!(st.check_for(&settled, b"owner", prof, &proof, false).is_err());
        for i in 0..3 {
            let mut changed = settled;
            changed[i][9] ^= 1;
            assert!(check(&st, &changed).is_err());
        }
        assert!(check(&SelfTerms { clear: FlowClear { k_buy: 127, ..st.clear }, ..st }, &settled).is_err());
        assert!(check(&SelfTerms { venue: [11; 32], ..st }, &settled).is_err());
        let (_, _, here) = st.prove_for(&caps[1], b"owner", prof, [8; 32], false).unwrap();
        assert!(st.check_for(&settled, b"owner", prof, &here, true).is_err());
        println!("owner public={} proof={} key={} pin={:02x?}", st.public_words(&settled).unwrap().len(), proof.byte_len(), l1_self_key().0.len(), l1_self_key().1);
    }

    #[test]
    fn the_self_settle_witness_is_one_by_the_lean_check() {
        let (terms, caps) = batch();
        let st = SelfTerms { venue: terms.venue, money: terms.money, goods: terms.goods, clear: terms.clear };
        let key = self_key();
        for c in &caps {
            let paid = c.mint(&st.clear, &st.money, &st.goods).unwrap();
            let settled = [c.escrow(&st.money, &st.goods).commitment(), paid.money.commitment(), paid.goods.commitment()];
            let public = st.public_words(&settled).unwrap();
            assert_eq!(public.len(), 29);
            let full = st.witness(c, &paid, &public).unwrap();
            assert_eq!(full.len(), public.len() + 2 + 8 + 1_679);
            let w: Vec<u64> = key.kept.iter().map(|k| full[*k]).collect();
            assert!(key.circuit.lean_check(&public, &w));
            // Tampering with the money note commitment fails the Lean check.
            let mut bad_pub = public.clone();
            bad_pub[21] ^= 1;
            let mut bad_w = w.clone();
            bad_w[21] ^= 1;
            assert!(!key.circuit.lean_check(&bad_pub, &bad_w));
        }
    }

    /// The tape of the key in word rows, by the compiled Lean check: whole, half, no fill, and a seller. And with the notes of a dearer clearing than the public one it is none.
    #[test]
    fn the_self_settle_word_witness_is_one_by_the_lean_check() {
        let (terms, caps) = batch();
        let st = SelfTerms { venue: terms.venue, money: terms.money, goods: terms.goods, clear: terms.clear };
        let dear = SelfTerms { clear: FlowClear { price: st.clear.price + 1, ..st.clear }, ..st };
        let key = self_word_key();
        let mut refused = 0;
        for c in &caps {
            let mint = |of: &SelfTerms| c.mint(&of.clear, &st.money, &st.goods).unwrap();
            // The settlement at `st`'s clearing, where the statement names the notes that the clearing `of` pays.
            let words = |of: &SelfTerms| {
                let named = mint(of);
                let public = st.public_words(&[c.escrow(&st.money, &st.goods).commitment(), named.money.commitment(), named.goods.commitment()]).unwrap();
                let full = st.word_witness(c, &mint(&st), &public).unwrap();
                (public, key.kept.iter().map(|k| full[*k]).collect::<Vec<u64>>())
            };
            let (public, w) = words(&st);
            assert!(key.circuit.lean_check(&public, &w));
            // An order that got nothing has the same notes at either price.
            let (public, w) = words(&dear);
            let filled = c.fill(&st.clear).unwrap().0 != 0;
            assert_eq!(key.circuit.lean_check(&public, &w), !filled);
            // And the tape of the dearer payout itself is not written.
            assert_eq!(st.word_witness(c, &mint(&dear), &public).is_none(), filled);
            refused += usize::from(filled);
        }
        assert_eq!(refused, 3);
    }

    #[test]
    fn a_self_settlement_is_proved_and_matches_keeper_payout() {
        let (terms, caps) = batch();
        let st = SelfTerms { venue: terms.venue, money: terms.money, goods: terms.goods, clear: terms.clear };
        let (keeper_orders, _) = terms.prove(&caps, b"leg", BinZkProfile::Everyday80, [7; 32]).unwrap();
        for (i, c) in caps.iter().enumerate() {
            let (settled, _amounts, proof) = prove_self_settle(&st, c, b"self-leg", BinZkProfile::Everyday80, [10 + i as u8; 32]).unwrap();
            assert_eq!(settled, keeper_orders[i]);
            check_self_settle(&st, &settled, b"self-leg", BinZkProfile::Everyday80, &proof).unwrap();
            assert!(check_self_settle(&st, &settled, b"other-leg", BinZkProfile::Everyday80, &proof).is_err());
            let mut swapped = settled;
            swapped.swap(1, 2);
            assert!(check_self_settle(&st, &swapped, b"self-leg", BinZkProfile::Everyday80, &proof).is_err());
            let wrong_clear = SelfTerms { clear: FlowClear { price: st.clear.price + 1, ..st.clear }, ..st };
            assert!(check_self_settle(&wrong_clear, &settled, b"self-leg", BinZkProfile::Everyday80, &proof).is_err());
        }
    }
}
