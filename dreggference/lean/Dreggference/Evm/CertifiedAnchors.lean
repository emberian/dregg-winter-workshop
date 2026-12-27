-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.AlpenglowCertVerifier
import Dreggference.Evm.WhirOrderGate

/-!
# What a registered anchor of the order gate rests on

`WhirOrderGate.setAnchor` asks `AlpenglowCertVerifier` for the bank hash of the anchor's slot. `bank_answer`: a non-zero answer is a bank
hash that the pinned table finalized at that slot (`Final`). `anchors_certified`: so every anchor that the gate has marked is the digest of a
slot, a root and a bank hash that the table finalized at that slot, whoever the authority is and whatever it does.

**The root is not in that sentence's proof.** `tooth_certificate_leaves_root_free`: for a finalized slot and ANY leaf, a record that no program
of Solana ever wrote among them, there is a root under which the leaf opens and whose anchor passes the certificate check. An authority that
registered it would let `admitBatch`, `proveLeaf` and the escrow's `settle` pay the payee that the leaf names. What forbids it is
`SolanaRecordsWprg.FinalizedRecords.accounts`, which `p.anchorAuthority` answers for: that the root's leaves are accounts of that bank. A proof of
it would open the slot's account changes under the bank hash (`PanZk.Solana.BankOpen`, `PanZk.Solana.Fold`), and no contract here checks one.
That is why `setAnchor` is not anybody's to call.
-/

namespace Dreggference.Evm.CertifiedAnchors
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.AlpenglowBls Dreggference.Evm.AlpenglowCertVerifier
open Dreggference.Evm.AlpenglowOpening (arg)
open Dreggference.Evm.Erc8551.Gate (cdRange_length)
open Dreggference.Evm.WhirOrderGate (AnchorsIn isAnchor climbs node depth)
open Dreggference.Evm.OrderEscrow (at_)
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open Dreggference.Evm.SolanaRecordsWprg (batchAnchorDigest)
set_option autoImplicit false

variable {ctx : CallContext}

/-- The address `a` runs the verifier's bytes, made with the table `s`: an account with that code and no delegation, not a precompile, on a chain
without state gas that has the precompiles of `blsPre`. -/
structure Deployed (pc : AlpenglowCertVerifier.Params) (s : Solana.Votor.Schedule) (rows : List Row) (ctx : CallContext) (w : World) (a : Nat) : Prop where
  pinned : Pinned pc s rows
  natives : Natives ctx blsPre w
  code : (verifier pc).prog.compile = .ok (Jaune.State.get w.state (Nat.toU256 a).toAddress).code
  plain : getDelegatedCodeAddress (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = none
  notPrecompile : ¬ ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress
  held : w.state.Protected (Nat.toU256 a).toAddress

theorem ask_input {d : Nat} (hd : d < 2 ^ 256) : let c := callInput WhirOrderGate.Sel.finalizedBank [d] []
    Bytes.toNat (c.sliceD 0 32 0) / 2 ^ 224 = WhirOrderGate.Sel.finalizedBank ∧ Bytes.toNat (c.sliceD 4 32 0) = d := by
  intro c
  have c0 : c = (word (WhirOrderGate.Sel.finalizedBank * 2 ^ 224)).take 4 ++ (word d ++ List.replicate (pad32 0 - 0) 0) := by
    show callInput _ _ _ = _
    simp [callInput, abi]
  have l4 : ((word (WhirOrderGate.Sel.finalizedBank * 2 ^ 224)).take 4).length = 4 := by rw [List.length_take, word_length]; rfl
  constructor
  · have r : c.sliceD 0 32 0 = (word (WhirOrderGate.Sel.finalizedBank * 2 ^ 224)).take 4 ++ (word d).take 28 := by
      unfold List.sliceD
      rw [List.drop_zero, c0, List.takeD_eq_take _ (by simp only [List.length_append, l4, word_length]; omega), List.take_append, l4,
        List.take_of_length_le (by rw [l4]; decide), List.take_append_of_le_length (by rw [word_length]; decide)]
    rw [r, toNat_append]
    have hl : ((word d).take 28).length = 28 := by rw [List.length_take, word_length]; rfl
    have hb := Bytes.toNat_lt ((word d).take 28)
    rw [hl] at hb ⊢
    rw [show Bytes.toNat ((word (WhirOrderGate.Sel.finalizedBank * 2 ^ 224)).take 4) = WhirOrderGate.Sel.finalizedBank by decide]
    omega
  · have r : c.sliceD 4 32 0 = word d := by
      unfold List.sliceD
      rw [c0, List.drop_left' l4, List.takeD_eq_take _ (by simp only [List.length_append, word_length]; omega), List.take_left' (word_length d)]
    rw [r, toNat_word hd]

theorem said_of_ask {p : AlpenglowCertVerifier.Params} {s : Solana.Votor.Schedule} {w w' : World} {l : List Nat} (o : Outcome p s ctx w l w')
    (hsel : WhirOrderGate.selOf ctx = Sel.finalizedBank) : l = [slot ctx w (arg ctx 0)] := by
  cases o with
  | marked _ _ sel => exact absurd (hsel.symm.trans sel) (by decide)
  | said _ => rfl
  | saidPins sel => exact absurd (hsel.symm.trans sel) (by decide)

/-- **An answer of the certificate verifier that is not zero is a finalized bank hash**: a `STATICCALL` of `finalizedBank(k)` to an address that runs its
bytes, whose marks are true. -/
theorem bank_answer {pc : AlpenglowCertVerifier.Params} {s : Solana.Votor.Schedule} {rows : List Row} {w w' : World} {a k bank : Nat} (hk : k < 2 ^ 256)
    (d : Deployed pc s rows ctx w a) {cV : CallContext} (hV : cV.recipient = (Nat.toU256 a).toAddress) (m : Marks s cV w) (hb : bank ≠ 0)
    (h : Ran ctx true w w' a 0 (callInput WhirOrderGate.Sel.finalizedBank [k] []) [bank]) : Final s k bank := by
  have hlen : (callInput WhirOrderGate.Sel.finalizedBank [k] []).length < 2 ^ 256 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨ctxC, sC, o, x, h1, h2, h3, h4, h5, -, -, h8, h9, h10, h11⟩ := h.child d.natives.stateGas hlen (by simp) d.plain d.notPrecompile
  obtain ⟨i1, i2⟩ := ask_input hk
  have r : OrderEscrow.Runs (verifier pc) ctxC sC :=
    ⟨by rw [h2]; exact d.code, by rw [h10]; exact d.natives.stateGas, h3, h11, by rw [h4, h9]; exact d.held⟩
  have nat : Natives ctxC blsPre sC.world :=
    ⟨by rw [h10]; exact d.natives.stateGas, by rw [h10]; exact d.natives.active, by rw [h4]; exact d.natives.plain⟩
  have hsel : WhirOrderGate.selOf ctxC = Sel.finalizedBank := by unfold WhirOrderGate.selOf cdRange; rw [h1]; exact i1
  have hask : arg ctxC 0 = k := by unfold arg cdRange; rw [h1]; exact i2
  rcases verifier_outcome d.pinned r nat h5 with ⟨bad, -⟩ | ⟨l, ho, out⟩
  · exact absurd (hsel.symm.trans bad) (by decide)
  · have hl : l = [slot ctxC sC.world k] := by rw [said_of_ask out hsel, hask]
    have h8 : [bank] = (List.range 1).map (fun i => Bytes.toNat ((o.take 32).drop (32 * i) |>.take 32)) := h8
    rw [ho, hl, WhirOrderGate.one_word (slot_lt ctxC sC.world k)] at h8
    have b : bank = slot cV w k := by rw [(List.cons.inj h8).1, h4]; exact WhirOrderGate.slot_congr (h9.trans hV.symm) w k
    rw [b] at hb ⊢
    exact m k hk hb

/-- `a` is the digest of a slot, a root and a bank hash that `s` finalized at that slot. Any root. -/
def CertifiedAnchor (p : WhirOrderGate.Params) (s : Solana.Votor.Schedule) (a : Nat) : Prop :=
  ∃ k root bank, k < 2 ^ 64 ∧ root < 2 ^ 256 ∧ bank ≠ 0 ∧ a = batchAnchorDigest p.program p.genesis k root bank ∧ Final s k bank

/-- **A call of the gate keeps every marked anchor certified**, when the contract that it asks runs the verifier's bytes with the table `s` and its
marks are true. The authority's part is only to call. -/
theorem anchors_certified {p : WhirOrderGate.Params} {pc : AlpenglowCertVerifier.Params} {s : Solana.Votor.Schedule} {rows : List Row} {w w' : World}
    {l : List Nat} (o : WhirOrderGate.Outcome p ctx w l w') (g : AnchorsIn (CertifiedAnchor p s) ctx w) (d : Deployed pc s rows ctx w p.certificates)
    {cV : CallContext} (hV : cV.recipient = (Nat.toU256 p.certificates).toAddress) (m : Marks s cV w) : AnchorsIn (CertifiedAnchor p s) ctx w' := by
  by_cases sel : WhirOrderGate.selOf ctx = WhirOrderGate.Sel.setAnchor
  · cases o with
    | anchorSet _ _ _ _ _ anchors _ _ _ small digest cert =>
      intro k hk r
      by_cases e : k = at_ ctx 4
      · obtain ⟨hb, w1, ran⟩ := cert
        rw [e]
        exact ⟨_, _, _, small, WhirOrderGate.at_lt 68, hb, digest, bank_answer (Nat.lt_trans small (by decide)) d hV m hb ran⟩
      · exact g k hk ((anchors k hk e).mp r)
    | admitted _ x | opened _ _ x | said x | saidRoot x | saidAnchor x | saidSeq x => exact absurd (sel.symm.trans x) (by decide)
  · exact WhirOrderGate.anchorsIn_step o g fun x _ _ => absurd x sel

theorem climbs_lt : ∀ (l : List Nat) (h i : Nat), h < 2 ^ 256 → climbs h i l < 2 ^ 256
  | [], _, _, hh => hh
  | s :: l, h, i, _ => climbs_lt l _ _ (by split <;> exact U256.toNat_lt _)

/-- **A certificate does not say which records the bank has.** Whatever word a leaf is, it opens under some root whose anchor, for a finalized slot,
passes everything that `setAnchor` checks. The gate cannot tell that root from the bank's, so registering an anchor stays the authority's. -/
#tooth tooth_certificate_leaves_root_free :
    ∀ (p : WhirOrderGate.Params) (s : Solana.Votor.Schedule) (k bank leaf : Nat), Final s k bank → k < 2 ^ 64 → bank ≠ 0 → leaf < 2 ^ 256 →
      ∃ root sibs, List.length sibs = depth ∧ climbs leaf 0 sibs = root ∧ CertifiedAnchor p s (batchAnchorDigest p.program p.genesis k root bank) := by
  intro p s k bank leaf f hk hb hl
  exact ⟨_, List.replicate depth 0, List.length_replicate, rfl, k, _, bank, hk, climbs_lt _ _ _ hl, hb, rfl, f⟩

#assert_std_axioms bank_answer anchors_certified tooth_certificate_leaves_root_free

end Dreggference.Evm.CertifiedAnchors
