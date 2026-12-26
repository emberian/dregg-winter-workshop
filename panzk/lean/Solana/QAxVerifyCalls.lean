-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxFamilies
import Solana.QAxSumcheck
import Solana.QAxFits

/-!
# The call verifier on the qAx certificate layout

The merged lane and digest factors and the constant come from the public calls.
The sender chooses the family evaluations before gamma. The authenticated
evaluation is at the single point `lo ++ hi`, in stacked boundary order.
-/

namespace Solana.QAx

open Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dsig.Spine
open Votor (Voter Schedule ranks select)
open Wiring

set_option autoImplicit false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- An accepted run of the two sumchecks on the public, merged layout yields
the exact input and output equations. -/
theorem callsEqsHold_of_verifyCalls (h2 : Char2 F) (dom : UInt8) (cs : List Call)
    (hw : ∀ c ∈ cs, CallWired c) (m : Nat) (tin tout : Table Bool)
    (s : List F) (p : LinearWiring.Proof F) (c : LinearWiring.Coins F)
    (hv : Wiring.verify dom cs m (Layout.merged dom cs m) s p c = true)
    (ho : p.tableEval = mle (fun k => boundary m tin tout (k/2048) (k%2048)) (c.lo ++ c.hi))
    (hg : exceptional dom cs m tin tout (Layout.merged dom cs m) s p c = false) :
    CallsEqsHold dom cs tin tout := by
  obtain ⟨hl, hv'⟩ := Bool.and_eq_true_iff.mp hv
  have hs := of_decide_eq_true (Bool.and_eq_true_iff.mp hl).2
  have hlo := (of_decide_eq_true hv').2.1
  refine callsEqsHold_of_verify h2 dom cs m tin tout _ s p c
    (merged_agrees dom cs m hw s hs) hv ?_ hg
  rw [LinearWiring.opening_flat, hlo]
  exact ho

/-- No factorization hypothesis for certificate calls. The family count used
in the gamma term is the count *after* merging. -/
theorem certCalls_wiring_bound (h2 : Char2 F) (S : List F) (hS : S.Nodup)
    (p : Params) (hp : p.Wired) (ks : Kinds) (msg : Bytes) (keys : List Bytes)
    (t : CertTable) (cs : List Call) (hc : certCalls p ks msg keys t.hints 0 = some cs)
    (m : Nat) (P : List F → LinearWiring.Strategy F)
    (hno : ¬ CallsEqsHold p.hash.dom cs t.tin t.tout) :
    let L := Layout.merged (F := F) p.hash.dom cs m
    ((tuples S (coins m)).filter (Wiring.accepts p.hash.dom cs m t.tin t.tout L P)).length * S.length ≤
      err m L.count * S.length ^ coins m :=
  callsEqsHold_or_wiring_bound h2 S hS _ _ _ _ _ _
    (merged_agrees _ _ _ (certCalls_wired p hp ks msg keys t.hints 0 cs hc)) P hno

/-- The public range checks follow from the certificate layout and capacity.
Whenever the table is wired, the merged-layout prover can meet both final
checks at every challenge tuple. -/
theorem certCalls_wiring_complete (h2 : Char2 F) (p : Params) (hp : p.Wired)
    (ks : Kinds) (msg : Bytes) (keys : List Bytes) (t : CertTable) (cs : List Call)
    (hc : certCalls p ks msg keys t.hints 0 = some cs)
    (m : Nat) (hcap : callsPerms cs ≤ 2^m) (s : List F) (c : LinearWiring.Coins F)
    (hs : s.length = width m) (hi : c.hi.length = m+1) (lo : c.lo.length = 11)
    (hh : CallsEqsHold p.hash.dom cs t.tin t.tout) :
    let L := Layout.merged (F := F) p.hash.dom cs m
    ∃ proof, Wiring.verify p.hash.dom cs m L s proof c = true ∧
      proof.tableEval = LinearWiring.opening (boundary m t.tin t.tout) c ∧
      exceptional p.hash.dom cs m t.tin t.tout L s proof c = false :=
  Wiring.complete h2 _ _ m _ _ _ s c hs hi lo
    (certCalls_fits p hp ks msg keys t.hints cs hc _ hcap)
    (merged_agrees _ _ _ (certCalls_wired p hp ks msg keys t.hints 0 cs hc) s hs) hh

/-- Supply the wiring conjunct at the actual statement and table. The roster
test and permutation rows remain separate, as do transcript sampling and the
opening. The bound on the exceptional coins is `Wiring.exceptional_bound`. -/
theorem certTableSound_of_verifyCalls (h2 : Char2 F) (p : Params) (hp : p.Wired)
    (ks : Kinds) (key : Voter → Bytes) (kind num den : Nat) (schedule : Schedule)
    (accepted : Bytes → Nat → Bytes → List Bool → Prop) (r : Bytes) (bits : List Bool)
    (w : Nat → Bytes → CertTable)
    (runs : ∀ slot hash, accepted r slot hash bits →
      bits.length ≤ (ranks schedule).length ∧ 0 < Votor.weight (ranks schedule) ∧
      num * Votor.weight (ranks schedule) ≤ den * Votor.weight (select (ranks schedule) bits) ∧
      ∃ cs, certCalls p ks (message kind slot hash) ((select (ranks schedule) bits).map key)
          (w slot hash).hints 0 = some cs ∧
        KeccakRows p.hash.perm (callsPerms cs) (w slot hash).tin (w slot hash).tout ∧
        ∃ (m : Nat) (s : List F) (proof : LinearWiring.Proof F) (c : LinearWiring.Coins F),
          let L := Layout.merged (F := F) p.hash.dom cs m
          let t := w slot hash
          Wiring.verify p.hash.dom cs m L s proof c = true ∧
          proof.tableEval = mle (fun k => boundary m t.tin t.tout (k/2048) (k%2048)) (c.lo ++ c.hi) ∧
          exceptional p.hash.dom cs m t.tin t.tout L s proof c = false) :
    CertTableSound p ks key kind num den schedule accepted r bits w := by
  intro slot hash ha
  obtain ⟨hl, hw, hq, cs, hc, hrows, m, s, proof, c, hv, ho, hg⟩ := runs slot hash ha
  exact ⟨hl, hw, hq, cs, hc, hrows, callsEqsHold_of_verifyCalls h2 _ cs
    (certCalls_wired p hp ks _ _ _ 0 cs hc) m _ _ s proof c hv ho hg⟩

/-- The changed bit in the chained example gives the failure premise at four
families. A draw has 14 weighting coins, 3 hi rounds, gamma and 11 lo rounds.
The error numerator is 14 + 6 + 3 + 22. -/
theorem changed_wiring_bound (h2 : Char2 F) (S : List F) (hS : S.Nodup)
    (P : List F → LinearWiring.Strategy F) :
    ((tuples S 29).filter (Wiring.accepts 1 chained 2 changed exampleOut
      (Layout.merged 1 chained 2) P)).length * S.length ≤ 45 * S.length ^ 29 := by
  have h := callsEqsHold_or_wiring_bound h2 S hS _ _ 2 _ _ _
    (merged_agrees 1 chained 2 chained_wired) P chained_changed.1
  rw [(merged_chained_count (F := F)).2.2.2] at h
  exact h

section Example

open Dsig.BinField

/-- The public-coin error for the one-bit control in the deployed challenge field. -/
theorem changed_binExt_bound (P : List BinExt320 → LinearWiring.Strategy BinExt320) :
    ((tuples BinExt320.elems 29).filter (Wiring.accepts 1 chained 2 changed exampleOut
      (Layout.merged 1 chained 2) P)).length * 2^320 ≤ 45 * (2^320)^29 := by
  have h := changed_wiring_bound binExt_char2 BinExt320.elems BinExt320.nodup_elems P
  rwa [BinExt320.length_elems] at h

/-- A closed witness in the verifier's field exercises the three reads at
input bit 4096, all four family evaluations, a true opening and no exceptional
event. The opening selects that same input bit. -/
theorem chained_merged_verified :
    let s := (List.replicate 12 false ++ [true, false]).map (bitVal (R := BinExt320))
    let c : LinearWiring.Coins (BinExt320) := ⟨[zero, one, zero], BinExt320.ofWords 2 0 0 0 0, List.replicate 11 zero⟩
    let L := Layout.merged (F := BinExt320) 1 chained 2
    ∃ proof, Wiring.verify 1 chained 2 L s proof c = true ∧
      proof.familyEvals.length = 4 ∧
      proof.tableEval = LinearWiring.opening (boundary 2 (fill 1 chained exampleOut) exampleOut) c ∧
      exceptional 1 chained 2 (fill 1 chained exampleOut) exampleOut L s proof c = false := by
  intro s c L
  obtain ⟨proof, hv, ho, hg⟩ := Wiring.complete binExt_char2 1 chained 2 _ _ L s c
    rfl rfl rfl chained_fits (merged_agrees _ _ _ chained_wired s rfl) chained_holds
  have hn : proof.familyEvals.length = L.count :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2).2.2.2.1
  exact ⟨proof, hv, hn.trans (merged_chained_count (F := BinExt320)).2.2.2, ho, hg⟩

end Example

end Solana.QAx

#assert_std_axioms Solana.QAx.callsEqsHold_of_verifyCalls Solana.QAx.certCalls_wiring_bound
  Solana.QAx.certCalls_wiring_complete Solana.QAx.changed_binExt_bound
  Solana.QAx.certTableSound_of_verifyCalls Solana.QAx.changed_wiring_bound Solana.QAx.chained_merged_verified
