-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.NativePaymentRbr
import Dsig.Prelude.OracleComp

/-!
# Classical Fiat–Shamir for the native payment outer rounds in a prefix oracle

Each eligible oracle input identifies a prover strategy and its challenge
prefix before the reply is drawn. An adaptive computation may query many
prefixes, reuse answers and select its final tape after all queries. We count
even the event that *some* complete recorded tape accepts a defective table.

The reduction uses the actual `NativePaymentRbr.game` transition. The model
assumes a prefix oracle with one field draw per input and a fixed opened
table. The PCS, the compilation of the hash transcript to this model, and
quantum queries are outside this theorem.
-/

namespace Dreggference.Evm.NativePaymentRom

open Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dsig.Prelude.CountingGame Dsig.Prelude.OracleComp Dsig.ConcreteSecurity
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.NativePaymentRbr
open Dreggference.Evm.P3SoundnessBudget (Game Shape Relation)

set_option autoImplicit false

variable {R Q α : Type} {m : Nat}

abbrev Parser (Q R : Type) := Q → Option (Strategy R × List R)

/-- Every draw has a corresponding entry at its own prefix. The order of
entries in the oracle table is irrelevant. -/
def Recorded (parse : Parser Q R) (draw : Fin m → R) (tab : RoTable Q m) (A : Strategy R) :
    List R → List R → Prop
  | _, [] => True
  | t, x :: xs =>
    (∃ u j, (u, j) ∈ tab ∧ parse u = some (A, t) ∧ draw j = x) ∧
      Recorded parse draw tab A (t ++ [x]) xs

variable [LawfulIntegralDomain R] [DecidableEq R]
  (P : Program R) (z : Nat → R) (r : Relation) (parse : Parser Q R) (draw : Fin m → R)

def flip (u : Q) (j : Fin m) : Bool :=
  match parse u with
  | none => false
  | some (A, t) => decide (t.length < r.outer) && clean P z A r.gateVars t &&
      !clean P z A r.gateVars (t ++ [draw j])

def Success (tab : RoTable Q m) : Prop :=
  ∃ (A : Strategy R) (xs : List R), xs.length = r.outer ∧ Recorded parse draw tab A [] xs ∧
    accept P z A r.gateVars xs = true

/-- No union over prover choices. Along the selected accepting tape
there is a first clean-to-unclean transition at a logged input. -/
theorem success_hit (bad : ∃ i, i < 2 ^ r.gateVars ∧ defect P z i ≠ zero)
    (tab : RoTable Q m) (hs : Success P z r parse draw tab) :
    roRbrHit (flip P z r parse draw) tab = true := by
  obtain ⟨A, xs, len, recd, acc⟩ := hs
  have follow (ys t : List R) (h : Recorded parse draw tab A t ys)
      (hc : clean P z A r.gateVars t = true) (ht : t.length + ys.length = r.outer)
      (ha : accept P z A r.gateVars (t ++ ys) = true) :
      roRbrHit (flip P z r parse draw) tab = true := by
    induction ys generalizing t with
    | nil =>
      rw [List.append_nil] at ha
      rw [List.length_nil, Nat.add_zero, outer_eq] at ht
      rw [clean_end A t ht hc] at ha
      contradiction
    | cons x ys ih =>
      obtain ⟨⟨u, j, hm, hu, rfl⟩, tail⟩ := h
      by_cases keep : clean P z A r.gateVars (t ++ [draw j]) = true
      · exact ih _ tail keep (by simp at ht ⊢; omega) (by simpa using ha)
      · have hlt : t.length < r.outer := by rw [List.length_cons] at ht; omega
        exact List.any_eq_true.mpr ⟨(u, j), hm, by simp [flip, hu, hlt, hc, keep]⟩
  exact follow xs [] recd (clean_nil A bad) (by simpa) acc

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem count_draws (f : R → Bool) :
    countBadFin m (fun j => f (draw j)) = ((List.ofFn draw).filter f).length := by
  rw [← List.countP_eq_length_filter]
  induction m with
  | zero => simp [countBadFin, countBad]
  | succ m ih =>
    rw [List.ofFn_succ_last, List.countP_append, ← ih]
    simp [countBadFin, countBad, qsum_succ]

variable {s : Shape} (pcsStep : (i : Fin s.rounds) → History R i.val → Frac)

/-- The local probability for one parsed input is exactly the game's
outer transition, converted to an integer cap on oracle replies. -/
theorem flip_count (hm : 0 < m) (hrounds : r.outer < s.rounds) (rom qrom e : Frac)
    (hr : (game (List.ofFn draw) P z r.gateVars pcsStep rom qrom).rbr e) (u : Q) :
    countBadFin m (flip P z r parse draw u) ≤ e.num * m / e.den := by
  cases hu : parse u with
  | none => simp [flip, hu, countBadFin, countBad]
  | some pair =>
    obtain ⟨A, t⟩ := pair
    by_cases h : t.length < r.outer
    · let i : Fin s.rounds := ⟨t.length, Nat.lt_trans h hrounds⟩
      have step := hr i (A, ⟨t, rfl⟩)
      have hi : i.val < 3 * r.gateVars + 3 := by rw [← outer_eq]; exact h
      let f := fun x => clean P z A r.gateVars t && !clean P z A r.gateVars (t ++ [x])
      have eq : flip P z r parse draw u = fun j => f (draw j) := by
        funext j
        simp [flip, f, hu, h]
      rw [eq, count_draws, Nat.le_div_iff_mul_le e.pos]
      simp only [game, hi, ↓reduceIte, List.length_ofFn, Frac.ofDiv, hm, ↓reduceDIte] at step
      exact step
    · simp [flip, hu, h, countBadFin, countBad]

variable [DecidableEq Q] (hm : 0 < m) (q : Nat) (c : OracleComp (roSpec Q m) α)

open Classical in
noncomputable def rom : Frac :=
  ⟨countBadFin (powCoins m q) fun ω =>
    decide (Success P z r parse draw (lazyRoRun hm q c [] ω).1),
    powCoins m q, powCoins_pos hm q⟩

/-- The classical inequality of the budget for the recorded outer game.
The adversary and any verifier completion calls share the query budget. -/
theorem classical {b : Budget (roSpec Q m)} (hw : WithinBudget b c) (hq : b.perDom () ≤ q)
    (hmax : q ≤ 2^64) (hrounds : r.outer < s.rounds)
    (bad : ∃ i, i < 2 ^ r.gateVars ∧ defect P z i ≠ zero)
    (e qrom : Frac) (digestBits : Nat)
    (hr : (game (List.ofFn draw) P z r.gateVars pcsStep
      (rom P z r parse draw hm q c) qrom).rbr e) :
    rom P z r parse draw hm q c ≤ Dsig.Spine.classicalEnvelopeAt digestBits e := by
  classical
  let d := e.num * m / e.den
  let w := powCoins m q
  let prob := rom P z r parse draw hm q c
  have hits := lazyRo_rbr_fs_count_le hm (flip P z r parse draw) d q
    (flip_count P z r parse draw pcsStep hm hrounds _ _ e hr) c hw hq
  have le : prob.num * m ≤ q * d * w := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) hits
    apply qsum_le_qsum
    intro ω
    dsimp only [id]
    split
    · rename_i h
      rw [ite_eq_left (success_hit P z r parse draw bad _ (of_decide_eq_true h))]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have bound : prob ≤ (⟨2^64, 1, Nat.one_pos⟩ : Frac) * e := by
    change prob.num * (1 * e.den) ≤ 2^64 * e.num * w
    rw [Nat.one_mul]
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ = prob.num * m * e.den := by ac_rfl
      _ ≤ q * d * w * e.den := Nat.mul_le_mul_right _ le
      _ = q * (d * e.den) * w := by ac_rfl
      _ ≤ 2^64 * (e.num * m) * w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hmax (Nat.div_mul_le_self _ _))
      _ = _ := by ac_rfl
  exact Frac.le_trans bound (Dsig.Tactics.SoundnessBound.Frac.le_add_left _ _)

/-- At Everyday80 field size the proved algebraic cover supplies the entire
outer transition bound. The omitted PCS steps receive zero transition
cost only because this experiment ends after the outer verifier. -/
theorem outer_everyday {b : Budget (roSpec Q m)} (hw : WithinBudget b c) (hq : b.perDom () ≤ q)
    (hmax : q ≤ 2^64) (size : m = 2^192) (nd : (List.ofFn draw).Nodup)
    (two : ∀ x : R, add x x = zero) (law : Laws P z r.gateVars)
    (bad : ∃ i, i < 2 ^ r.gateVars ∧ defect P z i ≠ zero) :
    rom P z r parse draw hm q c ≤ Frac.twoNeg 104 := by
  let later := fun (i : Fin r.drawLedger.rounds) (_ : History R i.val) => (0 : Frac)
  let prob := rom P z r parse draw hm q c
  have cov := covered (r := r) two law (List.ofFn draw) later prob 0 0
    (fun _ _ _ => Frac.le_refl _)
  have hr := P3SoundnessBudget.compose (bits := 192) (eps := Frac.twoNeg 169) nd
    (by rw [List.length_ofFn, size]) cov (by decide +kernel) (Frac.zero_le _)
  exact Frac.le_trans (classical P z r parse draw later hm q c hw hq hmax
    (P3SoundnessBudget.draw_ledger r).1.1 bad _ 0 256 hr) (by decide +kernel)

omit [LawfulIntegralDomain R] [DecidableEq R] in
/-- A full tape of the required length can be recorded, for either ledger,
using the literal prefix as the input and a fixed prover. -/
theorem recorded_full (A : Strategy R) (j : Fin m) :
    ∃ tab, Recorded (fun t => some (A, t)) draw tab A []
      (List.replicate r.outer (draw j)) := by
  let entry := fun i => (List.replicate i (draw j), j)
  refine ⟨(List.range r.outer).map entry, ?_⟩
  have aux (n i : Nat) (hi : i + n = r.outer) :
      Recorded (fun t => some (A, t)) draw ((List.range r.outer).map entry) A
        (List.replicate i (draw j)) (List.replicate n (draw j)) := by
    induction n generalizing i with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ, Recorded]
      refine ⟨⟨_, j, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, rfl, rfl⟩, ?_⟩
      have next := ih (i + 1) (by omega)
      rw [List.replicate_succ'] at next
      exact next
  exact aux _ 0 (by omega)

/-- The abstract budget fields alone do not describe an oracle experiment.
Even a valid ledger with an inhabited history at every round and zero
transition cost leaves both final fractions free. -/
theorem independent_fields (r : Relation) :
    ∃ g : Game r.drawLedger, r.drawLedger.valid r ∧ (∀ i, Nonempty (g.History i)) ∧
      g.rbr 0 ∧ ¬ g.rom ≤ Dsig.Spine.classicalEnvelopeAt 256 0 ∧
      ¬ g.qrom ≤ Dsig.Spine.qromEnvelopeAt 40 r.drawLedger.rounds 256 0 := by
  refine ⟨⟨fun _ => Unit, fun _ _ => 0, 1, 1⟩, (P3SoundnessBudget.draw_ledger r).1,
    fun _ => ⟨()⟩, fun _ _ => Frac.le_refl _, ?_, ?_⟩ <;> cases r <;> decide +kernel

#assert_std_axioms success_hit flip_count classical outer_everyday recorded_full independent_fields
end Dreggference.Evm.NativePaymentRom
