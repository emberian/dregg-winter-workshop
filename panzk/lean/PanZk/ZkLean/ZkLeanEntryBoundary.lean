-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SemVmBook
import PanZk.Zkvm.SemVmRefine
import Dsig.Tactics.StdAxioms

/-!
# PanZk.ZkLean.ZkLeanEntryBoundary — a theorem certificate never runs the regions that declare inductive types

`zkLeanSemBook` has 25 regions. Seven of them, `R_17 .. R_23`, check a certificate's own inductive type; they have a contract each
(`ZkLeanInductiveSound`) and no theorem that puts the contracts together. A receiver's theorem (`HolographicEnv.receiver_sound`,
`zkLeanSemBook_regions_sound`) is about a run entered at `R_0`, and `zkLeanSemBook_reflect_sound` about one entered at `R_15`. This module says
what such a run can reach:

* `bookSem_core`: a run of the book entered at one of the other eighteen regions (`R_0 .. R_16`, `R_24`) is a run of `coreBook`, the book of
  those eighteen. No record of it is of `R_17 .. R_23`, whether the run is accepted or not (`coreBook_region`). `entry_run_core` is the case
  of the two entries.
* `bookSem_of_core`: and a run of `coreBook` is a run of the book.

So the seven regions are outside what a certificate entered at `R_0` or `R_15` executes. Only a certificate that enters at `R_23`
(`ZoleanEntryMode::CustomInductive`) runs them, and `ZoleanCert::verify_closed` refuses that entry.

**How the callees are bounded.** A call names its region by a value of the lane, not by a constant of the program. In sixteen of the eighteen
regions every callee is a constant that the lane loaded. In two it is read from the certificate: the region that certifies a row of a table
(`R_4`) and the region a premise is taken from (`R_13`). There the lane compares the word with the regions it may be and traps before the
call, and a trapped lane makes no call. `calleesIn` follows that: it reads a region's operations in order, keeps for each value whether it is
a constant, a mask of a condition on earlier values, or a word that is zero exactly under such a condition, records what each trap leaves
true of a lane that goes on, and at each call decides that the callee is one of the given regions in every case the conditions allow
(`valid`, by trying each value of the words compared). `evalSrc_calls` is its soundness for every lane of every source, and
`core_callees` runs it on the eighteen regions.
-/

namespace PanZk.ZkLean.EntryBoundary

open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRefine.ESt
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-! ## Conditions on the values of a lane -/

/-- A condition: `atom i c` says that value `i` is the word `c`. -/
inductive BForm where
  | tt
  | ff
  | atom (i : Nat) (c : BitVec 64)
  | and (a b : BForm)
  | or (a b : BForm)
  | not (a : BForm)

namespace BForm

def eval (v : Nat → BitVec 64) : BForm → Bool
  | tt => true
  | ff => false
  | atom i c => decide (v i = c)
  | and a b => a.eval v && b.eval v
  | or a b => a.eval v || b.eval v
  | not a => !a.eval v

/-- `P` holds of every atom. -/
def Atoms (P : Nat → BitVec 64 → Prop) : BForm → Prop
  | tt => True
  | ff => True
  | atom i c => P i c
  | and a b => a.Atoms P ∧ b.Atoms P
  | or a b => a.Atoms P ∧ b.Atoms P
  | not a => a.Atoms P

theorem Atoms.mono {P Q : Nat → BitVec 64 → Prop} (h : ∀ i c, P i c → Q i c) : ∀ (F : BForm), F.Atoms P → F.Atoms Q
  | tt, _ => trivial
  | ff, _ => trivial
  | atom _ _, k => h _ _ k
  | and a b, k => ⟨Atoms.mono h a k.1, Atoms.mono h b k.2⟩
  | or a b, k => ⟨Atoms.mono h a k.1, Atoms.mono h b k.2⟩
  | not a, k => Atoms.mono h a k

/-- A condition on values below `n` reads the same in two lanes that agree there. -/
theorem eval_congr {v v' : Nat → BitVec 64} {n : Nat} (h : ∀ i, i < n → v i = v' i) :
    ∀ (F : BForm), F.Atoms (fun i _ => i < n) → F.eval v = F.eval v'
  | tt, _ => rfl
  | ff, _ => rfl
  | atom i c, k => by
    have e : v i = v' i := h i k
    show decide (v i = c) = decide (v' i = c)
    rw [e]
  | and a b, k => by
    show (a.eval v && b.eval v) = (a.eval v' && b.eval v')
    rw [eval_congr h a k.1, eval_congr h b k.2]
  | or a b, k => by
    show (a.eval v || b.eval v) = (a.eval v' || b.eval v')
    rw [eval_congr h a k.1, eval_congr h b k.2]
  | not a, k => by
    show (!a.eval v) = (!a.eval v')
    rw [eval_congr h a k]

def ids : BForm → List Nat
  | atom i _ => [i]
  | and a b => a.ids ++ b.ids
  | or a b => a.ids ++ b.ids
  | not a => a.ids
  | _ => []

def consts : BForm → List (BitVec 64)
  | atom _ c => [c]
  | and a b => a.consts ++ b.consts
  | or a b => a.consts ++ b.consts
  | not a => a.consts
  | _ => []

theorem atoms_in : ∀ (F : BForm), F.Atoms (fun i c => i ∈ F.ids ∧ c ∈ F.consts)
  | tt => trivial
  | ff => trivial
  | atom _ _ => ⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩
  | and a b =>
    ⟨Atoms.mono (fun _ _ h => ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩) a (atoms_in a),
      Atoms.mono (fun _ _ h => ⟨List.mem_append_right _ h.1, List.mem_append_right _ h.2⟩) b (atoms_in b)⟩
  | or a b =>
    ⟨Atoms.mono (fun _ _ h => ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩) a (atoms_in a),
      Atoms.mono (fun _ _ h => ⟨List.mem_append_right _ h.1, List.mem_append_right _ h.2⟩) b (atoms_in b)⟩
  | not a => atoms_in a

/-- The condition where each value is one of finitely many words or none of them. -/
def evalS (σ : Nat → Option (BitVec 64)) : BForm → Bool
  | tt => true
  | ff => false
  | atom i c => decide (σ i = some c)
  | and a b => a.evalS σ && b.evalS σ
  | or a b => a.evalS σ || b.evalS σ
  | not a => !a.evalS σ

theorem evalS_eq {σ : Nat → Option (BitVec 64)} {v : Nat → BitVec 64} {cs : List (BitVec 64)} {is : List Nat}
    (hσ : ∀ j ∈ is, σ j = if v j ∈ cs then some (v j) else none) :
    ∀ (F : BForm), F.Atoms (fun i c => i ∈ is ∧ c ∈ cs) → F.evalS σ = F.eval v
  | tt, _ => rfl
  | ff, _ => rfl
  | atom i c, k => by
    have k1 : i ∈ is := k.1
    have k2 : c ∈ cs := k.2
    show decide (σ i = some c) = decide (v i = c)
    rw [hσ i k1]
    by_cases h : v i = c
    · subst h
      simp [k2]
    · by_cases hm : v i ∈ cs <;> simp [hm, h]
  | and a b, k => by
    show (a.evalS σ && b.evalS σ) = (a.eval v && b.eval v)
    rw [evalS_eq hσ a k.1, evalS_eq hσ b k.2]
  | or a b, k => by
    show (a.evalS σ || b.evalS σ) = (a.eval v || b.eval v)
    rw [evalS_eq hσ a k.1, evalS_eq hσ b k.2]
  | not a, k => by
    show (!a.evalS σ) = (!a.eval v)
    rw [evalS_eq hσ a k]

end BForm

/-! ## Deciding a condition -/

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ dedup as then dedup as else a :: dedup as

theorem mem_dedup {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ l → a ∈ dedup l
  | [], h => nomatch h
  | b :: l, h => by
    show a ∈ (if b ∈ dedup l then dedup l else b :: dedup l)
    rcases List.mem_cons.mp h with e | h
    · subst e
      split
      · assumption
      · exact List.mem_cons_self
    · split
      · exact mem_dedup h
      · exact List.mem_cons_of_mem _ (mem_dedup h)

/-- Every way for the values `is` to be one of the words `cs` or none of them. -/
def sigmas (cs : List (BitVec 64)) : List Nat → List (Nat → Option (BitVec 64))
  | [] => [fun _ => none]
  | i :: is => (sigmas cs is).flatMap fun σ => (none :: cs.map some).map fun o j => if j = i then o else σ j

theorem sigmas_real (cs : List (BitVec 64)) (v : Nat → BitVec 64) :
    ∀ is : List Nat, ∃ σ ∈ sigmas cs is, ∀ j ∈ is, σ j = if v j ∈ cs then some (v j) else none
  | [] => ⟨_, List.mem_singleton.mpr rfl, fun _ h => nomatch h⟩
  | i :: is => by
    obtain ⟨σ, hσ, hj⟩ := sigmas_real cs v is
    refine ⟨fun j => if j = i then (if v i ∈ cs then some (v i) else none) else σ j, ?_, fun j hjm => ?_⟩
    · refine List.mem_flatMap.mpr ⟨σ, hσ, List.mem_map.mpr ⟨(if v i ∈ cs then some (v i) else none), ?_, rfl⟩⟩
      by_cases h : v i ∈ cs
      · simp only [h, ↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)
      · simp only [h, ↓reduceIte]
        exact List.mem_cons_self
    · by_cases h : j = i
      · subst h
        simp only [↓reduceIte]
      · simp only [h, ↓reduceIte]
        exact hj j ((List.mem_cons.mp hjm).resolve_left h)

/-- The condition holds whatever the values are: each value it compares is tried at each word it is compared with, and at none. -/
def valid (F : BForm) : Bool := (sigmas (dedup F.consts) (dedup F.ids)).all fun σ => F.evalS σ

theorem valid_sound {F : BForm} (h : valid F = true) (v : Nat → BitVec 64) : F.eval v = true := by
  obtain ⟨σ, hσ, hj⟩ := sigmas_real (dedup F.consts) v (dedup F.ids)
  have h1 : F.evalS σ = true := List.all_eq_true.mp h σ hσ
  rw [← BForm.evalS_eq hj F (BForm.Atoms.mono (fun _ _ k => ⟨mem_dedup k.1, mem_dedup k.2⟩) F (BForm.atoms_in F))]
  exact h1

def conj : List BForm → BForm
  | [] => .tt
  | F :: Fs => .and F (conj Fs)

theorem conj_eval {v : Nat → BitVec 64} : ∀ {Fs : List BForm}, (∀ F ∈ Fs, F.eval v = true) → (conj Fs).eval v = true
  | [], _ => rfl
  | F :: Fs, h => by
    show (F.eval v && (conj Fs).eval v) = true
    rw [h F List.mem_cons_self, conj_eval (fun G hG => h G (List.mem_cons_of_mem _ hG))]
    rfl

/-- Value `k` is one of the words `S`. -/
def anyOf (k : Nat) : List (BitVec 64) → BForm
  | [] => .ff
  | s :: S => .or (.atom k s) (anyOf k S)

theorem anyOf_mem {v : Nat → BitVec 64} {k : Nat} : ∀ {S : List (BitVec 64)}, (anyOf k S).eval v = true → v k ∈ S
  | [], h => nomatch h
  | s :: S, h => by
    have h' : (decide (v k = s) || (anyOf k S).eval v) = true := h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
    rcases h' with h1 | h1
    · rw [h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (anyOf_mem h1)

/-! ## What is known of a value -/

/-- A value of a lane: nothing known, a constant, the mask of a condition, or a word that is zero exactly under a condition. -/
inductive AV where
  | unk
  | const (c : BitVec 64)
  | mask (F : BForm)
  | zeroIff (G : BForm)

namespace AV

def ok (v : Nat → BitVec 64) (x : BitVec 64) : AV → Prop
  | unk => True
  | const c => x = c
  | mask F => x = maskOf (F.eval v)
  | zeroIff G => (x = 0#64 ↔ G.eval v = true)

/-- Its condition is about values below `n`. -/
def Below (n : Nat) : AV → Prop
  | mask F => F.Atoms (fun i _ => i < n)
  | zeroIff F => F.Atoms (fun i _ => i < n)
  | _ => True

theorem ok_congr {v v' : Nat → BitVec 64} {n : Nat} (h : ∀ i, i < n → v i = v' i) {x : BitVec 64} :
    ∀ (a : AV), a.Below n → a.ok v x → a.ok v' x
  | unk, _, _ => trivial
  | const _, _, k => k
  | mask F, b, k => by
    show x = maskOf (F.eval v')
    rw [← BForm.eval_congr h F b]
    exact k
  | zeroIff G, b, k => by
    show (x = 0#64 ↔ G.eval v' = true)
    rw [← BForm.eval_congr h G b]
    exact k

theorem Below.mono {n m : Nat} (h : n ≤ m) : ∀ (a : AV), a.Below n → a.Below m
  | unk, _ => trivial
  | const _, _ => trivial
  | mask F, k => BForm.Atoms.mono (fun _ _ hi => Nat.lt_of_lt_of_le hi h) F k
  | zeroIff F, k => BForm.Atoms.mono (fun _ _ hi => Nat.lt_of_lt_of_le hi h) F k

/-- Bit 0 of the value, when it is known as a condition. -/
def bit : AV → Option BForm
  | mask F => some F
  | const c => some (if c.getLsbD 0 then .tt else .ff)
  | _ => none

end AV

theorem maskOf_bit (b : Bool) : (maskOf b).getLsbD 0 = b := by cases b <;> decide
theorem mask_and (f g : Bool) : maskOf f &&& maskOf g = maskOf (f && g) := by cases f <;> cases g <;> decide
theorem mask_or (f g : Bool) : maskOf f ||| maskOf g = maskOf (f || g) := by cases f <;> cases g <;> decide
theorem mask_not (f : Bool) : ~~~ maskOf f = maskOf (!f) := by cases f <;> decide
theorem mask_isZero (f : Bool) : decide (maskOf f = 0#64) = !f := by cases f <;> decide
theorem mask_and_zero (f : Bool) (y : BitVec 64) (g : Bool) (h : y = 0#64 ↔ g = true) :
    (maskOf f &&& y = 0#64 ↔ (!f || g) = true) := by
  cases f
  · show ((0#64 : BitVec 64) &&& y = 0#64 ↔ (true || g) = true)
    simp
  · show (BitVec.allOnes 64 &&& y = 0#64 ↔ (false || g) = true)
    rw [BitVec.allOnes_and, Bool.false_or]
    exact h

theorem AV.bit_ok {v : Nat → BitVec 64} {x : BitVec 64} {n : Nat} (a : AV) {F : BForm} (hok : a.ok v x) (hb : a.Below n)
    (h : a.bit = some F) : x.getLsbD 0 = F.eval v ∧ F.Atoms (fun i _ => i < n) := by
  cases a with
  | unk => cases h
  | zeroIff G => cases h
  | mask G =>
    have e : G = F := Option.some.inj h
    subst e
    have hx : x = maskOf (G.eval v) := hok
    exact ⟨by rw [hx, maskOf_bit], hb⟩
  | const c =>
    have e : (if c.getLsbD 0 then BForm.tt else BForm.ff) = F := Option.some.inj h
    subst e
    have hx : x = c := hok
    subst hx
    cases hc : x.getLsbD 0 <;> simp [BForm.eval, BForm.Atoms]

/-! ## The operations that compare -/

def atomAV (n a : Nat) (c : BitVec 64) : AV := if a < n then .zeroIff (.atom a c) else .unk

theorem atomAV_ok {v : Nat → BitVec 64} {n a : Nat} {c : BitVec 64} : (atomAV n a c).ok v (v a ^^^ c) ∧ (atomAV n a c).Below n := by
  unfold atomAV
  by_cases h : a < n
  · simp only [h, ↓reduceIte]
    exact ⟨by show (v a ^^^ c = 0#64 ↔ decide (v a = c) = true); rw [BitVec.xor_eq_zero_iff, decide_eq_true_eq], h⟩
  · simp only [h, ↓reduceIte]
    exact ⟨trivial, trivial⟩

def xorAV (n a b : Nat) (A B : AV) : AV :=
  match B with
  | .const c =>
    match A with
    | .const d => .const (d ^^^ c)
    | _ => atomAV n a c
  | _ =>
    match A with
    | .const c => atomAV n b c
    | _ => .unk

theorem xorAV_ok {v : Nat → BitVec 64} {n a b : Nat} {A B : AV} (hA : A.ok v (v a)) (hB : B.ok v (v b)) :
    (xorAV n a b A B).ok v (v a ^^^ v b) ∧ (xorAV n a b A B).Below n := by
  cases B <;> cases A <;> first
    | exact ⟨trivial, trivial⟩
    | (have ha : v a = _ := hA
       have hb : v b = _ := hB
       exact ⟨by show v a ^^^ v b = _; rw [ha, hb], trivial⟩)
    | (have hb : v b = _ := hB
       rw [hb]
       exact atomAV_ok)
    | (have ha : v a = _ := hA
       rw [ha, BitVec.xor_comm]
       exact atomAV_ok)

def notAV : AV → AV
  | .mask F => .mask (.not F)
  | .const c => .const (~~~c)
  | _ => .unk

theorem notAV_ok {v : Nat → BitVec 64} {x : BitVec 64} {n : Nat} {A : AV} (hA : A.ok v x) (hb : A.Below n) :
    (notAV A).ok v (~~~x) ∧ (notAV A).Below n := by
  cases A with
  | unk => exact ⟨trivial, trivial⟩
  | zeroIff G => exact ⟨trivial, trivial⟩
  | const c =>
    have hx : x = c := hA
    exact ⟨by show ~~~x = ~~~c; rw [hx], trivial⟩
  | mask F =>
    have hx : x = maskOf (F.eval v) := hA
    exact ⟨by show ~~~x = maskOf (!F.eval v); rw [hx, mask_not], hb⟩

def andAV : AV → AV → AV
  | .mask F, .mask G => .mask (.and F G)
  | .mask F, .zeroIff G => .zeroIff (.or (.not F) G)
  | .zeroIff G, .mask F => .zeroIff (.or (.not F) G)
  | .const x, .const y => .const (x &&& y)
  | _, _ => .unk

theorem andAV_ok {v : Nat → BitVec 64} {x y : BitVec 64} {n : Nat} {A B : AV} (hA : A.ok v x) (hB : B.ok v y) (ha : A.Below n)
    (hb : B.Below n) : (andAV A B).ok v (x &&& y) ∧ (andAV A B).Below n := by
  cases A with
  | unk => cases B <;> exact ⟨trivial, trivial⟩
  | const c =>
    cases B with
    | const d =>
      have hx : x = c := hA
      have hy : y = d := hB
      exact ⟨by show x &&& y = c &&& d; rw [hx, hy], trivial⟩
    | unk => exact ⟨trivial, trivial⟩
    | mask G => exact ⟨trivial, trivial⟩
    | zeroIff G => exact ⟨trivial, trivial⟩
  | mask F =>
    have hx : x = maskOf (F.eval v) := hA
    cases B with
    | mask G =>
      have hy : y = maskOf (G.eval v) := hB
      exact ⟨by show x &&& y = maskOf (F.eval v && G.eval v); rw [hx, hy, mask_and], ha, hb⟩
    | zeroIff G =>
      have hy : (y = 0#64 ↔ G.eval v = true) := hB
      exact ⟨by show (x &&& y = 0#64 ↔ (!F.eval v || G.eval v) = true); rw [hx]; exact mask_and_zero _ _ _ hy, ha, hb⟩
    | unk => exact ⟨trivial, trivial⟩
    | const d => exact ⟨trivial, trivial⟩
  | zeroIff G =>
    have hx : (x = 0#64 ↔ G.eval v = true) := hA
    cases B with
    | mask F =>
      have hy : y = maskOf (F.eval v) := hB
      exact ⟨by show (x &&& y = 0#64 ↔ (!F.eval v || G.eval v) = true); rw [hy, BitVec.and_comm]; exact mask_and_zero _ _ _ hx,
        hb, ha⟩
    | unk => exact ⟨trivial, trivial⟩
    | const d => exact ⟨trivial, trivial⟩
    | zeroIff G' => exact ⟨trivial, trivial⟩

def orAV : AV → AV → AV
  | .mask F, .mask G => .mask (.or F G)
  | .const x, .const y => .const (x ||| y)
  | _, _ => .unk

theorem orAV_ok {v : Nat → BitVec 64} {x y : BitVec 64} {n : Nat} {A B : AV} (hA : A.ok v x) (hB : B.ok v y) (ha : A.Below n)
    (hb : B.Below n) : (orAV A B).ok v (x ||| y) ∧ (orAV A B).Below n := by
  cases A with
  | unk => cases B <;> exact ⟨trivial, trivial⟩
  | zeroIff G => cases B <;> exact ⟨trivial, trivial⟩
  | const c =>
    cases B with
    | const d =>
      have hx : x = c := hA
      have hy : y = d := hB
      exact ⟨by show x ||| y = c ||| d; rw [hx, hy], trivial⟩
    | unk => exact ⟨trivial, trivial⟩
    | mask G => exact ⟨trivial, trivial⟩
    | zeroIff G => exact ⟨trivial, trivial⟩
  | mask F =>
    cases B with
    | mask G =>
      have hx : x = maskOf (F.eval v) := hA
      have hy : y = maskOf (G.eval v) := hB
      exact ⟨by show x ||| y = maskOf (F.eval v || G.eval v); rw [hx, hy, mask_or], ha, hb⟩
    | unk => exact ⟨trivial, trivial⟩
    | const d => exact ⟨trivial, trivial⟩
    | zeroIff G => exact ⟨trivial, trivial⟩

def isZeroAV (n a : Nat) : AV → AV
  | .const c => .mask (if c = 0#64 then .tt else .ff)
  | .zeroIff G => .mask G
  | .mask F => .mask (.not F)
  | .unk => if a < n then .mask (.atom a 0#64) else .unk

theorem isZeroAV_ok {v : Nat → BitVec 64} {n a : Nat} {A : AV} (hA : A.ok v (v a)) (hb : A.Below n) :
    (isZeroAV n a A).ok v (maskOf (decide (v a = 0#64))) ∧ (isZeroAV n a A).Below n := by
  cases A with
  | const c =>
    have ha : v a = c := hA
    refine ⟨?_, ?_⟩
    · show maskOf (decide (v a = 0#64)) = maskOf ((if c = 0#64 then BForm.tt else BForm.ff).eval v)
      rw [ha]
      by_cases hc : c = 0#64 <;> simp [hc, BForm.eval]
    · show (if c = 0#64 then BForm.tt else BForm.ff).Atoms _
      by_cases hc : c = 0#64 <;> simp [hc, BForm.Atoms]
  | zeroIff G =>
    have ha : (v a = 0#64 ↔ G.eval v = true) := hA
    refine ⟨?_, hb⟩
    show maskOf (decide (v a = 0#64)) = maskOf (G.eval v)
    have e : decide (v a = 0#64) = G.eval v := by
      cases hg : G.eval v <;> simp [ha, hg]
    rw [e]
  | mask F =>
    have ha : v a = maskOf (F.eval v) := hA
    refine ⟨?_, hb⟩
    show maskOf (decide (v a = 0#64)) = maskOf (!F.eval v)
    rw [ha, mask_isZero]
  | unk =>
    show (if a < n then AV.mask (.atom a 0#64) else AV.unk).ok v _ ∧ (if a < n then AV.mask (.atom a 0#64) else AV.unk).Below n
    by_cases h : a < n
    · simp only [h, ↓reduceIte]
      exact ⟨rfl, h⟩
    · simp only [h, ↓reduceIte]
      exact ⟨trivial, trivial⟩

def neZeroAV (n a : Nat) : AV → AV
  | .const c => .mask (if c = 0#64 then .ff else .tt)
  | .zeroIff G => .mask (.not G)
  | .mask F => .mask F
  | .unk => if a < n then .mask (.not (.atom a 0#64)) else .unk

theorem neZeroAV_ok {v : Nat → BitVec 64} {n a : Nat} {A : AV} (hA : A.ok v (v a)) (hb : A.Below n) :
    (neZeroAV n a A).ok v (maskOf (decide (v a ≠ 0#64))) ∧ (neZeroAV n a A).Below n := by
  have hd : decide (v a ≠ 0#64) = !decide (v a = 0#64) := by simp
  rw [hd]
  cases A with
  | const c =>
    have ha : v a = c := hA
    refine ⟨?_, ?_⟩
    · show maskOf (!decide (v a = 0#64)) = maskOf ((if c = 0#64 then BForm.ff else BForm.tt).eval v)
      rw [ha]
      by_cases hc : c = 0#64 <;> simp [hc, BForm.eval]
    · show (if c = 0#64 then BForm.ff else BForm.tt).Atoms _
      by_cases hc : c = 0#64 <;> simp [hc, BForm.Atoms]
  | zeroIff G =>
    have ha : (v a = 0#64 ↔ G.eval v = true) := hA
    refine ⟨?_, hb⟩
    show maskOf (!decide (v a = 0#64)) = maskOf (!G.eval v)
    have e : decide (v a = 0#64) = G.eval v := by
      cases hg : G.eval v <;> simp [ha, hg]
    rw [e]
  | mask F =>
    have ha : v a = maskOf (F.eval v) := hA
    refine ⟨?_, hb⟩
    show maskOf (!decide (v a = 0#64)) = maskOf (F.eval v)
    rw [ha, mask_isZero, Bool.not_not]
  | unk =>
    show (if a < n then AV.mask (.not (.atom a 0#64)) else AV.unk).ok v _ ∧
      (if a < n then AV.mask (.not (.atom a 0#64)) else AV.unk).Below n
    by_cases h : a < n
    · simp only [h, ↓reduceIte]
      exact ⟨rfl, h⟩
    · simp only [h, ↓reduceIte]
      exact ⟨trivial, trivial⟩

def bit0AV (A : AV) : AV :=
  match A.bit with
  | some F => .mask F
  | none => .unk

theorem bit0AV_ok {v : Nat → BitVec 64} {x : BitVec 64} {n : Nat} {A : AV} (hA : A.ok v x) (hb : A.Below n) :
    (bit0AV A).ok v (maskOf (x.getLsbD 0)) ∧ (bit0AV A).Below n := by
  unfold bit0AV
  cases h : A.bit with
  | none => exact ⟨trivial, trivial⟩
  | some F =>
    obtain ⟨e, hF⟩ := AV.bit_ok A hA hb h
    exact ⟨by show maskOf (x.getLsbD 0) = maskOf (F.eval v); rw [e], hF⟩

/-! ## A region, an operation at a time -/

/-- What is known of each value so far, and the conditions that hold of a lane that has not trapped. -/
structure St where
  avs : List AV
  pc : List BForm

def avAt (avs : List AV) (i : Nat) : AV := (avs[i]?).getD .unk

def St.add (st : St) (as : List AV) : St := ⟨st.avs ++ as, st.pc⟩

def St.unks (st : St) (k : Nat) : St := st.add (List.replicate k .unk)

/-- After a trap on value `c`: a lane that goes on had bit 0 of it clear. -/
def trapSt (st : St) (c : Nat) : St :=
  match (avAt st.avs c).bit with
  | some F => ⟨st.avs, .not F :: st.pc⟩
  | none => st

/-- In a lane that reaches a call under value `c`, value `k` is one of `S`. -/
def goalForm (S : List (BitVec 64)) (st : St) (c k : Nat) : BForm :=
  .or (.not (.and (conj st.pc) ((avAt st.avs c).bit.getD .tt))) (anyOf k S)

def calleeOk (S : List (BitVec 64)) (st : St) (c k : Nat) : Bool :=
  match avAt st.avs k with
  | .const s => decide (s ∈ S)
  | _ => valid (goalForm S st c k)

/-- One operation. `none`: a call whose callee is not shown to be in `S`, or an operation the CIC book does not use. -/
def step (S : List (BitVec 64)) (st : St) : SOp → Option St
  | .const c => some (st.add [.const c])
  | .xor a b => some (st.add [xorAV st.avs.length a b (avAt st.avs a) (avAt st.avs b)])
  | .not a => some (st.add [notAV (avAt st.avs a)])
  | .and a b => some (st.add [andAV (avAt st.avs a) (avAt st.avs b)])
  | .or a b => some (st.add [orAV (avAt st.avs a) (avAt st.avs b)])
  | .isZero a => some (st.add [isZeroAV st.avs.length a (avAt st.avs a)])
  | .neZero a => some (st.add [neZeroAV st.avs.length a (avAt st.avs a)])
  | .bit0 a => some (st.add [bit0AV (avAt st.avs a)])
  | .shift _ _ => some (st.unks 1)
  | .add _ _ => some (st.unks 1)
  | .sub _ _ => some (st.unks 1)
  | .ltu _ _ => some (st.unks 1)
  | .mux _ _ _ => some (st.unks 1)
  | .mul _ _ => some (st.unks 2)
  | .trap c => some (trapSt st c)
  | .consRead _ _ => some (st.unks 2)
  | .consAlloc _ _ _ => some (st.unks 1)
  | .hashRead _ _ => some (st.unks 4)
  | .hashAlloc _ _ _ _ _ => some (st.unks 1)
  | .hash _ _ => some (st.unks 4)
  | .call c k _ _ _ _ => if calleeOk S st c k then some (st.unks 1) else none
  | .reserve _ => some st
  | _ => none

def run (S : List (BitVec 64)) : St → List SOp → Bool
  | _, [] => true
  | st, op :: ops =>
    match step S st op with
    | some st' => run S st' ops
    | none => false

/-- **Every call of the region is of one of the regions `S`**, as far as `step` can tell. -/
def calleesIn (S : List (BitVec 64)) (src : SemSrc) : Bool := run S ⟨List.replicate (2 + src.ncarry) .unk, []⟩ src.ops

/-! ## Soundness -/

/-- What `st` says of the lane `es`. -/
structure Inv (S : List (BitVec 64)) (st : St) (es : ESt) : Prop where
  len : st.avs.length = es.vals.length
  ok : ∀ i, (avAt st.avs i).ok es.v (es.v i) ∧ (avAt st.avs i).Below es.vals.length
  pc : ∀ F ∈ st.pc, F.Atoms (fun i _ => i < es.vals.length) ∧ (es.status = 0#64 → F.eval es.v = true)
  log : ∀ qr ∈ es.log, ∀ c, callRec qr = some c → c.region ∈ S

section Sound
variable {S : List (BitVec 64)} {st : St} {es : ESt}

theorem Inv.at (h : Inv S st es) (i : Nat) : (avAt st.avs i).ok es.v (es.v i) ∧ (avAt st.avs i).Below st.avs.length :=
  ⟨(h.ok i).1, AV.Below.mono (Nat.le_of_eq h.len.symm) _ (h.ok i).2⟩

/-- New values are appended, a lane that has not trapped had not, and the new log entries call into `S`. -/
theorem Inv.grow (h : Inv S st es) {es' : ESt} {xs : List (BitVec 64)} {as : List AV} (hv : es'.vals = es.vals ++ xs)
    (hs : es'.status = 0#64 → es.status = 0#64)
    (hl : ∀ qr ∈ es'.log, qr ∈ es.log ∨ ∀ c, callRec qr = some c → c.region ∈ S) (hlen : as.length = xs.length)
    (hok : ∀ j, j < as.length → ((as[j]?).getD .unk).ok es.v (xs.getD j 0#64) ∧ ((as[j]?).getD .unk).Below st.avs.length) :
    Inv S (st.add as) es' := by
  have hold : ∀ i, i < es.vals.length → es'.v i = es.v i := fun i hi => by
    show es'.vals.getD i 0#64 = es.vals.getD i 0#64
    rw [hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hle : es.vals.length ≤ es'.vals.length := by rw [hv, List.length_append]; omega
  refine ⟨?_, fun i => ?_, fun F hF => ?_, fun qr hq c hc => ?_⟩
  · show (st.avs ++ as).length = es'.vals.length
    rw [hv, List.length_append, List.length_append, h.len, hlen]
  · show (avAt (st.avs ++ as) i).ok es'.v (es'.v i) ∧ (avAt (st.avs ++ as) i).Below es'.vals.length
    by_cases hi : i < st.avs.length
    · have e : avAt (st.avs ++ as) i = avAt st.avs i := by unfold avAt; rw [List.getElem?_append_left hi]
      have hi' : i < es.vals.length := Nat.lt_of_lt_of_eq hi h.len
      rw [e, hold i hi']
      obtain ⟨h1, h2⟩ := h.ok i
      exact ⟨AV.ok_congr (fun j hj => (hold j hj).symm) _ h2 h1, AV.Below.mono hle _ h2⟩
    · have hi' : st.avs.length ≤ i := Nat.le_of_not_lt hi
      have e : avAt (st.avs ++ as) i = (as[i - st.avs.length]?).getD .unk := by
        unfold avAt; rw [List.getElem?_append_right hi']
      have ev : es'.v i = xs.getD (i - st.avs.length) 0#64 := by
        show es'.vals.getD i 0#64 = _
        rw [hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq h.len.symm) hi'), h.len]
      rw [e, ev]
      by_cases hj : i - st.avs.length < as.length
      · obtain ⟨h1, h2⟩ := hok _ hj
        have h2' := AV.Below.mono (Nat.le_of_eq h.len) _ h2
        exact ⟨AV.ok_congr (fun j hj => (hold j hj).symm) _ h2' h1, AV.Below.mono hle _ h2'⟩
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
        exact ⟨trivial, trivial⟩
  · obtain ⟨h1, h2⟩ := h.pc F hF
    exact ⟨BForm.Atoms.mono (fun _ _ hi => Nat.lt_of_lt_of_le hi hle) F h1,
      fun h0 => (BForm.eval_congr hold F h1).trans (h2 (hs h0))⟩
  · rcases hl qr hq with h1 | h1
    · exact h.log qr h1 c hc
    · exact h1 c hc

theorem Inv.push1 (h : Inv S st es) {x : BitVec 64} {a : AV} (hx : a.ok es.v x ∧ a.Below st.avs.length) :
    Inv S (st.add [a]) (es.push x) :=
  h.grow (xs := [x]) rfl id (fun _ hq => Or.inl hq) rfl fun j hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact hx

/-- An operation that appends `k` values of which nothing is kept. -/
def Ext (S : List (BitVec 64)) (es es' : ESt) (k : Nat) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = k ∧ es'.vals = es.vals ++ xs ∧ (es'.status = 0#64 → es.status = 0#64) ∧
    ∀ qr ∈ es'.log, qr ∈ es.log ∨ ∀ c, callRec qr = some c → c.region ∈ S

theorem Inv.ext (h : Inv S st es) {es' : ESt} {k : Nat} (he : Ext S es es' k) : Inv S (st.unks k) es' := by
  obtain ⟨xs, hk, hv, hs, hl⟩ := he
  refine h.grow hv hs hl (by rw [List.length_replicate, hk]) fun j hj => ?_
  rw [List.length_replicate] at hj
  rw [List.getElem?_replicate_of_lt hj]
  exact ⟨trivial, trivial⟩

theorem Inv.same (h : Inv S st es) {es' : ESt} (hv : es'.vals = es.vals) (hs : es'.status = 0#64 → es.status = 0#64)
    (hl : es'.log = es.log) : Inv S st es' := by
  have hvv : es'.v = es.v := by
    funext i
    show es'.vals.getD i 0#64 = es.vals.getD i 0#64
    rw [hv]
  refine ⟨by rw [hv]; exact h.len, fun i => ?_, fun F hF => ?_, fun qr hq => h.log qr (hl ▸ hq)⟩
  · rw [hvv, hv]; exact h.ok i
  · rw [hvv, hv]; exact ⟨(h.pc F hF).1, fun h0 => (h.pc F hF).2 (hs h0)⟩

theorem ext_push (S : List (BitVec 64)) (es : ESt) (x : BitVec 64) : Ext S es (es.push x) 1 :=
  ⟨[x], rfl, rfl, id, fun _ h => Or.inl h⟩

theorem ext_pushAll (S : List (BitVec 64)) (es : ESt) (xs : List (BitVec 64)) : Ext S es (es.pushAll xs) xs.length :=
  ⟨xs, rfl, rfl, id, fun _ h => Or.inl h⟩

theorem mem_ask {es : ESt} {q : Query} {qr : Query × Reply} (h : qr ∈ (es.ask q).log) : qr ∈ es.log ∨ qr = (q, es.reply) := by
  have h' : qr ∈ es.log ++ [(q, es.reply)] := h
  rcases List.mem_append.mp h' with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (List.mem_singleton.mp h1)

theorem ext_read (S : List (BitVec 64)) (en : Bool) (p : BitVec 64) (es : ESt) : Ext S es (readOp en p es) 2 := by
  unfold readOp
  split
  · refine ⟨_, rfl, rfl, id, fun qr h => ?_⟩
    rcases mem_ask h with h | h
    · exact Or.inl h
    · subst h; exact Or.inr fun c hc => nomatch hc
  · exact ⟨_, rfl, rfl, id, fun _ h => Or.inl h⟩

theorem ext_alloc (S : List (BitVec 64)) (en : Bool) (cells : List (BitVec 64 × BitVec 64)) (es : ESt) :
    Ext S es (allocOp en cells es) 1 := by
  unfold allocOp
  split
  · refine ⟨_, rfl, rfl, id, fun qr h => ?_⟩
    rcases mem_ask h with h | h
    · exact Or.inl h
    · subst h; exact Or.inr fun c hc => nomatch hc
  · exact ⟨_, rfl, rfl, id, fun _ h => Or.inl h⟩

theorem ext_hashRead (S : List (BitVec 64)) (en : Bool) (p : BitVec 64) (es : ESt) : Ext S es (hashReadOp en p es) 4 := by
  unfold hashReadOp
  split
  · refine ⟨_, rfl, rfl, id, fun qr h => ?_⟩
    rcases mem_ask h with h | h
    · rcases mem_ask h with h | h
      · exact Or.inl h
      · subst h; exact Or.inr fun c hc => nomatch hc
    · subst h; exact Or.inr fun c hc => nomatch hc
  · exact ⟨_, rfl, rfl, id, fun _ h => Or.inl h⟩

theorem ext_hash (S : List (BitVec 64)) (en : Bool) (ins : List (BitVec 64)) (es : ESt) : Ext S es (hashOp en ins es) 4 := by
  unfold hashOp
  split
  · refine ⟨_, rfl, rfl, id, fun qr h => ?_⟩
    rcases mem_ask h with h | h
    · exact Or.inl h
    · subst h; exact Or.inr fun c hc => nomatch hc
  · exact ⟨_, rfl, rfl, id, fun _ h => Or.inl h⟩

theorem runs_true {es : ESt} {x : BitVec 64} (h : es.runs x = true) : es.status = 0#64 ∧ x.getLsbD 0 = true := by
  simpa [ESt.runs] using h

theorem ext_call (S : List (BitVec 64)) (en : Bool) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) (es : ESt)
    (hen : en = true → es.status = 0#64) (hk : en = true → k ∈ S) : Ext S es (callOp en k a0 a1 cs es) 1 := by
  unfold callOp
  split
  · rename_i h
    refine ⟨_, rfl, rfl, fun _ => hen h, fun qr hq => ?_⟩
    rcases mem_ask hq with hq | hq
    · exact Or.inl hq
    · subst hq
      refine Or.inr fun c hc => ?_
      have e : c = ⟨k, a0, a1, es.fuel, es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, cs⟩ :=
        (Option.some.inj hc).symm
      rw [e]
      exact hk h
  · exact ⟨_, rfl, rfl, id, fun _ h => Or.inl h⟩

theorem inv_trap (h : Inv S st es) (c : Nat) : Inv S (trapSt st c) (trapOp (es.runs (es.v c)) es) := by
  have hvals : (trapOp (es.runs (es.v c)) es).vals = es.vals := by unfold trapOp; split <;> rfl
  have hlog : (trapOp (es.runs (es.v c)) es).log = es.log := by unfold trapOp; split <;> rfl
  have hst : (trapOp (es.runs (es.v c)) es).status = 0#64 → es.status = 0#64 ∧ es.runs (es.v c) = false := by
    unfold trapOp
    split
    · intro h2
      exact absurd (show (2#64 : BitVec 64) = 0#64 from h2) (by decide)
    · rename_i hn
      intro h0
      exact ⟨h0, by simpa using hn⟩
  have base : Inv S st (trapOp (es.runs (es.v c)) es) := h.same hvals (fun h0 => (hst h0).1) hlog
  unfold trapSt
  cases hb : (avAt st.avs c).bit with
  | none => exact base
  | some F =>
    obtain ⟨hbit, hat⟩ := AV.bit_ok _ (h.ok c).1 (h.ok c).2 hb
    refine ⟨base.len, base.ok, fun G hG => ?_, base.log⟩
    rcases List.mem_cons.mp hG with e | hG
    · subst e
      refine ⟨by rw [hvals]; exact hat, fun h0 => ?_⟩
      obtain ⟨h1, h2⟩ := hst h0
      have hc : (es.v c).getLsbD 0 = false := by simpa [ESt.runs, h1] using h2
      have hvv : (trapOp (es.runs (es.v c)) es).v = es.v := by
        funext i
        show (trapOp (es.runs (es.v c)) es).vals.getD i 0#64 = es.vals.getD i 0#64
        rw [hvals]
      show (!F.eval (trapOp (es.runs (es.v c)) es).v) = true
      rw [hvv, ← hbit, hc]
      rfl
    · exact base.pc G hG

theorem calleeOk_sound (h : Inv S st es) {c k : Nat} (hc : calleeOk S st c k = true) (hr : es.runs (es.v c) = true) :
    es.v k ∈ S := by
  obtain ⟨h0, hb⟩ := runs_true hr
  have key : valid (goalForm S st c k) = true → es.v k ∈ S := fun hval => by
    have hev : (!((conj st.pc).eval es.v && ((avAt st.avs c).bit.getD .tt).eval es.v) || (anyOf k S).eval es.v) = true :=
      valid_sound hval es.v
    have hpc : (conj st.pc).eval es.v = true := conj_eval fun F hF => (h.pc F hF).2 h0
    have hfc : ((avAt st.avs c).bit.getD .tt).eval es.v = true := by
      cases hbit : (avAt st.avs c).bit with
      | none => rfl
      | some F =>
        obtain ⟨e, _⟩ := AV.bit_ok _ (h.ok c).1 (h.ok c).2 hbit
        show F.eval es.v = true
        rw [← e]
        exact hb
    rw [hpc, hfc] at hev
    exact anyOf_mem (by simpa using hev)
  unfold calleeOk at hc
  have hk := (h.ok k).1
  cases hA : avAt st.avs k with
  | const s =>
    rw [hA] at hc hk
    have e : es.v k = s := hk
    rw [e]
    exact of_decide_eq_true hc
  | unk => rw [hA] at hc; exact key hc
  | mask F => rw [hA] at hc; exact key hc
  | zeroIff G => rw [hA] at hc; exact key hc

theorem step_sound {st' : St} (op : SOp) (hs : step S st op = some st') (h : Inv S st es) : Inv S st' (estep es op) := by
  cases op with
  | const c => cases hs; exact h.push1 ⟨rfl, trivial⟩
  | xor a b => cases hs; exact h.push1 (xorAV_ok (h.at a).1 (h.at b).1)
  | not a => cases hs; exact h.push1 (notAV_ok (h.at a).1 (h.at a).2)
  | and a b => cases hs; exact h.push1 (andAV_ok (h.at a).1 (h.at b).1 (h.at a).2 (h.at b).2)
  | or a b => cases hs; exact h.push1 (orAV_ok (h.at a).1 (h.at b).1 (h.at a).2 (h.at b).2)
  | isZero a => cases hs; exact h.push1 (isZeroAV_ok (h.at a).1 (h.at a).2)
  | neZero a => cases hs; exact h.push1 (neZeroAV_ok (h.at a).1 (h.at a).2)
  | bit0 a => cases hs; exact h.push1 (bit0AV_ok (h.at a).1 (h.at a).2)
  | shift a o => cases hs; exact h.ext (ext_push S es _)
  | add a b => cases hs; exact h.ext (ext_push S es _)
  | sub a b => cases hs; exact h.ext (ext_push S es _)
  | ltu a b => cases hs; exact h.ext (ext_push S es _)
  | mux m t f => cases hs; exact h.ext (ext_push S es _)
  | mul a b => cases hs; exact h.ext (ext_pushAll S es [_, _])
  | trap c => cases hs; exact inv_trap h c
  | consRead c p => cases hs; exact h.ext (ext_read S _ _ es)
  | consAlloc c f g => cases hs; exact h.ext (ext_alloc S _ _ es)
  | hashRead c p => cases hs; exact h.ext (ext_hashRead S _ _ es)
  | hashAlloc c v0 v1 v2 v3 => cases hs; exact h.ext (ext_alloc S _ _ es)
  | hash c ins => cases hs; exact h.ext (ext_hash S _ _ es)
  | call c k a0 a1 cs adj =>
    have hs' : (if calleeOk S st c k then some (st.unks 1) else none) = some st' := hs
    split at hs'
    · rename_i hc
      cases hs'
      exact h.ext (ext_call S _ _ _ _ _ es (fun hr => (runs_true hr).1) (fun hr => calleeOk_sound h hc hr))
    · cases hs'
  | reserve n => cases hs; exact h
  | _ => cases hs

theorem estepX_step {st' : St} (op : SOp) (hs : step S st op = some st') (xs : List Dsig.BinField.BinExt320) :
    estepX (es, xs) op = (estep es op, xs) := by
  cases op <;> first | rfl | cases hs

theorem run_sound : ∀ (ops : List SOp) (st : St) (es : ESt) (xs : List Dsig.BinField.BinExt320), run S st ops = true → Inv S st es →
    ∃ st', Inv S st' (ops.foldl estepX (es, xs)).1
  | [], st, _, _, _, h => ⟨st, h⟩
  | op :: ops, st, es, xs, hr, h => by
    have hr' : (match step S st op with
      | some st' => run S st' ops
      | none => false) = true := hr
    cases hs : step S st op with
    | none => rw [hs] at hr'; cases hr'
    | some st' =>
      rw [hs] at hr'
      show ∃ st'', Inv S st'' ((ops.foldl estepX (estepX (es, xs) op)).1)
      rw [estepX_step op hs xs]
      exact run_sound ops st' _ xs hr' (step_sound op hs h)

end Sound

/-- **A lane of a region that passes `calleesIn S` calls only regions of `S`**, on any arguments and replies, trapped or not. -/
theorem evalSrc_calls {S : List (BitVec 64)} {src : SemSrc} (h : calleesIn S src = true) (a0 a1 f : BitVec 64)
    (cs : List (BitVec 64)) (rs : List Reply) (hc : cs.length = src.ncarry) :
    ∀ c ∈ (evalSrc src a0 a1 f cs rs).log.filterMap callRec, c.region ∈ S := by
  have h0 : Inv S ⟨List.replicate (2 + src.ncarry) .unk, []⟩ (einit src a0 a1 f cs rs) := by
    refine ⟨?_, fun i => ?_, (fun F hF => nomatch hF), (fun qr hq => nomatch hq)⟩
    · show (List.replicate (2 + src.ncarry) AV.unk).length = ([a0, a1] ++ cs).length
      rw [List.length_replicate, List.length_append, hc]
      rfl
    · have e : avAt (List.replicate (2 + src.ncarry) AV.unk) i = .unk := by
        unfold avAt
        rw [List.getElem?_replicate]
        split <;> rfl
      show (avAt (List.replicate (2 + src.ncarry) AV.unk) i).ok _ _ ∧ (avAt (List.replicate (2 + src.ncarry) AV.unk) i).Below _
      rw [e]
      exact ⟨trivial, trivial⟩
  obtain ⟨st', h'⟩ := run_sound src.ops _ _ [] h h0
  intro c hcm
  obtain ⟨qr, hq, hqc⟩ := List.mem_filterMap.mp hcm
  exact h'.log qr hq c hqc

/-! ## The CIC book -/

/-- The regions a theorem certificate can run: all but `R_17 .. R_23`. -/
def coreIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24]

def coreRegions : List (BitVec 64) := coreIds.map (BitVec.ofNat 64)

/-- `zkLeanSemBook` without the regions `R_17 .. R_23`. -/
def coreBook : SemBook :=
  { zkLeanSemBook with srcs := zkLeanSemBook.srcs.filter fun s => decide (s.regionId ∈ coreIds) }

theorem coreBook_ids : (coreBook.srcs.map fun s => s.regionId) = coreIds := by decide +kernel

/-- **Every call of the eighteen regions is of one of the eighteen.** -/
theorem core_callees : coreBook.srcs.all (calleesIn coreRegions) = true := by decide +kernel

theorem core_entry : zkLeanSemBook.srcs.all
    (fun s => !decide (BitVec.ofNat 64 s.regionId ∈ coreRegions) || decide (s.regionId ∈ coreIds)) = true := by decide +kernel

section Book
variable {heap : BitVec 64 → BitVec 64 × BitVec 64} {sponge : List (BitVec 64) → Prop} {r : SRec}

/-- **A run of the book entered at one of the eighteen regions is a run of the eighteen.** Nothing is asked of its status. -/
theorem bookSem_core (h : BookSem zkLeanSemBook heap sponge r) : r.region ∈ coreRegions → BookSem coreBook heap sponge r := by
  induction h with
  | mk r calls hruns _ ih =>
    intro hr
    obtain ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ := hruns
    have hid : src.regionId ∈ coreIds := by
      have hx : (!decide (BitVec.ofNat 64 src.regionId ∈ coreRegions) || decide (src.regionId ∈ coreIds)) = true :=
        List.all_eq_true.mp core_entry src hsrc
      rw [hreg] at hx
      simpa [hr] using hx
    have hcore : src ∈ coreBook.srcs := List.mem_filter.mpr ⟨hsrc, decide_eq_true hid⟩
    have hin := evalSrc_calls (List.all_eq_true.mp core_callees src hcore) r.arg0 r.arg1 r.fuelIn r.carry rs hcl
    rw [hcalls] at hin
    exact Derives.mk r calls ⟨src, hcore, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ fun c hc => ih c hc (hin c hc)

/-- A run of the eighteen regions is a run of the book. -/
theorem bookSem_of_core (h : BookSem coreBook heap sponge r) : BookSem zkLeanSemBook heap sponge r := by
  induction h with
  | mk r calls hruns _ ih =>
    obtain ⟨src, hsrc, rest⟩ := hruns
    exact Derives.mk r calls ⟨src, (List.mem_filter.mp hsrc).1, rest⟩ ih

/-- Every record of a run of the eighteen regions is of one of them: none is of `R_17 .. R_23`. -/
theorem coreBook_region (h : BookSem coreBook heap sponge r) : r.region ∈ coreRegions := by
  cases h with
  | mk _ calls hruns _ =>
    obtain ⟨src, hsrc, hreg, _⟩ := hruns
    have hid : src.regionId ∈ coreIds := of_decide_eq_true (List.mem_filter.mp hsrc).2
    exact List.mem_map.mpr ⟨_, hid, hreg⟩

/-- **A run entered at `R_0` (a theorem) or at `R_15` (a reflected goal) is a run of the eighteen regions.** -/
theorem entry_run_core (h : BookSem zkLeanSemBook heap sponge r) (he : r.region = 0#64 ∨ r.region = 15#64) :
    BookSem coreBook heap sponge r :=
  bookSem_core h (by rcases he with e | e <;> rw [e] <;> decide)

end Book

#assert_std_axioms valid_sound evalSrc_calls coreBook_ids core_callees bookSem_core bookSem_of_core coreBook_region entry_run_core

end PanZk.ZkLean.EntryBoundary
