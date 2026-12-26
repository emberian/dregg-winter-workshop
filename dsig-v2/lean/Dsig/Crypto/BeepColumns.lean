-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BeepJohnson
import Dsig.Crypto.BeepSamples
import Dsig.Crypto.BeepCounting

/-!
# A BEEP fold of interleaved words

In Construction 4.5 each half of a fold can still contain many rows.
The zero evader acts on the whole linear code of `k * n` scalars.
The list and line bounds see only `n` columns. Two errors in the same
column count once, and the threshold stays `D + 1` at every width.
-/

namespace Dsig.Crypto.Beep.Columns

open Classical Dsig.Piop Dsig.ConcreteSecurity

set_option autoImplicit false

variable {F Z : Type} [LawfulField F] {n k d m D L E : Nat} {zs : List Z}

/-- Store each of the k component codewords contiguously. -/
def slot (j : Fin k) (i : Fin n) : Fin (k * n) :=
  ⟨j.val * n + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩

def code (C : Code F n) (k : Nat) : Code F (k * n) where
  mem f := ∀ j : Fin k, C.mem (fun i => f (slot j i))
  zero_mem := fun _ => C.zero_mem
  closed a b _ _ hx hy j := C.closed a b _ _ (hx j) (hy j)

variable {C : Code F n}

def read (x : CW (code C k)) (i : Fin n) (j : Fin k) := x.val (slot j i)

private theorem row_difference (x y : CW (code C k)) (hne : x ≠ y) :
    ∃ j : Fin k, (fun i => read x i j) ≠ (fun i => read y i j) := by
  apply Classical.byContradiction
  intro h
  apply hne
  apply Subtype.ext
  funext t
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
  let j : Fin k := ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr t.isLt⟩
  let i : Fin n := ⟨t.val % n, Nat.mod_lt _ hn⟩
  have ht : slot j i = t := Fin.ext (Nat.div_add_mod' t.val n)
  have he : (fun i => read x i j) = (fun i => read y i j) :=
    Classical.byContradiction fun e => h ⟨j,e⟩
  rw [← ht]
  exact congrFun he i

private theorem column_agreement (C : Code F n)
    (hd : ∀ x y : CW C, x ≠ y → d ≤ (errors x.val y.val).length)
    (x y : CW (code C k)) (hne : x ≠ y) :
    (List.finRange n).countP (fun i => decide (read x i = read y i)) ≤ n-d := by
  obtain ⟨j,hj⟩ := row_difference x y hne
  refine Nat.le_trans (List.countP_mono_left ?_)
    (pairAgreement C hd ⟨_, x.property j⟩ ⟨_, y.property j⟩
      (fun e => hj (congrArg Subtype.val e)))
  intro i _ hi
  exact decide_eq_true (congrFun (of_decide_eq_true hi) j)

def fold (w : Weights F) (a : F) (x y : Fin k → F) : Fin k → F :=
  fun j => mix w a (x j) (y j)

private theorem separate (w : Weights F) {a b : F} {x y x' y' : Fin k → F}
    (hne : ¬ (x = x' ∧ y = y'))
    (ha : fold w a x y = fold w a x' y') (hb : fold w b x y = fold w b x' y') :
    a = b := by
  apply Classical.byContradiction
  intro h
  have each : ∀ j, x j = x' j ∧ y j = y' j :=
    fun j => Classical.byContradiction fun e =>
      h (mix_unique w e (congrFun ha j) (congrFun hb j))
  exact hne ⟨funext fun j => (each j).1, funext fun j => (each j).2⟩

def pretender (C : Code F n) (w : Weights F) (D : Nat)
    (u v : Fin n → Fin k → F) (a : F) (c : CW (code C k)) : Prop :=
  (errors (fun i => fold w a (u i) (v i)) (read c)).length ≤ D ∧
  ¬ ∃ x y : CW (code C k), ∀ i, fold w a (u i) (v i) = read c i →
    u i = read x i ∧ v i = read y i

/-- One binary reduction of two k-row bundles. A single vector of m
field elements is the reply for each bundle, regardless of its width. -/
theorem interleaved_beep (S : List F) (hn : S.Nodup) (w : Weights F)
    (u v : Fin n → Fin k → F) (φ : ZeroEvader (code C k) zs m E)
    (hd : ∀ x y : CW C, x ≠ y → d ≤ (errors x.val y.val).length)
    (hl : BinPcsAffine.johnsonList n (n-D) (n-d) = some L) :
    let count := fun z (x y : Fin m → F) => S.countP fun a => decide
      (∃ c, pretender C w D u v a c ∧ consistent w φ (fun _ => x) (fun _ => y) z a c)
    zs.countP (fun z => decide (∃ x y, D+1 < count z x y)) * (D+1)^2 ≤
      (S.length * L)^3 * E := by
  intro count
  letI : Nonempty F := ⟨CommRingOps.zero⟩
  obtain ⟨b₁,b₂,hb⟩ := adaptive_replies (fun z x y => D+1 < count z x y)
  have h := counting_bound S zs (pretender C w D u v) (consistent w φ b₁ b₂)
      (off (code C k) w) (K := D+1) (L := L) hn (by
        intro a
        obtain ⟨cs,hlen,hcover⟩ := johnsonCover (List.finRange n) (read (C := C) (k := k))
          (fun i => fold w a (u i) (v i)) (r := D) (L := L) (List.nodup_finRange n)
          (column_agreement C hd) (by simpa using hl)
        refine ⟨cs,hlen,fun c hc => hcover c ?_⟩
        rw [List.countP_eq_length_filter]
        exact hc.1) (by
        intro p q hne xs f hxs hp ho
        obtain ⟨x,y,hxy⟩ := explanation w p q hne
        apply line_capacity (fold w) (fun h ha hb => separate w h ha hb)
          u v (read x) (read y) xs hxs
        intro a ha
        have he := hp a ha
        rw [hxy a (f a) (ho a ha)] at he
        exact ⟨he.1, fun h => he.2 ⟨x,y,h⟩⟩) (off_freq w φ b₁ b₂)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) h
  intro z _ hz
  exact decide_eq_true ((hb z).mp (of_decide_eq_true hz))

/-- Two rows both differ at the first symbol. The scalar distance is
two but the column distance in the list bound is one. -/
#tooth shared_column :
    let x := fun i : Fin 2 => fun _ : Fin 2 => decide (i = 0)
    let y := fun _ : Fin 2 => fun _ : Fin 2 => false
    (errors x y).length = 1 ∧
      (errors (fun i => x i 0) (fun i => y i 0)).length +
      (errors (fun i => x i 1) (fun i => y i 1)).length = 2 := by
  intro x y
  have h0 : x 0 ≠ y 0 := fun h => Bool.false_ne_true (congrFun h 0).symm
  have h1 : x 1 = y 1 := rfl
  simp only [errors, show List.finRange 2 = [0,1] by decide, List.filter_cons,
    decide_eq_true_eq, h0, h1, ne_eq, not_true_eq_false, not_false_eq_true,
    ↓reduceIte, List.filter_nil, List.length_nil, List.length_cons]
  simp [x,y]

#assert_std_axioms interleaved_beep shared_column

end Dsig.Crypto.Beep.Columns
