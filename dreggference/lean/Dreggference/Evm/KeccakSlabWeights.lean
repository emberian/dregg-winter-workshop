-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabTerms

/-!
# `fWeights` sums the key's terms by bucket

`keyEnts` lists the terms of a key's `N` rows as they stand in the call data, side by side in each row; `KeyOk` is what the
contract checks of them: the offsets start at zero, never decrease and end at the number of terms, and every term is
`Ent.Ok`. `weights_wp`: `fWeights` goes on only for such a key, and leaves in bucket `s` the sum over the terms with
`Ent.slot = s` of `eq(r_i, row) · eq(ρ_w, word)`.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.KeccakSlab
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero)
open Dreggference.Evm.KeccakSlab.Binding (wordAt' wordAt_lt)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.WiringSpec (sumList)
open Dsig.Verifier.WordRowsSpec (sumList_append sumList_mul_left)
set_option autoImplicit false

/-! ## The key's terms -/

/-- The number whose first `n` bytes, lowest first, are the top ones of `w`. -/
def leVal (w : Nat) (n : Nat) : Nat := (List.range n).foldl (fun acc k => acc ||| (((w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff) <<< ((8 * k) % 2 ^ 256)) % 2 ^ 256) 0

/-- Offset `j` of the key: where the terms of side `j % 3` of row `j / 3` begin. -/
def offAt (data : Bytes) (O j : Nat) : Nat := leVal (wordAt' data (O + 4 * j)) 4

/-- The terms of one side of a row. -/
def sideEnts (data : Bytes) (O T i σ : Nat) : List Ent :=
  (List.range' (offAt data O (3 * i + σ)) (offAt data O (3 * i + σ + 1) - offAt data O (3 * i + σ))).map fun k => entAt data i σ (T + 6 * k)

def rowEnts (data : Bytes) (O T i : Nat) : List Ent := (List.range 3).flatMap (sideEnts data O T i)

/-- **The terms of a key.** -/
def keyEnts (data : Bytes) (O T N : Nat) : List Ent := (List.range N).flatMap (rowEnts data O T)

structure KeyOk (data : Bytes) (O T N M W : Nat) : Prop where
  first : offAt data O 0 = 0
  mono : ∀ j, j < 3 * N → offAt data O j ≤ offAt data O (j + 1)
  last : offAt data O (3 * N) = M
  ents : ∀ e ∈ keyEnts data O T N, e.Ok W

/-- The sum of the terms in one bucket. -/
def bsum (eI eW : Nat → F) (es : List Ent) (s : Nat) : F := sumList (es.map fun e => if e.slot = some s then mul (eI e.row) (eW e.word) else zero)

theorem bsum_append (eI eW : Nat → F) (es fs : List Ent) (s : Nat) : bsum eI eW (es ++ fs) s = add (bsum eI eW es s) (bsum eI eW fs s) := by
  unfold bsum; rw [List.map_append, sumList_append]

theorem bsum_row (eI eW : Nat → F) (s i : Nat) : ∀ es : List Ent, (∀ e ∈ es, e.row = i) → bsum eI eW es s = mul (eI i) (rsum eW es s)
  | [], _ => (LawfulCommRing.mul_zero _).symm
  | e :: es, h => by
    show add (if e.slot = some s then mul (eI e.row) (eW e.word) else zero) (bsum eI eW es s) = mul (eI i) (add (if e.slot = some s then eW e.word else zero) (rsum eW es s))
    rw [bsum_row eI eW s i es fun x hx => h x (List.mem_cons_of_mem _ hx), LawfulCommRing.left_distrib, h e List.mem_cons_self]
    split
    · rfl
    · rw [LawfulCommRing.mul_zero]

theorem sideEnts_mem {data : Bytes} {O T i σ : Nat} {e : Ent} (h : e ∈ sideEnts data O T i σ) : e.row = i ∧ e.side = σ := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl⟩

theorem rowEnts_mem {data : Bytes} {O T i : Nat} {e : Ent} (h : e ∈ rowEnts data O T i) : e.row = i ∧ e.side < 3 := by
  obtain ⟨σ, hs, h⟩ := List.mem_flatMap.1 h
  have := sideEnts_mem h
  exact ⟨this.1, by rw [this.2]; exact List.mem_range.1 hs⟩

theorem leVal4_lt (w : Nat) : leVal w 4 < 2 ^ 32 := by
  have b : ∀ (k : Nat), k < 4 → (((w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff) <<< ((8 * k) % 2 ^ 256)) % 2 ^ 256 < 2 ^ 32 := fun k hk => by
    have h : (w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff < 2 ^ 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show 8 * k < 2 ^ 256 by omega)]
    calc _ < 2 ^ 8 * 2 ^ (8 * k) := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
      _ = 2 ^ (8 + 8 * k) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [leVal, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by decide) (b 0 (by decide))) (b 1 (by decide))) (b 2 (by decide))) (b 3 (by decide))

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

theorem leX_ev (w : X) (μ : Mem) : ∀ n, (leX n w).ev data μ = leVal (w.ev data μ) n := by
  intro n
  unfold leX leVal
  have key : ∀ (l : List Nat) (a : X) (v : Nat), a.ev data μ = v →
      (l.foldl (fun acc k => X.or acc (.shl (.and (.shr w (.k (248 - 8 * k))) (.k 0xff)) (.k (8 * k)))) a).ev data μ =
        l.foldl (fun acc k => acc ||| (((w.ev data μ >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff) <<< ((8 * k) % 2 ^ 256)) % 2 ^ 256) v := by
    intro l
    induction l with
    | nil => intro a v h; exact h
    | cons k l ih => intro a v h; exact ih _ _ (by show a.ev data μ ||| _ = _; rw [h]; rfl)
  exact key _ _ _ rfl

theorem leX_ok {w : X} {μ : Mem} (h : w.ok data μ) (n : Nat) : (leX n w).ok data μ := by
  unfold leX
  have key : ∀ (l : List Nat) (a : X), a.ok data μ → (l.foldl (fun acc k => X.or acc (.shl (.and (.shr w (.k (248 - 8 * k))) (.k 0xff)) (.k (8 * k)))) a).ok data μ := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons k l ih => intro a ha; exact ih _ ⟨ha, ⟨⟨⟨h, trivial⟩, trivial⟩, trivial⟩⟩
  exact key _ _ trivial

theorem csr_ev {μ : Mem} {x : X} {O j : Nat} (h59 : μ 187 = O) (hx : x.ev data μ = j) (hO : O < 2 ^ 64) (hj : j < 2 ^ 64) : (csrX x).ev data μ = offAt data O j := by
  unfold csrX offAt
  rw [leX_ev]
  show leVal (wordAt' data ((μ 187 + (x.ev data μ <<< (2 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256)) 4 = _
  rw [h59, hx, show 2 % 2 ^ 256 = 2 by decide, Nat.shiftLeft_eq, show (O + j * 2 ^ 2 % 2 ^ 256) % 2 ^ 256 = O + 4 * j by omega]

/-! ## A side -/

/-- The words that the side loop changes. -/
def sideD (L : Lay) (j : Nat) : Prop := (182 ≤ j ∧ j ≤ 183) ∨ (666 ≤ j ∧ j ≤ 677) ∨ (705 ≤ j ∧ j ≤ 707) ∨ L.rt ≤ j

/-- What the row's work keeps in view: registers and the word table. -/
structure Ctx (L : Lay) (N M W O T : Nat) (eI eW : Nat → F) (μ : Mem) : Prop where
  rg : Regs L N M W O T μ
  tI : Arr μ L.eI N eI
  tW : Arr μ L.eW W eW

theorem Ctx.same {L : Lay} {N M W O T : Nat} {eI eW : Nat → F} {μ ν : Mem} (h : Ctx L N M W O T eI eW μ) (lay : L.Ok N W) (s : Same (rowD L) μ ν) : Ctx L N M W O T eI eW ν := by
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay
  exact ⟨h.rg.same s (by omega), h.tI.same s fun i hi => by simp only [rowD]; omega, h.tW.same s fun i hi => by simp only [rowD]; omega⟩

theorem side_wp {L : Lay} {N M W O T i σ : Nat} {eI eW : Nat → F} {ts : List Ent} {ξ : Mem} {Q : Mem → Prop} (hrank : fnReject < rank) (lay : L.Ok N W) (cx : Ctx L N M W O T eI eW ξ)
    (hσ : σ < 3) (hi : i < 2 ^ 32) (hO : O < 2 ^ 64) (hT : T < 2 ^ 63) (hM : M < 2 ^ 32) (len : ts.length ≤ offAt data O (3 * i + σ)) (h53 : ξ 181 = i) (h54 : ξ 182 = 3 * i + σ) (h51 : ξ 707 = σ)
    (h11 : ξ 667 = offAt data O (3 * i + σ)) (rs : RowSums L eW i ts ξ)
    (h : ∀ ν, offAt data O (3 * i + σ) ≤ offAt data O (3 * i + σ + 1) → offAt data O (3 * i + σ + 1) ≤ M → (∀ e ∈ sideEnts data O T i σ, e.Ok W) →
      RowSums L eW i (ts ++ sideEnts data O T i σ) ν → ν 182 = 3 * i + σ + 1 → ν 707 = σ + 1 → ν 667 = offAt data O (3 * i + σ + 1) → Same (sideD L) ξ ν → Q ν) :
    sideS.wp data Γ rank Q ξ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  let lo := offAt data O (3 * i + σ)
  let hi' := offAt data O (3 * i + σ + 1)
  have hlt : hi' < 2 ^ 32 := leVal4_lt _
  have rg := cx.rg
  have lay' := lay
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay'
  refine ⟨by decide, o 667 (by decide), ?_⟩
  rw [show (X.r (Fr 11)).ev data ξ = lo from h11]
  let ξ1 := put ξ 672 lo
  refine ⟨by decide, leX_ok (w := .cd (.add (.r (R 59)) (.shl (X.inc (R 54)) (.k 2)))) ⟨o 187 (by decide), ⟨o 182 (by decide), trivial⟩, trivial⟩ 4, ?_⟩
  have vh : (csrX (X.inc (R 54))).ev data ξ1 = hi' := csr_ev (j := 3 * i + σ + 1) ((put_ne _ _ (by decide)).trans rg.offs)
    (by show (ξ1 182 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [show ξ1 182 = ξ 182 from put_ne _ _ (by decide), h54]; omega) hO (by omega)
  rw [show put ξ (Fr 16) lo = ξ1 from rfl, vh]
  let ξ2 := put ξ1 673 hi'
  have k2 : ∀ j, j ≠ 672 → j ≠ 673 → ξ2 j = ξ j := fun j a b => (put_ne _ _ b).trans (put_ne _ _ a)
  have g16 : ξ2 672 = lo := (put_ne _ _ (by decide)).trans (put_same _ _ _)
  have g17 : ξ2 673 = hi' := put_same _ _ _
  refine ⟨hrank, by decide, ⟨o 672 (by decide), o 673 (by decide)⟩, fun c1 => ⟨hrank, by decide, ⟨o 673 (by decide), o 185 (by decide)⟩, fun c2 => ?_⟩⟩
  have mono : lo ≤ hi' := ite01.1 (le_ev (data := data) (show (X.r (Fr 16)).ev data ξ2 = lo from g16) (show (X.r (Fr 17)).ev data ξ2 = hi' from g17) ▸ c1)
  have top : hi' ≤ M := ite01.1 (le_ev (data := data) (show (X.r (Fr 17)).ev data ξ2 = hi' from g17) (show (X.r (R 57)).ev data ξ2 = M from (k2 185 (by decide) (by decide)).trans rg.terms) ▸ c2)
  refine ⟨by decide, ⟨o 188 (by decide), o 672 (by decide), trivial⟩, ?_⟩
  have v55 : (X.add (.r (R 60)) (.mul (.r (Fr 16)) (.k 6))).ev data ξ2 = T + 6 * lo := by
    show (ξ2 188 + (ξ2 672 * (6 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _
    rw [(k2 188 (by decide) (by decide)).trans rg.termsB, g16]; omega
  rw [show put ξ1 (Fr 17) hi' = ξ2 from rfl, v55]
  let ξ3 := put ξ2 183 (T + 6 * lo)
  refine ⟨by decide, ⟨o 188 (by decide), o 673 (by decide), trivial⟩, ?_⟩
  have v19 : (X.add (.r (R 60)) (.mul (.r (Fr 17)) (.k 6))).ev data ξ3 = T + 6 * hi' := by
    show (ξ3 188 + (ξ3 673 * (6 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _
    rw [show ξ3 188 = T from (put_ne _ _ (by decide)).trans ((k2 188 (by decide) (by decide)).trans rg.termsB), show ξ3 673 = hi' from (put_ne _ _ (by decide)).trans g17]; omega
  rw [show put ξ2 (R 55) (T + 6 * lo) = ξ3 from rfl, v19]
  let ξ4 := put ξ3 675 (T + 6 * hi')
  refine ⟨by decide, ⟨o 707 (by decide), trivial⟩, ?_⟩
  have k4 : ∀ j, j ≠ 672 → j ≠ 673 → j ≠ 183 → j ≠ 675 → ξ4 j = ξ j := fun j a b c d => (put_ne _ _ d).trans ((put_ne _ _ c).trans (k2 j a b))
  have v20 : (X.mul (.r (Fr 51)) (.k 512)).ev data ξ4 = σ * 512 := by
    show (ξ4 707 * (512 % 2 ^ 256)) % 2 ^ 256 = _; rw [k4 707 (by decide) (by decide) (by decide) (by decide), h51]; omega
  rw [show put ξ3 (Fr 19) (T + 6 * hi') = ξ4 from rfl, v20]
  let ξ5 := put ξ4 676 (σ * 512)
  have k5 : ∀ j, j ≠ 672 → j ≠ 673 → j ≠ 183 → j ≠ 675 → j ≠ 676 → ξ5 j = ξ j := fun j a b c d e => (put_ne _ _ e).trans (k4 j a b c d)
  let E : Nat → List Ent := fun k => (List.range' lo k).map fun k => entAt data i σ (T + 6 * k)
  let I : Nat → Mem → Prop := fun k ν => k ≤ hi' - lo ∧ ν 183 = T + 6 * (lo + k) ∧ (∀ e ∈ E k, e.Ok W) ∧ RowSums L eW i (ts ++ E k) ν ∧
    Same (fun j => j = 183 ∨ j = 666 ∨ (668 ≤ j ∧ j ≤ 671) ∨ j = 677 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) ξ5 ν
  have lenE : ∀ k, (E k).length = k := fun k => by simp [E]
  refine wp_for (hi' - lo) I ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, ?_, fun e he => by simp [E] at he, ?_, Same.refl _ _⟩
    · exact (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
    · rw [show ts ++ E 0 = ts by simp [E]]
      obtain ⟨l, a, b, c, d, f, g, h'⟩ := rs.list
      exact ⟨fun x hx => (k5 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (rs.sums x hx),
        fun x hx => by rw [show put ξ4 (Fr 20) (σ * 512) = ξ5 from rfl, k5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact rs.marks x hx,
        l, a, b, (k5 666 (by decide) (by decide) (by decide) (by decide) (by decide)).trans c, fun j hj => (k5 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (d j hj),
        fun x hx => by rw [show put ξ4 (Fr 20) (σ * 512) = ξ5 from rfl, k5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact f x hx, g, h'⟩
  · intro k ν ⟨h1, h2, _, _, h5⟩
    have g19 : ν 675 = T + 6 * hi' := (h5 675 (by omega)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
    refine ⟨h1, ⟨o 183 (by decide), o 675 (by decide)⟩, ?_⟩
    rw [lt_ev (show (X.r (R 55)).ev data ν = _ from h2) (show (X.r (Fr 19)).ev data ν = _ from g19), ite01]; omega
  · intro k ν _ hk ⟨h1, h2, h3, h4, h5⟩
    have cν : Ctx L N M W O T eI eW ν := cx.same lay fun j hj => by
      have hj' := hj; simp only [rowD] at hj'
      rw [h5 j (by omega)]; exact k5 j (by omega) (by omega) (by omega) (by omega) (by omega)
    have snoc : E (k + 1) = E k ++ [entAt data i σ (T + 6 * (lo + k))] := by simp only [E]; rw [List.range'_1_concat, List.map_append]; rfl
    refine term_wp (L := L) (N := N) (M := M) (W := W) (O := O) (T := T) (σ := σ) (p := T + 6 * (lo + k)) hrank lay cν.rg cν.tW hσ hi
      (by simp only [List.length_append, lenE]; omega) (by omega) h2 ((h5 181 (by omega)).trans ((k5 181 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h53))
      ((h5 676 (by omega)).trans (put_same _ _ _)) h4 fun ζ z1 z2 z3 z4 => ⟨by omega, by rw [z3]; omega, fun e he => ?_, by rw [snoc, ← List.append_assoc]; exact z2, fun j hj => (z4 j hj).trans (h5 j hj)⟩
    rw [snoc] at he
    rcases List.mem_append.1 he with he | he
    · exact h3 e he
    · rw [List.mem_singleton.1 he]; exact z1
  · intro ν ⟨_, _, h3, h4, h5⟩
    have b : ∀ j, (672 ≤ j ∧ j ≤ 673) ∨ j = 707 ∨ j = 182 → ν j = ξ5 j := fun j hj => h5 j (by omega)
    have w17 : ν 673 = hi' := (b 673 (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans g17)))
    have w54 : ν 182 = 3 * i + σ := (b 182 (by decide)).trans ((k5 182 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h54)
    have w51 : ν 707 = σ := (b 707 (by decide)).trans ((k5 707 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h51)
    refine ⟨by decide, o 673 (by decide), by decide, ⟨o 182 (by decide), trivial⟩, by decide, ⟨o 707 (by decide), trivial⟩, ?_⟩
    have e1 : (X.inc (R 54)).ev data (put ν (Fr 11) ((X.r (Fr 17)).ev data ν)) = 3 * i + σ + 1 := by
      show (put ν 667 _ 182 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [put_ne _ _ (by decide), w54]; omega
    rw [e1]
    have e2 : (X.inc (Fr 51)).ev data (put (put ν (Fr 11) ((X.r (Fr 17)).ev data ν)) (R 54) (3 * i + σ + 1)) = σ + 1 := by
      show (put (put ν 667 _) 182 _ 707 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [put_ne _ _ (by decide), put_ne _ _ (by decide), w51]; omega
    rw [e2, show (X.r (Fr 17)).ev data ν = hi' from w17]
    have k : ∀ j, j ≠ 667 → j ≠ 182 → j ≠ 707 → put (put (put ν (Fr 11) hi') (R 54) (3 * i + σ + 1)) (Fr 51) (σ + 1) j = ν j := fun j a b c => by
      rw [put_ne _ _ (by simp only [Fr]; omega), put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [Fr]; omega)]
    obtain ⟨l, a1, a2, a3, a4, a5, a6, a7⟩ := h4.list
    refine h _ mono top h3 ⟨fun x hx => (k _ (by omega) (by omega) (by omega)).trans (h4.sums x hx), fun x hx => by rw [k _ (by omega) (by omega) (by omega)]; exact h4.marks x hx,
      l, a1, a2, (k _ (by decide) (by decide) (by decide)).trans a3, fun j hj => (k _ (by omega) (by omega) (by omega)).trans (a4 j hj),
      fun x hx => by rw [k _ (by omega) (by omega) (by omega)]; exact a5 x hx, a6, a7⟩ ?_ ?_ ?_ fun j hj => ?_
    · rw [put_ne _ _ (by decide)]; exact put_same _ _ _
    · exact put_same _ _ _
    · rw [put_ne _ _ (by decide), put_ne _ _ (by decide)]; exact put_same _ _ _
    · have hj' := hj; simp only [sideD] at hj'
      rw [k j (by omega) (by omega) (by omega), h5 j (by omega)]; exact k5 j (by omega) (by omega) (by omega) (by omega) (by omega)
/-! ## The buckets of a finished row -/

theorem touched_wp {L : Lay} {N M W O T i : Nat} {eI eW B : Nat → F} {ts : List Ent} {ξ : Mem} {Q : Mem → Prop} (hΓ : Γ 1 = some mulSpec) (lay : L.Ok N W) (cx : Ctx L N M W O T eI eW ξ)
    (len : ts.length < 2 ^ 33) (h2 : ξ 658 = rep (eI i)) (h55 : ξ 183 = 0) (rs : RowSums L eW i ts ξ) (bk : ∀ s, s < 1536 → ξ (L.bk + s) = rep (B s))
    (h : ∀ ν, (∀ s, s < 1536 → ν (L.rt + s) = 0) → (∀ s, s < 1536 → ν (L.seen + s) ≤ i + 1) → (∀ s, s < 1536 → ν (L.bk + s) = rep (add (B s) (mul (eI i) (rsum eW ts s)))) →
      Same (fun j => (128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ L.bk ≤ j) ξ ν → Q ν) :
    (S.loop (.lt (.r (R 55)) (.r (Fr 10))) touchedS).wp data Γ rank Q ξ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have rg := cx.rg
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay
  obtain ⟨l, nd, ll, h10, hl, mk, lt, un⟩ := rs.list
  let D : Nat → Prop := fun j => (128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ (L.bk ≤ j ∧ j < L.seen)
  refine wp_for l.length (fun k ν => k ≤ l.length ∧ ν 183 = k ∧ (∀ s, s < 1536 → ν (L.rt + s) = if s ∈ l.take k then 0 else rep (rsum eW ts s)) ∧
    (∀ s, s < 1536 → ν (L.bk + s) = rep (if s ∈ l.take k then add (B s) (mul (eI i) (rsum eW ts s)) else B s)) ∧ Same D ξ ν) ?_ ?_ ?_ ?_
  · exact ⟨Nat.zero_le _, h55, fun s hs => by simpa using rs.sums s hs, fun s hs => by simpa using bk s hs, Same.refl _ _⟩
  · intro k ν ⟨h1, h2, _, _, h5⟩
    refine ⟨h1, ⟨o 183 (by decide), o 666 (by decide)⟩, ?_⟩
    rw [lt_ev (show (X.r (R 55)).ev data ν = k from h2) (show (X.r (Fr 10)).ev data ν = l.length from (h5 666 (by simp only [D]; omega)).trans h10), ite01]
  · intro k ν _ hk ⟨_, h2', h3, h4, h5⟩
    have k0 : ∀ j, j = 191 ∨ (658 ≤ j ∧ j ≤ 665) ∨ L.seen ≤ j → ν j = ξ j := fun j hj => h5 j (by simp only [D]; omega)
    let s := l[k]
    have hs : s < 1536 := lt s (List.getElem_mem hk)
    have hnt : s ∉ l.take k := fun hm => by
      obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hm
      have : j = k := (List.getElem_inj nd).1 e
      omega
    have e1 : (X.idx (.r (Fr 9)) (.r (R 55))).ev data ν = s := by
      rw [idx_ev (data := data) (μ := ν) (b := .r (Fr 9)) (i := .r (R 55)) (p := L.touched) (k := k) ((k0 665 (by omega)).trans rg.touched) h2' (by omega), k0 _ (by omega)]; exact hl k hk
    refine ⟨by decide, idx_ok (data := data) (μ := ν) (b := .r (Fr 9)) (i := .r (R 55)) (p := L.touched) (k := k) (o 665 (by decide)) (o 183 (by decide)) ((k0 665 (by omega)).trans rg.touched) h2' (by omega), ?_⟩
    rw [e1]
    let ν1 := put ν 671 s
    have v49 : (X.adr (.r (Fr 7)) (.r (Fr 15))).ev data ν1 = 32 * (L.rt + s) :=
      adr_ev (p := L.rt) (k := s) ((put_ne _ _ (by decide)).trans ((k0 663 (by omega)).trans rg.rt)) (put_same _ _ _) (by omega)
    refine ⟨by decide, ⟨o 663 (by decide), o 671 (by decide), trivial⟩, ?_⟩
    rw [show put ν (Fr 15) s = ν1 from rfl, v49]
    let ν2 := put ν1 705 (32 * (L.rt + s))
    have k2 : ∀ j, j ≠ 671 → j ≠ 705 → ν2 j = ν j := fun j a b => (put_ne _ _ b).trans (put_ne _ _ a)
    have g49 : ν2 705 = 32 * (L.rt + s) := put_same _ _ _
    have g15 : ν2 671 = s := (put_ne _ _ (by decide)).trans (put_same _ _ _)
    have opb : ∀ v, (X.m (.r (Fr 49))).ok data (put ν2 128 v) ∧ (X.m (.r (Fr 49))).ev data (put ν2 128 v) = rep (rsum eW ts s) := fun v => by
      have e : (X.r (Fr 49)).ev data (put ν2 128 v) = 32 * (L.rt + s) := (put_ne _ _ (by decide)).trans g49
      refine ⟨⟨o 705 (by decide), by rw [e]; omega⟩, ?_⟩
      show put ν2 128 v ((X.r (Fr 49)).ev data (put ν2 128 v) / 32) = _
      rw [e, Nat.mul_div_cancel_left _ (by decide), put_ne _ _ (by omega), k2 _ (by omega) (by omega), h3 s hs, ite_eq_right hnt]
    refine wp_mul hΓ (by decide) (o 658 (by decide)) ((k2 658 (by decide) (by decide)).trans ((k0 658 (by omega)).trans h2)) opb fun ν3 g3 r3 => ?_
    have q49 : ν3 705 = 32 * (L.rt + s) := (g3 705 (by decide)).trans g49
    refine ⟨o 705 (by decide), trivial, by rw [show (X.r (Fr 49)).ev data ν3 = _ from q49]; omega, ?_⟩
    rw [show (X.r (Fr 49)).ev data ν3 = _ from q49, Nat.mul_div_cancel_left _ (by decide)]
    let ν4 := put ν3 (L.rt + s) (0 % 2 ^ 256)
    have k4 : ∀ j, ¬ (128 ≤ j ∧ j ≤ 137) → j ≠ 671 → j ≠ 705 → j ≠ 706 → j ≠ L.rt + s → ν4 j = ν j := fun j a b c d e =>
      (put_ne _ _ e).trans ((g3 j (by simp only [Fr]; omega)).trans (k2 j b c))
    have q15 : ν4 671 = s := (put_ne _ _ (by omega)).trans ((g3 671 (by decide)).trans g15)
    have v49' : (X.adr (.r (R 63)) (.r (Fr 15))).ev data ν4 = 32 * (L.bk + s) :=
      adr_ev (p := L.bk) (k := s) ((k4 191 (by omega) (by decide) (by decide) (by decide) (by omega)).trans ((k0 191 (by omega)).trans rg.bk)) q15 (by omega)
    refine ⟨by decide, ⟨o 191 (by decide), o 671 (by decide), trivial⟩, ?_⟩
    rw [show put ν3 (L.rt + s) ((X.k 0).ev data ν3) = ν4 from rfl, v49']
    let ν5 := put ν4 705 (32 * (L.bk + s))
    have q5 : (X.r (Fr 49)).ev data ν5 = 32 * (L.bk + s) := put_same _ _ _
    have q50 : ν5 706 = rep (mul (eI i) (rsum eW ts s)) := (put_ne _ _ (by decide)).trans ((put_ne _ _ (by omega)).trans r3)
    have vb : (X.xor (.m (.r (Fr 49))) (.r (Fr 50))).ev data ν5 = rep (add (B s) (mul (eI i) (rsum eW ts s))) := by
      show ν5 ((X.r (Fr 49)).ev data ν5 / 32) ^^^ ν5 706 = _
      rw [q5, Nat.mul_div_cancel_left _ (by decide), q50, show ν5 (L.bk + s) = ν4 (L.bk + s) from put_ne _ _ (by omega), k4 _ (by omega) (by omega) (by omega) (by omega) (by omega), h4 s hs, ite_eq_right hnt, ← rep_add]
    refine ⟨o 705 (by decide), ⟨⟨o 705 (by decide), by rw [show put ν4 (Fr 49) (32 * (L.bk + s)) = ν5 from rfl, q5]; omega⟩, o 706 (by decide)⟩, by rw [show put ν4 (Fr 49) (32 * (L.bk + s)) = ν5 from rfl, q5]; omega, ?_⟩
    rw [show put ν4 (Fr 49) (32 * (L.bk + s)) = ν5 from rfl, q5, vb, Nat.mul_div_cancel_left _ (by decide)]
    let ν6 := put ν5 (L.bk + s) (rep (add (B s) (mul (eI i) (rsum eW ts s))))
    have k6 : ∀ j, ¬ (128 ≤ j ∧ j ≤ 137) → j ≠ 671 → j ≠ 705 → j ≠ 706 → j ≠ L.rt + s → j ≠ L.bk + s → ν6 j = ν j := fun j a b c d e f =>
      (put_ne _ _ f).trans ((put_ne _ _ c).trans (k4 j a b c d e))
    have v55 : (X.inc (R 55)).ev data ν6 = k + 1 := by show (ν6 183 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [k6 183 (by omega) (by decide) (by decide) (by decide) (by omega) (by omega), h2']; omega
    refine ⟨by decide, ⟨o 183 (by decide), trivial⟩, hk, ?_, fun s' hs' => ?_, fun s' hs' => ?_, fun j hj => ?_⟩
    · rw [put_same]; exact v55
    all_goals rw [show put ν5 (L.bk + s) (rep (add (B s) (mul (eI i) (rsum eW ts s)))) = ν6 from rfl, put_ne _ _ (by simp only [R, D] at *; omega)]
    · have tk : (s' ∈ l.take (k + 1)) ↔ (s' ∈ l.take k ∨ s' = s) := by rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
      by_cases q : s' = s
      · rw [ite_eq_left (tk.2 (.inr q)), q, show ν6 (L.rt + s) = ν5 (L.rt + s) from put_ne _ _ (by omega), show ν5 (L.rt + s) = ν4 (L.rt + s) from put_ne _ _ (by omega)]; exact put_same _ _ _
      · rw [k6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3 s' hs']; simp only [tk, q, or_false]
    · have tk : (s' ∈ l.take (k + 1)) ↔ (s' ∈ l.take k ∨ s' = s) := by rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
      by_cases q : s' = s
      · rw [ite_eq_left (tk.2 (.inr q)), q]; exact put_same _ _ _
      · rw [k6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4 s' hs']; simp only [tk, q, or_false]
    · have hj' : ¬ ((128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ (L.bk ≤ j ∧ j < L.seen)) := hj
      rw [k6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5 j hj
  · intro ν ⟨_, _, h3, h4, h5⟩
    refine h ν (fun s hs => ?_) (fun s hs => by rw [h5 _ (by simp only [D]; omega)]; exact rs.marks s hs) (fun s hs => ?_) fun j hj => h5 j (by simp only [D]; omega)
    · rw [h3 s hs, List.take_length]
      split
      · rfl
      · next q => rw [un s hs q, rep_zero]
    · rw [h4 s hs, List.take_length]
      split
      · rfl
      · next q => rw [un s hs q, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

/-! ## Rows -/

/-- Between rows, `i` of them done. -/
structure RowsDone (data : Bytes) (L : Lay) (N M W O T : Nat) (eI eW : Nat → F) (μ : Mem) (i : Nat) (ν : Mem) : Prop where
  le : i ≤ N
  row : ν 181 = i
  side : ν 182 = 3 * i
  prev : ν 667 = offAt data O (3 * i)
  rt : ∀ s, s < 1536 → ν (L.rt + s) = 0
  seen : ∀ s, s < 1536 → ν (L.seen + s) ≤ i
  bk : ∀ s, s < 1536 → ν (L.bk + s) = rep (bsum eI eW (keyEnts data O T i) s)
  mono : ∀ j, j < 3 * i → offAt data O j ≤ offAt data O (j + 1)
  ents : ∀ e ∈ keyEnts data O T i, e.Ok W
  same : Same (rowD L) μ ν

theorem row_wp {L : Lay} {N M W O T i : Nat} {eI eW : Nat → F} {μ ν : Mem} (hΓ : Γ 1 = some mulSpec) (hrank : fnReject < rank) (lay : L.Ok N W) (cx : Ctx L N M W O T eI eW μ)
    (hN : N ≤ 2 ^ 14) (hO : O < 2 ^ 64) (hT : T < 2 ^ 63) (hM : M < 2 ^ 32) (hi : i < N) (rd : RowsDone data L N M W O T eI eW μ i ν) :
    rowS.wp data Γ rank (RowsDone data L N M W O T eI eW μ (i + 1)) ν := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have cν := cx.same lay rd.same
  have rg := cν.rg
  have lay' := lay
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay'
  refine ⟨by decide, idx_ok (data := data) (μ := ν) (b := .r (R 61)) (i := .r (R 53)) (p := L.eI) (k := i) (o 189 (by decide)) (o 181 (by decide)) rg.eI rd.row (by omega), ?_⟩
  rw [idx_ev (data := data) (μ := ν) (b := .r (R 61)) (i := .r (R 53)) (p := L.eI) (k := i) rg.eI rd.row (by omega), cν.tI i hi]
  refine ⟨by decide, trivial, by decide, trivial, ?_⟩
  let ν1 := put (put (put ν 658 (rep (eI i))) 666 0) 707 0
  have k1 : ∀ j, j ≠ 658 → j ≠ 666 → j ≠ 707 → ν1 j = ν j := fun j a b c => (put_ne _ _ c).trans ((put_ne _ _ b).trans (put_ne _ _ a))
  show S.wp data Γ rank _ _ ν1
  -- the sides
  let E : Nat → List Ent := fun σ => (List.range σ).flatMap (sideEnts data O T i)
  let I : Nat → Mem → Prop := fun σ ξ => σ ≤ 3 ∧ ξ 707 = σ ∧ ξ 182 = 3 * i + σ ∧ ξ 667 = offAt data O (3 * i + σ) ∧ RowSums L eW i (E σ) ξ ∧ (E σ).length ≤ offAt data O (3 * i + σ) ∧
    (∀ j, 3 * i ≤ j → j < 3 * i + σ → offAt data O j ≤ offAt data O (j + 1)) ∧ (∀ e ∈ E σ, e.Ok W) ∧ Same (sideD L) ν1 ξ
  refine wp_for 3 I ?_ ?_ ?_ ?_
  · refine ⟨by decide, put_same _ _ _, (k1 182 (by decide) (by decide) (by decide)).trans rd.side, (k1 667 (by decide) (by decide) (by decide)).trans rd.prev, ?_, Nat.zero_le _,
      fun j a b => by omega, fun e he => by simp [E] at he, Same.refl _ _⟩
    refine ⟨fun s hs => (k1 _ (by omega) (by omega) (by omega)).trans ((rd.rt s hs).trans rep_zero.symm), fun s hs => ?_, [], List.nodup_nil, Nat.zero_le _, ?_, fun j hj => by simp at hj, fun s hs => ?_,
      fun s hs => by simp at hs, fun s _ _ => rfl⟩
    · rw [k1 _ (by omega) (by omega) (by omega)]; have := rd.seen s hs; omega
    · exact (put_ne _ _ (by decide)).trans (put_same _ _ _)
    · rw [k1 _ (by omega) (by omega) (by omega)]; have := rd.seen s hs
      constructor
      · intro e; omega
      · intro e; simp at e
  · intro σ ξ ⟨h1, h2, _⟩
    exact ⟨h1, ⟨o 707 (by decide), trivial⟩, by rw [lt_ev (show (X.r (Fr 51)).ev data ξ = σ from h2) (show (X.k 3).ev data ξ = 3 from rfl), ite01]⟩
  · intro σ ξ _ hσ ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have cξ : Ctx L N M W O T eI eW ξ := cν.same lay fun j hj => by
      have hj' := hj; simp only [rowD] at hj'
      rw [h9 j (by simp only [sideD]; omega)]; exact k1 j (by omega) (by omega) (by omega)
    have snoc : E (σ + 1) = E σ ++ sideEnts data O T i σ := by simp only [E, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine side_wp hrank lay cξ hσ (by omega) hO hT hM h6 ((h9 181 (by simp only [sideD]; omega)).trans ((k1 181 (by decide) (by decide) (by decide)).trans rd.row)) h3 h2 h4 h5
      fun ζ z1 z2 z3 z4 z5 z6 z7 z8 => ⟨by omega, z6, z5, z7, by rw [snoc]; exact z4, ?_, fun j a b => ?_, fun e he => ?_, ?_⟩
    · rw [snoc, List.length_append]; simp only [sideEnts, List.length_map, List.length_range']; rw [← Nat.add_assoc]; omega
    · by_cases q : j = 3 * i + σ
      · rw [q]; exact z1
      · exact h7 j a (by omega)
    · rw [snoc] at he; exact (List.mem_append.1 he).elim (h8 e) (z3 e)
    · intro j hj; rw [z8 j hj]; exact h9 j hj
  · intro ξ ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have e3 : E 3 = rowEnts data O T i := rfl
    rw [e3] at h5 h6 h8
    have top : offAt data O (3 * i + 3) < 2 ^ 32 := leVal4_lt _
    refine ⟨by decide, trivial, ?_⟩
    let ξ1 := put ξ 183 0
    have p1 : ∀ j, j ≠ 183 → ξ1 j = ξ j := fun j hj => put_ne _ _ hj
    show S.wp data Γ rank _ _ ξ1
    have cξ : Ctx L N M W O T eI eW ξ1 := cν.same lay fun j hj => by
      have hj' := hj; simp only [rowD] at hj'
      rw [p1 j (by omega), h9 j (by simp only [sideD]; omega)]; exact k1 j (by omega) (by omega) (by omega)
    have rs1 : RowSums L eW i (rowEnts data O T i) ξ1 := by
      obtain ⟨l, a1, a2, a3, a4, a5, a6, a7⟩ := h5.list
      exact ⟨fun x hx => (p1 _ (by omega)).trans (h5.sums x hx), fun x hx => by rw [p1 _ (by omega)]; exact h5.marks x hx, l, a1, a2, (p1 _ (by decide)).trans a3,
        fun j hj => (p1 _ (by omega)).trans (a4 j hj), fun x hx => by rw [p1 _ (by omega)]; exact a5 x hx, a6, a7⟩
    refine touched_wp (B := bsum eI eW (keyEnts data O T i)) hΓ lay cξ (by omega) ?_ (put_same _ _ _) rs1 (fun s hs => ?_) fun ζ z1 z2 z3 z4 => ?_
    · rw [p1 _ (by decide), h9 658 (by simp only [sideD]; omega)]; exact (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
    · rw [p1 _ (by omega), h9 _ (by simp only [sideD]; omega), k1 _ (by omega) (by omega) (by omega)]; exact rd.bk s hs
    · have b : ∀ j, j = 181 ∨ j = 182 ∨ j = 667 → ζ j = ξ j := fun j hj => (z4 j (by omega)).trans (p1 j (by omega))
      have w181 : ζ 181 = i := (b 181 (by simp)).trans ((h9 181 (by simp only [sideD]; omega)).trans ((k1 181 (by decide) (by decide) (by decide)).trans rd.row))
      have v53 : (X.inc (R 53)).ev data ζ = i + 1 := by show (ζ 181 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [w181]; omega
      have succ : keyEnts data O T (i + 1) = keyEnts data O T i ++ rowEnts data O T i := by
        simp only [keyEnts, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨by decide, ⟨o 181 (by decide), trivial⟩, ?_⟩
      rw [v53]
      have p2 : ∀ j, j ≠ 181 → put ζ (R 53) (i + 1) j = ζ j := fun j hj => put_ne _ _ hj
      refine ⟨hi, put_same _ _ _, ?_, ?_, fun s hs => (p2 _ (by omega)).trans (z1 s hs), fun s hs => by rw [p2 _ (by omega)]; exact z2 s hs, fun s hs => ?_, fun j hj => ?_, fun e he => ?_, fun j hj => ?_⟩
      · rw [p2 _ (by decide), b 182 (by simp), h3]; omega
      · rw [p2 _ (by decide), b 667 (by simp), h4]; congr 1
      · rw [p2 _ (by omega), z3 s hs, succ, bsum_append, bsum_row eI eW s i _ fun e he => (rowEnts_mem he).1]
      · by_cases q : j < 3 * i
        · exact rd.mono j q
        · exact h7 j (by omega) (by omega)
      · rw [succ] at he; exact (List.mem_append.1 he).elim (rd.ents e) (h8 e)
      · have hj' := hj; simp only [rowD] at hj'
        rw [p2 j (by omega), z4 j (by omega), p1 j (by omega), h9 j (by simp only [sideD]; omega), k1 j (by omega) (by omega) (by omega)]; exact rd.same j hj

/-! ## The function -/

structure WeightsArgs (L : Lay) (N M W O T : Nat) (eI eW : Nat → F) (μ : Mem) : Prop where
  lay : L.Ok N W
  cx : Ctx L N M W O T eI eW μ
  rows : N ≤ 2 ^ 14
  offs : O < 2 ^ 64
  termsB : T < 2 ^ 63
  terms : M < 2 ^ 32

def weightsSpec (data : Bytes) (L : Lay) (N M W O T : Nat) (eI eW : Nat → F) : Spec where
  pre μ := WeightsArgs L N M W O T eI eW μ
  post μ ν := KeyOk data O T N M W ∧ (∀ s, s < 1536 → ν (L.bk + s) = rep (bsum eI eW (keyEnts data O T N) s)) ∧ Same (rowD L) μ ν

theorem weights_wp {L : Lay} {N M W O T : Nat} {eI eW : Nat → F} {μ : Mem} (hΓ : Γ 1 = some mulSpec) (hrank : fnReject < rank) (h : (weightsSpec data L N M W O T eI eW).pre μ) :
    weightsS.wp data Γ rank ((weightsSpec data L N M W O T eI eW).post μ) μ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  obtain ⟨lay, cx, hN, hO, hT, hM⟩ := h
  have lay' := lay
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay'
  have rg := cx.rg
  have wk : ∀ (ν : Mem) (a n j : Nat), (j < a ∨ a + n ≤ j) → wipe ν a n j = ν j := fun ν a n j h => ite_eq_right (by omega)
  have wz : ∀ (ν : Mem) (a n j : Nat), a ≤ j → j < a + n → wipe ν a n j = 0 := fun ν a n j h g => ite_eq_left ⟨h, g⟩
  let μ1 := wipe μ L.bk 1536
  let μ2 := wipe μ1 L.rt 1536
  let μ3 := wipe μ2 L.seen 1536
  have k3 : ∀ j, j < L.bk → μ3 j = μ j := fun j hj => (wk _ _ _ _ (by omega)).trans ((wk _ _ _ _ (by omega)).trans (wk _ _ _ _ (by omega)))
  refine ⟨o 191 (by decide), by decide, by rw [show μ (R 63) = _ from rg.bk]; omega, ?_⟩
  rw [show μ (R 63) = _ from rg.bk, Nat.mul_div_cancel_left _ (by decide)]
  have e1 : μ1 (Fr 7) = 32 * L.rt := (wk _ _ _ _ (by simp only [Fr]; omega)).trans rg.rt
  refine ⟨o 663 (by decide), by decide, by rw [show wipe μ L.bk 1536 (Fr 7) = _ from e1]; omega, ?_⟩
  rw [show wipe μ L.bk 1536 (Fr 7) = _ from e1, Nat.mul_div_cancel_left _ (by decide)]
  have e2 : μ2 (Fr 8) = 32 * L.seen := (wk _ _ _ _ (by simp only [Fr]; omega)).trans ((wk _ _ _ _ (by simp only [Fr]; omega)).trans rg.seen)
  refine ⟨o 664 (by decide), by decide, by rw [show wipe (wipe μ L.bk 1536) L.rt 1536 (Fr 8) = _ from e2]; omega, ?_⟩
  rw [show wipe (wipe μ L.bk 1536) L.rt 1536 (Fr 8) = _ from e2, Nat.mul_div_cancel_left _ (by decide)]
  show S.wp data Γ rank _ _ μ3
  refine ⟨hrank, by decide, leX_ok (w := .cd (.add (.r (R 59)) (.shl (.k 0) (.k 2)))) ⟨o 187 (by decide), trivial, trivial⟩ 4, fun hf => ?_⟩
  have first : offAt data O 0 = 0 := by
    have v := csr_ev (data := data) (μ := μ3) (x := .k 0) (j := 0) ((k3 187 (by omega)).trans rg.offs) rfl hO (by decide)
    rw [isz_ev v] at hf; exact ite01.1 hf
  refine ⟨by decide, trivial, by decide, trivial, by decide, trivial, ?_⟩
  let μ4 := put (put (put μ3 667 0) 182 0) 181 0
  have k4 : ∀ j, j ≠ 667 → j ≠ 182 → j ≠ 181 → μ4 j = μ3 j := fun j a b c => (put_ne _ _ c).trans ((put_ne _ _ b).trans (put_ne _ _ a))
  show S.wp data Γ rank _ _ μ4
  refine wp_for N (RowsDone data L N M W O T eI eW μ) ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, put_same _ _ _, (put_ne _ _ (by decide)).trans (put_same _ _ _), ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun j hj => by omega, fun e he => by simp [keyEnts] at he, fun j hj => ?_⟩
    · exact ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))).trans first.symm
    · rw [k4 _ (by omega) (by omega) (by omega)]; exact (wk _ _ _ _ (by omega)).trans (wz _ _ _ _ (by omega) (by omega))
    · rw [k4 _ (by omega) (by omega) (by omega)]; exact Nat.le_of_eq (wz _ _ _ _ (by omega) (by omega))
    · rw [k4 _ (by omega) (by omega) (by omega)]
      exact ((wk _ _ _ _ (by omega)).trans ((wk _ _ _ _ (by omega)).trans (wz _ _ _ _ (by omega) (by omega)))).trans rep_zero.symm
    · have hj' := hj; simp only [rowD] at hj'
      rw [k4 _ (by omega) (by omega) (by omega)]; exact k3 j (by omega)
  · intro i ν rd
    refine ⟨rd.le, ⟨o 181 (by decide), o 184 (by decide)⟩, ?_⟩
    rw [lt_ev (show (X.r (R 53)).ev data ν = i from rd.row) (show (X.r (R 56)).ev data ν = N from (cx.same lay rd.same).rg.rows), ite01]
  · intro i ν _ hi rd
    exact row_wp hΓ hrank lay cx hN hO hT hM hi rd
  · intro ν rd
    refine ⟨hrank, by decide, ⟨o 667 (by decide), o 185 (by decide)⟩, fun hl => ?_⟩
    have last : offAt data O (3 * N) = M :=
      ite01.1 (eq_ev (data := data) (show (X.r (Fr 11)).ev data ν = _ from rd.prev) (show (X.r (R 57)).ev data ν = M from (cx.same lay rd.same).rg.terms) ▸ hl)
    exact ⟨⟨first, rd.mono, last, rd.ents⟩, rd.bk, rd.same⟩
end

#assert_std_axioms side_wp touched_wp row_wp weights_wp

end Dreggference.Evm.KeccakSlab.Run
