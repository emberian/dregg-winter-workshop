-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabTerms

/-!
# `fWeights` sums the key's terms by bucket

`keyEnts` lists the terms of a key's `N` rows as they stand in the call data, side by side in each row; `KeyOk` is what the
contract checks of them: the offsets start at zero, never decrease and end at the number of terms, and every term is
`Ent.Ok`. `weights_wp`: `fWeights` goes on only for such a key, and leaves in bucket `s` the sum over the terms with
`Ent.slot = s` of `Tab.wt`: the joint table at the term's low row and word parts, times the two high tables at its blocks.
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
def bsum (P : Tab) (es : List Ent) (s : Nat) : F := sumList (es.map fun e => if e.slot = some s then P.wt e else zero)

theorem bsum_append (P : Tab) (es fs : List Ent) (s : Nat) : bsum P (es ++ fs) s = add (bsum P es s) (bsum P fs s) := by
  unfold bsum; rw [List.map_append, sumList_append]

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
def sideD (L : Lay) (j : Nat) : Prop := (182 ≤ j ∧ j ≤ 183) ∨ (666 ≤ j ∧ j ≤ 677) ∨ (705 ≤ j ∧ j ≤ 707) ∨ j = 731 ∨ (735 ≤ j ∧ j ≤ 741) ∨ L.seen ≤ j

theorem side_wp {L : Lay} {P : Tab} {N M W O T st i σ : Nat} {ids : List Nat} {ls : List (Nat × Nat)} {ts : List Ent} {ξ : Mem} {Q : Mem → Prop} (hrank : fnReject < rank) (lay : L.Ok P N W)
    (cx : Ctx L P N M W O T ξ) (hS : Sums L P st ids ls ts ξ) (pS : 0 < st) (st64 : st < 2 ^ 64) (hσ : σ < 3) (hi : i < 2 ^ 32) (hO : O < 2 ^ 64) (hT : T < 2 ^ 63)
    (h182 : ξ 182 = 3 * i + σ) (h707 : ξ 707 = σ) (h667 : ξ 667 = offAt data O (3 * i + σ)) (h732 : ξ 732 = st) (h733 : ξ 733 = 32 * (L.g + 2 ^ P.b * (i % 2 ^ P.a)))
    (h : ∀ ν ids' ls', offAt data O (3 * i + σ) ≤ offAt data O (3 * i + σ + 1) → (∀ e ∈ sideEnts data O T i σ, e.Ok W) →
      Sums L P st ids' ls' (ts ++ sideEnts data O T i σ) ν → ν 182 = 3 * i + σ + 1 → ν 707 = σ + 1 → ν 667 = offAt data O (3 * i + σ + 1) → Same (sideD L) ξ ν → Q ν) :
    sideS.wp data Γ rank Q ξ := by
  let lo := offAt data O (3 * i + σ)
  let hi' := offAt data O (3 * i + σ + 1)
  have hlt : hi' < 2 ^ 32 := leVal4_lt _
  have rm := lay.room
  obtain ⟨r1, r2, r3⟩ := lay.room
  have rg := cx.rg
  simp only [sideS, wp_cons, wp_one, S.up, X.inc, R, Fr, Nat.reduceAdd]
  refine wp_set (x := lo) (by decide) (by oks) h667 ?_
  refine wp_set (x := hi') (by decide) (leX_ok (w := .cd (.add (.r 187) (.shl (.add (.r 182) (.k 1)) (.k 2)))) (by oks) 4)
    (csr_ev (j := 3 * i + σ + 1) (by mem; exact rg.offs) (inc_ev (by mem; exact h182) (by omega)) hO (by omega)) ?_
  refine wp_need (lo ≤ hi') hrank (by oks) (le_ev (by show put _ _ _ _ = _; mem) (by show put _ _ _ _ = _; mem)) fun mono => ?_
  refine wp_need (hi' ≤ M) hrank (by oks) (le_ev (by show put _ _ _ _ = _; mem) (by show put _ _ _ _ = _; mem; exact rg.terms)) fun _ => ?_
  refine wp_set (x := T + 6 * lo) (by decide) (by oks) (by show (put _ _ _ 188 + (put _ _ _ 672 * (6 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _; mem; rw [rg.termsB]; omega) ?_
  refine wp_set (x := T + 6 * hi') (by decide) (by oks) (by show (put _ _ _ 188 + (put _ _ _ 673 * (6 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _; mem; rw [rg.termsB]; omega) ?_
  refine wp_set (x := σ * 512) (by decide) (by oks) (by show (put _ _ _ 707 * (512 % 2 ^ 256)) % 2 ^ 256 = _; mem; rw [h707]; omega) ?_
  let ζ := put (put (put (put (put ξ 672 lo) 673 hi') 183 (T + 6 * lo)) 675 (T + 6 * hi')) 676 (σ * 512)
  have f : ∀ j, j ≠ 672 → j ≠ 673 → j ≠ 183 → j ≠ 675 → j ≠ 676 → ζ j = ξ j := fun j a b c d e => by show put _ _ _ _ = _; mem
  have z183 : ζ 183 = T + 6 * lo := by show put _ _ _ _ = _; mem
  have z673 : ζ 673 = hi' := by show put _ _ _ _ = _; mem
  have z675 : ζ 675 = T + 6 * hi' := by show put _ _ _ _ = _; mem
  have z676 : ζ 676 = σ * 512 := by show put _ _ _ _ = _; mem
  let E : Nat → List Ent := fun k => (List.range' lo k).map fun k => entAt data i σ (T + 6 * k)
  let I : Nat → Mem → Prop := fun k ν => k ≤ hi' - lo ∧ ν 183 = T + 6 * (lo + k) ∧ (∀ e ∈ E k, e.Ok W) ∧ (∃ ids' ls', Sums L P st ids' ls' (ts ++ E k) ν) ∧ Same (termD L) ζ ν
  refine wp_for (μ := ζ) (hi' - lo) I ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, z183, fun e he => by simp [E] at he, ⟨ids, ls, ?_⟩, Same.refl _ _⟩
    rw [show ts ++ E 0 = ts by simp [E]]
    exact hS.same (fun j hj => f j (by omega) (by omega) (by omega) (by omega) (by omega)) rm
  · intro k ν ⟨h1, h2, _, _, h5⟩
    refine ⟨h1, by oks, ?_⟩
    rw [lt_ev (show (X.r 183).ev data ν = _ from h2) (show (X.r 675).ev data ν = _ from (h5 675 (by simp only [termD]; omega)).trans z675), ite01]; omega
  · intro k ν _ hk ⟨h1, h2, h3, ⟨ids1, ls1, h4⟩, h5⟩
    have cν : Ctx L P N M W O T ν := cx.same lay fun j hj => by
      have := lay.b
      simp only [rowD] at hj
      rw [h5 j (by simp only [termD]; omega)]; exact f j (by omega) (by omega) (by omega) (by omega) (by omega)
    have g : ∀ j, j = 732 ∨ j = 733 → ν j = ξ j := fun j hj => by
      rw [h5 j (by simp only [termD]; omega)]; exact f j (by omega) (by omega) (by omega) (by omega) (by omega)
    have snoc : E (k + 1) = E k ++ [entAt data i σ (T + 6 * (lo + k))] := by simp only [E]; rw [List.range'_1_concat, List.map_append]; rfl
    refine term_wp (σ := σ) (p := T + 6 * (lo + k)) hrank lay cν h4 pS st64 hσ (by omega) h2 ((h5 676 (by simp only [termD]; omega)).trans z676) ((g 732 (by simp)).trans h732)
      ((g 733 (by simp)).trans h733) fun ζ' ids2 ls2 z1 z2 z3 z4 => ⟨by omega, by rw [z3]; omega, fun e he => ?_, ⟨ids2, ls2, by rw [snoc, ← List.append_assoc]; exact z2⟩, fun j hj => (z4 j hj).trans (h5 j hj)⟩
    rw [snoc] at he
    rcases List.mem_append.1 he with he | he
    · exact h3 e he
    · rw [List.mem_singleton.1 he]; exact z1
  · intro ν ⟨_, _, h3, ⟨ids1, ls1, h4⟩, h5⟩
    have b : ∀ j, j = 673 ∨ j = 707 ∨ j = 182 → ν j = ζ j := fun j hj => h5 j (by simp only [termD]; omega)
    have w182 := (b 182 (by simp)).trans ((f 182 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h182)
    have w707 := (b 707 (by simp)).trans ((f 707 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h707)
    refine wp_set (x := hi') (by decide) (by oks) ((b 673 (by simp)).trans z673) ?_
    refine wp_set (x := 3 * i + σ + 1) (by decide) (by oks) (inc_ev (by mem; exact w182) (by omega)) ?_
    refine wp_set (x := σ + 1) (by decide) (by oks) (inc_ev (by mem; exact w707) (by omega)) ?_
    refine h _ ids1 ls1 mono h3 (h4.same (fun j hj => by mem) rm) (by mem) (by mem) (by mem; rfl) fun j hj => ?_
    simp only [sideD] at hj
    mem
    rw [h5 j (by simp only [termD]; omega)]; exact f j (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## A row of a block -/

/-- The terms of `k` rows from row `i`. -/
def blockEnts (data : Bytes) (O T i k : Nat) : List Ent := (List.range' i k).flatMap (rowEnts data O T)

theorem blockEnts_succ (data : Bytes) (O T i k : Nat) : blockEnts data O T i (k + 1) = blockEnts data O T i k ++ rowEnts data O T (i + k) := by
  unfold blockEnts; rw [List.range'_1_concat, List.flatMap_append]; simp

theorem keyEnts_succ (data : Bytes) (O T i : Nat) : keyEnts data O T (i + 1) = keyEnts data O T i ++ rowEnts data O T i := by
  simp only [keyEnts, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem keyEnts_block (data : Bytes) (O T i : Nat) : ∀ k, keyEnts data O T (i + k) = keyEnts data O T i ++ blockEnts data O T i k
  | 0 => by simp [blockEnts]
  | k + 1 => by rw [← Nat.add_assoc, keyEnts_succ, keyEnts_block data O T i k, blockEnts_succ, List.append_assoc]

theorem blockEnts_mem {data : Bytes} {O T i k : Nat} {e : Ent} (h : e ∈ blockEnts data O T i k) : i ≤ e.row ∧ e.row < i + k := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
  have := (rowEnts_mem h).1
  have := List.mem_range'_1.1 hj
  omega

/-- Inside block `B`, which ends before row `E`, with `k` of its rows done. -/
structure RowsDone (data : Bytes) (L : Lay) (P : Tab) (M W O T : Nat) (μ : Mem) (B E k : Nat) (ν : Mem) : Prop where
  row : ν 181 = B * 2 ^ P.a + k
  side : ν 182 = 3 * (B * 2 ^ P.a + k)
  prev : ν 667 = offAt data O (3 * (B * 2 ^ P.a + k))
  stamp : ν 732 = B + 1
  fin : ν 734 = E
  sums : ∃ ids ls, Sums L P (B + 1) ids ls (blockEnts data O T (B * 2 ^ P.a) k) ν
  bk : ∀ s, s < 1536 → ν (L.bk + s) = rep (bsum P (keyEnts data O T (B * 2 ^ P.a)) s)
  hv : ∀ w, w < 64 → ν (L.hv + w) / 2 ^ 192 < B + 1
  mono : ∀ j, j < 3 * (B * 2 ^ P.a + k) → offAt data O j ≤ offAt data O (j + 1)
  ents : ∀ e ∈ keyEnts data O T (B * 2 ^ P.a + k), e.Ok W
  same : Same (rowD L) μ ν

theorem Lay.Ok.small {L : Lay} {P : Tab} {N W : Nat} (h : L.Ok P N W) : 2 ^ P.a < 2 ^ 27 ∧ 2 ^ P.b < 2 ^ 27 ∧ P.a < 2 ^ 27 ∧ P.b < 2 ^ 27 := by
  have h1 : 2 ^ (P.a + P.b) < 2 ^ 27 := by have := h.low; have := h.e; have := h.h; have := h.j; have := h.b; have := h.s; have := h.top; omega
  have a := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right P.a P.b)) h1
  have b := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_add_left P.b P.a)) h1
  exact ⟨a, b, Nat.lt_trans Nat.lt_two_pow_self a, Nat.lt_trans Nat.lt_two_pow_self b⟩

theorem one_shl {n : Nat} (h : 2 ^ n < 2 ^ 27) : ((1 % 2 ^ 256) <<< n) % 2 ^ 256 = 2 ^ n := by
  rw [Nat.shiftLeft_eq, show 1 % 2 ^ 256 = 1 by decide, Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem row_wp {L : Lay} {P : Tab} {N M W O T B E k : Nat} {μ ν : Mem} (hrank : fnReject < rank) (lay : L.Ok P N W) (cx : Ctx L P N M W O T μ)
    (hN : N ≤ 2 ^ 14) (hO : O < 2 ^ 64) (hT : T < 2 ^ 63) (hB : B < 2 ^ 32) (hk : k < 2 ^ P.a) (hi : B * 2 ^ P.a + k < N) (rd : RowsDone data L P M W O T μ B E k ν) :
    rowS.wp data Γ rank (RowsDone data L P M W O T μ B E (k + 1)) ν := by
  have cν := cx.same lay rd.same
  have rg := cν.rg
  have rm := lay.room
  obtain ⟨r1, r2, r3⟩ := lay.room
  obtain ⟨a27, b27, a', b'⟩ := lay.small
  have l0 := lay.low; have l1 := lay.e; have l3 := lay.h; have l4 := lay.j; have l5 := lay.b
  have pab := Nat.two_pow_pos (P.a + P.b)
  obtain ⟨ids, ls, hS⟩ := rd.sums
  generalize hx : B * 2 ^ P.a + k = i at *
  have rrow : ν 181 = i := rd.row.trans hx
  have rside : ν 182 = 3 * i := rd.side.trans (by rw [hx])
  have rprev : ν 667 = offAt data O (3 * i) := rd.prev.trans (by rw [hx])
  have im : i % 2 ^ P.a = k := by rw [← hx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  simp only [rowS, wp_cons, wp_one, S.up, X.inc, R, Fr, Nat.reduceAdd]
  refine wp_set (x := 32 * (L.g + 2 ^ P.b * (i % 2 ^ P.a))) (by decide) (by oks) ?_ ?_
  · show (ν 729 + ((ν 181 &&& (2 ^ 256 + ((1 % 2 ^ 256) <<< ν 725) % 2 ^ 256 - 1 % 2 ^ 256) % 2 ^ 256) <<< ((ν 726 + 5 % 2 ^ 256) % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _
    have jl := join_lt (a := P.a) (b := P.b) (x := i % 2 ^ P.a) (y := 0) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    rw [rg.g, rrow, rg.a, rg.b, one_shl a27, show (2 ^ 256 + 2 ^ P.a - 1 % 2 ^ 256) % 2 ^ 256 = 2 ^ P.a - 1 by have := Nat.two_pow_pos P.a; omega, Nat.and_two_pow_sub_one_eq_mod,
      show (P.b + 5 % 2 ^ 256) % 2 ^ 256 = P.b + 5 by omega, Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (i % 2 ^ P.a)]
    omega
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  let ν1 := put (put ν 733 (32 * (L.g + 2 ^ P.b * (i % 2 ^ P.a)))) 707 0
  have k1 : ∀ j, j ≠ 733 → j ≠ 707 → ν1 j = ν j := fun j a b => by show put _ _ _ _ = _; mem
  have w733 : ν1 733 = 32 * (L.g + 2 ^ P.b * (i % 2 ^ P.a)) := by show put _ _ _ _ = _; mem
  let ts := blockEnts data O T (B * 2 ^ P.a) k
  let E' : Nat → List Ent := fun σ => (List.range σ).flatMap (sideEnts data O T i)
  let I : Nat → Mem → Prop := fun σ ξ => σ ≤ 3 ∧ ξ 707 = σ ∧ ξ 182 = 3 * i + σ ∧ ξ 667 = offAt data O (3 * i + σ) ∧ (∃ ids' ls', Sums L P (B + 1) ids' ls' (ts ++ E' σ) ξ) ∧
    (∀ j, 3 * i ≤ j → j < 3 * i + σ → offAt data O j ≤ offAt data O (j + 1)) ∧ (∀ e ∈ E' σ, e.Ok W) ∧ Same (sideD L) ν1 ξ
  refine wp_for (μ := ν1) 3 I ?_ ?_ ?_ ?_
  · refine ⟨by decide, put_same _ _ _, (k1 182 (by decide) (by decide)).trans rside, (k1 667 (by decide) (by decide)).trans rprev, ⟨ids, ls, ?_⟩,
      fun j a b => by omega, fun e he => by simp [E'] at he, Same.refl _ _⟩
    rw [show ts ++ E' 0 = ts by simp [E']]
    exact hS.same (fun j hj => k1 j (by omega) (by omega)) rm
  · intro σ ξ ⟨h1, h2, _⟩
    exact ⟨h1, by oks, by rw [lt_ev (show (X.r 707).ev data ξ = σ from h2) (show (X.k 3).ev data ξ = 3 from rfl), ite01]⟩
  · intro σ ξ _ hσ ⟨_, h2, h3, h4, ⟨ids1, ls1, h5⟩, h7, h8, h9⟩
    have cξ : Ctx L P N M W O T ξ := cν.same lay fun j hj => by
      simp only [rowD] at hj
      rw [h9 j (by simp only [sideD]; omega)]; exact k1 j (by omega) (by omega)
    have snoc : E' (σ + 1) = E' σ ++ sideEnts data O T i σ := by simp only [E', List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine side_wp hrank lay cξ h5 (by omega) (by omega) hσ (by omega) hO hT h3 h2 h4 ((h9 732 (by simp only [sideD]; omega)).trans ((k1 732 (by decide) (by decide)).trans rd.stamp))
      ((h9 733 (by simp only [sideD]; omega)).trans w733) fun ζ ids2 ls2 z1 z3 z4 z5 z6 z7 z8 =>
        ⟨by omega, z6, z5, z7, ⟨ids2, ls2, by rw [snoc, ← List.append_assoc]; exact z4⟩, fun j a b => ?_, fun e he => ?_, fun j hj => (z8 j hj).trans (h9 j hj)⟩
    · by_cases q : j = 3 * i + σ
      · rw [q]; exact z1
      · exact h7 j a (by omega)
    · rw [snoc] at he; exact (List.mem_append.1 he).elim (h8 e) (z3 e)
  · intro ξ ⟨_, h2, h3, h4, ⟨ids1, ls1, h5⟩, h7, h8, h9⟩
    have e3 : E' 3 = rowEnts data O T i := rfl
    rw [e3] at h5 h8
    have g : ∀ j, ¬ sideD L j → j ≠ 733 → j ≠ 707 → ξ j = ν j := fun j a b c => (h9 j a).trans (k1 j b c)
    refine wp_set (x := i + 1) (by decide) (by oks) (inc_ev ((g 181 (by simp only [sideD]; omega) (by decide) (by decide)).trans rrow) (by omega)) ?_
    have hx' : B * 2 ^ P.a + (k + 1) = i + 1 := by omega
    refine ⟨by rw [hx']; mem, by rw [hx']; mem; rw [h3]; omega, by rw [hx']; mem; rw [h4]; congr 1, ?_, ?_, ⟨ids1, ls1, ?_⟩, fun s hs => ?_, fun w hw => ?_, fun j hj => ?_, fun e he => ?_, fun j hj => ?_⟩
    · mem; exact (g 732 (by simp only [sideD]; omega) (by decide) (by decide)).trans rd.stamp
    · mem; exact (g 734 (by simp only [sideD]; omega) (by decide) (by decide)).trans rd.fin
    · rw [blockEnts_succ, hx]; exact h5.same (fun j hj => by mem) rm
    · mem; exact (g _ (by simp only [sideD]; omega) (by omega) (by omega)).trans (rd.bk s hs)
    · mem; rw [g _ (by simp only [sideD]; omega) (by omega) (by omega)]; exact rd.hv w hw
    · by_cases q : j < 3 * i
      · exact rd.mono j (by omega)
      · exact h7 j (by omega) (by omega)
    · rw [hx', keyEnts_succ] at he
      exact (List.mem_append.1 he).elim (fun he => rd.ents e (by rw [hx]; exact he)) (h8 e)
    · have hj' := hj
      simp only [rowD] at hj'
      mem; rw [g j (by simp only [sideD]; omega) (by omega) (by omega)]; exact rd.same j hj

/-! ## The end of a block -/

theorem sum_add {α : Type} (f g : α → F) : ∀ l : List α, sumList (l.map fun a => add (f a) (g a)) = add (sumList (l.map f)) (sumList (l.map g))
  | [] => (LawfulCommRing.add_zero _).symm
  | a :: l => by
    show add (add (f a) (g a)) (sumList (l.map fun a => add (f a) (g a))) = add (add (f a) (sumList (l.map f))) (add (g a) (sumList (l.map g)))
    rw [sum_add f g l, LawfulCommRing.add_assoc, ← LawfulCommRing.add_assoc (g a), LawfulCommRing.add_comm (g a), LawfulCommRing.add_assoc (sumList (l.map f)), ← LawfulCommRing.add_assoc]

theorem sum_zero {α : Type} (f : α → F) : ∀ l : List α, (∀ a ∈ l, f a = zero) → sumList (l.map f) = zero
  | [], _ => rfl
  | a :: l, h => by
    show add (f a) (sumList (l.map f)) = zero
    rw [h a List.mem_cons_self, sum_zero f l fun x hx => h x (List.mem_cons_of_mem _ hx), LawfulCommRing.add_zero]

theorem sum_one {α : Type} (f : α → F) (q : α) : ∀ l : List α, l.Nodup → q ∈ l → (∀ a ∈ l, a ≠ q → f a = zero) → sumList (l.map f) = f q
  | [], _, h, _ => by simp at h
  | a :: l, nd, m, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    show add (f a) (sumList (l.map f)) = f q
    rcases List.mem_cons.1 m with rfl | m
    · rw [sum_zero f l fun x hx => h x (List.mem_cons_of_mem _ hx) fun e => n1 (e ▸ hx), LawfulCommRing.add_zero]
    · rw [h a List.mem_cons_self fun e => n1 (e ▸ m), LawfulCommRing.zero_add, sum_one f q l n2 m fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem zmul (a : F) : mul zero a = zero := by rw [LawfulCommRing.mul_comm, LawfulCommRing.mul_zero]
theorem add_mul' (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [LawfulCommRing.mul_comm, LawfulCommRing.left_distrib, LawfulCommRing.mul_comm c a, LawfulCommRing.mul_comm c b]

/-- What one listed sum of block `B` adds to bucket `s`. -/
def share (P : Tab) (ids : List Nat) (ts : List Ent) (B s : Nat) (p : Nat × Nat) : F :=
  if ids[p.1]? = some s then mul (psum P ts s p.2) (mul (P.EH B) (P.FH p.2)) else zero

/-- **The listed sums are the block's terms.** -/
theorem share_sum {P : Tab} {ids : List Nat} {ls : List (Nat × Nat)} {B : Nat} (idn : ids.Nodup) (lsn : ls.Nodup) (s : Nat) : ∀ ts : List Ent,
    (∀ e ∈ ts, e.row / 2 ^ P.a = B) → (∀ e ∈ ts, ∀ s, e.slot = some s → ∃ k : Nat, ids[k]? = some s ∧ (k, e.word / 2 ^ P.b) ∈ ls) → sumList (ls.map (share P ids ts B s)) = bsum P ts s
  | [], _, _ => sum_zero _ _ fun p _ => by
    unfold share; split
    · exact zmul _
    · rfl
  | e :: ts, hr, hc => by
    let one : Nat × Nat → F := fun p => if ids[p.1]? = some s then mul (if e.slot = some s ∧ e.word / 2 ^ P.b = p.2 then P.g e else zero) (mul (P.EH B) (P.FH p.2)) else zero
    have split : share P ids (e :: ts) B s = fun p => add (one p) (share P ids ts B s p) := funext fun p => by
      by_cases q : ids[p.1]? = some s
      · simp only [share, one, ite_eq_left q]; exact add_mul' _ _ _
      · simp only [share, one, ite_eq_right q, LawfulCommRing.add_zero]
    rw [split, sum_add, share_sum idn lsn s ts (fun x hx => hr x (List.mem_cons_of_mem _ hx)) fun x hx => hc x (List.mem_cons_of_mem _ hx)]
    show _ = add (if e.slot = some s then P.wt e else zero) (bsum P ts s)
    congr 1
    by_cases q : e.slot = some s
    · obtain ⟨k, hk, m⟩ := hc e List.mem_cons_self s q
      rw [ite_eq_left q, sum_one one (k, e.word / 2 ^ P.b) ls lsn m fun p _ ne => ?_]
      · simp only [one, ite_eq_left hk, q, and_self, ite_true]
        rw [← hr e List.mem_cons_self]; rfl
      · by_cases r : ids[p.1]? = some s
        · have : ¬ (e.slot = some s ∧ e.word / 2 ^ P.b = p.2) := fun h => ne (Prod.ext (nodup_idx idn r hk) h.2.symm)
          simp only [one, ite_eq_left r, ite_eq_right this]; exact zmul _
        · simp only [one, ite_eq_right r]
    · rw [ite_eq_right q]
      refine sum_zero _ _ fun p _ => ?_
      simp only [one, q, false_and, ite_false, zmul, ite_self]

/-- A block product is stale or right. -/
def HighOk (L : Lay) (P : Tab) (B : Nat) (μ : Mem) : Prop :=
  ∀ w, w < 64 → μ (L.hv + w) / 2 ^ 192 < B + 1 ∨ μ (L.hv + w) = (B + 1) * 2 ^ 192 + rep (mul (P.EH B) (P.FH w))

theorem high_wp {L : Lay} {P : Tab} {N M W O T B w : Nat} {μ : Mem} {Q : Mem → Prop} (hΓ : Γ 1 = some mulSpec) (lay : L.Ok P N W) (cx : Ctx L P N M W O T μ) (hB : B < 2 ^ 32) (hw : w < L.nF)
    (hv : HighOk L P B μ) (h732 : μ 732 = B + 1) (h658 : μ 658 = rep (P.EH B)) (h706 : μ 706 = 32 * w) (h736 : μ 736 = μ (L.hv + w))
    (h : ∀ ν, ν 736 = (B + 1) * 2 ^ 192 + rep (mul (P.EH B) (P.FH w)) → HighOk L P B ν → Same (fun j => (128 ≤ j ∧ j ≤ 137) ∨ j = 736 ∨ j = L.hv + w) μ ν → Q ν) : highS.wp data Γ rank Q μ := by
  have rg := cx.rg
  have l0 := lay.low; have l1 := lay.e; have l2 := lay.f; have l3 := lay.h; have l4 := lay.j; have l5 := lay.b; have l6 := lay.s; have l7 := lay.top
  have pab := Nat.two_pow_pos (P.a + P.b)
  simp only [highS, Fr, R, Nat.reduceAdd]
  refine wp_when (¬ μ (L.hv + w) / 2 ^ 192 = B + 1) (by oks) (ne_ev (high_ev h736) (show (X.r 732).ev data μ = _ from h732)) (fun n => ?_) fun o => ?_
  · simp only [wp_cons, wp_one]
    have ad : ∀ v, (X.add (.r 190) (.r 706)).ev data (put μ 128 v) = 32 * (L.fH + w) := fun v => add_ev (by show put _ _ _ _ = _; mem; exact rg.fH) (by show put _ _ _ _ = _; mem; exact h706) (by omega)
    refine wp_mul hΓ (by decide) (by oks) (show (X.r 658).ev data μ = _ from h658) (fun v => ⟨m_ok (by oks) (ad v), by rw [m_ev (ad v)]; mem; exact cx.tF w hw⟩) fun ν1 s1 v1 => ?_
    have k1 : ∀ j, ¬ (128 ≤ j ∧ j ≤ 137) → j ≠ 736 → ν1 j = μ j := fun j a b => s1 j (by omega)
    have val : (X.or (.r 736) (.shl (.r 732) (.k 192))).ev data ν1 = (B + 1) * 2 ^ 192 + rep (mul (P.EH B) (P.FH w)) := by
      have sh : ((B + 1) <<< (192 % 2 ^ 256)) % 2 ^ 256 = 2 ^ 192 * (B + 1) := by simp only [Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]; omega
      show ν1 736 ||| (ν1 732 <<< (192 % 2 ^ 256)) % 2 ^ 256 = _
      rw [v1, k1 732 (by decide) (by decide), h732, sh, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (rep_lt _), Nat.mul_comm]
    refine wp_set (x := (B + 1) * 2 ^ 192 + rep (mul (P.EH B) (P.FH w))) (by decide) (by oks) val ?_
    refine wp_store (p := L.hv + w) (x := (B + 1) * 2 ^ 192 + rep (mul (P.EH B) (P.FH w))) (by oks) (by oks)
      (add_ev (by show put _ _ _ _ = _; mem; rw [k1 730 (by decide) (by decide)]; exact rg.hv) (by show put _ _ _ _ = _; mem; rw [k1 706 (by decide) (by decide)]; exact h706) (by omega))
      (by show put _ _ _ _ = _; mem) ?_
    refine h _ (by mem) (fun x hx => ?_) fun j hj => ?_
    · by_cases q : x = w
      · subst q; right; mem
      · mem; rw [k1 _ (by omega) (by omega)]; exact hv x hx
    · have hj' : ¬ ((128 ≤ j ∧ j ≤ 137) ∨ j = 736 ∨ j = L.hv + w) := hj
      mem; exact k1 j (by omega) (by omega)
  · have o := Classical.not_not.1 o
    refine h μ ?_ hv (Same.refl _ _)
    rcases hv w (Nat.lt_of_lt_of_le hw lay.blocks) with q | q
    · omega
    · exact h736.trans q

/-- **The block's sums go to the buckets.** -/
theorem entries_wp {L : Lay} {P : Tab} {N M W O T B : Nat} {ids : List Nat} {ls : List (Nat × Nat)} {ts : List Ent} {C : Nat → F} {ξ : Mem} {Q : Mem → Prop} (hΓ : Γ 1 = some mulSpec)
    (lay : L.Ok P N W) (cx : Ctx L P N M W O T ξ) (hB : B < 2 ^ 32) (hS : Sums L P (B + 1) ids ls ts ξ) (hr : ∀ e ∈ ts, e.row / 2 ^ P.a = B) (hv : HighOk L P B ξ)
    (h732 : ξ 732 = B + 1) (h658 : ξ 658 = rep (P.EH B)) (h183 : ξ 183 = 0) (bk : ∀ s, s < 1536 → ξ (L.bk + s) = rep (C s))
    (h : ∀ ν, HighOk L P B ν → (∀ s, s < 1536 → ν (L.bk + s) = rep (add (C s) (bsum P ts s))) →
      Same (fun j => (128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ j = 736 ∨ (L.hv ≤ j ∧ j < L.hv + 64) ∨ (L.bk ≤ j ∧ j < L.seen)) ξ ν → Q ν) :
    (S.loop (.lt (.r (R 55)) (.r (Fr 10))) entryS).wp data Γ rank Q ξ := by
  have l0 := lay.low; have l1 := lay.e; have l2 := lay.f; have l3 := lay.h; have l4 := lay.j; have l5 := lay.b; have l6 := lay.s; have l7 := lay.top; have l8 := lay.blocks
  have pab := Nat.two_pow_pos (P.a + P.b)
  have cp := hS.cap
  have il := hS.ids_le
  simp only [entryS, S.up, X.inc, R, Fr, Nat.reduceAdd]
  let D : Nat → Prop := fun j => (128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ j = 736 ∨ (L.hv ≤ j ∧ j < L.hv + 64) ∨ (L.bk ≤ j ∧ j < L.seen)
  refine wp_for ls.length (fun t ν => t ≤ ls.length ∧ ν 183 = t ∧ HighOk L P B ν ∧
    (∀ s, s < 1536 → ν (L.bk + s) = rep (add (C s) (sumList ((ls.take t).map (share P ids ts B s))))) ∧ Same D ξ ν) ?_ ?_ ?_ ?_
  · exact ⟨Nat.zero_le _, h183, hv, fun s hs => by rw [bk s hs]; exact congrArg rep (LawfulCommRing.add_zero _).symm, Same.refl _ _⟩
  · intro t ν ⟨h1, h2, _, _, h5⟩
    refine ⟨h1, by oks, ?_⟩
    rw [lt_ev (show (X.r 183).ev data ν = t from h2) (show (X.r 666).ev data ν = ls.length from (h5 666 (by simp only [D]; omega)).trans hS.nt), ite01]
  · intro t ν _ ht ⟨_, h2, h3, h4, h5⟩
    have k0 : ∀ j, ¬ D j → ν j = ξ j := h5
    have cν : Ctx L P N M W O T ν := cx.same lay fun j hj => h5 j (by simp only [rowD] at hj; simp only [D]; omega)
    have rg := cν.rg
    obtain ⟨⟨k, w⟩, hp⟩ : ∃ p, ls[t] = p := ⟨_, rfl⟩
    have gt : ls[t]? = some (k, w) := by rw [List.getElem?_eq_getElem ht, hp]
    have mem' : (k, w) ∈ ls := List.mem_of_getElem? gt
    have kl : k < ids.length := (hS.lsl _ mem').1
    have w64 : w < 64 := (hS.lsl _ mem').2
    have wF : w < L.nF := hS.lsw _ mem'
    obtain ⟨s, hs⟩ : ∃ s, ids[k]? = some s := ⟨_, List.getElem?_eq_getElem kl⟩
    have s15 : s < 1536 := hS.idl s (List.mem_of_getElem? hs)
    let A := L.rt + 128 * k + w
    simp only [wp_cons, wp_one]
    have la := listX_ev (data := data) (tx := .r 183) (μ := ν) rg.rt h2 (by omega) (by omega)
    refine wp_set (x := 32 * A + 2 ^ 32 * s + 2 ^ 48 * w) (by decide) (m_ok (by oks) la) (by rw [m_ev la, k0 _ (by simp only [D]; omega)]; exact hS.entries t k w s gt hs) ?_
    refine wp_set (x := 32 * w) (by decide) (by oks) ?_ ?_
    · show ((put _ _ _ 671 >>> (48 % 2 ^ 256)) <<< (5 % 2 ^ 256)) % 2 ^ 256 = _
      mem
      rw [show 48 % 2 ^ 256 = 48 by decide, show 5 % 2 ^ 256 = 5 by decide, Nat.shiftRight_eq_div_pow, unpack_block (by omega) (by omega), Nat.shiftLeft_eq]; omega
    have ad : (X.add (.r 730) (.r 706)).ev data (put (put ν 671 (32 * A + 2 ^ 32 * s + 2 ^ 48 * w)) 706 (32 * w)) = 32 * (L.hv + w) :=
      add_ev (by show put _ _ _ _ = _; mem; exact rg.hv) (by show put _ _ _ _ = _; mem) (by omega)
    refine wp_set (x := ν (L.hv + w)) (by decide) (m_ok (by oks) ad) (by rw [m_ev ad]; mem) ?_
    let ν1 := put (put (put ν 671 (32 * A + 2 ^ 32 * s + 2 ^ 48 * w)) 706 (32 * w)) 736 (ν (L.hv + w))
    have k1 : ∀ j, j ≠ 671 → j ≠ 706 → j ≠ 736 → ν1 j = ν j := fun j a b c => by show put _ _ _ _ = _; mem
    have c1 : Ctx L P N M W O T ν1 := cν.same lay fun j hj => k1 j (by simp only [rowD] at hj; omega) (by simp only [rowD] at hj; omega) (by simp only [rowD] at hj; omega)
    refine high_wp (μ := ν1) hΓ lay c1 hB wF (fun x hx => by rw [k1 _ (by omega) (by omega) (by omega)]; exact h3 x hx) ((k1 732 (by decide) (by decide) (by decide)).trans ((k0 _ (by simp only [D]; omega)).trans h732))
      ((k1 658 (by decide) (by decide) (by decide)).trans ((k0 _ (by simp only [D]; omega)).trans h658)) (by show put _ _ _ _ = _; mem)
      ((put_same _ _ _).trans (k1 _ (by omega) (by omega) (by omega)).symm) fun ν2 e736 hv2 s2 => ?_
    have k2 : ∀ j, ¬ (128 ≤ j ∧ j ≤ 137) → j ≠ 671 → j ≠ 706 → j ≠ 736 → j ≠ L.hv + w → ν2 j = ν j := fun j a b c d e => (s2 j (by omega)).trans (k1 j b c d)
    have e671 : ν2 671 = 32 * A + 2 ^ 32 * s + 2 ^ 48 * w := (s2 671 (by omega)).trans (by show put _ _ _ _ = _; mem)
    have eA : ν2 A = (B + 1) * 2 ^ 192 + rep (psum P ts s w) := by
      rw [k2 _ (by omega) (by omega) (by omega) (by omega) (by omega), k0 _ (by simp only [D]; omega)]; exact hS.live k w s mem' hs
    have m1 : m192 % 2 ^ 256 = m192 := by decide
    have low : ∀ v : F, ((B + 1) * 2 ^ 192 + rep v) &&& m192 = rep v := fun v => by rw [and192]; have := rep_lt v; omega
    have ak : (X.and (.r 671) (.k 0xffffffff)).ev data ν2 = 32 * A := by
      show ν2 671 &&& (0xffffffff % 2 ^ 256) = _
      rw [e671, show 0xffffffff % 2 ^ 256 = 0xffffffff by decide, and32]; omega
    refine wp_mul (x := psum P ts s w) (y := mul (P.EH B) (P.FH w)) hΓ (by decide) ⟨m_ok (by oks) ak, trivial⟩ ?_ (fun v => ⟨by oks, ?_⟩) fun ν3 s3 e705 => ?_
    · show (X.m (.and (.r 671) (.k 0xffffffff))).ev data ν2 &&& (m192 % 2 ^ 256) = _
      rw [m_ev ak, eA, m1]; exact low _
    · show put ν2 128 v 736 &&& (m192 % 2 ^ 256) = _
      rw [put_ne _ _ (by decide), e736, m1]; exact low _
    have k3 : ∀ j, ¬ (128 ≤ j ∧ j ≤ 137) → j ≠ 671 → j ≠ 705 → j ≠ 706 → j ≠ 736 → j ≠ L.hv + w → ν3 j = ν j := fun j a b c d e f => (s3 j (by omega)).trans (k2 j a b d e f)
    have b3 : ν3 (L.bk + s) = rep (add (C s) (sumList ((ls.take t).map (share P ids ts B s)))) := (k3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h4 s s15)
    refine wp_set (x := 32 * (L.bk + s)) (by decide) (by oks) (adr_ev (p := L.bk) (k := s) ((k3 191 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)).trans rg.bk) ?_ (by omega)) ?_
    · show (ν3 671 >>> (32 % 2 ^ 256)) &&& (0xffff % 2 ^ 256) = _
      rw [(s3 671 (by omega)).trans e671, show 0xffff % 2 ^ 256 = 0xffff by decide, and16, show 32 % 2 ^ 256 = 32 by decide, Nat.shiftRight_eq_div_pow]
      exact unpack_slot (by omega) (by omega)
    have e6 : ∀ v, (X.r 706).ev data (put ν3 706 v) = v := fun v => put_same _ _ _
    refine wp_store (p := L.bk + s) (x := rep (add (add (C s) (sumList ((ls.take t).map (share P ids ts B s)))) (mul (psum P ts s w) (mul (P.EH B) (P.FH w))))) (by oks) ⟨m_ok (by oks) (e6 _), by oks⟩ (e6 _) ?_ ?_
    · show (X.m (.r 706)).ev data _ ^^^ put _ _ _ 705 = _
      rw [m_ev (e6 _)]; mem; rw [b3, e705, ← rep_add]
    refine wp_set (x := t + 1) (by decide) (by oks) (inc_ev (by mem; exact (k3 183 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)).trans h2) (by omega)) ?_
    refine ⟨ht, put_same _ _ _, fun x hx => ?_, fun s' hs' => ?_, fun j hj => ?_⟩
    · mem; rw [s3 _ (by omega)]; exact hv2 x hx
    · have sn : sumList ((ls.take (t + 1)).map (share P ids ts B s')) = add (sumList ((ls.take t).map (share P ids ts B s'))) (share P ids ts B s' (k, w)) := by
        rw [List.take_succ_eq_append_getElem ht, hp, List.map_append, sumList_append]
        exact congrArg _ (LawfulCommRing.add_zero _)
      rw [sn]
      by_cases q : s' = s
      · subst q; mem; rw [LawfulCommRing.add_assoc]; simp only [share, ite_eq_left hs]
      · mem
        rw [k3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4 s' hs']
        have : ¬ ids[k]? = some s' := fun e => q (Option.some.inj (e.symm.trans hs))
        simp only [share, ite_eq_right this, LawfulCommRing.add_zero]
    · have hj' : ¬ ((128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ j = 736 ∨ (L.hv ≤ j ∧ j < L.hv + 64) ∨ (L.bk ≤ j ∧ j < L.seen)) := hj
      mem; rw [k3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5 j hj
  · intro ν ⟨_, _, h3, h4, h5⟩
    exact h ν h3 (fun s hs => by rw [h4 s hs, List.take_length, share_sum hS.idn hS.lsn s ts hr hS.cover]) h5

/-! ## Blocks -/

/-- Between blocks, `k` of them done: the first `min (k 2^a) N` rows. -/
structure BlocksDone (data : Bytes) (L : Lay) (P : Tab) (N M W O T : Nat) (μ : Mem) (k : Nat) (ν : Mem) : Prop where
  row : ν 181 = min (k * 2 ^ P.a) N
  side : ν 182 = 3 * min (k * 2 ^ P.a) N
  prev : ν 667 = offAt data O (3 * min (k * 2 ^ P.a) N)
  stamp : ν 732 = k
  next : ∃ ids, ∀ ξ : Mem, ξ 666 = 0 → (∀ j, j = 731 ∨ L.seen ≤ j → ξ j = ν j) → Sums L P (k + 1) ids [] [] ξ
  bk : ∀ s, s < 1536 → ν (L.bk + s) = rep (bsum P (keyEnts data O T (min (k * 2 ^ P.a) N)) s)
  hv : ∀ w, w < 64 → ν (L.hv + w) / 2 ^ 192 < k + 1
  mono : ∀ j, j < 3 * min (k * 2 ^ P.a) N → offAt data O j ≤ offAt data O (j + 1)
  ents : ∀ e ∈ keyEnts data O T (min (k * 2 ^ P.a) N), e.Ok W
  same : Same (rowD L) μ ν

theorem block_wp {L : Lay} {P : Tab} {N M W O T k : Nat} {μ ν : Mem} (hΓ : Γ 1 = some mulSpec) (hrank : fnReject < rank) (lay : L.Ok P N W) (cx : Ctx L P N M W O T μ)
    (hN : N ≤ 2 ^ 14) (hO : O < 2 ^ 64) (hT : T < 2 ^ 63) (hk : k * 2 ^ P.a < N) (bd : BlocksDone data L P N M W O T μ k ν) :
    blockS.wp data Γ rank (BlocksDone data L P N M W O T μ (k + 1)) ν := by
  have cν := cx.same lay bd.same
  have rg := cν.rg
  have rm := lay.room
  obtain ⟨r1, r2, r3⟩ := lay.room
  obtain ⟨a27, b27, a', b'⟩ := lay.small
  have l0 := lay.low; have l1 := lay.e; have l2 := lay.f; have l3 := lay.h; have l4 := lay.j; have l5 := lay.b; have l8 := lay.blocks
  have pab := Nat.two_pow_pos (P.a + P.b)
  have pa := Nat.two_pow_pos P.a
  have kle : k ≤ k * 2 ^ P.a := Nat.le_mul_of_pos_right _ pa
  have kE : k < L.nE := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hk lay.rows)
  obtain ⟨b1, b2, b3, b4, ⟨ids, b5⟩, b6, b7, b8, b9, b10⟩ := bd
  have e0 : min (k * 2 ^ P.a) N = k * 2 ^ P.a := by omega
  rw [e0] at b1 b2 b3 b8 b9
  simp only [e0] at b6
  have e1 : (k + 1) * 2 ^ P.a = k * 2 ^ P.a + 2 ^ P.a := Nat.succ_mul _ _
  let n := min ((k + 1) * 2 ^ P.a) N - k * 2 ^ P.a
  have hn : k * 2 ^ P.a + n = min ((k + 1) * 2 ^ P.a) N := by omega
  simp only [blockS, wp_cons, wp_one, S.up, X.inc, R, Fr, Nat.reduceAdd]
  refine wp_set (x := k + 1) (by decide) (by oks) (inc_ev b4 (by omega)) ?_
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  refine wp_set (x := k * 2 ^ P.a + 2 ^ P.a) (by decide) (by oks) ?_ ?_
  · show (put _ _ _ 181 + ((1 % 2 ^ 256) <<< put _ _ _ 725) % 2 ^ 256) % 2 ^ 256 = _
    mem; rw [b1, rg.a, one_shl a27]; omega
  -- the rows
  have rows : ∀ ξ : Mem, ξ 732 = k + 1 → ξ 666 = 0 → ξ 734 = k * 2 ^ P.a + n → (∀ j, j ≠ 732 → j ≠ 666 → j ≠ 734 → ξ j = ν j) → RowsDone data L P M W O T μ k (k * 2 ^ P.a + n) 0 ξ := fun ξ x1 x2 x3 x4 => by
    refine ⟨(x4 181 (by decide) (by decide) (by decide)).trans b1, (x4 182 (by decide) (by decide) (by decide)).trans b2, (x4 667 (by decide) (by decide) (by decide)).trans b3, x1, x3,
      ⟨ids, [], b5 ξ x2 fun j hj => x4 j (by omega) (by omega) (by omega)⟩, fun s hs => (x4 _ (by omega) (by omega) (by omega)).trans (b6 s hs),
      fun w hw => by rw [x4 _ (by omega) (by omega) (by omega)]; exact b7 w hw, b8, b9, fun j hj => ?_⟩
    have hj' := hj
    simp only [rowD] at hj'
    rw [x4 j (by omega) (by omega) (by omega)]; exact b10 j hj
  have main : ∀ ξ : Mem, RowsDone data L P M W O T μ k (k * 2 ^ P.a + n) 0 ξ → (S.block [.loop (.lt (.r 181) (.r 734)) rowS, .set 658 (X.idx (.r 189) (.sub (.r 732) (.k 1))), .set 183 (.k 0),
      .loop (.lt (.r 183) (.r 666)) entryS]).wp data Γ rank (BlocksDone data L P N M W O T μ (k + 1)) ξ := fun ξ rd0 => by
    simp only [wp_cons, wp_one]
    refine wp_for n (fun i ζ => i ≤ n ∧ RowsDone data L P M W O T μ k (k * 2 ^ P.a + n) i ζ) ⟨Nat.zero_le _, rd0⟩ ?_ ?_ ?_
    · intro i ζ ⟨h1, rd⟩
      refine ⟨h1, by oks, ?_⟩
      rw [lt_ev (show (X.r 181).ev data ζ = _ from rd.row) (show (X.r 734).ev data ζ = _ from rd.fin), ite01]; omega
    · intro i ζ _ hi ⟨_, rd⟩
      exact rowS.wp_mono data Γ rank (fun _ q => ⟨hi, q⟩) (row_wp hrank lay cx hN hO hT (by omega) (by omega) (by omega) rd)
    · intro ζ ⟨_, rd⟩
      obtain ⟨c1, c2, c3, c4, _, ⟨ids1, ls1, c5⟩, c6, c7, c8, c9, c10⟩ := rd
      have cζ := cx.same lay c10
      have sub : (X.sub (.r 732) (.k 1)).ev data ζ = k := by show (2 ^ 256 + ζ 732 - 1 % 2 ^ 256) % 2 ^ 256 = _; rw [c4]; omega
      refine wp_set (x := rep (P.EH k)) (by decide) (idx_ok (b := .r 189) (p := L.eH) (k := k) (by oks) (by oks) cζ.rg.eH sub (by omega)) ((idx_ev (b := .r 189) (p := L.eH) cζ.rg.eH sub (by omega)).trans (cζ.tE k kE)) ?_
      refine wp_set (x := 0) (by decide) (by oks) rfl ?_
      let ζ1 := put (put ζ 658 (rep (P.EH k))) 183 0
      have k1 : ∀ j, j ≠ 658 → j ≠ 183 → ζ1 j = ζ j := fun j a b => by show put _ _ _ _ = _; mem
      have cz1 : Ctx L P N M W O T ζ1 := cζ.same lay fun j hj => k1 j (by simp only [rowD] at hj; omega) (by simp only [rowD] at hj; omega)
      have hS1 := c5.same (ν := ζ1) (fun j hj => k1 j (by omega) (by omega)) rm
      refine entries_wp (ξ := ζ1) (B := k) (C := bsum P (keyEnts data O T (k * 2 ^ P.a))) hΓ lay cz1 (by omega) hS1 (fun e he => ?_)
        (fun w hw => .inl (by rw [k1 _ (by omega) (by omega)]; exact c7 w (by omega))) ((k1 732 (by decide) (by decide)).trans c4) (by show put _ _ _ _ = _; mem) (put_same _ _ _)
        (fun s hs => (k1 _ (by omega) (by omega)).trans (c6 s hs)) fun ω hv bk sm => ?_
      · have := blockEnts_mem he
        refine Nat.div_eq_of_lt_le this.1 ?_
        show e.row < (k + 1) * 2 ^ P.a
        omega
      · have g : ∀ j, ¬ ((128 ≤ j ∧ j ≤ 137) ∨ j = 183 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ j = 736 ∨ (L.hv ≤ j ∧ j < L.hv + 64) ∨ (L.bk ≤ j ∧ j < L.seen)) → j ≠ 658 → ω j = ζ j := fun j a b =>
          (sm j a).trans (k1 j b (by omega))
        rw [hn] at c1 c2 c3 c8 c9
        refine ⟨(g 181 (by omega) (by decide)).trans c1, (g 182 (by omega) (by decide)).trans c2, (g 667 (by omega) (by decide)).trans c3, (g 732 (by omega) (by decide)).trans c4,
          ⟨ids1, fun χ x0 x1 => c5.next rm x0 fun j hj => (x1 j hj).trans (g j (by omega) (by omega))⟩, fun s hs => ?_, fun w hw => ?_, c8, c9, fun j hj => ?_⟩
        · rw [bk s hs, ← hn, keyEnts_block, bsum_append]
        · rcases hv w hw with x | x
          · omega
          · rw [x]; have := rep_lt (mul (P.EH k) (P.FH w)); omega
        · have hj' := hj
          simp only [rowD] at hj'
          rw [g j (by omega) (by omega)]; exact c10 j hj
  refine wp_when (N < k * 2 ^ P.a + 2 ^ P.a) (by oks) (gt_ev (by show put _ _ _ _ = _; mem) (by show put _ _ _ _ = _; mem; exact rg.rows)) (fun lt => ?_) fun ge => ?_
  · refine wp_set (x := N) (by decide) (by oks) (by show put _ _ _ _ = _; mem; exact rg.rows) ?_
    exact main _ (rows _ (by mem) (by mem) (by mem; omega) fun j a b c => by mem)
  · exact main _ (rows _ (by mem) (by mem) (by mem; omega) fun j a b c => by mem)

/-! ## The function -/

structure WeightsArgs (L : Lay) (P : Tab) (N M W O T : Nat) (μ : Mem) : Prop where
  lay : L.Ok P N W
  cx : Ctx L P N M W O T μ
  rows : N ≤ 2 ^ 14
  offs : O < 2 ^ 64
  termsB : T < 2 ^ 63

/-- **`fWeights`**, called with the tables `P` laid out as `L` says, for a key of `N` rows, `M` terms and `W` words, its offsets at byte `O`
and its terms at byte `T` of the call data. -/
def weightsSpec (data : Bytes) (L : Lay) (P : Tab) (N M W O T : Nat) : Spec where
  pre μ := WeightsArgs L P N M W O T μ
  post μ ν := KeyOk data O T N M W ∧ (∀ s, s < 1536 → ν (L.bk + s) = rep (bsum P (keyEnts data O T N) s)) ∧ Same (rowD L) μ ν

theorem weights_wp {L : Lay} {P : Tab} {N M W O T : Nat} {μ : Mem} (hΓ : Γ 1 = some mulSpec) (hrank : fnReject < rank) (h : (weightsSpec data L P N M W O T).pre μ) :
    weightsS.wp data Γ rank ((weightsSpec data L P N M W O T).post μ) μ := by
  obtain ⟨lay, cx, hN, hO, hT⟩ := h
  have rm := lay.room
  obtain ⟨r1, r2, r3⟩ := lay.room
  have l0 := lay.low; have l1 := lay.e; have l3 := lay.h; have l4 := lay.j; have l5 := lay.b
  have pab := Nat.two_pow_pos (P.a + P.b)
  have pa := Nat.two_pow_pos P.a
  have rg := cx.rg
  simp only [weightsS, wp_cons, wp_one, R, Fr, Nat.reduceAdd]
  refine wp_zero (p := L.bk) (by decide) (by decide) rg.bk ?_
  refine wp_zero (p := L.seen) (by decide) (by decide) (by mem; exact rg.seen) ?_
  refine wp_zero (p := L.hv) (by decide) (by decide) (by mem; exact rg.hv) ?_
  refine wp_need (offAt data O 0 = 0) hrank (leX_ok (w := .cd (.add (.r 187) (.shl (.k 0) (.k 2)))) (by oks) 4) (isz_ev (csr_ev (j := 0) (by mem; exact rg.offs) rfl hO (by decide))) fun first => ?_
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  refine wp_set (x := 0) (by decide) (by oks) rfl ?_
  have count : ∀ k, k < (N + 2 ^ P.a - 1) / 2 ^ P.a ↔ k * 2 ^ P.a < N := fun k => by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le pa, Nat.succ_mul]; omega
  refine wp_for ((N + 2 ^ P.a - 1) / 2 ^ P.a) (fun k ν => k ≤ (N + 2 ^ P.a - 1) / 2 ^ P.a ∧ BlocksDone data L P N M W O T μ k ν) ?_ ?_ ?_ ?_
  · have e0 : min (0 * 2 ^ P.a) N = 0 := by omega
    refine ⟨Nat.zero_le _, by rw [e0]; mem, by rw [e0]; mem, by rw [e0]; mem; exact first.symm, by mem, ⟨[], fun ξ x0 x1 => ?_⟩, fun s hs => ?_, fun w hw => ?_, fun j hj => by omega, fun e he => ?_, fun j hj => ?_⟩
    · have z : ∀ s, s < 1536 → ξ (L.seen + s) = 0 := fun s hs => by rw [x1 _ (by omega)]; mem
      exact ⟨by rw [x1 _ (by omega)]; mem; rfl, x0, List.nodup_nil, fun s hs => by simp at hs, fun s hs _ => z s hs, fun k s e => by simp at e, List.nodup_nil, fun p hp => by simp at hp, fun p hp => by simp at hp,
        fun k w hk => by simp at hk, fun k w s hp => by simp at hp, fun t k w s e => by simp at e, fun e he => by simp at he⟩
    · rw [e0]; mem; exact rep_zero.symm
    · mem; simp
    · rw [e0] at he; simp [keyEnts] at he
    · simp only [rowD] at hj
      mem
  · intro k ν ⟨h1, bd⟩
    refine ⟨h1, by oks, ?_⟩
    rw [lt_ev (show (X.r 181).ev data ν = _ from bd.row) (show (X.r 184).ev data ν = N from (cx.same lay bd.same).rg.rows), ite01, count]; omega
  · intro k ν _ hk ⟨_, bd⟩
    exact blockS.wp_mono data Γ rank (fun _ q => ⟨hk, q⟩) (block_wp hΓ hrank lay cx hN hO hT ((count k).1 hk) bd)
  · intro ν ⟨_, bd⟩
    have eN : min ((N + 2 ^ P.a - 1) / 2 ^ P.a * 2 ^ P.a) N = N := by
      have : ¬ (N + 2 ^ P.a - 1) / 2 ^ P.a * 2 ^ P.a < N := fun h => Nat.lt_irrefl _ ((count _).2 h)
      omega
    obtain ⟨_, _, b3, _, _, b6, _, b8, b9, b10⟩ := bd
    rw [eN] at b3 b8 b9
    simp only [eN] at b6
    refine wp_need (offAt data O (3 * N) = M) hrank (by oks) (eq_ev (show (X.r 667).ev data ν = _ from b3) (show (X.r 185).ev data ν = M from (cx.same lay b10).rg.terms)) fun last => ?_
    exact ⟨⟨first, b8, last, b9⟩, b6, b10⟩
end

/-! ## The layout of `_outer` meets the hypotheses -/

/-- Low row variables of the joint table, for `n` row variables of one copy. -/
def lowR (n : Nat) : Nat := min n 5
/-- Low word variables of the joint table, for `cv` word variables of one copy. -/
def lowW (cv : Nat) : Nat := if 10 < cv then cv - 6 else min cv 4

/-- The work area as `_outer` lays it out, from `mFrontBig`: `eq(r_i)` high and low, `eq(ρ_w)` high and low, the block products,
the joint table, the buckets, the slots' entries, the sums. -/
def workLay (n cv : Nat) : Lay where
  eH := 4096
  nE := 2 ^ (n - lowR n)
  fH := 4096 + 2 ^ (n - lowR n) + 2 ^ lowR n
  nF := 2 ^ (cv - lowW cv)
  hv := 4096 + 2 ^ (n - lowR n) + 2 ^ lowR n + 64 + 2 ^ lowW cv
  g := 4096 + 2 ^ (n - lowR n) + 2 ^ lowR n + 64 + 2 ^ lowW cv + 64
  bk := 4096 + 2 ^ (n - lowR n) + 2 ^ lowR n + 64 + 2 ^ lowW cv + 64 + 2 ^ (lowR n + lowW cv)
  seen := 4096 + 2 ^ (n - lowR n) + 2 ^ lowR n + 64 + 2 ^ lowW cv + 64 + 2 ^ (lowR n + lowW cv) + 1536
  rt := 4096 + 2 ^ (n - lowR n) + 2 ^ lowR n + 64 + 2 ^ lowW cv + 64 + 2 ^ (lowR n + lowW cv) + 3072

theorem workLay_ok {P : Tab} {n cv N W : Nat} (ha : P.a = lowR n) (hb : P.b = lowW cv) (hn : n ≤ 14) (hc : cv ≤ 14) (hN : N ≤ 2 ^ n) (hW : W ≤ 2 ^ cv) : (workLay n cv).Ok P N W := by
  have a5 : lowR n ≤ 5 ∧ lowR n ≤ n := by unfold lowR; omega
  have b8 : lowW cv ≤ 8 ∧ lowW cv ≤ cv ∧ cv - lowW cv ≤ 6 := by unfold lowW; split <;> omega
  have le : ∀ {x y : Nat}, x ≤ y → 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by decide)
  have p1 := le (show n - lowR n ≤ 14 by omega)
  have p2 := le a5.1
  have p3 := le b8.1
  have p4 := le (show lowR n + lowW cv ≤ 13 by omega)
  have p5 := le b8.2.2
  have q1 := Nat.two_pow_pos (n - lowR n); have q2 := Nat.two_pow_pos (lowR n); have q3 := Nat.two_pow_pos (lowW cv); have q4 := Nat.two_pow_pos (lowR n + lowW cv)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p5⟩
  · simp only [workLay]; omega
  · simp only [workLay]; omega
  · simp only [workLay]; omega
  · simp only [workLay]; omega
  · simp only [workLay, ha, hb]; omega
  · simp only [workLay]; omega
  · simp only [workLay]; omega
  · simp only [workLay]; omega
  · rw [ha, show (workLay n cv).nE = 2 ^ (n - lowR n) from rfl, ← Nat.pow_add, Nat.sub_add_cancel a5.2]; exact hN
  · rw [hb, show (workLay n cv).nF = 2 ^ (cv - lowW cv) from rfl, ← Nat.pow_add, Nat.sub_add_cancel b8.2.1]; exact hW

/-- The registers and tables in place. -/
def workMem (L : Lay) (P : Tab) (N M W O T : Nat) : Mem := fun i =>
  if i < 4096 then
    if i = 184 then N else if i = 185 then M else if i = 187 then O else if i = 188 then T else if i = 189 then 32 * L.eH else if i = 190 then 32 * L.fH
    else if i = 191 then 32 * L.bk else if i = 656 then W else if i = 663 then 32 * L.rt else if i = 664 then 32 * L.seen else if i = 725 then P.a
    else if i = 726 then P.b else if i = 729 then 32 * L.g else if i = 730 then 32 * L.hv else if i = 742 then 2 ^ P.b - 1 else 0
  else if L.g ≤ i then rep (P.G (i - L.g)) else if L.fH ≤ i then rep (P.FH (i - L.fH)) else rep (P.EH (i - L.eH))

/-- **`fWeights` can be called**: for all tables and every key of these sizes there is a memory as `weightsSpec` asks. -/
theorem weightsArgs_inhabited {P : Tab} {n cv N M W O T : Nat} (ha : P.a = lowR n) (hb : P.b = lowW cv) (hn : n ≤ 14) (hc : cv ≤ 14) (hN : N ≤ 2 ^ n) (hW : W ≤ 2 ^ cv)
    (hO : O < 2 ^ 64) (hT : T < 2 ^ 63) : WeightsArgs (workLay n cv) P N M W O T (workMem (workLay n cv) P N M W O T) := by
  have lay := workLay_ok ha hb hn hc hN hW
  have p : 2 ^ n ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hn
  have nF := lay.blocks
  have q1 := Nat.two_pow_pos (n - lowR n); have q2 := Nat.two_pow_pos (lowR n); have q3 := Nat.two_pow_pos (lowW cv); have q4 := Nat.two_pow_pos (lowR n + lowW cv)
  refine ⟨lay, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, by omega, hO, hT⟩
  · unfold workMem
    rw [ite_eq_right (by simp only [workLay] at *; omega), ite_eq_right (by simp only [workLay] at *; omega), ite_eq_right (by simp only [workLay] at *; omega), Nat.add_sub_cancel_left]
  · unfold workMem
    rw [ite_eq_right (by simp only [workLay] at *; omega), ite_eq_right (by simp only [workLay] at *; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · unfold workMem
    rw [ite_eq_right (by simp only [workLay] at *; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

#assert_std_axioms side_wp row_wp entries_wp block_wp weights_wp workLay_ok weightsArgs_inhabited

end Dreggference.Evm.KeccakSlab.Run
