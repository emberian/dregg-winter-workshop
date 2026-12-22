-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenAligned
import PanZk.Zkvm.SemVmHiddenPointerTables
import Dsig.Crypto.HiddenShared

/-! # `PanZk.Zkvm.SemVmHiddenPointer` — the pointer link's verifier as a program, and its bound

`PointerLinkCo::verify_in` (`dsig_slab::pointer_link`, with `shared_batches`, as `sem_vm.rs`
builds the exec, arena and hash links) as a `Dsig.Crypto.HiddenRun.VProg` over the points of the
committed table, in its order:

* `bind`: `τ_b`, `γ`, then per host `(τ_k, μ_k, α_k)`; the tables of
  `SemVmHiddenPointerTables` read them in the order `(τ_b, γ, τ_s, μ_s, α_s)` (`toTab`);
* `rv`; the index rounds (degree 2, `w` rounds); `t_vals` (part-major, one per column); `access`;
  the product `access · M~(r)` (`entry_eval`) and the check `reduced + product = 0`;
* one claim batch per target part (`verify_batch_in`: `segBatch`);
* the shares `(access_k, rv_k)` of every host and the two checks `Σ access_k = access`,
  `Σ rv_k = rv`; `λ, λ2`;
* per host: the row rounds (degree `max(d + 2, 3)`, `pv + m` rounds) from `row_target`; the row
  values `[en, coords, chunk, mirror]`; `row_summand` (`d - 1` products for the chunks, `d` for
  the mirrors, one for `en`); the check `reduced + summand · eq(τ_k, point) = 0`; its host and
  pointer `SegClaims` (`row_claims`);
* `shared::verify` on the hosts' pairs (`Dsig.Crypto.HiddenRun.sharedProg`).
-/

namespace PanZk.Zkvm.HiddenPointer

set_option autoImplicit false

open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open PanZk.Zkvm.HiddenAligned (APort AHost hostPt tgtPt tgtZ hostTab tgtTab)
open Dsig.Piop.PointerLink.One (bitsPt)

/-! ## 1. The layout -/

/-- A target part (`TargetPart`) with its segment's variables and selector. -/
structure TPart where
  tv : Nat
  sel : Nat
  wk : Nat
  sv : Nat
  cols : List Nat

/-- A host (`LinkHost`) with its segment's selector, its pointer segment's selector, its port
variables and its ports `(en_word, coord_words)`. -/
structure PHost where
  m : Nat
  st : Nat
  sel : Nat
  psel : Nat
  pv : Nat
  ports : List (Nat × List Nat)

/-- A pointer link of `nv` table variables. -/
structure PLay where
  nv : Nat
  parts : List TPart
  indexed : Bool
  ws : List Nat
  hosts : List PHost

namespace PHost
def P (h : PHost) : Nat := h.ports.length
def n (h : PHost) : Nat := h.pv + h.m
def enW (h : PHost) (p : Nat) : Nat := (h.ports.getD p (0, [])).1
def coW (h : PHost) (p : Nat) : List Nat := (h.ports.getD p (0, [])).2
/-- The host segment as a lane table of `2^(st - 6)` words. -/
def ah (h : PHost) : AHost := ⟨h.m, h.st - 6, h.sel, []⟩
/-- The pointer segment as a lane table of one word a row. -/
def ap (h : PHost) : AHost := ⟨h.pv + h.m, 0, h.psel, []⟩
end PHost

namespace TPart
/-- The part as a companion port of the aligned link's geometry. -/
def ap (t : TPart) : APort := ⟨[], t.tv, t.sel, t.sv, t.cols⟩
def free (t : TPart) : Nat := t.tv - t.wk
end TPart

namespace PLay
variable (L : PLay)
def K : Nat := L.hosts.length
def host (k : Nat) : PHost := L.hosts.getD k ⟨0, 6, 0, 0, 0, []⟩
def part (k : Nat) : TPart := L.parts.getD k ⟨0, 0, 0, 6, []⟩
/-- `LinkTarget::columns`. -/
def nc : Nat := (L.part 0).cols.length
/-- `LinkTarget::coords`. -/
def C : Nat := L.nc + if L.indexed then 1 else 0
def d : Nat := L.ws.length
/-- The pointer's bits: the entry variables. -/
def w : Nat := L.ws.sum
def wd (i : Nat) : Nat := L.ws.getD i 0
/-- `chunk_shift`. -/
def sh (i : Nat) : Nat := (L.ws.take i).sum
/-- `chunk_offset`: the first bit of chunk `i` in the pointer word. -/
def off (i : Nat) : Nat := ((L.ws.take i).map (2 ^ ·)).sum
/-- `row_degree`. -/
def D : Nat := max (L.d + 2) 3
/-- The parts' entry variables and their placement (`LinkTarget::placement`). -/
def pws : List Nat := L.parts.map (·.wk)
def place : List (Nat × Nat) := placeAlong L.pws (rustOrder L.pws) 0
/-- The first entry of part `k`. -/
def first (k : Nat) : Nat := ((L.place.find? (·.1 = k)).map (·.2)).getD 0
/-- The coins `bind` draws: `τ_b`, `γ`, and `(τ_k, μ_k, α_k)` a host. -/
def N0 : Nat := (6 + L.C) + ((L.hosts.map fun h => h.n + 1 + L.d).sum)
end PLay

/-! ## 2. Counting is blind to the order of the coins -/

section Perm

variable {α : Type}

theorem mem_tuples_iff' (S : List α) : ∀ (n : Nat) (p : List α), p ∈ tuples S n ↔ p.length = n ∧ ∀ x ∈ p, x ∈ S
  | 0, p => by
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | n + 1, p => by
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r, hr, rs, hrs, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_tuples_iff' S n rs).mp hrs
      refine ⟨by simp [h1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact h2 x hx
    · rintro ⟨hl, hm⟩
      cases p with
      | nil => simp at hl
      | cons a l =>
        exact ⟨a, hm a List.mem_cons_self, l, (mem_tuples_iff' S n l).mpr ⟨by simpa using hl,
          fun x hx => hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem nodup_cons_map (T : List (List α)) (hT : T.Nodup) (a : α) : (T.map (a :: ·)).Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons t T ihT =>
    obtain ⟨ht, hT⟩ := List.nodup_cons.mp hT
    exact List.nodup_cons.mpr ⟨fun h => ht (by
      obtain ⟨t', ht', he⟩ := List.mem_map.mp h
      cases he; exact ht'), ihT hT⟩

theorem nodup_flatMap_cons (T : List (List α)) (hT : T.Nodup) : ∀ S : List α, S.Nodup →
    (S.flatMap fun r => T.map (r :: ·)).Nodup
  | [], _ => List.nodup_nil
  | a :: S, hS => by
    obtain ⟨ha, hS'⟩ := List.nodup_cons.mp hS
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nodup_cons_map T hT a, nodup_flatMap_cons T hT S hS', ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hy
    obtain ⟨t', _, he⟩ := List.mem_map.mp hm
    cases he
    exact ha hr

theorem tuples_nodup (S : List α) (hS : S.Nodup) : ∀ n, (tuples S n).Nodup
  | 0 => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | n + 1 => nodup_flatMap_cons (tuples S n) (tuples_nodup S hS n) S hS

theorem nodup_map_of_inv {β : Type} (f : α → β) (g : β → α) : ∀ (l : List α), l.Nodup → (∀ x ∈ l, g (f x) = x) →
    (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, h, hg => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inv f g l hl fun y hy => hg y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    have h1 := hg y (List.mem_cons_of_mem _ hy)
    rw [he, hg x List.mem_cons_self] at h1
    exact hx (by rw [h1]; exact hy)

/-- **Reordering the coins by a bijection of the tuples changes no count.** -/
theorem count_perm (S : List α) (hS : S.Nodup) (n : Nat) (f g : List α → List α)
    (hf : ∀ z ∈ tuples S n, f z ∈ tuples S n) (hg : ∀ z ∈ tuples S n, g z ∈ tuples S n)
    (hgf : ∀ z ∈ tuples S n, g (f z) = z) (hfg : ∀ z ∈ tuples S n, f (g z) = z) (A : List α → Bool) :
    ((tuples S n).filter fun z => A (f z)).length = ((tuples S n).filter A).length := by
  have hp : ((tuples S n).map f).Perm (tuples S n) :=
    (List.perm_ext_iff_of_nodup (nodup_map_of_inv f g _ (tuples_nodup S hS n) hgf) (tuples_nodup S hS n)).mpr
      fun a => ⟨fun ha => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha; exact hf z hz,
        fun ha => List.mem_map.mpr ⟨g a, hg a ha, hfg a ha⟩⟩
  rw [← (hp.filter A).length_eq, List.filter_map, List.length_map]
  rfl

end Perm

/-! ## 3. The coins in the tables' order -/

section Coins

variable {R : Type}

/-- Rust's host blocks `τ_k ‖ μ_k ‖ α_k` regrouped as `(τ_0 … τ_{K-1}, μ_0 … μ_{K-1}, α_0 … α_{K-1})`. -/
def unzip3 (d : Nat) : List Nat → List R → List R × List R × List R
  | [], _ => ([], [], [])
  | n :: ns, z =>
    let t := unzip3 d ns (z.drop (n + 1 + d))
    (z.take n ++ t.1, (z.drop n).take 1 ++ t.2.1, (z.drop (n + 1)).take d ++ t.2.2)

/-- The inverse regrouping. -/
def zip3 (d : Nat) : List Nat → List R → List R → List R → List R
  | [], _, _, _ => []
  | n :: ns, T, M, A => T.take n ++ M.take 1 ++ A.take d ++ zip3 d ns (T.drop n) (M.drop 1) (A.drop d)

/-- The bind coins in Rust's order, in the tables' order `(τ_b, γ, τ_s, μ_s, α_s)`. -/
def toTab (p d : Nat) (ns : List Nat) (z : List R) : List R :=
  let t := unzip3 d ns (z.drop p)
  z.take p ++ t.1 ++ t.2.1 ++ t.2.2

def fromTab (p d : Nat) (ns : List Nat) (t : List R) : List R :=
  t.take p ++ zip3 d ns ((t.drop p).take ns.sum) (((t.drop p).drop ns.sum).take ns.length)
    (((t.drop p).drop ns.sum).drop ns.length)

theorem take_app_cons {α : Type} (a c z : List α) (b : α) :
    (a ++ b :: (c ++ z)).take a.length = a ∧ ((a ++ b :: (c ++ z)).drop a.length).take 1 = [b] ∧
      ((a ++ b :: (c ++ z)).drop (a.length + 1)).take c.length = c ∧
      (a ++ b :: (c ++ z)).drop (a.length + 1 + c.length) = z := by
  refine ⟨List.take_left' rfl, ?_, ?_, ?_⟩
  · rw [List.drop_left' rfl]; rfl
  · rw [← List.drop_drop, List.drop_left' rfl]; exact List.take_left' rfl
  · rw [← List.drop_drop, ← List.drop_drop, List.drop_left' rfl]
    show (c ++ z).drop c.length = z
    exact List.drop_left' rfl

theorem unzip3_app (d : Nat) (ns : List Nat) (a c z : List R) (b : R) (hc : c.length = d) :
    unzip3 d (a.length :: ns) (a ++ b :: (c ++ z)) =
      (a ++ (unzip3 d ns z).1, b :: (unzip3 d ns z).2.1, c ++ (unzip3 d ns z).2.2) := by
  obtain ⟨e1, e2, e3, e4⟩ := take_app_cons a c z b
  subst hc
  simp only [unzip3, e1, e2, e3, e4]
  rfl

theorem zip3_app (d : Nat) (ns : List Nat) (a c T M A : List R) (b : R) (hc : c.length = d) :
    zip3 d (a.length :: ns) (a ++ T) (b :: M) (c ++ A) = a ++ b :: (c ++ zip3 d ns T M A) := by
  subst hc
  simp only [zip3, List.take_left' rfl, List.drop_left' rfl]
  show a ++ [b] ++ c ++ _ = _
  simp

theorem split_block (z : List R) (n d : Nat) (h : n + 1 + d ≤ z.length) :
    ∃ a b c z', a.length = n ∧ c.length = d ∧ z = a ++ b :: (c ++ z') := by
  refine ⟨z.take n, z[n]'(by omega), (z.drop (n + 1)).take d, (z.drop (n + 1)).drop d, by simp; omega,
    by simp; omega, ?_⟩
  rw [List.take_append_drop, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]

theorem unzip3_lengths (d : Nat) : ∀ (ns : List Nat) (z : List R), z.length = (ns.map fun n => n + 1 + d).sum →
    (unzip3 d ns z).1.length = ns.sum ∧ (unzip3 d ns z).2.1.length = ns.length ∧
      (unzip3 d ns z).2.2.length = ns.length * d
  | [], _, _ => by simp [unzip3]
  | n :: ns, z, hz => by
    simp only [List.map_cons, List.sum_cons] at hz
    obtain ⟨a, b, c, z', ha, hc, rfl⟩ := split_block z n d (by omega)
    subst ha
    simp only [List.length_append, List.length_cons] at hz
    rw [unzip3_app d ns a c z' b hc]
    obtain ⟨h1, h2, h3⟩ := unzip3_lengths d ns z' (by omega)
    refine ⟨?_, ?_, ?_⟩
    · show (a ++ (unzip3 d ns z').1).length = a.length + ns.sum
      rw [List.length_append, h1]
    · show ((unzip3 d ns z').2.1).length + 1 = ns.length + 1
      rw [h2]
    · show (c ++ (unzip3 d ns z').2.2).length = (ns.length + 1) * d
      rw [List.length_append, h3, hc, Nat.succ_mul, Nat.add_comm]

theorem zip3_unzip3 (d : Nat) : ∀ (ns : List Nat) (z : List R), z.length = (ns.map fun n => n + 1 + d).sum →
    zip3 d ns (unzip3 d ns z).1 (unzip3 d ns z).2.1 (unzip3 d ns z).2.2 = z
  | [], z, hz => by simp at hz; subst hz; rfl
  | n :: ns, z, hz => by
    simp only [List.map_cons, List.sum_cons] at hz
    obtain ⟨a, b, c, z', ha, hc, rfl⟩ := split_block z n d (by omega)
    subst ha
    simp only [List.length_append, List.length_cons] at hz
    rw [unzip3_app d ns a c z' b hc, zip3_app d ns a c _ _ _ b hc, zip3_unzip3 d ns z' (by omega)]

theorem unzip3_zip3 (d : Nat) : ∀ (ns : List Nat) (T M A : List R), T.length = ns.sum → M.length = ns.length →
    A.length = ns.length * d → unzip3 d ns (zip3 d ns T M A) = (T, M, A)
  | [], T, M, A, hT, hM, hA => by
    simp at hT hM hA
    subst hT hM hA; rfl
  | n :: ns, T, M, A, hT, hM, hA => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hT hM hA
    obtain ⟨a, T', ha, rfl, -⟩ : ∃ a T', a.length = n ∧ T = a ++ T' ∧ T'.length = ns.sum :=
      ⟨T.take n, T.drop n, by simp; omega, (List.take_append_drop n T).symm, by simp; omega⟩
    obtain ⟨b, M', rfl⟩ : ∃ b M', M = b :: M' := by
      cases M with
      | nil => simp at hM
      | cons b M' => exact ⟨b, M', rfl⟩
    obtain ⟨c, A', hc, rfl, -⟩ : ∃ c A', c.length = d ∧ A = c ++ A' ∧ A'.length = ns.length * d :=
      ⟨A.take d, A.drop d, by simp; omega, (List.take_append_drop d A).symm, by simp; omega⟩
    subst ha
    simp only [List.length_append, List.length_cons] at hT hM hA
    rw [zip3_app d ns a c _ _ _ b hc, unzip3_app d ns a c _ b hc,
      unzip3_zip3 d ns T' M' A' (by omega) (by omega) (by omega)]

theorem mem_unzip3 (d : Nat) : ∀ (ns : List Nat) (z : List R) (x : R),
    x ∈ (unzip3 d ns z).1 ∨ x ∈ (unzip3 d ns z).2.1 ∨ x ∈ (unzip3 d ns z).2.2 → x ∈ z
  | [], _, _, h => by simp [unzip3] at h
  | n :: ns, z, x, h => by
    simp only [unzip3, List.mem_append] at h
    have ih := mem_unzip3 d ns (z.drop (n + 1 + d)) x
    rcases h with (h | h) | (h | h) | (h | h)
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (ih (Or.inl h))
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · exact List.mem_of_mem_drop (ih (Or.inr (Or.inl h)))
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · exact List.mem_of_mem_drop (ih (Or.inr (Or.inr h)))

theorem mem_zip3 (d : Nat) : ∀ (ns : List Nat) (T M A : List R) (x : R), x ∈ zip3 d ns T M A → x ∈ T ∨ x ∈ M ∨ x ∈ A
  | [], _, _, _, _, h => by simp [zip3] at h
  | n :: ns, T, M, A, x, h => by
    simp only [zip3, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (Or.inl (List.mem_of_mem_take h))
    · exact Or.inr (Or.inr (List.mem_of_mem_take h))
    · rcases mem_zip3 d ns _ _ _ x h with h | h | h
      · exact Or.inl (List.mem_of_mem_drop h)
      · exact Or.inr (Or.inl (List.mem_of_mem_drop h))
      · exact Or.inr (Or.inr (List.mem_of_mem_drop h))

theorem zip3_length (d : Nat) : ∀ (ns : List Nat) (T M A : List R), T.length = ns.sum → M.length = ns.length →
    A.length = ns.length * d → (zip3 d ns T M A).length = (ns.map fun n => n + 1 + d).sum
  | [], _, _, _, _, _, _ => rfl
  | n :: ns, T, M, A, hT, hM, hA => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hT hM hA
    simp only [zip3, List.length_append, List.length_take, List.map_cons, List.sum_cons]
    rw [zip3_length d ns _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)]
    omega

theorem map_sum_eq (d : Nat) : ∀ ns : List Nat, (ns.map fun n => n + 1 + d).sum = ns.sum + ns.length + ns.length * d
  | [] => by simp
  | n :: ns => by simp only [List.map_cons, List.sum_cons, List.length_cons, map_sum_eq d ns, Nat.succ_mul]; omega

/-- **The tables' order of the bind coins is a reordering of Rust's**: a count over the coins in
one order is the count over the other. -/
theorem count_toTab [DecidableEq R] (S : List R) (hS : S.Nodup) (p d : Nat) (ns : List Nat) (A : List R → Bool) :
    ((tuples S (p + (ns.map fun n => n + 1 + d).sum)).filter fun z => A (toTab p d ns z)).length
      = ((tuples S (p + (ns.map fun n => n + 1 + d).sum)).filter A).length := by
  have hsum := map_sum_eq d ns
  refine count_perm S hS _ (toTab p d ns) (fromTab p d ns) (fun z hz => ?_) (fun t ht => ?_) (fun z hz => ?_)
    (fun t ht => ?_) A
  · obtain ⟨hl, hm⟩ := (mem_tuples_iff' S _ z).mp hz
    obtain ⟨h1, h2, h3⟩ := unzip3_lengths d ns (z.drop p) (by simp [hl])
    refine (mem_tuples_iff' S _ _).mpr ⟨?_, fun x hx => hm x ?_⟩
    · simp only [toTab, List.length_append, List.length_take, h1, h2, h3, hl]; omega
    · simp only [toTab, List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact List.mem_of_mem_take hx
      · exact List.mem_of_mem_drop (mem_unzip3 d ns _ x (Or.inl hx))
      · exact List.mem_of_mem_drop (mem_unzip3 d ns _ x (Or.inr (Or.inl hx)))
      · exact List.mem_of_mem_drop (mem_unzip3 d ns _ x (Or.inr (Or.inr hx)))
  · obtain ⟨hl, hm⟩ := (mem_tuples_iff' S _ t).mp ht
    refine (mem_tuples_iff' S _ _).mpr ⟨?_, fun x hx => hm x ?_⟩
    · simp only [fromTab, List.length_append, List.length_take]
      rw [zip3_length d ns _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)]; omega
    · simp only [fromTab, List.mem_append] at hx
      rcases hx with hx | hx
      · exact List.mem_of_mem_take hx
      · rcases mem_zip3 d ns _ _ _ x hx with hx | hx | hx
        · exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
        · exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_drop hx))
  · obtain ⟨hl, -⟩ := (mem_tuples_iff' S _ z).mp hz
    obtain ⟨h1, h2, h3⟩ := unzip3_lengths d ns (z.drop p) (by simp [hl])
    have hp : (z.take p).length = p := by simp; omega
    simp only [fromTab, toTab, List.append_assoc]
    rw [List.take_left' hp, List.drop_left' hp, List.take_left' h1, List.drop_left' h1, List.take_left' h2,
      List.drop_left' h2, zip3_unzip3 d ns _ (by simp [hl]), List.take_append_drop]
  · obtain ⟨hl, -⟩ := (mem_tuples_iff' S _ t).mp ht
    have hp : (t.take p).length = p := by simp; omega
    have hz := zip3_length d ns ((t.drop p).take ns.sum) (((t.drop p).drop ns.sum).take ns.length)
      (((t.drop p).drop ns.sum).drop ns.length) (by simp; omega) (by simp; omega) (by simp; omega)
    simp only [fromTab, toTab]
    rw [List.take_left' hp, List.drop_left' hp, unzip3_zip3 d ns _ _ _ (by simp; omega) (by simp; omega)
      (by simp; omega)]
    simp only [List.append_assoc, List.take_append_drop]

end Coins

/-! ## 4. The program -/

section Prog

variable {R : Type} [LawfulField R]

variable (L : PLay)

/-- The claims of part `k` at `τ_b`: one per column, the values the wires from `n0 + k · nc`. -/
def partClaims (τb : List R) (n0 k : Nat) : List (BClaim R) :=
  (List.range L.nc).map fun c => ⟨eqTab (tgtZ (L.part k).wk (L.part k).ap τb c), Lin.at' (n0 + (k * L.nc + c))⟩

/-- The parts' claim batches from part `k` on (`verify_batch_in` per `target_claims`). -/
def partsProg (node : Nat → R) (τb r : List R) (n0 : Nat) (cont : Nat → VProg R (List R)) :
    Nat → Nat → VProg R (List R)
  | 0, nw => cont nw
  | j + 1, nw =>
    let k := L.parts.length - (j + 1)
    segBatch node (L.part k).free nw (tgtPt L.nv (L.part k).ap (r.take (L.part k).wk)) (partClaims L τb n0 k)
      fun nw' => partsProg node τb r n0 cont j nw'

/-- `entry_eval` on the wires of `t_vals` from `n0`: `Σ_k sel_k(r) Σ_c γ_c t_kc`, and for an indexed
target `γ_nc Σ_{b < w} eq(τ_b, b) r_b`. -/
def entryForm (τb γ r : List R) (n0 : Nat) : Lin R :=
  (Lin.sum (fun k => (Lin.sum (fun c => (Lin.at' (n0 + (k * L.nc + c))).smul (γ.getD c zero)) L.nc).smul
      (eqAtIndexRs (r.drop (L.part k).wk) (L.first k / 2 ^ (L.part k).wk))) L.parts.length).plus
    (Lin.const (if L.indexed then mul (γ.getD L.nc zero) (sumTo (fun b => mul (eqTab τb b) (r.getD b zero)) L.w)
      else zero))

/-- The chunk slice of `r` and the pointer claim's tail (`bits_point(off >> w_i, 6 - w_i)`). -/
def slR (r : List R) (i : Nat) : List R := (r.drop (L.sh i)).take (L.wd i)
def tail (i : Nat) : List R := bitsPt (L.off i / 2 ^ L.wd i) (6 - L.wd i)

/-- A gather's weight on the host's free variables: `eq(low, b) Σ_p eq(π, p) [q = word_(p, col)]`. -/
def gatherW (h : PHost) (π low : List R) (col : Nat) (j : Nat) : R :=
  mul (eqTab low (j % 64)) (sumTo (fun p => mul (eqTab π p) (ind (((h.enW p :: h.coW p)).getD col 0) (j / 64))) h.P)

/-- The pair of `SegClaims` of host `k` at its row point `pt`, the row values on the wires from
`base` (`row_claims`). -/
def groupOf (τb r : List R) (k : Nat) (pt : List R) (base : Nat) : SSeg R (List R) × SSeg R (List R) :=
  let h := L.host k
  (⟨h.st, ⟨gatherW h (pt.take h.pv) (List.replicate 6 zero) 0, Lin.at' base⟩ ::
      (List.range L.C).map (fun c => ⟨gatherW h (pt.take h.pv) τb (1 + c), Lin.at' (base + 1 + c)⟩),
    hostPt L.nv h.ah (pt.drop h.pv)⟩,
   ⟨6, (List.range L.d).flatMap (fun i =>
      [⟨eqTab (slR L r i ++ tail L i), Lin.at' (base + 1 + L.C + i)⟩,
       ⟨eqTab (mirrorPt (slR L r i) ++ tail L i), Lin.at' (base + 1 + L.C + L.d + i)⟩]),
    hostPt L.nv h.ap pt⟩)

/-- The product of the chunk values: `prod = chunk_0`, then `prod = prod · chunk_c`. -/
def prodChain (acc : Lin R) : List Nat → Nat → (Lin R → Nat → VProg R (List R)) → VProg R (List R)
  | [], nw, k => k acc nw
  | c :: cs, nw, k => .mul acc (Lin.at' c) (prodChain (Lin.at' nw) cs nw.succ k)

/-- The mirror products `Σ_i α_i · chunk_i · mirror_i`. -/
def ohChain (α : List R) (cw mw : Nat) (acc : Lin R) : Nat → Nat → Nat → (Lin R → Nat → VProg R (List R)) → VProg R (List R)
  | 0, _, nw, k => k acc nw
  | j + 1, i, nw, k => .mul (Lin.at' (cw + i)) (Lin.at' (mw + i))
      (ohChain α cw mw (acc.plus ((Lin.at' nw).smul (α.getD i zero))) j (i + 1) nw.succ k)

/-- `row_target`: `access_k + λ2 rv_k + λ live Σ_i α_i π(r_i)`. -/
def targetForm (τk αk r : List R) (lam lam2 : R) (h : PHost) (sa : Nat) : Lin R :=
  ((Lin.at' sa).plus ((Lin.at' (sa + 1)).smul lam2)).plus
    (Lin.const (mul lam (mul (sumTo (eqTab (τk.take h.pv)) h.P)
      (sumTo (fun i => mul (αk.getD i zero) (piW (slR L r i))) L.d))))

/-- The link's tables of `SemVmHiddenPointerTables` with the chunks, ports and entries given. -/
def mkLink (en : Nat → Nat → Nat → R) (port : Nat → Nat → Nat → List Nat) (entry : Nat → List Nat)
    (chunk : Nat → Nat → Nat → Nat → R) : PLink R :=
  ⟨L.K, fun k => (L.host k).pv, fun k => (L.host k).m, fun k => (L.host k).P, L.C, L.ws, en, port, entry, chunk⟩

/-- The coins' names only: what the verifier knows of the link. -/
def shape : PLink R := mkLink L (fun _ _ _ => zero) (fun _ _ _ => []) (fun _ => []) (fun _ _ _ _ => zero)

/-- The row side of the hosts from host `k` on (`j` left): the rounds, the values, the summand's
products, the final check; the shared batch after the last. `acc` holds each host's row point and
first value wire. -/
def hostsProg (node : Nat → R) (z r : List R) (lam lam2 : R) (nb : Nat) :
    Nat → Nat → Nat → List (Nat × List R × Nat) → VProg R (List R)
  | 0, _, nw, acc => sharedProg node (acc.map fun a => groupOf L ((shape L).τb z) r a.1 a.2.1 a.2.2) nw
  | j + 1, k, nw, acc =>
    rounds node L.D (L.host k).n nw
      (targetForm L ((shape L).τ z k) ((shape L).α z k) r lam lam2 (L.host k) (nb + 2 * k)) [] fun nw' pt red =>
      recvs (1 + L.C + 2 * L.d) (
        prodChain (Lin.at' (nw' + 1 + L.C)) ((List.range (L.d - 1)).map (nw' + 1 + L.C + 1 + ·))
          (nw' + (1 + L.C + 2 * L.d)) fun prod n1 =>
        ohChain ((shape L).α z k) (nw' + 1 + L.C) (nw' + 1 + L.C + L.d) (Lin.const zero) L.d 0 n1 fun oh n2 =>
        .mul (Lin.at' nw')
          (prod.plus ((Lin.sum (fun c => (Lin.at' (nw' + 1 + c)).smul (((shape L).γ z).getD c zero)) L.C).smul lam2))
          (.check (red.plus ((((Lin.at' n2).smul ((shape L).μ z k)).plus (oh.smul lam)).smul
              (mle (eqTab ((shape L).τ z k)) pt)))
            (hostsProg node z r lam lam2 nb j (k + 1) (n2 + 1) (acc ++ [(k, pt, nw')]))))

/-- The parts' values from wire `n1`, `access`, and the wire of `access · M~(r)`. -/
def nt : Nat := L.parts.length * L.nc

/-- **`PointerLinkCo::verify_in`** with `shared_batches`. -/
def pointerProg (node : Nat → R) : VProg R (List R) :=
  coins L.N0 fun zR =>
    let z := toTab (6 + L.C) L.d (L.hosts.map (·.n)) zR
    .recv (rounds node 2 L.w 1 (Lin.at' 0) [] fun n1 r red =>
      recvs (nt L) (.recv (
        .mul (Lin.at' (n1 + nt L)) (entryForm L ((shape L).τb z) ((shape L).γ z) r n1)
          (.check (red.plus (Lin.at' (n1 + nt L + 1)))
            (partsProg L node ((shape L).τb z) r n1 (fun nb =>
              recvs (2 * L.K) (
                .check ((Lin.sum (fun k => Lin.at' (nb + 2 * k)) L.K).plus (Lin.at' (n1 + nt L)))
                  (.check ((Lin.sum (fun k => Lin.at' (nb + 2 * k + 1)) L.K).plus (Lin.at' 0))
                    (.coin fun lam => .coin fun lam2 =>
                      hostsProg L node z r lam lam2 nb L.K 0 (nb + 2 * L.K) []))))
              L.parts.length (n1 + nt L + 2))))))

end Prog

#assert_std_axioms count_perm tuples_nodup zip3_unzip3 unzip3_zip3 count_toTab

end PanZk.Zkvm.HiddenPointer
