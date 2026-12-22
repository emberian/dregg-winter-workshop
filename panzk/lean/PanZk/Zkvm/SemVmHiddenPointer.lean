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
open PanZk.Zkvm.HiddenAligned (APort AHost hostPt tgtPt tgtZ hostTab tgtTab hostZ hostIdx tgtIdx colVal hostPt_mle
  tgtPt_mle host_honest tgt_honest mle_bitsPt mle_bitsPt_append mle_fubini)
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

/-- Port `p`'s word for row column `col`: `en`, then the coordinates. -/
def PHost.word (h : PHost) (p col : Nat) : Nat := (h.enW p :: h.coW p).getD col 0

/-- A gather's weight on the host's free variables, `eq(low, b) Σ_p eq(π, p) [q = word_(p, col)]`
(`Gather::add_to`), written as the sum of the ports' point weights at `low ‖ bits(word)`. -/
def gatherW (h : PHost) (π low : List R) (col : Nat) (j : Nat) : R :=
  sumTo (fun p => mul (eqTab π p) (eqTab (hostZ h.ah low (h.word p col)) j)) h.P

/-- The pair of `SegClaims` of host `k` at its row point `pt`, the row values on the wires from
`base` (`row_claims`). -/
def groupOf (τb r : List R) (k : Nat) (pt : List R) (base : Nat) : SSeg R (List R) × SSeg R (List R) :=
  let h := L.host k
  (⟨h.st, ⟨gatherW h (pt.take h.pv) (bitsPt 0 6) 0, Lin.at' base⟩ ::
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

/-! ## 5. The committed table -/

section Table

variable {R : Type} [LawfulField R] (L : PLay) (W : Nat → Nat)

/-- Word `w` of lane `u` of a lane table: `hostIdx nv h w u b = b + 64 · hostWord nv h w u`. -/
def hostWord (nv : Nat) (h : AHost) (w u : Nat) : Nat :=
  w % 2 ^ h.wv + 2 ^ h.wv * (u + 2 ^ h.m * (h.sel % 2 ^ (nv - (h.stride + h.m))))

/-- The word of column `c` of entry `u` of a part. -/
def tgtWord (nv m : Nat) (p : APort) (c u : Nat) : Nat :=
  (p.cols.getD c 0 % 2 ^ p.s) / 64 % 2 ^ (p.s - 6) + 2 ^ (p.s - 6) * (u + 2 ^ m *
    (p.cols.getD c 0 / 2 ^ (p.s + m) % 2 ^ (p.tvars - p.s - m) + 2 ^ (p.tvars - p.s - m) * (p.tsel % 2 ^ (nv - p.tvars))))

theorem hostIdx_eq (nv : Nat) (h : AHost) (w u b : Nat) : hostIdx nv h w u b = b + 2 ^ 6 * hostWord nv h w u := rfl
theorem tgtIdx_eq (nv m : Nat) (p : APort) (c u b : Nat) : tgtIdx nv m p c u b = b + 2 ^ 6 * tgtWord nv m p c u := rfl

omit [LawfulField R] in
theorem bits_at [LawfulCommRing R] (b X : Nat) (hb : b < 64) :
    (One.bits W (b + 2 ^ 6 * X) : R) = bitVal ((W X).testBit b) := by
  unfold One.bits
  rw [show (b + 2 ^ 6 * X) / 64 = X by omega, show (b + 2 ^ 6 * X) % 64 = b by omega]

/-- **The link the committed words hold**: the hosts' `en` bits and coordinate words, the pointer
chunks, and the parts' records (the address appended for an indexed target). -/
def tabLink : PLink R :=
  mkLink L (fun k p u => bitVal ((W (hostWord L.nv (L.host k).ah ((L.host k).enW p) u)).testBit 0))
    (fun k p u => ((L.host k).coW p).map fun q => W (hostWord L.nv (L.host k).ah q u))
    (fun j => entryAt L.pws (fun k u => (List.range L.nc).map fun c =>
        W (tgtWord L.nv (L.part k).wk (L.part k).ap c u)) L.nc L.place j ++ if L.indexed then [j] else [])
    (fun k i x v => bitVal ((W (hostWord L.nv (L.host k).ap 0 x)).testBit (L.off i + v)))

end Table

/-! ## 6. What the row claims are, on the committed table -/

section Truths

variable {R : Type} [LawfulField R] (L : PLay) (W : Nat → Nat)

/-- What `PointerLinkCo::new`, `check` and `chunk_widths` require of the layout, as far as the row
side reads it. -/
structure PLay.RowValid (L : PLay) : Prop where
  st6 : ∀ k, k < L.K → 6 ≤ (L.host k).st
  fit : ∀ k, k < L.K → (L.host k).P ≤ 2 ^ (L.host k).pv
  words : ∀ k, k < L.K → ∀ p, p < (L.host k).P → ∀ col, col < 1 + L.C → (L.host k).word p col < 2 ^ ((L.host k).st - 6)
  coLen : ∀ k, k < L.K → ∀ p, p < (L.host k).P → ((L.host k).coW p).length = L.C
  wd6 : ∀ i, i < L.d → L.wd i ≤ 6
  aligned : ∀ i, i < L.d → L.off i % 2 ^ L.wd i = 0
  fits : ∀ i, i < L.d → L.off i + 2 ^ L.wd i ≤ 64
  chunks : 0 < L.d

theorem colVal_bits (τb ρ : List R) (hτ : τb.length = 6) (f : Nat → Nat → Nat) (X : Nat → Nat) (hf : ∀ u b, f u b = b + 2 ^ 6 * X u) :
    colVal τb ρ (fun u b => (One.bits W (f u b) : R)) = mle (fun u => compress τb (W (X u))) ρ := by
  unfold colVal compress
  refine mle_congr _ fun u _ => mle_congr _ fun b hb => ?_
  rw [hτ] at hb
  show (One.bits W (f u b) : R) = _
  rw [hf, bits_at W b _ (by omega)]
  rfl

/-- **The true value of a host claim** (a gather) is the ports' columns at `ρ`, weighted by `eq(π, p)`. -/
theorem gather_truth (k : Nat) (hk : k < L.K) (hv : L.RowValid) (π ρ low : List R) (hρ : ρ.length = (L.host k).m)
    (hlow : low.length = 6) (col : Nat) (hcol : col < 1 + L.C) :
    sumTo (fun x => mul (gatherW (L.host k) π low col x) (hostTab L.nv (L.host k).ah ρ (One.bits W) x)) (2 ^ (L.host k).st)
      = sumTo (fun p => mul (eqTab π p)
          (mle (fun u => compress low (W (hostWord L.nv (L.host k).ah ((L.host k).word p col) u))) ρ)) (L.host k).P := by
  have hst := hv.st6 k hk
  unfold gatherW
  rw [sumTo_congr _ (fun x _ => (pl_sumTo_mul_right _ _ _).symm), pl_sumTo_swap]
  refine sumTo_congr _ fun p hp => ?_
  have hz : (hostZ (L.host k).ah low ((L.host k).word p col)).length = (L.host k).st := by
    simp [hostZ, PHost.ah, hlow, bitsPt]; omega
  rw [sumTo_congr _ (fun x _ => mul_assoc _ _ _), pl_sumTo_mul_left, ← hz, sum_eq_mul_eq_mle,
    host_honest L.nv (L.host k).ah (One.bits W) hlow hρ]
  exact congrArg _ (colVal_bits W low ρ hlow (fun u b => hostIdx L.nv (L.host k).ah ((L.host k).word p col) u b)
    (fun u => hostWord L.nv (L.host k).ah ((L.host k).word p col) u) (fun u b => hostIdx_eq _ _ _ _ _))

/-- The chunk of a row at a point of its six bit variables. -/
theorem chunk_point (hv : L.RowValid) (i : Nat) (hi : i < L.d) (X : Nat) (y : List R) (hy : y.length = L.wd i) :
    mle (fun b => (One.bits W (b + 2 ^ 6 * X) : R)) (y ++ tail L i) = mle (fun v => bitVal ((W X).testBit (L.off i + v))) y := by
  have h6 := hv.wd6 i hi
  have hal := hv.aligned i hi
  have hfit := hv.fits i hi
  have hpw : 2 ^ (6 - L.wd i) * 2 ^ L.wd i = 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel h6]
  have hpos := Nat.two_pow_pos (L.wd i)
  have h1 : L.off i / 2 ^ L.wd i % 2 ^ (6 - L.wd i) = L.off i / 2 ^ L.wd i :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hpos).mpr (by rw [hpw]; omega))
  have h2 : 2 ^ L.wd i * (L.off i / 2 ^ L.wd i) = L.off i := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal)
  unfold tail
  rw [mle_append, mle_bitsPt, hy, h1, h2]
  refine mle_congr _ fun lo hlo => ?_
  rw [hy] at hlo
  show (One.bits W (lo + L.off i + 2 ^ 6 * X) : R) = _
  rw [bits_at W _ _ (by omega), Nat.add_comm lo]

/-- **The true values of host `k`'s host claims**: `en` and the coordinates of its row table at
the row point. -/
theorem host_truths (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (k : Nat) (hk : k < L.K) (hv : L.RowValid)
    (pt : List R) (hpt : pt.length = (L.host k).n) (base : Nat) :
    (groupOf L ((shape L).τb z) r k pt base).1.cl.map (fun c => sumTo (fun x => mul (c.w x)
        (hostTab L.nv (L.host k).ah (pt.drop (L.host k).pv) (One.bits W) x)) (2 ^ (L.host k).st))
      = mle ((tabLink L W).enR k) pt :: (List.range L.C).map fun c => mle ((tabLink L W).coR z k c) pt := by
  have hfit := hv.fit k hk
  have hπ : (pt.take (L.host k).pv).length = (L.host k).pv := by simp [PHost.n] at hpt ⊢; omega
  have hρ : (pt.drop (L.host k).pv).length = (L.host k).m := by simp [PHost.n] at hpt ⊢; omega
  have hsplit : pt = pt.take (L.host k).pv ++ pt.drop (L.host k).pv := (List.take_append_drop _ _).symm
  have hτb : ((shape L).τb z).length = 6 := (tabLink L W).len_τb hz
  simp only [groupOf, List.map_cons, List.map_map]
  congr 1
  · rw [gather_truth L W k hk hv _ _ _ hρ (by simp [bitsPt]) 0 (by omega)]
    conv => rhs; rw [hsplit]
    unfold PLink.enR
    show _ = mle (portRows (L.host k).pv (L.host k).P _) _
    have hm := mle_portRows (R := R) (L.host k).P ((tabLink L W).en k) (pt.take (L.host k).pv) (pt.drop (L.host k).pv)
      (by rw [hπ]; exact hfit)
    rw [hπ] at hm
    rw [hm]
    refine sumTo_congr _ fun p _ => congrArg _ (mle_congr _ fun u _ => ?_)
    show compress (bitsPt 0 6) _ = bitVal _
    unfold compress
    rw [mle_bitsPt]
    rfl
  · refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hc
    show sumTo (fun x => mul (gatherW (L.host k) (pt.take (L.host k).pv) ((shape L).τb z) (1 + c) x)
      (hostTab L.nv (L.host k).ah (pt.drop (L.host k).pv) (One.bits W) x)) (2 ^ (L.host k).st) = _
    rw [gather_truth L W k hk hv _ _ _ hρ hτb (1 + c) (by omega)]
    conv => rhs; rw [hsplit]
    unfold PLink.coR
    have hm := mle_portRows (R := R) (L.host k).P
      (fun p u => compress ((tabLink (R := R) L W).τb z) (((tabLink (R := R) L W).port k p u).getD c 0)) (pt.take (L.host k).pv)
      (pt.drop (L.host k).pv) (by rw [hπ]; exact hfit)
    rw [hπ] at hm
    show _ = mle (portRows (L.host k).pv (L.host k).P _) _
    rw [hm]
    refine sumTo_congr _ fun p hp => congrArg _ (mle_congr _ fun u _ => ?_)
    have hl := hv.coLen k hk p hp
    have e1 : ((shape L).τb z : List R) = (tabLink (R := R) L W).τb z := rfl
    have e2 : ((tabLink (R := R) L W).port k p u).getD c 0 = W (hostWord L.nv (L.host k).ah ((L.host k).word p (1 + c)) u) := by
      show (((L.host k).coW p).map fun q => W (hostWord L.nv (L.host k).ah q u)).getD c 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        Option.getD_some]
      unfold PHost.word
      rw [show 1 + c = c + 1 from Nat.add_comm 1 c, List.getD_cons_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [e1, e2]

theorem slR_length (r : List R) (hr : r.length = L.w) (i : Nat) (hi : i < L.d) : (slR L r i).length = L.wd i := by
  have := (tabLink (R := R) L (fun _ => 0)).sh_wd_le hi
  unfold slR
  simp only [List.length_take, List.length_drop, hr]
  unfold PLink.sh PLink.wd PLink.w at this
  unfold PLay.sh PLay.wd PLay.w
  simp only [tabLink, mkLink] at this
  omega

/-- A point claim on the pointer segment at `y ‖ tail_i` is the chunk's extension at `y`, over the rows. -/
theorem ptr_point (k : Nat) (hv : L.RowValid) (i : Nat) (hi : i < L.d) (pt y : List R) (hpt : pt.length = (L.host k).n)
    (hy : y.length = L.wd i) :
    sumTo (fun x => mul (eqTab (y ++ tail L i) x) (hostTab L.nv (L.host k).ap pt (One.bits W) x)) (2 ^ 6)
      = mle (fun x => mle (fun v => bitVal ((W (hostWord L.nv (L.host k).ap 0 x)).testBit (L.off i + v))) y) pt := by
  have h6 := hv.wd6 i hi
  have hl : (y ++ tail L i).length = 6 := by simp [tail, bitsPt, hy]; omega
  have hh := host_honest L.nv (L.host k).ap (One.bits W) hl (show pt.length = (L.host k).ap.m from hpt) 0
  have hz : hostZ (L.host k).ap (y ++ tail L i) 0 = y ++ tail L i := by simp [hostZ, PHost.ap, bitsPt]
  rw [hz] at hh
  rw [← hl, sum_eq_mul_eq_mle, hh]
  unfold colVal
  refine mle_congr _ fun x _ => ?_
  exact chunk_point L W hv i hi _ y hy

/-- **The true values of host `k`'s pointer claims**: each chunk's two forms at the row point. -/
theorem ptr_truths (τb r : List R) (hr : r.length = L.w) (k : Nat) (hv : L.RowValid) (pt : List R)
    (hpt : pt.length = (L.host k).n) (base : Nat) :
    (groupOf L τb r k pt base).2.cl.map (fun c => sumTo (fun x => mul (c.w x)
        (hostTab L.nv (L.host k).ap pt (One.bits W) x)) (2 ^ 6))
      = (List.range L.d).flatMap fun i => [mle ((tabLink L W).chE r k i) pt, mle ((tabLink L W).miE r k i) pt] := by
  simp only [groupOf, List.map_flatMap]
  unfold List.flatMap
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [List.map_cons, List.map_nil]
  rw [ptr_point L W k hv i hi pt _ hpt (slR_length L r hr i hi),
    ptr_point L W k hv i hi pt _ hpt (by rw [mirrorPt, List.length_map]; exact slR_length L r hr i hi)]
  rfl

end Truths

/-! ## 7. The row side's products -/

section Chains

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}

omit [DecidableEq R] in
theorem getD_append_lt' {l l' : List R} {j : Nat} (h : j < l.length) : (l ++ l').getD j zero = l.getD j zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [DecidableEq R] in
theorem val_last (env : List R) (x : R) : Val (env ++ [x]) (Lin.at' env.length) x := by
  have := Val.at (env := env ++ [x]) (i := env.length) (by simp)
  simpa [List.getD_eq_getElem?_getD] using this

/-- `prodChain` multiplies the running product by each listed wire. -/
theorem prodChain_bound (val : Nat → R) {k : Lin R → Nat → VProg R (List R)} {i : Nat} {dr : List R} {n X : Nat} :
    ∀ (ws : List Nat) (acc : Lin R) (a : R) (env : List R), Val env acc a →
      (∀ w ∈ ws, w < env.length ∧ env.getD w zero = val w) →
      (∀ e f, Val (env ++ e) f (ws.foldl (fun b w => CommRingOps.mul b (val w)) a) →
        Bound Q msg S (k f (env ++ e).length) i dr (env ++ e) n X) →
      Bound Q msg S (prodChain acc ws env.length k) i dr env n X
  | [], acc, a, env, ha, _, hk => by
    show Bound Q msg S (k acc env.length) i dr env n X
    simpa using hk [] acc (by simpa using ha)
  | w :: ws, acc, a, env, ha, hw, hk => by
    refine Bound.mul ?_
    obtain ⟨hw1, hw2⟩ := hw w List.mem_cons_self
    have hx : CommRingOps.mul (acc.eval (wire zero env)) ((Lin.at' w).eval (wire zero env))
        = CommRingOps.mul a (val w) := by rw [ha.here, (Val.at hw1).here, hw2]
    rw [hx]
    have h := prodChain_bound val ws (Lin.at' env.length) _ (env ++ [CommRingOps.mul a (val w)])
      (val_last env _) (fun w' hw' => by
        obtain ⟨h1, h2⟩ := hw w' (List.mem_cons_of_mem _ hw')
        exact ⟨by simp; omega, by rw [getD_append_lt' h1]; exact h2⟩)
      (fun e f hf => by simpa [List.append_assoc] using hk ([CommRingOps.mul a (val w)] ++ e) f (by simpa using hf))
    simpa using h

/-- `ohChain` adds `α_i · chunk_i · mirror_i` for `i` from `i₀`. -/
theorem ohChain_bound (α : List R) (cw mw : Nat) (chv miv : Nat → R) {k : Lin R → Nat → VProg R (List R)} {i' : Nat}
    {dr : List R} {n X : Nat} :
    ∀ (j i : Nat) (acc : Lin R) (a : R) (env : List R), Val env acc a →
      (∀ t, t < j → cw + (i + t) < env.length ∧ mw + (i + t) < env.length ∧
        env.getD (cw + (i + t)) zero = chv (i + t) ∧ env.getD (mw + (i + t)) zero = miv (i + t)) →
      (∀ e f, Val (env ++ e) f (add a (sumTo (fun t => CommRingOps.mul (α.getD (i + t) zero)
          (CommRingOps.mul (chv (i + t)) (miv (i + t)))) j)) →
        Bound Q msg S (k f (env ++ e).length) i' dr (env ++ e) n X) →
      Bound Q msg S (ohChain α cw mw acc j i env.length k) i' dr env n X
  | 0, i, acc, a, env, ha, _, hk => by
    show Bound Q msg S (k acc env.length) i' dr env n X
    have h := hk [] acc (by rw [List.append_nil]; show Val env acc (add a zero); rw [add_zero]; exact ha)
    simpa using h
  | j + 1, i, acc, a, env, ha, hw, hk => by
    refine Bound.mul ?_
    obtain ⟨h1, h2, h3, h4⟩ := hw 0 (by omega)
    simp only [Nat.add_zero] at h1 h2 h3 h4
    have hx : CommRingOps.mul ((Lin.at' (cw + i)).eval (wire zero env)) ((Lin.at' (mw + i)).eval (wire zero env))
        = CommRingOps.mul (chv i) (miv i) := by
      rw [(Val.at h1).here, (Val.at h2).here, ← h3, ← h4]
    rw [hx]
    let x := CommRingOps.mul (chv i) (miv i)
    have h := ohChain_bound α cw mw chv miv j (i + 1) (acc.plus ((Lin.at' env.length).smul (α.getD i zero)))
      (add a (CommRingOps.mul (α.getD i zero) x)) (env ++ [x])
      ((ha.ext [x]).plus ((val_last env x).smul _)) (fun t ht => by
        obtain ⟨g1, g2, g3, g4⟩ := hw (t + 1) (by omega)
        rw [show i + (t + 1) = i + 1 + t by omega] at g1 g2 g3 g4
        exact ⟨by simp; omega, by simp; omega, by rw [getD_append_lt' g1]; exact g3, by rw [getD_append_lt' g2]; exact g4⟩)
      (fun e f hf => by
        have heq : add (add a (CommRingOps.mul (α.getD i zero) x)) (sumTo (fun t => CommRingOps.mul (α.getD (i + 1 + t) zero)
            (CommRingOps.mul (chv (i + 1 + t)) (miv (i + 1 + t)))) j)
            = add a (sumTo (fun t => CommRingOps.mul (α.getD (i + t) zero)
              (CommRingOps.mul (chv (i + t)) (miv (i + t)))) (j + 1)) := by
          rw [sumTo_succ_left', add_assoc]
          congr 2
          exact sumTo_congr _ fun t _ => by rw [show i + (t + 1) = i + 1 + t by omega]
        rw [heq, List.append_assoc] at hf
        simpa [List.append_assoc] using hk ([x] ++ e) f hf)
    simpa using h

end Chains

/-! ## 8. The row side and the shared batch -/

section Tail

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}
variable (L : PLay) (W : Nat → Nat)

/-- The values of a host's row claims on the wires from `base`, and their true values. -/
def hostVals (env : List R) (base : Nat) : List R :=
  env.getD base zero :: (List.range L.C).map fun c => env.getD (base + 1 + c) zero
def ptrVals (env : List R) (base : Nat) : List R :=
  (List.range L.d).flatMap fun i => [env.getD (base + 1 + L.C + i) zero, env.getD (base + 1 + L.C + L.d + i) zero]
def hostTru (z : List R) (k : Nat) (pt : List R) : List R :=
  mle ((tabLink L W).enR k) pt :: (List.range L.C).map fun c => mle ((tabLink L W).coR z k c) pt
def ptrTru (r : List R) (k : Nat) (pt : List R) : List R :=
  (List.range L.d).flatMap fun i => [mle ((tabLink L W).chE r k i) pt, mle ((tabLink L W).miE r k i) pt]

/-- The hosts' row points and first value wires so far. -/
structure AccOk (acc : List (Nat × List R × Nat)) (k : Nat) (env : List R) : Prop where
  idx : acc.map (·.1) = List.range k
  lens : ∀ a ∈ acc, a.2.1.length = (L.host a.1).n ∧ a.2.2 + (1 + L.C + 2 * L.d) ≤ env.length

/-- Some host's row values are not its tables' extensions at its row point. -/
def BadAcc (z r env : List R) (acc : List (Nat × List R × Nat)) : Prop :=
  ∃ a ∈ acc, hostVals L env a.2.2 ≠ hostTru L W z a.1 a.2.1 ∨ ptrVals L env a.2.2 ≠ ptrTru L W r a.1 a.2.1

/-- The row rounds of the hosts from `k` on. -/
def rowsN : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, k => (L.host k).n + rowsN j (k + 1)

/-- The shared batch's shape: its coins and its cost. -/
def G0 : List (SSeg R (List R) × SSeg R (List R)) := (List.range L.K).map fun k => groupOf L [] [] k [] 0
def shN : Nat := sharedN (G0 (R := R) L)
def shX : Nat := (1 + L.C + 2 * L.d) + (loopN (sdim (G0 (R := R) L)) (flat (G0 (R := R) L)) (sdim (G0 (R := R) L)) +
  sdim (G0 (R := R) L))

omit [DecidableEq R] in
theorem mixCount_map {P : Type} (n i : Nat) : ∀ segs : List (SSeg R P),
    mixCount n i segs = ((segs.map (·.f)).filter fun f => n - f = i).length
  | [] => rfl
  | g :: gs => by
    rw [mixCount_cons, List.map_cons, List.filter_cons, mixCount_map n i gs]
    split <;> simp_all <;> omega

omit [DecidableEq R] in
theorem loopN_congr {P : Type} (n : Nat) (segs segs' : List (SSeg R P)) (h : segs.map (·.f) = segs'.map (·.f)) :
    ∀ j, loopN n segs j = loopN n segs' j
  | 0 => by simp only [loopN, mixCount_map, h]
  | j + 1 => by simp only [loopN, mixCount_map, h, loopN_congr n segs segs' h j]

omit [DecidableEq R] in
theorem flat_groups_f (τb r : List R) : ∀ acc : List (Nat × List R × Nat),
    (flat (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2)).map (·.f)
      = (acc.map (·.1)).flatMap fun k => [(L.host k).st, 6]
  | [] => rfl
  | a :: acc => by
    simp only [List.map_cons, flat, List.flatMap_cons]
    rw [flat_groups_f τb r acc]
    rfl

omit [DecidableEq R] in
theorem sharedN_full (τb r : List R) (acc : List (Nat × List R × Nat)) (h : acc.map (·.1) = List.range L.K) :
    sharedN (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2) = shN (R := R) L ∧
      loopN (sdim (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2)) (flat (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2))
          (sdim (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2)) + sdim (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2)
        = loopN (sdim (G0 (R := R) L)) (flat (G0 (R := R) L)) (sdim (G0 (R := R) L)) + sdim (G0 (R := R) L) := by
  have hf : (flat (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2)).map (·.f) = (flat (G0 (R := R) L)).map (·.f) := by
    rw [flat_groups_f, h]
    have := flat_groups_f (R := R) L [] [] ((List.range L.K).map fun k => (k, ([] : List R), 0))
    simp only [List.map_map] at this
    unfold G0
    rw [show ((List.range L.K).map fun k => groupOf (R := R) L [] [] k [] 0)
      = ((List.range L.K).map fun k => (k, ([] : List R), 0)).map (fun a => groupOf L [] [] a.1 a.2.1 a.2.2) by
        simp [List.map_map]]
    rw [flat_groups_f]
    simp [List.map_map, Function.comp_def]
  have hd : sdim (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2) = sdim (G0 (R := R) L) := by
    unfold sdim; rw [hf]
  have hl : (flat (acc.map fun a => groupOf L τb r a.1 a.2.1 a.2.2)).length = (flat (G0 (R := R) L)).length := by
    rw [← List.length_map (f := (·.f)), hf, List.length_map]
  refine ⟨?_, ?_⟩
  · unfold shN sharedN
    rw [hl, hd, loopN_congr _ _ _ hf]
  · rw [hd, loopN_congr _ _ _ hf]

omit [LawfulField R] [DecidableEq R] in
theorem length_flatMap_pair {β : Type} (a b : Nat → β) : ∀ d, ((List.range d).flatMap fun i => [a i, b i]).length = 2 * d
  | 0 => rfl
  | d + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_pair a b d]
    simp; omega

omit [LawfulField R] [DecidableEq R] in
theorem flat_getElem? {P : Type} : ∀ (G : List (SSeg R P × SSeg R P)) (s : Nat),
    (flat G)[s]? = (G[s / 2]?).map fun g => if s % 2 = 0 then g.1 else g.2
  | [], s => by simp [flat]
  | g :: G, 0 => rfl
  | g :: G, 1 => rfl
  | g :: G, s + 2 => by
    show (flat G)[s]? = _
    rw [flat_getElem? G s, show (s + 2) / 2 = s / 2 + 1 by omega, show (s + 2) % 2 = s % 2 by omega]
    rfl

omit [DecidableEq R] in
theorem host_cvals (τb r env : List R) (k : Nat) (pt : List R) (base : Nat) :
    (groupOf L τb r k pt base).1.cl.map (fun c => c.v.eval (wire zero env)) = hostVals L env base := by
  simp [groupOf, hostVals, Lin.eval_at, wire]

omit [DecidableEq R] in
theorem ptr_cvals (τb r env : List R) (k : Nat) (pt : List R) (base : Nat) :
    (groupOf L τb r k pt base).2.cl.map (fun c => c.v.eval (wire zero env)) = ptrVals L env base := by
  simp [groupOf, ptrVals, Lin.eval_at, wire, List.map_flatMap]

omit [DecidableEq R] in
theorem group_claimVals (τb r env : List R) (k : Nat) (pt : List R) (base : Nat)
    (hb : base + (1 + L.C + 2 * L.d) ≤ env.length) (g : SSeg R (List R))
    (hg : g = (groupOf L τb r k pt base).1 ∨ g = (groupOf L τb r k pt base).2) :
    ClaimVals env g.cl (g.cl.map fun c => c.v.eval (wire zero env)) := by
  have h := ClaimVals.map (env := env) (fun c => c) (fun c => c.v.eval (wire zero env)) g.cl ?_
  · rwa [List.map_id'] at h
  intro c hc
  have hw : ∃ w, c.v = Lin.at' w ∧ w < env.length := by
    rcases hg with rfl | rfl
    · simp only [groupOf, List.mem_cons, List.mem_map, List.mem_range] at hc
      rcases hc with rfl | ⟨t, ht, rfl⟩
      · exact ⟨base, rfl, by omega⟩
      · exact ⟨base + 1 + t, rfl, by omega⟩
    · simp only [groupOf, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨t, ht, rfl | rfl⟩ := hc
      · exact ⟨base + 1 + L.C + t, rfl, by omega⟩
      · exact ⟨base + 1 + L.C + L.d + t, rfl, by omega⟩
  obtain ⟨w, hcw, hwl⟩ := hw
  show Val env c.v (c.v.eval (wire zero env))
  rw [hcw, Lin.eval_at]
  exact Val.at hwl

/-- **A false row value is caught by the shared batch.** -/
theorem shared_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w)
    (acc : List (Nat × List R × Nat)) (env : List R) (hacc : AccOk L acc L.K env) (hbad : BadAcc L W z r env acc)
    (i : Nat) (dr : List R) :
    Bound Q msg S (sharedProg node (acc.map fun a => groupOf L ((shape L).τb z) r a.1 a.2.1 a.2.2) env.length) i dr env
      (shN (R := R) L) (shX (R := R) L) := by
  let G := acc.map fun a => groupOf L ((shape L).τb z) r a.1 a.2.1 a.2.2
  have hK : ∀ a ∈ acc, a.1 < L.K := fun a ha => by
    have : a.1 ∈ acc.map (·.1) := List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hacc.idx, List.mem_range] at this; exact this
  let F : Nat → Nat → R := fun s => match acc[s / 2]? with
    | some a => if s % 2 = 0 then hostTab L.nv (L.host a.1).ah (a.2.1.drop (L.host a.1).pv) (One.bits W)
      else hostTab L.nv (L.host a.1).ap a.2.1 (One.bits W)
    | none => fun _ => zero
  have hseg : ∀ s g, (flat G)[s]? = some g → ∃ a, acc[s / 2]? = some a ∧
      g = if s % 2 = 0 then (groupOf L ((shape L).τb z) r a.1 a.2.1 a.2.2).1 else (groupOf L ((shape L).τb z) r a.1 a.2.1 a.2.2).2 := by
    intro s g hs
    rw [flat_getElem?] at hs
    simp only [G, List.getElem?_map] at hs
    cases hacs : acc[s / 2]? with
    | none => rw [hacs] at hs; simp at hs
    | some a => rw [hacs] at hs; simp only [Option.map_some, Option.some.injEq] at hs; exact ⟨a, rfl, hs.symm⟩
  have hQ' : ∀ s g, (flat G)[s]? = some g → ∀ x : List R, x.length = g.f → ∀ e, Q (g.pt x) e = true →
      mle (F s) x = e := by
    intro s g hs x hx e he
    obtain ⟨a, hacs, rfl⟩ := hseg s g hs
    have ha : a ∈ acc := List.mem_of_getElem? hacs
    obtain ⟨hl1, -⟩ := hacc.lens a ha
    have hk := hK a ha
    have := hQ _ e he
    show mle (match acc[s / 2]? with
      | some a => if s % 2 = 0 then hostTab L.nv (L.host a.1).ah (a.2.1.drop (L.host a.1).pv) (One.bits W)
        else hostTab L.nv (L.host a.1).ap a.2.1 (One.bits W)
      | none => fun _ => zero) x = e
    rw [hacs]
    by_cases hp : s % 2 = 0
    · simp only [hp, ↓reduceIte] at hx this ⊢
      rw [← hostPt_mle L.nv (L.host a.1).ah (One.bits W)
        (by simp only [PHost.n] at hl1; simp only [List.length_drop, PHost.ah]; omega)
        (by simp [groupOf] at hx; simp [hx, PHost.ah, AHost.stride]; have := hv.st6 _ hk; omega)]
      exact this
    · simp only [hp, ↓reduceIte] at hx this ⊢
      rw [← hostPt_mle L.nv (L.host a.1).ap (One.bits W) hl1 (by simp [groupOf] at hx; simp [hx, PHost.ap, AHost.stride])]
      exact this
  let vals : Nat → List R := fun s => ((flat G)[s]?.map fun g => g.cl.map fun c => c.v.eval (wire zero env)).getD []
  have hv' : ∀ s g, (flat G)[s]? = some g → ClaimVals env g.cl (vals s) := by
    intro s g hs
    obtain ⟨a, hacs, hg⟩ := hseg s g hs
    show ClaimVals env g.cl (((flat G)[s]?.map _).getD [])
    rw [hs]
    refine group_claimVals L ((shape L).τb z) r env a.1 a.2.1 a.2.2 (hacc.lens a (List.mem_of_getElem? hacs)).2 g ?_
    by_cases hp : s % 2 = 0 <;> simp [hp] at hg <;> simp [hg]
  obtain ⟨a, ha, hb⟩ := hbad
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
  have hqa : acc[q]? = some acc[q] := List.getElem?_eq_getElem hq
  obtain ⟨hl1, hl2⟩ := hacc.lens _ ha
  have hk := hK _ ha
  have hN := sharedN_full (R := R) L ((shape L).τb z) r acc hacc.idx
  have hcl1 : (groupOf L ((shape L).τb z) r acc[q].1 acc[q].2.1 acc[q].2.2).1.cl.length = 1 + L.C := by
    simp [groupOf]; omega
  have hcl2 : (groupOf L ((shape L).τb z) r acc[q].1 acc[q].2.1 acc[q].2.2).2.cl.length = 2 * L.d := by
    simp only [groupOf]; exact length_flatMap_pair _ _ _
  rw [← hN.1]
  rcases hb with hb | hb
  · have hg₀ : (flat G)[2 * q]? = some (groupOf L ((shape L).τb z) r acc[q].1 acc[q].2.1 acc[q].2.2).1 := by
      rw [flat_getElem?]; simp [G, hqa, Nat.mul_div_cancel_left q (by decide : 0 < 2)]
    have hF : F (2 * q) = hostTab L.nv (L.host acc[q].1).ah (acc[q].2.1.drop (L.host acc[q].1).pv) (One.bits W) := by
      show (match acc[2 * q / 2]? with
        | some a => if 2 * q % 2 = 0 then hostTab L.nv (L.host a.1).ah (a.2.1.drop (L.host a.1).pv) (One.bits W)
          else hostTab L.nv (L.host a.1).ap a.2.1 (One.bits W)
        | none => fun _ => zero) = _
      rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), hqa]
      simp
    have hB := Bound.shared (Q := Q) (msg := msg) h2 hS node h0 h1 hnd G F hQ' hv' (2 * q) _ hg₀ (by
      show (((flat G)[2 * q]?.map _).getD []) ≠ _
      rw [hg₀, Option.map_some, Option.getD_some, host_cvals, hF]
      show _ ≠ List.map _ _
      rw [show (groupOf L ((shape L).τb z) r acc[q].1 acc[q].2.1 acc[q].2.2).1.f = (L.host acc[q].1).st from rfl,
        host_truths L W z r hz _ hk hv _ hl1]
      exact hb) i dr
    refine Bound.mono hB ?_
    rw [hcl1, hN.2]; unfold shX; omega
  · have hg₀ : (flat G)[2 * q + 1]? = some (groupOf L ((shape L).τb z) r acc[q].1 acc[q].2.1 acc[q].2.2).2 := by
      rw [flat_getElem?]
      simp [G, hqa, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]
    have hF : F (2 * q + 1) = hostTab L.nv (L.host acc[q].1).ap acc[q].2.1 (One.bits W) := by
      show (match acc[(2 * q + 1) / 2]? with
        | some a => if (2 * q + 1) % 2 = 0 then hostTab L.nv (L.host a.1).ah (a.2.1.drop (L.host a.1).pv) (One.bits W)
          else hostTab L.nv (L.host a.1).ap a.2.1 (One.bits W)
        | none => fun _ => zero) = _
      rw [show (2 * q + 1) / 2 = q by omega, hqa]
      simp
    have hB := Bound.shared (Q := Q) (msg := msg) h2 hS node h0 h1 hnd G F hQ' hv' (2 * q + 1) _ hg₀ (by
      show (((flat G)[2 * q + 1]?.map _).getD []) ≠ _
      rw [hg₀, Option.map_some, Option.getD_some, ptr_cvals, hF]
      show _ ≠ List.map _ _
      rw [show (groupOf L ((shape L).τb z) r acc[q].1 acc[q].2.1 acc[q].2.2).2.f = 6 from rfl,
        ptr_truths L W _ r hr _ hv _ hl1]
      exact hb) i dr
    refine Bound.mono hB ?_
    rw [hcl2, hN.2]; unfold shX; omega

end Tail

#assert_std_axioms count_perm tuples_nodup zip3_unzip3 unzip3_zip3 count_toTab gather_truth chunk_point host_truths
  ptr_point ptr_truths prodChain_bound ohChain_bound sharedN_full shared_bad

end PanZk.Zkvm.HiddenPointer
