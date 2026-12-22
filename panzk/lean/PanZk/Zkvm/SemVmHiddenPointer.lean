-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenAligned
import PanZk.Zkvm.SemVmHiddenPointerTables
import Dsig.Crypto.HiddenShared
import PanZk.Zkvm.SemVmLinkChecks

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

`entry_eval` takes the parts in their placement (the same linear form); `eq` evaluations are
computed as the extensions they equal; a gather's weight is written as the sum of its ports' point
weights (the table `Gather::add_to` writes).

## What is proved

The committed table is the bit table of 64-bit words `W` (`One.bits W`), and a returned claim is
judged against its extension (`hQ`). `tabLink L W` is the link those words hold.

* `pointer_bound`: if an enabled port of a real lane holds a tuple other than the entry that every
  one-hot reading of its pointer chunks names, `pointerProg` is accepted, on any strategy, on at
  most `PLay.X / |S|` of its `PLay.coins` coins. When every chunk is one-hot the lookup defect over
  rows is nonzero except on few bind coins (`rows_lookup_rejects`, `count_toTab`) and the index sum
  misses the hosts' `R_k` (`index_defect`); otherwise a mirror sum is nonzero except on few bind coins
  and index points together (`PLink.Ok_rejects`, `count_joint`, `Bound.joint`). Either way some
  value is false: the index final, `access` or a part's column (`index_tail`, `mle_mTab`,
  `partsProg_bad`), a share (`shares_bound`, `lam_bound`), a row claim (`hosts_bound`,
  `row_final_true`) or a row value (`shared_bad`, `Dsig.Crypto.HiddenRun.Bound.shared`).
* `pointer_checked`: a SemVM `Link` checked by a run that is `pointerProg` on a layout whose words
  hold the link (`PtrHolds`, `PtrRun`) satisfies `Checked`; `exec_checked`, `arena_checked`,
  `hash_checked` are the `exec`, `arena` and `hash` fields of `SemVmLinks.LinkRuns`.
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

/-- `toTab` and `fromTab` are inverse bijections of the coin tuples. -/
theorem toTab_bij (S : List R) (p d : Nat) (ns : List Nat) :
    (∀ z ∈ tuples S (p + (ns.map fun n => n + 1 + d).sum), toTab p d ns z ∈ tuples S (p + (ns.map fun n => n + 1 + d).sum)) ∧
    (∀ t ∈ tuples S (p + (ns.map fun n => n + 1 + d).sum), fromTab p d ns t ∈ tuples S (p + (ns.map fun n => n + 1 + d).sum)) ∧
    (∀ z ∈ tuples S (p + (ns.map fun n => n + 1 + d).sum), fromTab p d ns (toTab p d ns z) = z) ∧
    (∀ t ∈ tuples S (p + (ns.map fun n => n + 1 + d).sum), toTab p d ns (fromTab p d ns t) = t) := by
  have hsum := map_sum_eq d ns
  refine ⟨fun z hz => ?_, fun t ht => ?_, fun z hz => ?_, fun t ht => ?_⟩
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

/-- **The tables' order of the bind coins is a reordering of Rust's**: a count over the coins in
one order is the count over the other. -/
theorem count_toTab [DecidableEq R] (S : List R) (hS : S.Nodup) (p d : Nat) (ns : List Nat) (A : List R → Bool) :
    ((tuples S (p + (ns.map fun n => n + 1 + d).sum)).filter fun z => A (toTab p d ns z)).length
      = ((tuples S (p + (ns.map fun n => n + 1 + d).sum)).filter A).length :=
  have h := toTab_bij S p d ns
  count_perm S hS _ (toTab p d ns) (fromTab p d ns) h.1 h.2.1 h.2.2.1 h.2.2.2 A

theorem take_drop_mem {S : List R} {a b : Nat} {u : List R} (h : u ∈ tuples S (a + b)) :
    u.take a ∈ tuples S a ∧ u.drop a ∈ tuples S b := by
  obtain ⟨hl, hm⟩ := (mem_tuples_iff' S _ u).mp h
  exact ⟨(mem_tuples_iff' S _ _).mpr ⟨by simp; omega, fun x hx => hm x (List.mem_of_mem_take hx)⟩,
    (mem_tuples_iff' S _ _).mpr ⟨by simp; omega, fun x hx => hm x (List.mem_of_mem_drop hx)⟩⟩

theorem append_mem {S : List R} {a b : Nat} {u v : List R} (hu : u ∈ tuples S a) (hv : v ∈ tuples S b) :
    u ++ v ∈ tuples S (a + b) := by
  obtain ⟨h1, h2⟩ := (mem_tuples_iff' S _ u).mp hu
  obtain ⟨h3, h4⟩ := (mem_tuples_iff' S _ v).mp hv
  exact (mem_tuples_iff' S _ _).mpr ⟨by simp [h1, h3], fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · exact h4 x hx⟩

/-- **The bind coins in Rust's order, then the index point**, against the index point then the bind
coins in the tables' order (`PLink.Ok_rejects`). -/
theorem count_joint [DecidableEq R] (S : List R) (hS : S.Nodup) (p d : Nat) (ns : List Nat) (w : Nat) (B : List R → Bool) :
    ((tuples S ((p + (ns.map fun n => n + 1 + d).sum) + w)).filter fun u =>
        B (u.drop (p + (ns.map fun n => n + 1 + d).sum) ++ toTab p d ns (u.take (p + (ns.map fun n => n + 1 + d).sum)))).length
      = ((tuples S (w + (p + (ns.map fun n => n + 1 + d).sum))).filter B).length := by
  generalize hN : p + (ns.map fun n => n + 1 + d).sum = N
  have hb := toTab_bij S p d ns
  rw [hN] at hb
  obtain ⟨b1, b2, b3, b4⟩ := hb
  rw [Nat.add_comm w N]
  refine count_perm S hS _ (fun u => u.drop N ++ toTab p d ns (u.take N)) (fun v => fromTab p d ns (v.drop w) ++ v.take w)
    (fun u hu => ?_) (fun v hv => ?_) (fun u hu => ?_) (fun v hv => ?_) B
  · obtain ⟨h1, h2⟩ := take_drop_mem hu
    rw [Nat.add_comm]; exact append_mem h2 (b1 _ h1)
  · rw [Nat.add_comm] at hv
    obtain ⟨h1, h2⟩ := take_drop_mem hv
    exact append_mem (b2 _ h2) h1
  · obtain ⟨h1, h2⟩ := take_drop_mem hu
    have hl := tuples_length S w _ h2
    show fromTab p d ns ((u.drop N ++ toTab p d ns (u.take N)).drop w) ++ (u.drop N ++ toTab p d ns (u.take N)).take w = u
    rw [List.drop_left' hl, List.take_left' hl, b3 _ h1, List.take_append_drop]
  · rw [Nat.add_comm] at hv
    obtain ⟨h1, h2⟩ := take_drop_mem hv
    have hl := tuples_length S N _ (b2 _ h2)
    show (fromTab p d ns (v.drop w) ++ v.take w).drop N ++ toTab p d ns ((fromTab p d ns (v.drop w) ++ v.take w).take N) = v
    rw [List.drop_left' hl, List.take_left' hl, b4 _ h2, List.take_append_drop]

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

/-- The parts' terms of `entry_eval`, over the placement `(k, first_k)`: `Σ_k sel_k(r) Σ_c γ_c t_kc`. -/
def partsForm (γ r : List R) (n0 : Nat) : List (Nat × Nat) → Lin R
  | [] => Lin.const zero
  | (k, f) :: pl => ((Lin.sum (fun c => (Lin.at' (n0 + (k * L.nc + c))).smul (γ.getD c zero)) L.nc).smul
      (eqAtIndexRs (r.drop (L.part k).wk) (f / 2 ^ (L.part k).wk))).plus (partsForm γ r n0 pl)

/-- `entry_eval` on the wires of `t_vals` from `n0` (`part_selectors` and the columns' `γ`, the parts
taken in their placement; for an indexed target `γ_nc Σ_{b < w} eq(τ_b, b) r_b`). -/
def entryForm (τb γ r : List R) (n0 : Nat) : Lin R :=
  (partsForm L γ r n0 L.place).plus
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

omit [DecidableEq R] in
theorem prod_fold (g : Nat → R) (cw : Nat) : ∀ d, 0 < d →
    (((List.range (d - 1)).map (cw + 1 + ·)).foldl (fun b w => CommRingOps.mul b (g w)) (g cw))
      = (List.range d).foldl (fun a i => CommRingOps.mul a (g (cw + i))) one
  | d + 1, _ => by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.add_sub_cancel, List.foldl_map, one_mul,
      Nat.add_zero]
    exact One.foldl_congr' _ _ _ _ fun acc i _ => by rw [show cw + 1 + i = cw + (i + 1) by omega]

/-- **The row final with true values** ends at the row sum-check's last value. -/
theorem row_final_true (h2 : Char2 R) (z r ρ : List R) (lam lam2 : R) (k : Nat) (c' en : R) (co ch mi : Nat → R)
    (hen : en = mle ((tabLink L W).enR k) ρ) (hco : ∀ c, c < L.C → co c = mle ((tabLink L W).coR z k c) ρ)
    (hch : ∀ i, i < L.d → ch i = mle ((tabLink L W).chE r k i) ρ)
    (hmi : ∀ i, i < L.d → mi i = mle ((tabLink L W).miE r k i) ρ)
    (h0 : add c' (CommRingOps.mul (mle (eqTab ((tabLink L W).τ z k)) ρ)
      (add (CommRingOps.mul ((tabLink L W).μ z k) (CommRingOps.mul en (add ((List.range L.d).foldl
          (fun a i => CommRingOps.mul a (ch i)) one)
          (CommRingOps.mul lam2 (sumTo (fun c => CommRingOps.mul (((tabLink L W).γ z).getD c zero) (co c)) L.C)))))
        (CommRingOps.mul lam (add zero (sumTo (fun t => CommRingOps.mul (((tabLink L W).α z k).getD (0 + t) zero)
          (CommRingOps.mul (ch (0 + t)) (mi (0 + t)))) L.d))))) = zero) :
    c' = evalMle ((tabLink L W).rowT z r lam lam2 k) ρ := by
  have e1 : (List.range L.d).foldl (fun a i => CommRingOps.mul a (ch i)) one
      = (List.range L.d).foldl (fun a i => CommRingOps.mul a (mle ((tabLink L W).chE r k i) ρ)) one :=
    One.foldl_congr' _ _ _ _ fun acc i hi => by rw [hch i (List.mem_range.mp hi)]
  have e2 : sumTo (fun c => CommRingOps.mul (((tabLink L W).γ z).getD c zero) (co c)) L.C
      = sumTo (fun c => CommRingOps.mul (((tabLink L W).γ z).getD c zero) (mle ((tabLink L W).coR z k c) ρ)) L.C :=
    sumTo_congr _ fun c hc => by rw [hco c hc]
  have e3 : sumTo (fun t => CommRingOps.mul (((tabLink L W).α z k).getD (0 + t) zero) (CommRingOps.mul (ch (0 + t)) (mi (0 + t)))) L.d
      = sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((tabLink L W).α z k).getD i zero) (mle ((tabLink L W).chE r k i) ρ))
          (mle ((tabLink L W).miE r k i) ρ)) L.d :=
    sumTo_congr _ fun t ht => by rw [Nat.zero_add, hch t ht, hmi t ht, mul_assoc]
  rw [e1, e2, e3, hen] at h0
  rw [PLink.rowT_end]
  unfold rowSummandModel
  have hc : c' = add (add c' (CommRingOps.mul (mle (eqTab ((tabLink L W).τ z k)) ρ) (add (CommRingOps.mul ((tabLink L W).μ z k)
      (CommRingOps.mul (mle ((tabLink L W).enR k) ρ) (add ((List.range L.d).foldl (fun a i =>
        CommRingOps.mul a (mle ((tabLink L W).chE r k i) ρ)) one) (CommRingOps.mul lam2 (sumTo (fun c =>
          CommRingOps.mul (((tabLink L W).γ z).getD c zero) (mle ((tabLink L W).coR z k c) ρ)) L.C)))))
      (CommRingOps.mul lam (add zero (sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((tabLink L W).α z k).getD i zero)
        (mle ((tabLink L W).chE r k i) ρ)) (mle ((tabLink L W).miE r k i) ρ)) L.d))))))
      (CommRingOps.mul (mle (eqTab ((tabLink L W).τ z k)) ρ) (add (CommRingOps.mul ((tabLink L W).μ z k)
      (CommRingOps.mul (mle ((tabLink L W).enR k) ρ) (add ((List.range L.d).foldl (fun a i =>
        CommRingOps.mul a (mle ((tabLink L W).chE r k i) ρ)) one) (CommRingOps.mul lam2 (sumTo (fun c =>
          CommRingOps.mul (((tabLink L W).γ z).getD c zero) (mle ((tabLink L W).coR z k c) ρ)) L.C)))))
      (CommRingOps.mul lam (add zero (sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((tabLink L W).α z k).getD i zero)
        (mle ((tabLink L W).chE r k i) ρ)) (mle ((tabLink L W).miE r k i) ρ)) L.d))))) := by
    rw [add_assoc, add_self_char2 h2, add_zero]
  rw [hc, h0, zero_add]
  field_alg

/-- Host `k₀`'s row claim is false: its target on its shares is not its row sum. -/
def BadRow (z r : List R) (lam lam2 : R) (nb : Nat) (env : List R) (k₀ : Nat) : Prop :=
  (tabLink L W).target z r lam lam2 (env.getD (nb + 2 * k₀) zero) (env.getD (nb + 2 * k₀ + 1) zero) k₀
    ≠ cubeSum ((tabLink L W).rowT z r lam lam2 k₀) (L.host k₀).n

omit [DecidableEq R] in
theorem hostVals_ext (env e : List R) (base : Nat) (h : base + (1 + L.C + 2 * L.d) ≤ env.length) :
    hostVals L (env ++ e) base = hostVals L env base ∧ ptrVals L (env ++ e) base = ptrVals L env base := by
  constructor
  · unfold hostVals
    rw [getD_append_lt' (by omega)]
    congr 1
    exact List.map_congr_left fun c hc => getD_append_lt' (by rw [List.mem_range] at hc; omega)
  · unfold ptrVals
    unfold List.flatMap
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [getD_append_lt' (by omega), getD_append_lt' (by omega)]

omit [DecidableEq R] in
theorem flatMap_pair_eq {β : Type} (a b a' b' : Nat → β) : ∀ d,
    ((List.range d).flatMap fun i => [a i, b i]) = ((List.range d).flatMap fun i => [a' i, b' i]) →
      ∀ i, i < d → a i = a' i ∧ b i = b' i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append] at h
    have hl : ((List.range d).flatMap fun i => [a i, b i]).length = ((List.range d).flatMap fun i => [a' i, b' i]).length := by
      rw [length_flatMap_pair, length_flatMap_pair]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    by_cases hid : i = d
    · subst hid
      simp at h2
      exact h2
    · exact flatMap_pair_eq a b a' b' d h1 i (by omega)

/-- **The row side.** If some host from `k` on has a false row claim, or some host before it has a
false row value, the hosts from `k` on and the shared batch are accepted on at most
`(D · rows + shX) / |S|` of their coins. -/
theorem hosts_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (lam lam2 : R) (nb : Nat) :
    ∀ (j k : Nat) (env : List R) (acc : List (Nat × List R × Nat)) (i : Nat) (dr : List R),
      j + k = L.K → nb + 2 * L.K ≤ env.length → AccOk L acc k env →
      ((∃ k₀, k ≤ k₀ ∧ k₀ < L.K ∧ BadRow L W z r lam lam2 nb env k₀) ∨ BadAcc L W z r env acc) →
      Bound Q msg S (hostsProg L node z r lam lam2 nb j k env.length acc) i dr env
        (rowsN L j k + shN (R := R) L) (L.D * rowsN L j k + shX (R := R) L)
  | 0, k, env, acc, i, dr, hjk, _, hacc, hbad => by
    have hk : k = L.K := by omega
    subst hk
    have hb : BadAcc L W z r env acc := hbad.resolve_left fun ⟨k₀, h1', h2', _⟩ => by omega
    have := shared_bad (msg := msg) L W h2 hS node h0 h1 hnd hQ hv z r hz hr acc env hacc hb i dr
    simpa [hostsProg, rowsN] using this
  | j + 1, k, env, acc, i, dr, hjk, hnb, hacc, hbad => by
    have hk : k < L.K := by omega
    have hD : 0 < L.D := by unfold PLay.D; omega
    let live := sumTo (eqTab (((shape L).τ z k).take (L.host k).pv)) (L.host k).P
    let ohc := sumTo (fun i => CommRingOps.mul (((shape L).α z k).getD i zero) (piW (slR L r i))) L.d
    have htv : Val env (targetForm L ((shape L).τ z k) ((shape L).α z k) r lam lam2 (L.host k) (nb + 2 * k))
        ((tabLink L W).target z r lam lam2 (env.getD (nb + 2 * k) zero) (env.getD (nb + 2 * k + 1) zero) k) := by
      have hval := ((Val.at (env := env) (i := nb + 2 * k) (by omega)).plus
        ((Val.at (env := env) (i := nb + 2 * k + 1) (by omega)).smul lam2)).plus
        (Val.const env (CommRingOps.mul lam (CommRingOps.mul live ohc)))
      have e : (tabLink L W).target z r lam lam2 (env.getD (nb + 2 * k) zero) (env.getD (nb + 2 * k + 1) zero) k
          = add (add (env.getD (nb + 2 * k) zero) (CommRingOps.mul lam2 (env.getD (nb + 2 * k + 1) zero)))
            (CommRingOps.mul lam (CommRingOps.mul live ohc)) := by
        show add _ (CommRingOps.mul (CommRingOps.mul lam live) ohc) = _
        rw [mul_assoc]
      rw [e]; exact hval
    let K : Nat → List R → Lin R → VProg R (List R) := fun nw' pt red =>
      recvs (1 + L.C + 2 * L.d) (
        prodChain (Lin.at' (nw' + 1 + L.C)) ((List.range (L.d - 1)).map (nw' + 1 + L.C + 1 + ·))
          (nw' + (1 + L.C + 2 * L.d)) fun prod n1 =>
        ohChain ((shape L).α z k) (nw' + 1 + L.C) (nw' + 1 + L.C + L.d) (Lin.const zero) L.d 0 n1 fun oh n2 =>
        .mul (Lin.at' nw')
          (prod.plus ((Lin.sum (fun c => (Lin.at' (nw' + 1 + c)).smul (((shape L).γ z).getD c zero)) L.C).smul lam2))
          (.check (red.plus ((((Lin.at' n2).smul ((shape L).μ z k)).plus (oh.smul lam)).smul
              (mle (eqTab ((shape L).τ z k)) pt)))
            (hostsProg L node z r lam lam2 nb j (k + 1) (n2 + 1) (acc ++ [(k, pt, nw')]))))
    have hcont : ∀ ρ ∈ tuples S (L.host k).n, ∀ (ext : List R) (f' : Lin R) (c' : R),
        ext.length = L.D * (L.host k).n → Val (env ++ ext) f' c' →
        (c' ≠ evalMle ((tabLink L W).rowT z r lam lam2 k) ρ ∨
          ((∃ k₀, k + 1 ≤ k₀ ∧ k₀ < L.K ∧ BadRow L W z r lam lam2 nb env k₀) ∨ BadAcc L W z r env acc)) →
        Bound Q msg S (K (env ++ ext).length ρ f') (i + L.D * (L.host k).n) (dr ++ ρ) (env ++ ext)
          (rowsN L j (k + 1) + shN (R := R) L) (L.D * rowsN L j (k + 1) + shX (R := R) L) := by
      intro ρ hρ ext f' c' hl hf' hcase
      have hρl : ρ.length = (L.host k).n := tuples_length S _ ρ hρ
      refine Bound.recvs (s := 1 + L.C + 2 * L.d) ?_
      generalize hms : (List.range (1 + L.C + 2 * L.d)).map (fun t => msg (i + L.D * (L.host k).n + t) (dr ++ ρ)) = ms
      have hmsl : ms.length = 1 + L.C + 2 * L.d := by rw [← hms]; simp
      have hl1 : (env ++ ext).length = env.length + ext.length := List.length_append
      have hl2 : (env ++ ext ++ ms).length = (env ++ ext).length + (1 + L.C + 2 * L.d) := by simp [hmsl]; omega
      show Bound Q msg S (prodChain _ _ ((env ++ ext).length + (1 + L.C + 2 * L.d)) _) _ _ (env ++ ext ++ ms) _ _
      rw [← hl2]
      have hd0 := hv.chunks
      refine prodChain_bound (fun w => (env ++ ext ++ ms).getD w zero) _ _ _ (env ++ ext ++ ms) (Val.at (by omega))
        (fun w hw => ⟨by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          rw [List.mem_range] at ht; omega, rfl⟩) fun e f hf => ?_
      refine ohChain_bound ((shape L).α z k) ((env ++ ext).length + 1 + L.C) ((env ++ ext).length + 1 + L.C + L.d)
        (fun t => (env ++ ext ++ ms).getD ((env ++ ext).length + 1 + L.C + t) zero)
        (fun t => (env ++ ext ++ ms).getD ((env ++ ext).length + 1 + L.C + L.d + t) zero) L.d 0 (Lin.const zero) zero
        (env ++ ext ++ ms ++ e) (Val.const _ _) (fun t ht => ⟨by simp; omega, by simp; omega,
          getD_append_lt' (by omega), getD_append_lt' (by omega)⟩) fun e' f'' hf'' => ?_
      refine Bound.mul ?_
      have hen := (((Val.at (env := env ++ ext ++ ms) (i := (env ++ ext).length) (by omega)).ext e).ext e').here
      have hvs : Val (env ++ ext ++ ms ++ e ++ e')
          (Lin.sum (fun c => (Lin.at' ((env ++ ext).length + 1 + c)).smul (((shape L).γ z).getD c zero)) L.C)
          (sumTo (fun c => CommRingOps.mul (((shape L).γ z).getD c zero)
            ((env ++ ext ++ ms).getD ((env ++ ext).length + 1 + c) zero)) L.C) :=
        Val.sum L.C fun c hc => ((((Val.at (env := env ++ ext ++ ms) (i := (env ++ ext).length + 1 + c) (by omega)).ext e).ext
          e').smul _)
      rw [hen, ((hf.ext e').plus (hvs.smul lam2)).here]
      refine Bound.check fun hc0 => ?_
      generalize hx : CommRingOps.mul ((env ++ ext ++ ms).getD (env ++ ext).length zero) (add
        ((List.map ((env ++ ext).length + 1 + L.C + 1 + ·) (List.range (L.d - 1))).foldl
          (fun b w => CommRingOps.mul b ((env ++ ext ++ ms).getD w zero))
          ((env ++ ext ++ ms).getD ((env ++ ext).length + 1 + L.C) zero))
        (CommRingOps.mul lam2 (sumTo (fun c => CommRingOps.mul (((shape L).γ z).getD c zero)
          ((env ++ ext ++ ms).getD ((env ++ ext).length + 1 + c) zero)) L.C))) = x at hc0 ⊢
      have hchk := (((((hf'.ext ms).ext e).ext e').ext [x]).plus (((((val_last (env ++ ext ++ ms ++ e ++ e') x).smul
        ((shape L).μ z k)).plus ((hf''.ext [x]).smul lam)).smul (mle (eqTab ((shape L).τ z k)) ρ))))
      rw [hchk.here] at hc0
      have hl5 : (env ++ ext ++ ms ++ e ++ e' ++ [x]).length = (env ++ ext ++ ms ++ e ++ e').length + 1 := by simp; omega
      rw [← hl5]
      have hsplit : env ++ ext ++ ms ++ e ++ e' ++ [x] = env ++ (ext ++ ms ++ e ++ e' ++ [x]) := by simp
      have hsplit2 : env ++ ext ++ ms ++ e ++ e' ++ [x] = (env ++ ext ++ ms) ++ (e ++ e' ++ [x]) := by simp
      have hlen5 : (env ++ ext ++ ms).length ≤ (env ++ ext ++ ms ++ e ++ e' ++ [x]).length := by simp
      refine hosts_bound h2 hS node h0 h1 hnd hndD hQ hv z r hz hr lam lam2 nb j (k + 1) _ _ _ _ (by omega)
        (by simp; omega) ⟨by rw [List.map_append, hacc.idx, List.range_succ]; rfl, fun a ha => ?_⟩ ?_
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨g1, g2⟩ := hacc.lens a ha
          exact ⟨g1, by simp at g2 ⊢; omega⟩
        · rw [List.mem_singleton] at ha; subst ha
          exact ⟨hρl, by simp; omega⟩
      · rcases hcase with hne | ⟨k₀, hk₀, hk₀K, hb₀⟩ | ⟨a, ha, hb⟩
        · refine Or.inr ⟨(k, ρ, (env ++ ext).length), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          have hH : hostVals L (env ++ ext ++ ms ++ e ++ e' ++ [x]) (env ++ ext).length
              = hostVals L (env ++ ext ++ ms) (env ++ ext).length := by
            rw [hsplit2]; exact (hostVals_ext L _ _ _ (by omega)).1
          have hP : ptrVals L (env ++ ext ++ ms ++ e ++ e' ++ [x]) (env ++ ext).length
              = ptrVals L (env ++ ext ++ ms) (env ++ ext).length := by
            rw [hsplit2]; exact (hostVals_ext L _ _ _ (by omega)).2
          rw [hH, hP]
          by_cases hh : hostVals L (env ++ ext ++ ms) (env ++ ext).length = hostTru L W z k ρ
          · by_cases hp : ptrVals L (env ++ ext ++ ms) (env ++ ext).length = ptrTru L W r k ρ
            · exfalso
              unfold hostVals hostTru at hh
              obtain ⟨hen', hco'⟩ := List.cons.inj hh
              have hco'' := List.map_inj_left.mp hco'
              have hcm := flatMap_pair_eq _ _ _ _ L.d hp
              rw [prod_fold _ _ L.d hd0] at hx
              subst hx
              exact hne (row_final_true L W h2 z r ρ lam lam2 k c' _ _ _ _ hen'
                (fun c hc => hco'' c (List.mem_range.mpr hc)) (fun i hi => (hcm i hi).1) (fun i hi => (hcm i hi).2) hc0)
            · exact Or.inr hp
          · exact Or.inl hh
        · refine Or.inl ⟨k₀, hk₀, hk₀K, ?_⟩
          unfold BadRow at hb₀ ⊢
          rw [hsplit, getD_append_lt' (by omega), getD_append_lt' (by omega)]
          exact hb₀
        · refine Or.inr ⟨a, List.mem_append_left _ ha, ?_⟩
          obtain ⟨-, g2⟩ := hacc.lens a ha
          rw [hsplit, (hostVals_ext L _ _ _ g2).1, (hostVals_ext L _ _ _ g2).2]
          exact hb
    show Bound Q msg S (rounds node L.D (L.host k).n env.length
      (targetForm L ((shape L).τ z k) ((shape L).α z k) r lam lam2 (L.host k) (nb + 2 * k)) [] K) i dr env _ _
    rw [show rowsN L (j + 1) k + shN (R := R) L = (L.host k).n + (rowsN L j (k + 1) + shN (R := R) L) by
        simp only [rowsN]; omega,
      show L.D * rowsN L (j + 1) k + shX (R := R) L = (L.host k).n * L.D + (L.D * rowsN L j (k + 1) + shX (R := R) L) by
        simp only [rowsN, Nat.mul_add]; rw [Nat.mul_comm L.D]; omega]
    rcases hbad with ⟨k₀, hk₀, hk₀K, hb₀⟩ | hb
    · by_cases hkk : k₀ = k
      · subst hkk
        exact Bound.rounds (Q := Q) (msg := msg) h2 hS node h0 h1 (deg := L.D) (v := (L.host k₀).n) hD hndD htv
          ((tabLink L W).rowT z r lam lam2 k₀) ((tabLink L W).rowT_valid z r lam lam2 k₀)
          ((tabLink L W).rowT_deg z r lam lam2 k₀) hb₀
          fun ρ hρ ext f' c' hl hf' hne => hcont ρ hρ ext f' c' hl hf' (Or.inl hne)
      · exact Bound.mono (Bound.rounds_any (Q := Q) (msg := msg) h2 node (deg := L.D) (v := (L.host k).n) hD htv
          fun ρ hρ ext f' c' hl hf' => hcont ρ hρ ext f' c' hl hf' (Or.inr (Or.inl ⟨k₀, by omega, hk₀K, hb₀⟩)))
          (Nat.le_add_left _ _)
    · exact Bound.mono (Bound.rounds_any (Q := Q) (msg := msg) h2 node (deg := L.D) (v := (L.host k).n) hD htv
          fun ρ hρ ext f' c' hl hf' => hcont ρ hρ ext f' c' hl hf' (Or.inr (Or.inr hb)))
          (Nat.le_add_left _ _)

end Tail

/-! ## 9. The shares and `λ, λ2` -/

section Shares

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}
variable (L : PLay) (W : Nat → Nat)

theorem tabLink_valid (hv : L.RowValid) : (tabLink (R := R) L W).Valid := ⟨fun k hk => hv.fit k hk, hv.chunks⟩

/-- **`λ, λ2` separate a wrong share or a non-one-hot row.** -/
theorem lam_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (nb : Nat) (env : List R)
    (henv : env.length = nb + 2 * L.K) (i : Nat) (dr : List R) (k₀ : Nat) (hk₀ : k₀ < L.K)
    (hbad : env.getD (nb + 2 * k₀) zero ≠ (tabLink L W).Ak z r k₀ ∨ env.getD (nb + 2 * k₀ + 1) zero ≠ (tabLink L W).Rk z k₀ ∨
      (tabLink L W).Ok z r k₀ ≠ zero) :
    Bound Q msg S (.coin fun lam => .coin fun lam2 => hostsProg L node z r lam lam2 nb L.K 0 (nb + 2 * L.K) []) i dr env
      (2 + (rowsN L L.K 0 + shN (R := R) L)) (2 + (L.D * rowsN L L.K 0 + shX (R := R) L)) := by
  let A := (tabLink L W).Ak z r k₀
  let Rt := (tabLink L W).Rk z k₀
  let O := (tabLink L W).Ok z r k₀
  let a := env.getD (nb + 2 * k₀) zero
  let b := env.getD (nb + 2 * k₀ + 1) zero
  have hsep := lambda_separation S hS A Rt O a b (by
    rcases hbad with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  show Bound Q msg S (coins 2 fun l => hostsProg L node z r (l.getD 0 zero) (l.getD 1 zero) nb L.K 0 (nb + 2 * L.K) [])
    i dr env _ _
  refine Bound.coins (a := 2) (fun l => decide (rowGap A Rt O a b l = zero)) hsep fun l hl hA => ?_
  obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, l = [l0, l1] := by
    have := tuples_length S 2 l hl
    match l, this with
    | [l0, l1], _ => exact ⟨l0, l1, rfl⟩
  have hgap := (tabLink L W).row_gap (tabLink_valid L W hv) z r hz l0 l1 a b k₀ hk₀
  rw [← henv]
  refine hosts_bound L W h2 hS node h0 h1 hnd hndD hQ hv z r hz hr l0 l1 nb L.K 0 env [] i (dr ++ [l0, l1])
    (by omega) (by omega) ⟨rfl, fun _ h => by simp at h⟩ (Or.inl ⟨k₀, Nat.zero_le _, hk₀, fun he => ?_⟩)
  have : rowGap A Rt O a b [l0, l1] = zero := by
    rw [← hgap]
    show sub (cubeSum _ _) _ = zero
    rw [he]; exact LawfulCommRing.sub_self _
  simp [this] at hA

theorem sumTo_ne {f g : Nat → R} : ∀ n, sumTo f n ≠ sumTo g n → ∃ k, k < n ∧ f k ≠ g k
  | 0, h => absurd rfl h
  | n + 1, h => by
    by_cases hn : f n = g n
    · obtain ⟨k, hk, hne⟩ := sumTo_ne n fun he => h (by show add _ _ = add _ _; rw [he, hn])
      exact ⟨k, by omega, hne⟩
    · exact ⟨n, by omega, hn⟩

omit [DecidableEq R] in
theorem eq_of_add_zero (h2 : Char2 R) {a b : R} (h : add a b = zero) : a = b := by
  have : a = add (add a b) b := by rw [add_assoc, add_self_char2 h2, add_zero]
  rw [this, h, zero_add]

/-- **The shares.** If the index side's `access` is not `Σ_k A_k(r)`, or `rv` is not `Σ_k R_k`, or some
host's mirror sum is not zero, the shares, their checks, `λ, λ2` and the row side are accepted on at most
`(2 + D · rows + shX) / |S|` of their coins. -/
theorem shares_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (env : List R)
    (wa wr : Nat) (hwa : wa < env.length) (hwr : wr < env.length) (i : Nat) (dr : List R)
    (hbad : env.getD wa zero ≠ sumTo (fun k => (tabLink L W).Ak z r k) L.K ∨
      env.getD wr zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ ∃ k₀, k₀ < L.K ∧ (tabLink L W).Ok z r k₀ ≠ zero) :
    Bound Q msg S (recvs (2 * L.K) (
        .check ((Lin.sum (fun k => Lin.at' (env.length + 2 * k)) L.K).plus (Lin.at' wa))
          (.check ((Lin.sum (fun k => Lin.at' (env.length + 2 * k + 1)) L.K).plus (Lin.at' wr))
            (.coin fun lam => .coin fun lam2 =>
              hostsProg L node z r lam lam2 env.length L.K 0 (env.length + 2 * L.K) [])))) i dr env
      (2 + (rowsN L L.K 0 + shN (R := R) L)) (2 + (L.D * rowsN L L.K 0 + shX (R := R) L)) := by
  refine Bound.recvs ?_
  generalize hms : (List.range (2 * L.K)).map (fun t => msg (i + t) dr) = ms
  have hmsl : ms.length = 2 * L.K := by rw [← hms]; simp
  let E := env ++ ms
  have hsa : Val E (Lin.sum (fun k => Lin.at' (env.length + 2 * k)) L.K) (sumTo (fun k => E.getD (env.length + 2 * k) zero) L.K) :=
    Val.sum L.K fun k hk => Val.at (by simp [E, hmsl]; omega)
  have hsr : Val E (Lin.sum (fun k => Lin.at' (env.length + 2 * k + 1)) L.K)
      (sumTo (fun k => E.getD (env.length + 2 * k + 1) zero) L.K) :=
    Val.sum L.K fun k hk => Val.at (by simp [E, hmsl]; omega)
  have hva : Val E (Lin.at' wa) (env.getD wa zero) := by
    have := Val.at (env := E) (i := wa) (by simp [E]; omega)
    rwa [show E.getD wa zero = env.getD wa zero from getD_append_lt' hwa] at this
  have hvr : Val E (Lin.at' wr) (env.getD wr zero) := by
    have := Val.at (env := E) (i := wr) (by simp [E]; omega)
    rwa [show E.getD wr zero = env.getD wr zero from getD_append_lt' hwr] at this
  refine Bound.check fun hca => Bound.check fun hcr => ?_
  rw [(hsa.plus hva).here] at hca
  rw [(hsr.plus hvr).here] at hcr
  have hea := eq_of_add_zero h2 hca
  have her := eq_of_add_zero h2 hcr
  have hk : ∃ k₀, k₀ < L.K ∧ (E.getD (env.length + 2 * k₀) zero ≠ (tabLink L W).Ak z r k₀ ∨
      E.getD (env.length + 2 * k₀ + 1) zero ≠ (tabLink L W).Rk z k₀ ∨ (tabLink L W).Ok z r k₀ ≠ zero) := by
    rcases hbad with h | h | ⟨k₀, hk₀, h⟩
    · obtain ⟨k₀, hk₀, hne⟩ := sumTo_ne (f := fun k => E.getD (env.length + 2 * k) zero)
        (g := fun k => (tabLink L W).Ak z r k) L.K (by rw [hea]; exact h)
      exact ⟨k₀, hk₀, Or.inl hne⟩
    · obtain ⟨k₀, hk₀, hne⟩ := sumTo_ne (f := fun k => E.getD (env.length + 2 * k + 1) zero)
        (g := fun k => (tabLink L W).Rk z k) L.K (by rw [her]; exact h)
      exact ⟨k₀, hk₀, Or.inr (Or.inl hne)⟩
    · exact ⟨k₀, hk₀, Or.inr (Or.inr h)⟩
  obtain ⟨k₀, hk₀, hb⟩ := hk
  exact lam_bound L W h2 hS node h0 h1 hnd hndD hQ hv z r hz hr env.length E (by simp [E, hmsl]) _ _ k₀ hk₀ hb

end Shares

/-! ## 10. The parts' claim batches -/

section Parts

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}
variable (L : PLay) (W : Nat → Nat)

/-- The coins of the parts' batches from the `j`-th last on. -/
def partsN : Nat → Nat
  | 0 => 0
  | j + 1 => 1 + ((L.part (L.parts.length - (j + 1))).free + partsN j)

/-- A bound on any one part's batch. -/
def partsX : Nat := ((List.range L.parts.length).map fun k => (L.nc - 1) + (L.part k).free * 2).sum

omit [DecidableEq R] in
theorem partClaims_vals (τb : List R) (n0 k : Nat) (env : List R) (hk : k < L.parts.length)
    (h : n0 + nt L ≤ env.length) :
    ClaimVals env (partClaims L τb n0 k) ((List.range L.nc).map fun c => env.getD (n0 + (k * L.nc + c)) zero) := by
  have hkn : (k + 1) * L.nc ≤ nt L := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at hkn
  exact ClaimVals.map _ _ _ fun c hc => Val.at (by rw [List.mem_range] at hc; unfold nt at *; omega)

/-- The parts' batches pass their continuation's bound on. -/
theorem partsProg_any (h2 : Char2 R) (node : Nat → R) (τb r : List R) (n0 : Nat) (env0 : List R)
    {cont : Nat → VProg R (List R)} {N Y : Nat}
    (hk : ∀ i' dr' ext, Bound Q msg S (cont (env0 ++ ext).length) i' dr' (env0 ++ ext) N Y) :
    ∀ (j i : Nat) (dr ext : List R), n0 + nt L ≤ env0.length → j ≤ L.parts.length →
      Bound Q msg S (partsProg L node τb r n0 cont j (env0 ++ ext).length) i dr (env0 ++ ext) (partsN L j + N) Y
  | 0, i, dr, ext, _, _ => by simpa [partsProg, partsN] using hk i dr ext
  | j + 1, i, dr, ext, hn, hj => by
    have hb := Bound.segBatch_any (Q := Q) (msg := msg) (S := S) (i := i) (dr := dr) h2 node
      (partClaims_vals L τb n0 (L.parts.length - (j + 1)) (env0 ++ ext) (by omega) (by simp; omega))
      (N := partsN L j + N) (Y := Y)
      (k := fun nw' => partsProg L node τb r n0 cont j nw') (free := (L.part (L.parts.length - (j + 1))).free)
      (pt := tgtPt L.nv (L.part (L.parts.length - (j + 1))).ap (r.take (L.part (L.parts.length - (j + 1))).wk))
      (fun i' dr' ext' => by
        have := partsProg_any h2 node τb r n0 env0 hk j i' dr' (ext ++ ext') hn (by omega)
        simpa [List.append_assoc] using this)
    show Bound Q msg S (segBatch node _ (env0 ++ ext).length _ _ _) i dr (env0 ++ ext) (1 + (_ + partsN L j) + N) Y
    rw [show 1 + ((L.part (L.parts.length - (j + 1))).free + partsN L j) + N
      = 1 + ((L.part (L.parts.length - (j + 1))).free + (partsN L j + N)) by omega]
    exact hb

/-- What `TargetPart::fits` and the placement require of the parts. -/
structure PLay.PartsValid (L : PLay) : Prop where
  sv6 : ∀ k, k < L.parts.length → 6 ≤ (L.part k).sv
  fits : ∀ k, k < L.parts.length → (L.part k).sv + (L.part k).wk ≤ (L.part k).tv
  wkw : ∀ k, k < L.parts.length → (L.part k).wk ≤ L.w

omit [DecidableEq R] in
theorem tgtZ_length (k : Nat) (hpv : L.PartsValid) (hk : k < L.parts.length) (τb : List R) (hτ : τb.length = 6) (c : Nat) :
    (tgtZ (L.part k).wk (L.part k).ap τb c).length = (L.part k).free := by
  have := hpv.sv6 k hk; have := hpv.fits k hk
  simp [tgtZ, hτ, bitsPt, TPart.ap, TPart.free]; omega

theorem le_sum_range (f : Nat → Nat) : ∀ n k, k < n → f k ≤ ((List.range n).map f).sum
  | n + 1, k, hk => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : k = n
    · subst h; simp
    · have := le_sum_range f n k (by omega); omega

theorem le_partsX (k : Nat) (hk : k < L.parts.length) : (L.nc - 1) + (L.part k).free * 2 ≤ partsX L :=
  le_sum_range (fun k => (L.nc - 1) + (L.part k).free * 2) _ k hk

/-- **A part's batch with a false column value** bounds the parts' batches, whatever follows. -/
theorem partsProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (τb r : List R)
    (hτ : τb.length = 6) (hr : r.length = L.w) (hpv : L.PartsValid) (n0 : Nat) (env0 : List R)
    {cont : Nat → VProg R (List R)} {N : Nat} :
    ∀ (j i : Nat) (dr ext : List R), n0 + nt L ≤ env0.length → j ≤ L.parts.length → ∀ q, L.parts.length - j ≤ q →
      q < L.parts.length → (∃ c, c < L.nc ∧ env0.getD (n0 + (q * L.nc + c)) zero
        ≠ mle (tgtTab L.nv (L.part q).wk (L.part q).ap (r.take (L.part q).wk) (One.bits W)) (tgtZ (L.part q).wk (L.part q).ap τb c)) →
      Bound Q msg S (partsProg L node τb r n0 cont j (env0 ++ ext).length) i dr (env0 ++ ext) (partsN L j + N) (partsX L)
  | 0, i, dr, ext, _, _, q, hq, hqp, _ => by omega
  | j + 1, i, dr, ext, hn, hj, q, hq, hqp, ⟨c, hc, hne⟩ => by
    let k := L.parts.length - (j + 1)
    have hk : k < L.parts.length := by omega
    show Bound Q msg S (segBatch node _ (env0 ++ ext).length _ _ _) i dr (env0 ++ ext) (1 + ((L.part k).free + partsN L j) + N) _
    rw [show 1 + ((L.part k).free + partsN L j) + N = 1 + ((L.part k).free + (partsN L j + N)) by omega]
    have hvals := partClaims_vals L τb n0 k (env0 ++ ext) hk (by simp; omega)
    by_cases hqk : q = k
    · subst hqk
      have hlt : n0 + (k * L.nc + c) < env0.length := by
        have : (k + 1) * L.nc ≤ L.parts.length * L.nc := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at this; unfold nt at hn; omega
      have hsv := hpv.sv6 _ hk
      have hfit := hpv.fits _ hk
      have hwk := hpv.wkw _ hk
      refine Bound.mono (Bound.segBatch (Q := Q) (msg := msg) h2 hS node h0 h1 hnd
        (tgtTab L.nv (L.part k).wk (L.part k).ap (r.take (L.part k).wk) (One.bits W))
        (fun x hx e he => by
          rw [← tgtPt_mle L.nv (L.part k).wk (L.part k).ap (One.bits W) (by rw [List.length_take, hr]; omega)
            (by rw [hx]; show (L.part k).sv ≤ (L.part k).tv - (L.part k).wk; omega) (by rw [hx]; rfl)]
          exact hQ _ e he) hvals (by
          unfold partClaims
          rw [List.map_map]
          refine HiddenAligned.vals_ne hc ?_
          show (env0 ++ ext).getD (n0 + (k * L.nc + c)) zero ≠ sumTo (fun x => CommRingOps.mul
            (eqTab (tgtZ (L.part k).wk (L.part k).ap τb c) x) (tgtTab L.nv (L.part k).wk (L.part k).ap
              (r.take (L.part k).wk) (One.bits W) x)) (2 ^ (L.part k).free)
          rw [← tgtZ_length L k hpv hk τb hτ c, sum_eq_mul_eq_mle, getD_append_lt' hlt]
          exact hne) (partsN L j + N)) ?_
      simpa [partClaims] using le_partsX L k hk
    · refine Bound.segBatch_any h2 node hvals fun i' dr' ext' => ?_
      have := partsProg_bad (cont := cont) (N := N) h2 hS node h0 h1 hnd hQ τb r hτ hr hpv n0 env0
        j i' dr' (ext ++ ext') hn (by omega) q
        (by omega) hqp ⟨c, hc, hne⟩
      simpa [List.append_assoc] using this

end Parts

/-! ## 11. `entry_eval` on true column values is `M~(r)` -/

section Entry

variable {R : Type} [LawfulField R] (L : PLay) (W : Nat → Nat)

/-- The placement and the pointer's width agree (`entry_vars`), and the pointer fits a word. -/
structure PLay.EntryValid (L : PLay) : Prop where
  wsum : L.w = entryVarsOf L.pws
  w64 : L.w ≤ 64

theorem placeAlong_fst (ws : List Nat) : ∀ (order : List Nat) (next : Nat), (placeAlong ws order next).map (·.1) = order
  | [], _ => rfl
  | k :: ks, next => by simp only [placeAlong, List.map_cons]; rw [placeAlong_fst ws ks]

/-- The record of part `k`'s entry `u`: its columns' words. -/
def recOf (k u : Nat) : List Nat := (List.range L.nc).map fun c => W (tgtWord L.nv (L.part k).wk (L.part k).ap c u)

theorem pws_getD (k : Nat) (hk : k < L.parts.length) : L.pws.getD k 0 = (L.part k).wk := by
  simp [PLay.pws, PLay.part, List.getD_eq_getElem?_getD, hk]

/-- `Σ_{(k, f)} sel_kf(r) · t_k` over a placement, `t_k` given per part. -/
def selSum (r : List R) (t : Nat → R) : List (Nat × Nat) → R
  | [] => zero
  | (k, f) :: pl => add (mul (eqAtIndexRs (r.drop (L.part k).wk) (f / 2 ^ (L.part k).wk)) (t k)) (selSum r t pl)

/-- The value of the parts' terms of `entry_eval`. -/
theorem partsForm_val (γ r : List R) (n0 : Nat) (env : List R) (hn : n0 + nt L ≤ env.length) :
    ∀ pl : List (Nat × Nat), (∀ k f, (k, f) ∈ pl → k < L.parts.length) →
      Val env (partsForm L γ r n0 pl)
        (selSum L r (fun k => sumTo (fun c => CommRingOps.mul (γ.getD c zero) (env.getD (n0 + (k * L.nc + c)) zero)) L.nc) pl)
  | [], _ => Val.const env zero
  | (k, f) :: pl, h => by
    have hk := h k f List.mem_cons_self
    have hkn : (k + 1) * L.nc ≤ nt L := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hkn
    refine (Val.smul _ (Val.sum L.nc fun c hc => (Val.at (by omega)).smul _)).plus
      (partsForm_val γ r n0 env hn pl fun k' f' h' => h k' f' (List.mem_cons_of_mem _ h'))

/-- `mle` of the address column of an indexed target: `Σ_{b < w} eq(τ_b, b) r_b`. -/
theorem mle_compress_index (τb r : List R) (hτ : τb.length = 6) (hr : r.length ≤ 64) :
    mle (fun j => compress τb j) r = sumTo (fun b => CommRingOps.mul (eqTab τb b) (r.getD b zero)) r.length := by
  have h1 : (fun j => compress τb j) = fun j => sumTo (fun b => CommRingOps.mul (eqTab τb b) (bitVal (j.testBit b) : R)) 64 :=
    funext fun j => by
      unfold compress
      rw [← sum_eq_mul_eq_mle, hτ]
      rfl
  rw [h1, mle_sumTo]
  have h2 : ∀ b, mle (fun j => CommRingOps.mul (eqTab τb b) (bitVal (j.testBit b) : R)) r
      = CommRingOps.mul (eqTab τb b) (r.getD b zero) := fun b => by
    rw [mle_scale]
    congr 1
    by_cases hb : b < r.length
    · exact mle_testBit r b hb
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [mle_congr (w := fun _ => zero) r (fun j hj => by
        have : j.testBit b = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this]; rfl), mle_const]
  rw [sumTo_congr _ fun b _ => h2 b]
  obtain ⟨e, he⟩ : ∃ e, 64 = r.length + e := ⟨64 - r.length, by omega⟩
  rw [he, sumTo_add_len, sumTo_eq_zero e (fun b _ => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, LawfulCommRing.mul_zero]), add_zero]

theorem selSum_sum (r : List R) (g : Nat → Nat → R) (n : Nat) : ∀ pl : List (Nat × Nat),
    sumTo (fun c => selSum L r (fun k => g c k) pl) n = selSum L r (fun k => sumTo (fun c => g c k) n) pl
  | [] => sumTo_eq_zero _ fun _ _ => rfl
  | (k, f) :: pl => by
    show sumTo (fun c => add (CommRingOps.mul _ (g c k)) (selSum L r (fun k => g c k) pl)) n = add _ _
    rw [sumTo_add, selSum_sum r g n pl, sumTo_mul_left]

theorem selSum_scale (r : List R) (a : R) (t : Nat → R) : ∀ pl : List (Nat × Nat),
    CommRingOps.mul a (selSum L r t pl) = selSum L r (fun k => CommRingOps.mul a (t k)) pl
  | [] => LawfulCommRing.mul_zero a
  | (k, f) :: pl => by
    show CommRingOps.mul a (add _ (selSum L r t pl)) = add _ (selSum L r _ pl)
    rw [left_distrib, selSum_scale r a t pl]
    congr 1
    show CommRingOps.mul a (CommRingOps.mul (eqAtIndexRs (r.drop (L.part k).wk) (f / 2 ^ (L.part k).wk)) (t k))
      = CommRingOps.mul (eqAtIndexRs (r.drop (L.part k).wk) (f / 2 ^ (L.part k).wk)) (CommRingOps.mul a (t k))
    field_alg

theorem selSum_congr (r : List R) (t t' : Nat → R) : ∀ pl : List (Nat × Nat), (∀ k f, (k, f) ∈ pl → t k = t' k) →
    selSum L r t pl = selSum L r t' pl
  | [], _ => rfl
  | (k, f) :: pl, h => by
    show add _ (selSum L r t pl) = add _ (selSum L r t' pl)
    rw [h k f List.mem_cons_self, selSum_congr r t t' pl fun k' f' h' => h k' f' (List.mem_cons_of_mem _ h')]

theorem entryEvalParts_selSum (r : List R) (V : Nat → Nat → R) : ∀ pl : List (Nat × Nat),
    (∀ k f, (k, f) ∈ pl → k < L.parts.length) →
    entryEvalParts L.pws V r pl = selSum L r (fun k => mle (V k) (r.take (L.part k).wk)) pl
  | [], _ => rfl
  | (k, f) :: pl, h => by
    show add _ (entryEvalParts L.pws V r pl) = add _ (selSum L r _ pl)
    rw [pws_getD L k (h k f List.mem_cons_self),
      entryEvalParts_selSum r V pl fun k' f' h' => h k' f' (List.mem_cons_of_mem _ h')]

theorem place_keys (k f : Nat) (h : (k, f) ∈ L.place) : k < L.parts.length := by
  have := placeAlong_keys L.pws (rustOrder L.pws) 0 k f h
  rw [rust_order_mem] at this
  simpa [PLay.pws] using this

/-- A column of the entries, compressed: the placed parts' column, zero in a gap. -/
theorem compress_entryAt (τb : List R) (c : Nat) (j : Nat) :
    compress τb ((entryAt L.pws (recOf L W) L.nc L.place j).getD c 0)
      = entryTable L.pws (fun k u => compress τb ((recOf L W k u).getD c 0)) L.place j := by
  have hsound := rust_placement_sound L.pws
  have hnd : (L.place.map Prod.fst).Nodup := by
    unfold PLay.place; rw [placeAlong_fst]; exact rust_order_nodup _
  have hat := entryTable_at L.pws (fun k u => compress τb ((recOf L W k u).getD c 0)) L.place j hnd hsound.2.1
  unfold entryAt
  cases hf : L.place.find? (fun kf => decide (kf.2 ≤ j ∧ j < kf.2 + 2 ^ L.pws.getD kf.1 0)) with
  | none =>
    simp only []
    rw [show (List.replicate L.nc 0).getD c 0 = 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl, compress_zero]
    · refine (hat.2 fun k f hkf hin => ?_).symm
      have := List.find?_eq_none.mp hf (k, f) hkf
      simp only [decide_eq_true_eq] at this
      exact this hin
  | some kf =>
    obtain ⟨k, f⟩ := kf
    simp only []
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    exact (hat.1 k f hmem hp.1 hp.2).symm

theorem entryAt_length (j : Nat) : (entryAt L.pws (recOf L W) L.nc L.place j).length = L.nc := by
  unfold entryAt
  split
  · simp [recOf]
  · simp

/-- **`M~(r)`**, the compressed entries' extension at the index point: the parts' columns at their
entry points, weighted by the selectors, and the address column for an indexed target. -/
theorem mle_mTab (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (hev : L.EntryValid) :
    mle ((tabLink L W).mTab z) r = add (selSum L r (fun k => sumTo (fun c => CommRingOps.mul (((tabLink L W).γ z).getD c zero)
        (mle (fun u => compress ((tabLink L W).τb z) ((recOf L W k u).getD c 0)) (r.take (L.part k).wk))) L.nc) L.place)
      (if L.indexed then CommRingOps.mul (((tabLink L W).γ z).getD L.nc zero)
        (sumTo (fun b => CommRingOps.mul (eqTab ((tabLink L W).τb z) b) (r.getD b zero)) L.w) else zero) := by
  have hγ := (tabLink (R := R) L W).len_γ hz
  have hτ := (tabLink (R := R) L W).len_τb hz
  let τb := (tabLink (R := R) L W).τb z
  let γ := (tabLink (R := R) L W).γ z
  have hm : ∀ j, (tabLink L W).mTab z j = add (sumTo (fun c => CommRingOps.mul (γ.getD c zero)
      (compress τb ((entryAt L.pws (recOf L W) L.nc L.place j).getD c 0))) L.nc)
      (if L.indexed then CommRingOps.mul (γ.getD L.nc zero) (compress τb j) else zero) := by
    intro j
    show coord τb γ (entryAt L.pws (recOf L W) L.nc L.place j ++ if L.indexed then [j] else []) = _
    rw [PortChecks.coord_sum _ _ L.C hγ]
    have hlen := entryAt_length L W j
    unfold PLay.C
    cases hi : L.indexed
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, Nat.add_zero, add_zero]
      rfl
    · simp only [↓reduceIte]
      show add (sumTo _ L.nc) _ = _
      congr 1
      · exact sumTo_congr _ fun c hc => by
          congr 2
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      · show CommRingOps.mul (γ.getD L.nc zero) (compress τb ((entryAt L.pws (recOf L W) L.nc L.place j ++ [j]).getD L.nc 0)) = _
        congr 2
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
  rw [show (tabLink L W).mTab z = fun j => _ from funext hm, mle_add, mle_sumTo]
  have hsound := rust_placement_sound L.pws
  congr 1
  · rw [← selSum_sum]
    refine sumTo_congr _ fun c _ => ?_
    rw [mle_scale, show (fun j => compress τb ((entryAt L.pws (recOf L W) L.nc L.place j).getD c 0))
      = entryTable L.pws (fun k u => compress τb ((recOf L W k u).getD c 0)) L.place from funext (compress_entryAt L W τb c),
      mle_entryTable L.pws _ r L.place (fun k f h => ⟨hsound.1 k f h, by rw [hr, hev.wsum]; exact hsound.2.2 k f h⟩),
      entryEvalParts_selSum L r _ _ (place_keys L), selSum_scale]
  · cases hi : L.indexed
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact mle_const _ _
    · simp only [↓reduceIte]
      rw [mle_scale, mle_compress_index τb r hτ (by rw [hr]; exact hev.w64), hr]

end Entry

/-! ## 12. The index side -/

section Index

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}
variable (L : PLay) (W : Nat → Nat)

/-- The true value of part `k`'s column `c` at the index point. -/
theorem part_truth (hpv : L.PartsValid) (k : Nat) (hk : k < L.parts.length) (τb r : List R) (hτ : τb.length = 6)
    (hr : r.length = L.w) (c : Nat) (hc : c < L.nc) :
    mle (tgtTab L.nv (L.part k).wk (L.part k).ap (r.take (L.part k).wk) (One.bits W)) (tgtZ (L.part k).wk (L.part k).ap τb c)
      = mle (fun u => compress τb ((recOf L W k u).getD c 0)) (r.take (L.part k).wk) := by
  have hwk := hpv.wkw k hk
  rw [tgt_honest L.nv (L.part k).wk (L.part k).ap (One.bits W) hτ (by simp; omega) (hpv.sv6 k hk) (hpv.fits k hk) c,
    colVal_bits W τb _ hτ (fun u b => tgtIdx L.nv (L.part k).wk (L.part k).ap c u b)
      (fun u => tgtWord L.nv (L.part k).wk (L.part k).ap c u) (fun u b => tgtIdx_eq _ _ _ _ _ _)]
  refine mle_congr _ fun u _ => ?_
  simp [recOf, List.getD_eq_getElem?_getD, hc]

/-- **The index side's tail.** After the index rounds end at `c'`: if `c'` is not `access~(r) M~(r)`, or
`rv` is not `Σ_k R_k`, or some host's mirror sum is not zero, the column values, `access`, the
index final, the parts' batches and everything after are accepted on at most
`(partsX + 2 + D · rows + shX) / |S|` of their coins. -/
theorem index_tail (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid) (hpv : L.PartsValid) (hev : L.EntryValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (env : List R) (henv : 0 < env.length)
    (red : Lin R) (c' : R) (hred : Val env red c') (i : Nat) (dr : List R)
    (hbad : c' ≠ CommRingOps.mul (mle ((tabLink L W).aTab z) r) (mle ((tabLink L W).mTab z) r) ∨
      env.getD 0 zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ ∃ k₀, k₀ < L.K ∧ (tabLink L W).Ok z r k₀ ≠ zero) :
    Bound Q msg S (recvs (nt L) (.recv (
        .mul (Lin.at' (env.length + nt L)) (entryForm L ((shape L).τb z) ((shape L).γ z) r env.length)
          (.check (red.plus (Lin.at' (env.length + nt L + 1)))
            (partsProg L node ((shape L).τb z) r env.length (fun nb =>
              recvs (2 * L.K) (
                .check ((Lin.sum (fun k => Lin.at' (nb + 2 * k)) L.K).plus (Lin.at' (env.length + nt L)))
                  (.check ((Lin.sum (fun k => Lin.at' (nb + 2 * k + 1)) L.K).plus (Lin.at' 0))
                    (.coin fun lam => .coin fun lam2 =>
                      hostsProg L node z r lam lam2 nb L.K 0 (nb + 2 * L.K) []))))
              L.parts.length (env.length + nt L + 2)))))) i dr env
      (partsN L L.parts.length + (2 + (rowsN L L.K 0 + shN (R := R) L)))
      (partsX L + (2 + (L.D * rowsN L L.K 0 + shX (R := R) L))) := by
  have hτ : ((shape L).τb z : List R).length = 6 := (tabLink (R := R) L W).len_τb hz
  refine Bound.recvs ?_
  generalize hms : (List.range (nt L)).map (fun t => msg (i + t) dr) = ms
  have hmsl : ms.length = nt L := by rw [← hms]; simp
  refine Bound.recvs (s := 1) ?_
  generalize hacs : (List.range 1).map (fun t => msg (i + nt L + t) dr) = as
  obtain ⟨acc, rfl⟩ : ∃ a, as = [a] := ⟨msg (i + nt L + 0) dr, by rw [← hacs]; rfl⟩
  have hE3 : (env ++ ms ++ [acc]).length = env.length + nt L + 1 := by simp [hmsl]; omega
  have hacc : Val (env ++ ms ++ [acc]) (Lin.at' (env.length + nt L)) acc := by
    have := val_last (env ++ ms) acc
    rwa [show (env ++ ms).length = env.length + nt L by simp [hmsl]] at this
  have hM : Val (env ++ ms ++ [acc]) (entryForm L ((shape L).τb z) ((shape L).γ z) r env.length)
      (add (selSum L r (fun k => sumTo (fun c => CommRingOps.mul (((shape L).γ z).getD c zero)
        ((env ++ ms ++ [acc]).getD (env.length + (k * L.nc + c)) zero)) L.nc) L.place)
      (if L.indexed then CommRingOps.mul (((shape L).γ z).getD L.nc zero)
        (sumTo (fun b => CommRingOps.mul (eqTab ((shape L).τb z) b) (r.getD b zero)) L.w) else zero)) :=
    (partsForm_val L ((shape L).γ z) r env.length (env ++ ms ++ [acc]) (by omega) L.place (place_keys L)).plus
      (Val.const (env ++ ms ++ [acc]) _)
  refine Bound.mul ?_
  rw [hacc.here, hM.here]
  refine Bound.check fun hc0 => ?_
  generalize hMv : add (selSum L r (fun k => sumTo (fun c => CommRingOps.mul (((shape L).γ z).getD c zero)
      ((env ++ ms ++ [acc]).getD (env.length + (k * L.nc + c)) zero)) L.nc) L.place)
    (if L.indexed then CommRingOps.mul (((shape L).γ z).getD L.nc zero)
      (sumTo (fun b => CommRingOps.mul (eqTab ((shape L).τb z) b) (r.getD b zero)) L.w) else zero) = Mv at hc0 ⊢
  have hchk := ((((hred.ext ms).ext [acc]).ext [CommRingOps.mul acc Mv]).plus
    (by have := val_last (env ++ ms ++ [acc]) (CommRingOps.mul acc Mv); rwa [hE3] at this))
  rw [hchk.here] at hc0
  have hE4 : (env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]).length = env.length + nt L + 2 := by simp [hmsl]; omega
  rw [← hE4]
  let E4 := env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]
  have hsplit : ∀ ext : List R, E4 ++ ext = env ++ (ms ++ [acc] ++ [CommRingOps.mul acc Mv] ++ ext) := fun ext => by simp [E4]
  have hgacc : ∀ ext : List R, (E4 ++ ext).getD (env.length + nt L) zero = acc := fun ext => by
    simp [E4, List.getD_eq_getElem?_getD, List.getElem?_append_left, hmsl]
  have hg0 : ∀ ext : List R, (E4 ++ ext).getD 0 zero = env.getD 0 zero := fun ext => by
    rw [hsplit]; exact getD_append_lt' henv
  let cont : Nat → VProg R (List R) := fun nb => recvs (2 * L.K) (
    .check ((Lin.sum (fun k => Lin.at' (nb + 2 * k)) L.K).plus (Lin.at' (env.length + nt L)))
      (.check ((Lin.sum (fun k => Lin.at' (nb + 2 * k + 1)) L.K).plus (Lin.at' 0))
        (.coin fun lam => .coin fun lam2 => hostsProg L node z r lam lam2 nb L.K 0 (nb + 2 * L.K) [])))
  have hsh : ∀ (hb' : acc ≠ sumTo (fun k => (tabLink L W).Ak z r k) L.K ∨
      env.getD 0 zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ ∃ k₀, k₀ < L.K ∧ (tabLink L W).Ok z r k₀ ≠ zero),
      ∀ i' dr' ext, Bound Q msg S (cont (E4 ++ ext).length)
        i' dr' (E4 ++ ext) (2 + (rowsN L L.K 0 + shN (R := R) L)) (2 + (L.D * rowsN L L.K 0 + shX (R := R) L)) :=
    fun hb' i' dr' ext => shares_bound L W h2 hS node h0 h1 hnd hndD hQ hv z r hz hr (E4 ++ ext) _ 0
      (by simp [E4, hmsl] <;> omega) (by simp [E4] <;> omega) i' dr' (by rw [hgacc, hg0]; exact hb')
  have hany : ∀ (hb' : acc ≠ sumTo (fun k => (tabLink L W).Ak z r k) L.K ∨
      env.getD 0 zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ ∃ k₀, k₀ < L.K ∧ (tabLink L W).Ok z r k₀ ≠ zero),
      Bound Q msg S (partsProg L node ((shape L).τb z) r env.length cont L.parts.length E4.length) (i + nt L + 1)
      dr E4 (partsN L L.parts.length + (2 + (rowsN L L.K 0 + shN (R := R) L)))
      (partsX L + (2 + (L.D * rowsN L L.K 0 + shX (R := R) L))) := fun hb' => by
    have := partsProg_any L h2 node ((shape L).τb z) r env.length E4 (hsh hb') L.parts.length (i + nt L + 1) dr []
      (by simp [E4, hmsl] <;> omega) (Nat.le_refl _)
    rw [List.append_nil] at this
    exact Bound.mono this (Nat.le_add_left _ _)
  rcases hbad with hb | hb | hb
  · by_cases htrue : ∀ q, q < L.parts.length → ∀ c, c < L.nc →
        (env ++ ms ++ [acc]).getD (env.length + (q * L.nc + c)) zero
          = mle (tgtTab L.nv (L.part q).wk (L.part q).ap (r.take (L.part q).wk) (One.bits W))
            (tgtZ (L.part q).wk (L.part q).ap ((shape L).τb z) c)
    · refine hany (Or.inl fun he => hb ?_)
      have hMv : Mv = mle ((tabLink L W).mTab z) r := by
        rw [← hMv, mle_mTab L W z r hz hr hev]
        congr 1
        exact selSum_congr L r _ _ L.place fun k f hkf => sumTo_congr _ fun c hc => by
          rw [htrue k (place_keys L k f hkf) c hc, part_truth L W hpv k (place_keys L k f hkf) _ r hτ hr c hc]
          rfl
      rw [(tabLink (R := R) L W).mle_aTab z r hr]
      show c' = CommRingOps.mul (sumTo (fun k => (tabLink L W).Ak z r k) L.K) _
      rw [← he, ← hMv]
      exact (eq_of_add_zero h2 hc0)
    · obtain ⟨q, hq⟩ := Classical.not_forall.mp htrue
      obtain ⟨hq, hq'⟩ := Classical.not_imp.mp hq
      obtain ⟨c, hc⟩ := Classical.not_forall.mp hq'
      obtain ⟨hc, hne⟩ := Classical.not_imp.mp hc
      have := partsProg_bad (Q := Q) (msg := msg) (cont := cont) (N := 2 + (rowsN L L.K 0 + shN (R := R) L)) L W h2 hS node
        h0 h1 hnd hQ ((shape L).τb z) r hτ hr hpv env.length E4 L.parts.length (i + nt L + 1) dr []
        (by simp [E4, hmsl] <;> omega) (Nat.le_refl _) q (by omega) hq ⟨c, hc, by
          rw [show E4.getD (env.length + (q * L.nc + c)) zero = (env ++ ms ++ [acc]).getD (env.length + (q * L.nc + c)) zero by
            have : (q + 1) * L.nc ≤ L.parts.length * L.nc := Nat.mul_le_mul_right _ hq
            rw [Nat.succ_mul] at this
            exact getD_append_lt' (by simp [hmsl]; unfold nt at *; omega)]
          exact hne⟩
      rw [List.append_nil] at this
      exact Bound.mono this (Nat.le_add_right _ _)
  · exact hany (Or.inr (Or.inl hb))
  · exact hany (Or.inr (Or.inr hb))

end Index

/-! ## 13. The whole verifier -/

section Top

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}

/-- Digits within their widths are the digits of one number. -/
theorem decode_exists : ∀ (ws : List Nat) (a : Nat → Nat), (∀ i, i < ws.length → a i < 2 ^ ws.getD i 0) →
    ∃ σ, σ < 2 ^ ws.sum ∧ ∀ i, i < ws.length → σ / 2 ^ (ws.take i).sum % 2 ^ ws.getD i 0 = a i
  | [], _, _ => ⟨0, by simp, fun i hi => by simp at hi⟩
  | w :: ws, a, ha => by
    obtain ⟨σ', hσ', hd⟩ := decode_exists ws (fun i => a (i + 1)) fun i hi => by
      simpa using ha (i + 1) (by simp; omega)
    have ha0 : a 0 < 2 ^ w := by simpa using ha 0 (by simp)
    have hp := Nat.two_pow_pos w
    refine ⟨a 0 + 2 ^ w * σ', ?_, fun i hi => ?_⟩
    · rw [List.sum_cons, Nat.pow_add]
      calc a 0 + 2 ^ w * σ' < 2 ^ w + 2 ^ w * σ' := by omega
        _ = 2 ^ w * (σ' + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ 2 ^ w * 2 ^ ws.sum := Nat.mul_le_mul_left _ hσ'
    · cases i with
      | zero =>
        simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
      | succ i =>
        simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ, Nat.pow_add]
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha0, Nat.zero_add]
        exact hd i (by simp at hi; omega)

/-- **A bad event over the bind coins and the index point together.** -/
theorem Bound.joint (h2 : Char2 R) (node : Nat → R) {deg v a n X Y : Nat} (hd : 0 < deg)
    {K : List R → Nat → List R → Lin R → VProg R (List R)} (E : List R → Bool)
    (hE : ((tuples S (a + v)).filter E).length * S.length ≤ X * S.length ^ (a + v))
    (h : ∀ z ∈ tuples S a, ∀ ρ ∈ tuples S v, E (z ++ ρ) = false → ∀ ext f' c', ext.length = deg * v →
      Val ([msg 0 z] ++ ext) f' c' →
      Bound Q msg S (K z ([msg 0 z] ++ ext).length ρ f') (1 + deg * v) (z ++ ρ) ([msg 0 z] ++ ext) n Y) :
    Bound Q msg S (coins a fun z => .recv (rounds node deg v 1 (Lin.at' 0) [] (K z))) 0 [] [] (a + (v + n)) (X + Y) := by
  unfold Bound
  rw [← Nat.add_assoc]
  refine count_compose S (a + v) n X Y E _ hE fun pre hpre hEp => ?_
  obtain ⟨hl, hm⟩ := (mem_tuples_iff' S _ pre).mp hpre
  obtain ⟨z, ρ, rfl, hz, hρ⟩ : ∃ z ρ, pre = z ++ ρ ∧ z ∈ tuples S a ∧ ρ ∈ tuples S v :=
    ⟨pre.take a, pre.drop a, (List.take_append_drop _ _).symm,
      (mem_tuples_iff' S _ _).mpr ⟨by simp; omega, fun x hx => hm x (List.mem_of_mem_take hx)⟩,
      (mem_tuples_iff' S _ _).mpr ⟨by simp; omega, fun x hx => hm x (List.mem_of_mem_drop hx)⟩⟩
  have hzl : z.length = a := tuples_length S a z hz
  have hρl : ρ.length = v := tuples_length S v ρ hρ
  have hv0 : Val [msg 0 z] (Lin.at' 0) (msg 0 z) := by
    have := Val.at (env := [msg 0 z]) (i := 0) (by simp); simpa using this
  obtain ⟨ext, f', c', h1, h3, -, h6⟩ := clear_rounds Q msg h2 node deg hd (K z) 1 z ρ [] [msg 0 z] (Lin.at' 0) (msg 0 z) [] hv0
  have hB := h z hz ρ hρ hEp ext f' c' (by rw [h1, hρl]) h3
  unfold Bound at hB
  refine Nat.le_trans (Nat.le_of_eq ?_) hB
  congr 2
  refine List.filter_congr fun s _ => ?_
  rw [List.append_assoc]
  have hc := clear_coins Q msg z (fun z => VProg.recv (rounds node deg v 1 (Lin.at' 0) [] (K z))) 0 [] [] (ρ ++ s)
  rw [hzl] at hc
  rw [hc]
  show clear Q msg (rounds node deg v 1 (Lin.at' 0) [] (K z)) (0 + 1) ([] ++ z) ([] ++ [msg 0 ([] ++ z)]) (ρ ++ s) = _
  simp only [List.nil_append, Nat.zero_add]
  have e1 := h6 s
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append, List.append_nil, Nat.zero_add, hρl,
    List.length_singleton] at e1
  exact e1

variable (L : PLay) (W : Nat → Nat)

/-- The coins of the pointer link's run. -/
def PLay.coins : Nat := L.N0 + (L.w + (partsN L L.parts.length + (2 + (rowsN L L.K 0 + shN (R := R) L))))

/-- Its bound: the bind coins' and the index point's bad events, the index rounds, and the rest. -/
def PLay.X : Nat := ((6 + L.C) + (rowsN L L.K 0 + L.K)) + ((2 * L.w + (rowsN L L.K 0 + L.d)) +
  (L.w * 2 + (partsX L + (2 + (L.D * rowsN L L.K 0 + shX (R := R) L)))))

omit [LawfulField R] [DecidableEq R] in
theorem le_rowsN (k₀ : Nat) : ∀ j k, k ≤ k₀ → k₀ < k + j → (L.host k₀).n ≤ rowsN L j k
  | 0, k, h1, h2 => by omega
  | j + 1, k, h1, h2 => by
    show _ ≤ (L.host k).n + rowsN L j (k + 1)
    by_cases h : k₀ = k
    · subst h; omega
    · have := le_rowsN k₀ j (k + 1) (by omega) (by omega); omega

omit [DecidableEq R] in
theorem n0_eq : L.N0 = (tabLink (R := R) L W).N0 := by
  have hm : (L.hosts.map fun h => h.n + 1 + L.d) = (L.hosts.map (·.n)).map fun n => n + 1 + L.d := by simp [List.map_map]
  have hr : ((tabLink (R := R) L W).rv).sum = (L.hosts.map (·.n)).sum := by
    show ((List.range L.K).map fun k => (L.host k).pv + (L.host k).m).sum = _
    congr 1
    refine List.ext_getElem (by simp [PLay.K]) fun t h1 h2 => ?_
    simp [PLay.host, PHost.n, List.getD_eq_getElem?_getD, PLay.K] at h1 ⊢
    simp [h1]
  unfold PLay.N0 PLink.N0 PLink.N1
  rw [hm, map_sum_eq, hr]
  show _ = 6 + L.C + ((L.hosts.map (·.n)).sum + L.K) + L.K * L.d
  simp [PLay.K, PLay.d]; omega

/-- **The pointer link's bound.** If an enabled port `p₀` of lane `u₀` of host `k₀` of the committed
table holds a tuple other than the entry that every one-hot reading of its pointer chunks names, the
verifier is accepted, on any strategy, on at most `L.X / |S|` of its coins. -/
theorem pointer_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid) (hpv : L.PartsValid) (hev : L.EntryValid)
    (k₀ p₀ u₀ : Nat) (hk : k₀ < L.K) (hp : p₀ < (L.host k₀).P) (hu : u₀ < 2 ^ (L.host k₀).m)
    (hen : (tabLink (R := R) L W).en k₀ p₀ u₀ ≠ zero) (hlp : ((tabLink (R := R) L W).port k₀ p₀ u₀).length = L.C)
    (hle : ∀ j, ((tabLink (R := R) L W).entry j).length = L.C)
    (hwp : ∀ x ∈ (tabLink (R := R) L W).port k₀ p₀ u₀, x < 2 ^ 64)
    (hwe : ∀ j, j < 2 ^ L.w → ∀ x ∈ (tabLink (R := R) L W).entry j, x < 2 ^ 64)
    (hbad : ∀ σ₀, σ₀ < 2 ^ L.w → (∀ i, i < L.d → ∀ v, v < 2 ^ L.wd i →
        (tabLink (R := R) L W).chunk k₀ i (p₀ + 2 ^ (L.host k₀).pv * u₀) v = ind (σ₀ / 2 ^ L.sh i % 2 ^ L.wd i) v) →
      (tabLink (R := R) L W).entry σ₀ ≠ (tabLink (R := R) L W).port k₀ p₀ u₀) :
    Bound Q msg S (pointerProg L node) 0 [] [] (PLay.coins (R := R) L) (PLay.X (R := R) L) := by
  let TL := tabLink (R := R) L W
  have hN0 := n0_eq (R := R) L W
  have htb := toTab_bij S (6 + L.C) L.d (L.hosts.map (·.n))
  have hmapN : (6 + L.C) + ((L.hosts.map (·.n)).map fun n => n + 1 + L.d).sum = L.N0 := by
    simp [PLay.N0, List.map_map, Function.comp_def]
  rw [hmapN] at htb
  have hzlen : ∀ zR ∈ tuples S L.N0, (toTab (6 + L.C) L.d (L.hosts.map (·.n)) zR).length = TL.N0 := fun zR h => by
    rw [tuples_length S _ _ (htb.1 zR h), hN0]
  have hrowle := le_rowsN L k₀ L.K 0 (Nat.zero_le _) (by omega)
  have htail : ∀ (z r : List R), z.length = TL.N0 → r.length = L.w → ∀ (env : List R), 0 < env.length →
      ∀ (red : Lin R) (c' : R), Val env red c' → ∀ (i : Nat) (dr : List R),
      (c' ≠ CommRingOps.mul (mle (TL.aTab z) r) (mle (TL.mTab z) r) ∨
        env.getD 0 zero ≠ sumTo (fun k => TL.Rk z k) L.K ∨ ∃ k₀, k₀ < L.K ∧ TL.Ok z r k₀ ≠ zero) →
      Bound Q msg S (recvs (nt L) (.recv (
        .mul (Lin.at' (env.length + nt L)) (entryForm L ((shape L).τb z) ((shape L).γ z) r env.length)
          (.check (red.plus (Lin.at' (env.length + nt L + 1)))
            (partsProg L node ((shape L).τb z) r env.length (fun nb =>
              recvs (2 * L.K) (
                .check ((Lin.sum (fun k => Lin.at' (nb + 2 * k)) L.K).plus (Lin.at' (env.length + nt L)))
                  (.check ((Lin.sum (fun k => Lin.at' (nb + 2 * k + 1)) L.K).plus (Lin.at' 0))
                    (.coin fun lam => .coin fun lam2 =>
                      hostsProg L node z r lam lam2 nb L.K 0 (nb + 2 * L.K) []))))
              L.parts.length (env.length + nt L + 2)))))) i dr env
        (partsN L L.parts.length + (2 + (rowsN L L.K 0 + shN (R := R) L)))
        (partsX L + (2 + (L.D * rowsN L L.K 0 + shX (R := R) L))) :=
    fun z r hz hr env henv red c' hred i dr hb =>
      index_tail L W h2 hS node h0 h1 hnd hndD hQ hv hpv hev z r hz hr env henv red c' hred i dr hb
  by_cases hall : ∀ k, k < L.K → ∀ p, p < (L.host k).P → ∀ u, u < 2 ^ (L.host k).m → ∀ i, i < L.d →
      OneHot (TL.chunk k i (p + 2 ^ (L.host k).pv * u)) (L.wd i)
  · have hdec : ∀ k p u, k < L.K → p < (L.host k).P → u < 2 ^ (L.host k).m → ∃ σ, σ < 2 ^ L.w ∧
        ∀ i, i < L.d → ∀ v, v < 2 ^ L.wd i →
          TL.chunk k i (p + 2 ^ (L.host k).pv * u) v = ind (σ / 2 ^ L.sh i % 2 ^ L.wd i) v := by
      intro k p u hk' hp' hu'
      obtain ⟨σ, hσ, hd⟩ := decode_exists L.ws
        (fun i => if h : i < L.d then Classical.choose (hall k hk' p hp' u hu' i h) else 0)
        (fun i hi => by
          have hi' : i < L.d := hi
          simp only [dif_pos hi']; exact (Classical.choose_spec (hall k hk' p hp' u hu' i hi')).1)
      refine ⟨σ, hσ, fun i hi v hv => ?_⟩
      have := hd i hi
      simp only [dif_pos hi] at this
      show _ = ind (σ / 2 ^ (L.ws.take i).sum % 2 ^ L.ws.getD i 0) v
      rw [this]
      exact (Classical.choose_spec (hall k hk' p hp' u hu' i hi)).2 v hv
    let σ : Nat → Nat → Nat → Nat := fun k p u =>
      if h : k < L.K ∧ p < (L.host k).P ∧ u < 2 ^ (L.host k).m then Classical.choose (hdec k p u h.1 h.2.1 h.2.2) else 0
    have hσ : ∀ k p u (h : k < L.K ∧ p < (L.host k).P ∧ u < 2 ^ (L.host k).m),
        σ k p u = Classical.choose (hdec k p u h.1 h.2.1 h.2.2) := fun k p u h => dif_pos h
    have hEnc : TL.Encodes σ := fun k p u hk' hp' hu' => by
      rw [hσ k p u ⟨hk', hp', hu'⟩]
      exact Classical.choose_spec (hdec k p u hk' hp' hu')
    have hrows := rows_lookup_rejects S hS TL.K TL.pv TL.m TL.P TL.C TL.en (TL.σr σ) TL.port TL.entry k₀ p₀ u₀ hk hp
      (hv.fit k₀ hk) hu hen hlp (hle _) hwp (hwe _ (Classical.choose_spec (hdec k₀ p₀ u₀ hk hp hu)).1 |> fun h => by
        have : TL.σr σ k₀ p₀ u₀ = Classical.choose (hdec k₀ p₀ u₀ hk hp hu) := by
          show (if p₀ < (L.host k₀).P ∧ u₀ < 2 ^ (L.host k₀).m then σ k₀ p₀ u₀ else 0) = _
          rw [if_pos ⟨hp, hu⟩, hσ k₀ p₀ u₀ ⟨hk, hp, hu⟩]
        rw [this]; exact h) (by
        have hs := Classical.choose_spec (hdec k₀ p₀ u₀ hk hp hu)
        have : TL.σr σ k₀ p₀ u₀ = Classical.choose (hdec k₀ p₀ u₀ hk hp hu) := by
          show (if p₀ < (L.host k₀).P ∧ u₀ < 2 ^ (L.host k₀).m then σ k₀ p₀ u₀ else 0) = _
          rw [if_pos ⟨hp, hu⟩, hσ k₀ p₀ u₀ ⟨hk, hp, hu⟩]
        rw [this]
        exact hbad _ hs.1 hs.2)
    let P0 : List R → Bool := fun z => decide (rowsDefect TL.K TL.pv TL.m TL.P TL.en (TL.σr σ) TL.port TL.entry
      ((z.take (6 + TL.C)).take 6) ((z.take (6 + TL.C)).drop 6) ((z.drop (6 + TL.C)).take TL.rv.sum)
      ((z.drop (6 + TL.C)).drop TL.rv.sum) = zero)
    have hA1 := Dsig.Piop.PointerLink.count_take S TL.N1 (TL.K * TL.d) _ P0 hrows
    have hA2 := count_toTab S hS (6 + L.C) L.d (L.hosts.map (·.n)) (fun z => P0 (z.take TL.N1))
    rw [hmapN] at hA2
    have hA : ((tuples S L.N0).filter fun zR => P0 ((toTab (6 + L.C) L.d (L.hosts.map (·.n)) zR).take TL.N1)).length
        * S.length ≤ ((6 + L.C) + ((L.host k₀).pv + (L.host k₀).m + L.K)) * S.length ^ L.N0 := by
      rw [hA2, hN0]; exact hA1
    refine Bound.mono (Bound.coins (a := L.N0) (n := L.w + (partsN L L.parts.length + (2 + (rowsN L L.K 0 + shN (R := R) L))))
      (Y := L.w * 2 + (partsX L + (2 + (L.D * rowsN L L.K 0 + shX (R := R) L)))) _ hA fun zR hzR hAz => ?_) (by
        unfold PLay.X; simp only [PHost.n] at hrowle; omega)
    let z := toTab (6 + L.C) L.d (L.hosts.map (·.n)) zR
    have hz : z.length = TL.N0 := hzlen zR hzR
    have hdef : sub (sumTo (fun j => CommRingOps.mul (TL.aTab z j) (TL.mTab z j)) (2 ^ TL.w)) (sumTo (fun k => TL.Rk z k) TL.K)
        ≠ zero := by
      rw [TL.index_defect σ hEnc z hz]
      intro h0
      have : P0 (z.take TL.N1) = true := decide_eq_true h0
      rw [this] at hAz; exact absurd hAz (by decide)
    refine Bound.recvs (s := 1) ?_
    have hr1 : ([] : List R) ++ (List.range 1).map (fun j => msg (0 + j) ([] ++ zR)) = [msg 0 zR] := by simp
    rw [hr1]
    let rv := msg 0 zR
    have hv0 : Val [rv] (Lin.at' 0) rv := by
      have := Val.at (env := [rv]) (i := 0) (by simp); simpa using this
    by_cases hrv : rv = cubeSum (batchTerms (TL.aTab z) (TL.mTab z)) L.w
    · refine Bound.mono (Bound.rounds_any (Q := Q) (msg := msg) h2 node (deg := 2) (v := L.w) (by decide) hv0
        fun ρ hρ ext f' c' hl hf' => htail z ρ hz (tuples_length S _ ρ hρ) _ (by simp) f' c' hf' _ _
          (Or.inr (Or.inl (by
            show ([rv] ++ ext).getD 0 zero ≠ _
            simp only [List.singleton_append, List.getD_cons_zero]
            intro he; apply hdef
            rw [batchTerms_cube] at hrv
            have hrv' : sumTo (fun j => CommRingOps.mul (TL.aTab z j) (TL.mTab z j)) (2 ^ TL.w) = rv := hrv.symm
            have he' : sumTo (fun k => TL.Rk z k) TL.K = rv := he.symm
            rw [hrv', he']; exact LawfulCommRing.sub_self _)))) (by omega)
    · exact Bound.rounds (Q := Q) (msg := msg) h2 hS node h0 h1 (deg := 2) (v := L.w) (by decide) hnd hv0
        (batchTerms (TL.aTab z) (TL.mTab z)) (batchTerms_valid _ _) (batchTerms_deg _ _) hrv
        fun ρ hρ ext f' c' hl hf' hne => htail z ρ hz (tuples_length S _ ρ hρ) _ (by simp) f' c' hf' _ _
          (Or.inl (by rwa [batchTerms_mle] at hne))
  · obtain ⟨k₁, hk₁⟩ := Classical.not_forall.mp hall
    obtain ⟨hk₁, h'⟩ := Classical.not_imp.mp hk₁
    obtain ⟨p₁, hp₁⟩ := Classical.not_forall.mp h'
    obtain ⟨hp₁, h'⟩ := Classical.not_imp.mp hp₁
    obtain ⟨u₁, hu₁⟩ := Classical.not_forall.mp h'
    obtain ⟨hu₁, h'⟩ := Classical.not_imp.mp hu₁
    obtain ⟨i₁, hi₁⟩ := Classical.not_forall.mp h'
    obtain ⟨hi₁, hno⟩ := Classical.not_imp.mp hi₁
    have hOk := TL.Ok_rejects h2 S hS (tabLink_valid L W hv) k₁ i₁ p₁ u₁ hk₁ hi₁ hp₁ hu₁ hno
    have hJ := count_joint S hS (6 + L.C) L.d (L.hosts.map (·.n)) L.w
      (fun v => decide (TL.Ok (v.drop L.w) (v.take L.w) k₁ = zero))
    rw [hmapN] at hJ
    let E : List R → Bool := fun u => decide (TL.Ok (toTab (6 + L.C) L.d (L.hosts.map (·.n)) (u.take L.N0))
      (u.drop L.N0) k₁ = zero)
    have hE : ((tuples S (L.N0 + L.w)).filter E).length * S.length
        ≤ (2 * L.wd i₁ + ((L.host k₁).n + L.d)) * S.length ^ (L.N0 + L.w) := by
      have hc : (tuples S (L.N0 + L.w)).filter E = (tuples S (L.N0 + L.w)).filter fun u =>
          decide (TL.Ok ((u.drop L.N0 ++ toTab (6 + L.C) L.d (L.hosts.map (·.n)) (u.take L.N0)).drop L.w)
            ((u.drop L.N0 ++ toTab (6 + L.C) L.d (L.hosts.map (·.n)) (u.take L.N0)).take L.w) k₁ = zero) :=
        List.filter_congr fun u hu => by
          have hl := tuples_length S L.w _ (take_drop_mem hu).2
          rw [List.drop_left' hl, List.take_left' hl]
      rw [hc, hJ, Nat.add_comm L.N0 L.w, hN0]
      exact hOk
    have hwd := (tabLink (R := R) L W).sh_wd_le hi₁
    have hrow1 := le_rowsN L k₁ L.K 0 (Nat.zero_le _) (by omega)
    refine Bound.mono (Bound.joint (Q := Q) (msg := msg) h2 node (deg := 2) (v := L.w) (a := L.N0) (by decide) E hE
      fun zR hzR ρ hρ hEz ext f' c' hl hf' => htail _ ρ (hzlen zR hzR) (tuples_length S _ ρ hρ) _ (by simp) f' c' hf' _ _
        (Or.inr (Or.inr ⟨k₁, hk₁, fun h0 => by
          have hzl := tuples_length S L.N0 zR hzR
          have : E (zR ++ ρ) = true := by
            show decide (TL.Ok (toTab (6 + L.C) L.d (L.hosts.map (·.n)) ((zR ++ ρ).take L.N0)) ((zR ++ ρ).drop L.N0) k₁ = zero) = true
            rw [← hzl, List.take_left' rfl, List.drop_left' rfl]
            exact decide_eq_true h0
          rw [this] at hEz; exact absurd hEz (by decide)⟩))) ?_
    unfold PLay.X
    simp only [PLink.wd, PLink.w, tabLink, mkLink] at hwd
    unfold PLay.wd PLay.w
    omega

end Top

/-! ## 14. The exec, arena and hash links of a `sem_vm` trace -/

section Trace

open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- **The committed words hold a pointer link of a trace**: the hosts and ports are the link's, every
lane of a host is a lane of the table, the table's `en` bits and coordinate words of each real lane
are the link's lane words, a one-hot reading of a real row's pointer chunks is the link's pointer,
and the table's entries are the link's. -/
structure PtrHolds (PL : PLay) (W : Nat → Nat) (Lk : Link) : Prop where
  K : PL.K = Lk.hosts.length
  C : PL.C = Lk.C
  ports : ∀ k (hk : k < Lk.hosts.length), (PL.host k).P = Lk.hosts[k].ports.length
  lanes : ∀ k (hk : k < Lk.hosts.length), Lk.hosts[k].lanes.length ≤ 2 ^ (PL.host k).m
  en : ∀ k (hk : k < Lk.hosts.length) p (hp : p < Lk.hosts[k].ports.length) u (hu : u < Lk.hosts[k].lanes.length),
    (tabLink (R := R) PL W).en k p u = bitVal ((Lk.hosts[k].lanes[u] Lk.hosts[k].ports[p].en).getLsbD 0)
  port : ∀ k (hk : k < Lk.hosts.length) p (hp : p < Lk.hosts[k].ports.length) u (hu : u < Lk.hosts[k].lanes.length),
    (tabLink (R := R) PL W).port k p u = portWords Lk.hosts[k].ports[p] Lk.hosts[k].lanes[u]
  ptr : ∀ k (hk : k < Lk.hosts.length) p (hp : p < Lk.hosts[k].ports.length) u (hu : u < Lk.hosts[k].lanes.length),
    ∀ σ₀, σ₀ < 2 ^ PL.w → (∀ i, i < PL.d → ∀ v, v < 2 ^ PL.wd i →
      (tabLink (R := R) PL W).chunk k i (p + 2 ^ (PL.host k).pv * u) v = ind (σ₀ / 2 ^ PL.sh i % 2 ^ PL.wd i) v) →
    σ₀ = Lk.ptr k p u
  entry : ∀ j, j < 2 ^ PL.w → (tabLink (R := R) PL W).entry j = Lk.entry j

/-- Run `i` of the proof is the pointer link's verifier on a layout whose committed words hold `Lk`. -/
def PtrRun (Q : List R → R → Bool) (cs : List (Co R (List R))) (X : Nat) (W : Nat → Nat) (Lk : Link) : Prop :=
  ∃ (PL : PLay) (node : Nat → R) (i : Nat) (hi : i < cs.length), cs[i].prog = pointerProg PL node ∧
    cs[i].n = PLay.coins (R := R) PL ∧ PLay.X (R := R) PL ≤ X ∧ node 0 = zero ∧ node 1 = one ∧
    NodesDistinct node 3 ∧ NodesDistinct node (PL.D + 1) ∧ PL.RowValid ∧ PL.PartsValid ∧ PL.EntryValid ∧
    PtrHolds (R := R) PL W Lk

theorem entry_length' (PL : PLay) (W : Nat → Nat) (j : Nat) : ((tabLink (R := R) PL W).entry j).length = PL.C := by
  show (entryAt PL.pws (recOf PL W) PL.nc PL.place j ++ if PL.indexed then [j] else []).length = PL.C
  rw [List.length_append, entryAt_length]
  unfold PLay.C
  cases PL.indexed <;> rfl

/-- **A pointer link checked by a run of the proof**: when it does not hold, that run is sound. -/
theorem pointer_checked {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool) (cs : List (Co R (List R)))
    (X : Nat) (W : Nat → Nat) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (Lk : Link) (hwf : Lk.WF)
    (hrun : PtrRun Q cs X W Lk) : Checked S Q cs X Lk.Ok := by
  intro hbad
  obtain ⟨PL, node, i, hi, hprog, hn, hX, h0, h1, hnd, hndD, hv, hpv, hev, hold⟩ := hrun
  have hno : ∃ (k : Nat) (hk : k < Lk.hosts.length) (p : Nat) (hp : p < Lk.hosts[k].ports.length)
      (u : Nat) (hu : u < Lk.hosts[k].lanes.length),
      (Lk.hosts[k].lanes[u] Lk.hosts[k].ports[p].en).getLsbD 0 = true ∧
        Lk.entry (Lk.ptr k p u) ≠ portWords Lk.hosts[k].ports[p] Lk.hosts[k].lanes[u] := by
    apply Classical.byContradiction
    intro hn'
    apply hbad
    intro k hk p hp u hu hen
    apply Classical.byContradiction
    intro hne
    exact hn' ⟨k, hk, p, hp, u, hu, hen, hne⟩
  obtain ⟨k, hk, p, hp, u, hu, hen, hne⟩ := hno
  refine ⟨i, hi, fun msg => ?_⟩
  have hP := hold.ports k hk
  have hB := pointer_bound (Q := Q) (msg := msg) PL W h2 hS node h0 h1 hnd hndD hQ hv hpv hev k p u
    (by rw [hold.K]; exact hk) (by rw [hP]; exact hp) (Nat.lt_of_lt_of_le hu (hold.lanes k hk))
    (by rw [hold.en k hk p hp u hu, hen]; exact fun h => LawfulIntegralDomain.zero_ne_one (R := R) h.symm)
    (by rw [hold.port k hk p hp u hu, portWords_length, hold.C]
        exact hwf.1 _ (List.getElem_mem hk) (fun h => by rw [h] at hu; exact absurd hu (Nat.not_lt_zero _)) _
          (List.getElem_mem hp))
    (entry_length' PL W) (by rw [hold.port k hk p hp u hu]; exact portWords_lt _ _)
    (fun j hj => by rw [hold.entry j hj]; exact (hwf.2 j).2)
    (fun σ₀ hσ hd => by
      rw [hold.entry σ₀ hσ, hold.port k hk p hp u hu, hold.ptr k hk p hp u hu σ₀ hσ hd]
      exact hne)
  rw [hprog, hn]
  exact Nat.le_trans hB (Nat.mul_le_mul_right _ hX)

/-- **`LinkRuns.exec`**: every exec link with a host is checked by a pointer-link run. -/
theorem exec_checked {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool) (cs : List (Co R (List R)))
    (X : Nat) (W : Nat → Nat) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (T : Trace)
    (hrun : ∀ W', (execLink T W').hosts ≠ [] → PtrRun Q cs X W (execLink T W')) :
    ∀ W', Checked S Q cs X (execLink T W').Ok := by
  intro W'
  by_cases hh : (execLink T W').hosts = []
  · intro hbad; exact absurd (Link.ok_of_no_hosts hh) hbad
  · exact pointer_checked h2 hS Q cs X W hQ _ (execLink_wf T W') (hrun W' hh)

/-- **`LinkRuns.arena`**. -/
theorem arena_checked {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool) (cs : List (Co R (List R)))
    (X : Nat) (W : Nat → Nat) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (T : Trace)
    (hrun : (arenaLink T).hosts ≠ [] → PtrRun Q cs X W (arenaLink T)) : Checked S Q cs X (arenaLink T).Ok := by
  by_cases hh : (arenaLink T).hosts = []
  · intro hbad; exact absurd (Link.ok_of_no_hosts hh) hbad
  · exact pointer_checked h2 hS Q cs X W hQ _ (arenaLink_wf T) (hrun hh)

/-- **`LinkRuns.hash`**, for a book whose links are well formed. -/
theorem hash_checked {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool) (cs : List (Co R (List R)))
    (X : Nat) (W : Nat → Nat) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (b : SemBook) (hwfb : LinksWF b)
    (T : Trace) (hSrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
    (hrun : (hashLink T).hosts ≠ [] → PtrRun Q cs X W (hashLink T)) : Checked S Q cs X (hashLink T).Ok := by
  by_cases hh : (hashLink T).hosts = []
  · intro hbad; exact absurd (Link.ok_of_no_hosts hh) hbad
  · exact pointer_checked h2 hS Q cs X W hQ _ (hashLink_wf b hwfb T hSrc) (hrun hh)

end Trace

#assert_std_axioms count_perm tuples_nodup zip3_unzip3 unzip3_zip3 count_toTab gather_truth chunk_point host_truths
  ptr_point ptr_truths prodChain_bound ohChain_bound sharedN_full shared_bad
  row_final_true hosts_bound lam_bound shares_bound partsProg_any partsProg_bad partsForm_val mle_compress_index
  compress_entryAt mle_mTab part_truth index_tail decode_exists Bound.joint count_joint n0_eq pointer_bound
  pointer_checked exec_checked arena_checked hash_checked

end PanZk.Zkvm.HiddenPointer
