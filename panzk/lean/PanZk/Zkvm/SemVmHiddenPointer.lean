-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenAligned
import PanZk.Zkvm.SemVmHiddenPointerRows
import Dsig.Crypto.HiddenShared
import PanZk.Zkvm.SemVmLinkChecks

/-! # `PanZk.Zkvm.SemVmHiddenPointer` — the pointer link's verifier as a program, and its bound

`PointerLinkCo::verify_in` (`dsig_slab::pointer_link`, with `shared_batches`, as `sem_vm.rs`
builds the exec, arena and hash links) as a `Dsig.Crypto.HiddenRun.VProg` over the points of the
committed table, in its order:

* `bind`: `τ_b`, the coin whose powers are `γ`, then per host `(τ_k, μ_k, α_k)`; the tables of
  `SemVmHiddenPointerTables` read them in the order `(τ_b, γ, τ_s, μ_s, α_s)` (`toTab`);
* `rv`; the index rounds (degree 2, `w` rounds); `t_vals` (one a part: its columns combined by `γ`); `access`;
  the product `access · M~(r)` (`entry_eval`) and the check `reduced + product = 0`;
* `λ, λ2`, drawn after `access` and `rv`;
* one row sum-check for all hosts (degree `max(d + 2, 3)`, `rn` rounds, `rn` the most row variables a
  host has) from `access + λ2 rv + λ Σ_k live_k Σ_i α_ki π(r_i)` (`row_target`). Host `k`'s summand is
  on the zero suffix past its own `pv + m` variables, so its row point is the first `pv + m`
  coordinates of the one point, and the hosts send no shares of `access` and `rv`;
* per host: its row values `[en, val, chunk, mirror]`, `val` the coordinates combined by `γ`;
  `row_summand` (`d - 1` products for the chunks, `d` for the mirrors, one for `en`); its term of the
  final check, `summand · eq(τ_k, point_k) · Π_{j ≥ pv + m} (1 + point_j)`; its host and pointer
  `SegClaims` (`row_claims`); then the check that the reduced claim and the hosts' terms add to zero;
* `shared::verify` on the parts' claims and the hosts' pairs: one batch for every segment of the link
  (`Dsig.Crypto.HiddenRun.sharedProg`).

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
  misses the hosts' `R_k` (`index_defect`); otherwise the hosts' mirror sums do not add up to zero
  except on few bind coins and index points together (`PLink.OkSum_rejects`, `count_joint`,
  `Bound.joint`). Either way some value is false: the index final, `access` or a part's value
  (`index_tail`, `mle_mTab`), the one row target (`lam_bound`, `PLink.all_gap`), the row sum-check's
  end (`rows_bound`, `hosts_bound`, `accSum_true`) or a part's or a row's value (`shared_bad`,
  `Dsig.Crypto.HiddenRun.Bound.shared`).
* `PLay.X` against the verifier that ran one row sum-check a host and one claim batch a part: the
  two bad events of the coins and the row rounds had the sum of the hosts' row variables where they
  have `rn`, the most a host has (`n k ≤ rn`, `PLay.n_le_rn`); the parts' batches cost two a free
  variable of every part and one a part, where the shared batch has a mix a part and two a round of
  its own rounds; the two share checks are gone and `λ, λ2` cost two as before.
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
/-- The coins `bind` draws: `τ_b`, the coin of `γ`, and `(τ_k, μ_k, α_k)` a host. -/
def N0 : Nat := 7 + ((L.hosts.map fun h => h.n + 1 + L.d).sum)
/-- The variables of the one row sum-check: the most row variables a host has. -/
def rn : Nat := (rowVars L.K (fun k => (L.host k).pv) (fun k => (L.host k).m)).foldr max 0
end PLay

theorem PLay.n_le_rn (L : PLay) {k : Nat} (hk : k < L.K) : (L.host k).n ≤ L.rn :=
  PLink.le_foldr_max _ _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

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

/-- The weight of part `k`'s claim: its columns' point weights at `τ_b`, combined by `γ`
(`target_claims`: a `Gather` over the columns' words). -/
def partW (τb γ : List R) (k : Nat) (j : Nat) : R :=
  sumTo (fun c => mul (γ.getD c zero) (eqTab (tgtZ (L.part k).wk (L.part k).ap τb c) j)) L.nc

/-- The claim of part `k`: one, its value the wire `n0 + k`. -/
def partClaims (τb γ : List R) (n0 k : Nat) : List (BClaim R) := [⟨partW L τb γ k, Lin.at' (n0 + k)⟩]

/-- The parts' values are the wires from `n1`, one a part; then `access`, and the wire of `access · M~(r)`. -/
def nt : Nat := L.parts.length

/-- Part `k` as a segment of the shared batch: its one claim, at its entry point `r_<w_k`
(`target_claims`). -/
def partSeg (τb γ r : List R) (n0 k : Nat) : SSeg R (List R) :=
  ⟨(L.part k).free, partClaims L τb γ n0 k, tgtPt L.nv (L.part k).ap (r.take (L.part k).wk)⟩

/-- The parts' segments, in order. -/
def partSegs (τb γ r : List R) (n0 : Nat) : List (SSeg R (List R)) :=
  (List.range (nt L)).map (partSeg L τb γ r n0)

/-- The parts' terms of `entry_eval`, over the placement `(k, first_k)`: `Σ_k sel_k(r) t_k`. -/
def partsForm (r : List R) (n0 : Nat) : List (Nat × Nat) → Lin R
  | [] => Lin.const zero
  | (k, f) :: pl => ((Lin.at' (n0 + k)).smul
      (eqAtIndexRs (r.drop (L.part k).wk) (f / 2 ^ (L.part k).wk))).plus (partsForm r n0 pl)

/-- `entry_eval` on the wires of `t_vals` from `n0` (`part_selectors`, the parts
taken in their placement; for an indexed target `γ_nc Σ_{b < w} eq(τ_b, b) r_b`). -/
def entryForm (τb γ r : List R) (n0 : Nat) : Lin R :=
  (partsForm L r n0 L.place).plus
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

/-- The weight of a host's value claim: the coordinates' gathers combined by `γ` (one `Gather` over all coordinate
words, with the weights `eq(π, port) γ_c`). -/
def valW (h : PHost) (π τb γ : List R) (j : Nat) : R :=
  sumTo (fun c => mul (γ.getD c zero) (gatherW h π τb (1 + c) j)) L.C

/-- The pair of `SegClaims` of host `k` at its row point `pt`, the row values on the wires from
`base` (`row_claims`). -/
def groupOf (τb γ r : List R) (k : Nat) (pt : List R) (base : Nat) : SSeg R (List R) × SSeg R (List R) :=
  let h := L.host k
  (⟨h.st, [⟨gatherW h (pt.take h.pv) (bitsPt 0 6) 0, Lin.at' base⟩,
      ⟨valW L h (pt.take h.pv) τb γ, Lin.at' (base + 1)⟩],
    hostPt L.nv h.ah (pt.drop h.pv)⟩,
   ⟨6, (List.range L.d).flatMap (fun i =>
      [⟨eqTab (slR L r i ++ tail L i), Lin.at' (base + 2 + i)⟩,
       ⟨eqTab (mirrorPt (slR L r i) ++ tail L i), Lin.at' (base + 2 + L.d + i)⟩]),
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

/-- The link's tables of `SemVmHiddenPointerTables` with the chunks, ports and entries given. -/
def mkLink (en : Nat → Nat → Nat → R) (port : Nat → Nat → Nat → List Nat) (entry : Nat → List Nat)
    (chunk : Nat → Nat → Nat → Nat → R) : PLink R :=
  ⟨L.K, fun k => (L.host k).pv, fun k => (L.host k).m, fun k => (L.host k).P, L.C, L.ws, en, port, entry, chunk⟩

/-- The coins' names only: what the verifier knows of the link. -/
def shape : PLink R := mkLink L (fun _ _ _ => zero) (fun _ _ _ => []) (fun _ => []) (fun _ _ _ _ => zero)

/-- `row_target` of the one row sum-check: `access + λ2 rv + λ Σ_k live_k Σ_i α_ki π(r_i)`, `access` and `rv`
the wires `wa` and `wr` (the index side's own values: the hosts send no shares). -/
def targetForm (z r : List R) (lam lam2 : R) (wa wr : Nat) : Lin R :=
  ((Lin.at' wa).plus ((Lin.at' wr).smul lam2)).plus
    (Lin.const (mul lam (sumTo (fun k => (shape L).livePi z r k) L.K)))

/-- Host `k`'s row point: its prefix of the one row point. -/
def rowPt (pt : List R) (k : Nat) : List R := pt.take (L.host k).n

/-- The scalar of host `k`'s term of the row final check: the selector of the zero suffix past the host's
variables, and `eq(τ_k, pt_k)`. -/
def hostScale (z pt : List R) (k : Nat) : R :=
  mul (ZeroSuffix.suffix (L.host k).n pt) (mle (eqTab ((shape L).τ z k)) (rowPt L pt k))

/-- The segments of the shared batch: the parts, then each host's host segment and pointer segment. `acc`
holds each host's index and first value wire. -/
def segsOf (τb γ r pt : List R) (n0 : Nat) (acc : List (Nat × Nat)) : List (SSeg R (List R)) :=
  partSegs L τb γ r n0 ++ flat (acc.map fun a => groupOf L τb γ r a.1 (rowPt L pt a.1) a.2)

/-- The row values of the hosts from `k` on (`j` left), after the one row sum-check ended at `pt`: per host its
values, the summand's products, and its term of the final check, added to `sum`; then the check that `sum` is
zero, and the shared batch. `sum` starts as the sum-check's reduced claim. -/
def hostsProg (node : Nat → R) (z r pt : List R) (lam lam2 : R) (n0 : Nat) :
    Nat → Nat → Nat → Lin R → List (Nat × Nat) → VProg R (List R)
  | 0, _, nw, sum, acc =>
    .check sum (sharedProg node (segsOf L ((shape L).τb z) ((shape L).γ z) r pt n0 acc) nw)
  | j + 1, k, nw, sum, acc =>
    recvs (2 + 2 * L.d) (
      prodChain (Lin.at' (nw + 2)) ((List.range (L.d - 1)).map (nw + 2 + 1 + ·))
        (nw + (2 + 2 * L.d)) fun prod n1 =>
      ohChain ((shape L).α z k) (nw + 2) (nw + 2 + L.d) (Lin.const zero) L.d 0 n1 fun oh n2 =>
      .mul (Lin.at' nw)
        (prod.plus ((Lin.at' (nw + 1)).smul lam2))
        (hostsProg node z r pt lam lam2 n0 j (k + 1) (n2 + 1)
          (sum.plus ((((Lin.at' n2).smul ((shape L).μ z k)).plus (oh.smul lam)).smul (hostScale L z pt k)))
          (acc ++ [(k, nw)])))

/-- The verifier after the index rounds ended at `r` with the reduced claim `red`, on `n1` wires: the parts'
values, `access`, the index final; `λ, λ2`; the one row sum-check (degree `max(d + 2, 3)`, `rn` rounds); the
hosts' values and the shared batch. -/
def tailProg (node : Nat → R) (z r : List R) (n1 : Nat) (red : Lin R) : VProg R (List R) :=
  recvs (nt L) (.recv (
    .mul (Lin.at' (n1 + nt L)) (entryForm L ((shape L).τb z) ((shape L).γ z) r n1)
      (.check (red.plus (Lin.at' (n1 + nt L + 1)))
        (.coin fun lam => .coin fun lam2 =>
          rounds node L.D L.rn (n1 + nt L + 2) (targetForm L z r lam lam2 (n1 + nt L) 0) [] fun nw pt red' =>
            hostsProg L node z r pt lam lam2 n1 L.K 0 nw red' []))))

/-- **`PointerLinkCo::verify_in`** with `shared_batches`. -/
def pointerProg (node : Nat → R) : VProg R (List R) :=
  coins L.N0 fun zR =>
    let z := toTab 7 L.d (L.hosts.map (·.n)) zR
    .recv (rounds node 2 L.w 1 (Lin.at' 0) [] fun n1 r red => tailProg L node z r n1 red)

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
    (hlow : low.length = 6) (col : Nat) :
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

/-- **The true value of a coordinate's gather** is the coordinate of the host's row table at the row point. -/
theorem co_truth (z : List R) (hz : z.length = (tabLink (R := R) L W).N0) (k : Nat) (hk : k < L.K) (hv : L.RowValid)
    (pt : List R) (hpt : pt.length = (L.host k).n) (c : Nat) (hc : c < L.C) :
    sumTo (fun x => mul (gatherW (L.host k) (pt.take (L.host k).pv) ((shape L).τb z) (1 + c) x)
        (hostTab L.nv (L.host k).ah (pt.drop (L.host k).pv) (One.bits W) x)) (2 ^ (L.host k).st)
      = mle ((tabLink L W).coR z k c) pt := by
  have hfit := hv.fit k hk
  have hπ : (pt.take (L.host k).pv).length = (L.host k).pv := by simp [PHost.n] at hpt ⊢; omega
  have hρ : (pt.drop (L.host k).pv).length = (L.host k).m := by simp [PHost.n] at hpt ⊢; omega
  have hsplit : pt = pt.take (L.host k).pv ++ pt.drop (L.host k).pv := (List.take_append_drop _ _).symm
  have hτb : ((shape L).τb z).length = 6 := (tabLink L W).len_τb hz
  rw [gather_truth L W k hk hv _ _ _ hρ hτb (1 + c)]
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

/-- **The true values of host `k`'s host claims**: `en` and the compressed coordinates of its row table at
the row point. -/
theorem host_truths (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (k : Nat) (hk : k < L.K) (hv : L.RowValid)
    (pt : List R) (hpt : pt.length = (L.host k).n) (base : Nat) :
    (groupOf L ((shape L).τb z) ((shape L).γ z) r k pt base).1.cl.map (fun c => sumTo (fun x => mul (c.w x)
        (hostTab L.nv (L.host k).ah (pt.drop (L.host k).pv) (One.bits W) x)) (2 ^ (L.host k).st))
      = [mle ((tabLink L W).enR k) pt, mle ((tabLink L W).vR z k) pt] := by
  have hfit := hv.fit k hk
  have hπ : (pt.take (L.host k).pv).length = (L.host k).pv := by simp [PHost.n] at hpt ⊢; omega
  have hρ : (pt.drop (L.host k).pv).length = (L.host k).m := by simp [PHost.n] at hpt ⊢; omega
  have hsplit : pt = pt.take (L.host k).pv ++ pt.drop (L.host k).pv := (List.take_append_drop _ _).symm
  simp only [groupOf, List.map_cons, List.map_nil]
  congr 1
  · rw [gather_truth L W k hk hv _ _ _ hρ (by simp [bitsPt]) 0]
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
  · congr 1
    show sumTo (fun x => mul (valW L (L.host k) (pt.take (L.host k).pv) ((shape L).τb z) ((shape L).γ z) x)
      (hostTab L.nv (L.host k).ah (pt.drop (L.host k).pv) (One.bits W) x)) (2 ^ (L.host k).st) = _
    unfold valW
    rw [sumTo_congr _ (fun x _ => (pl_sumTo_mul_right _ _ _).symm), pl_sumTo_swap, PLink.mle_vR]
    refine sumTo_congr _ fun c hc => ?_
    rw [sumTo_congr _ (fun x _ => mul_assoc _ _ _), pl_sumTo_mul_left, co_truth L W z hz k hk hv pt hpt c hc]
    rfl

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
theorem ptr_truths (τb γ r : List R) (hr : r.length = L.w) (k : Nat) (hv : L.RowValid) (pt : List R)
    (hpt : pt.length = (L.host k).n) (base : Nat) :
    (groupOf L τb γ r k pt base).2.cl.map (fun c => sumTo (fun x => mul (c.w x)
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

/-! ## 8. The parts' claims -/

section Parts

variable {R : Type} [LawfulField R] (L : PLay) (W : Nat → Nat)

/-- What `TargetPart::fits` and the placement require of the parts. -/
structure PLay.PartsValid (L : PLay) : Prop where
  sv6 : ∀ k, k < L.parts.length → 6 ≤ (L.part k).sv
  fits : ∀ k, k < L.parts.length → (L.part k).sv + (L.part k).wk ≤ (L.part k).tv
  wkw : ∀ k, k < L.parts.length → (L.part k).wk ≤ L.w

theorem tgtZ_length (k : Nat) (hpv : L.PartsValid) (hk : k < L.parts.length) (τb : List R) (hτ : τb.length = 6) (c : Nat) :
    (tgtZ (L.part k).wk (L.part k).ap τb c).length = (L.part k).free := by
  have := hpv.sv6 k hk; have := hpv.fits k hk
  simp [tgtZ, hτ, bitsPt, TPart.ap, TPart.free]; omega

/-- The true value of part `q`'s claim: its columns' extensions at its entry point, combined by `γ`. -/
def partTru (τb γ r : List R) (q : Nat) : R :=
  sumTo (fun c => mul (γ.getD c zero)
    (mle (tgtTab L.nv (L.part q).wk (L.part q).ap (r.take (L.part q).wk) (One.bits W))
      (tgtZ (L.part q).wk (L.part q).ap τb c))) L.nc

/-- Some part's value, on the wires from `n0`, is not its true value. -/
def BadPart (τb γ r env : List R) (n0 : Nat) : Prop :=
  ∃ q, q < L.parts.length ∧ env.getD (n0 + q) zero ≠ partTru L W τb γ r q

/-- **The true value of a part's claim**: its weight against its table at the entry point. -/
theorem part_claim_truth (hpv : L.PartsValid) (τb γ r : List R) (hτ : τb.length = 6) (k : Nat)
    (hk : k < L.parts.length) :
    sumTo (fun x => mul (partW L τb γ k x)
        (tgtTab L.nv (L.part k).wk (L.part k).ap (r.take (L.part k).wk) (One.bits W) x)) (2 ^ (L.part k).free)
      = partTru L W τb γ r k := by
  unfold partW partTru
  rw [sumTo_congr _ (fun x _ => (pl_sumTo_mul_right _ _ _).symm), pl_sumTo_swap]
  refine sumTo_congr _ fun c _ => ?_
  rw [sumTo_congr _ (fun x _ => mul_assoc _ _ _), pl_sumTo_mul_left, ← tgtZ_length L k hpv hk τb hτ c,
    sum_eq_mul_eq_mle]

end Parts

/-! ## 9. The hosts' values and the shared batch -/

section Tail

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}
variable (L : PLay) (W : Nat → Nat)

/-- The values of a host's row claims on the wires from `base`, and their true values. -/
def hostVals (env : List R) (base : Nat) : List R := [env.getD base zero, env.getD (base + 1) zero]
def ptrVals (env : List R) (base : Nat) : List R :=
  (List.range L.d).flatMap fun i => [env.getD (base + 2 + i) zero, env.getD (base + 2 + L.d + i) zero]
def hostTru (z : List R) (k : Nat) (pt : List R) : List R :=
  [mle ((tabLink L W).enR k) pt, mle ((tabLink L W).vR z k) pt]
def ptrTru (r : List R) (k : Nat) (pt : List R) : List R :=
  (List.range L.d).flatMap fun i => [mle ((tabLink L W).chE r k i) pt, mle ((tabLink L W).miE r k i) pt]

/-- The hosts so far: their indices in order, and their value wires on `env`. -/
structure AccOk (acc : List (Nat × Nat)) (k : Nat) (env : List R) : Prop where
  idx : acc.map (·.1) = List.range k
  lens : ∀ a ∈ acc, a.2 + (2 + 2 * L.d) ≤ env.length

/-- Some host's row values are not its tables' extensions at its row point. -/
def BadAcc (z r pt env : List R) (acc : List (Nat × Nat)) : Prop :=
  ∃ a ∈ acc, hostVals env a.2 ≠ hostTru L W z a.1 (rowPt L pt a.1) ∨
    ptrVals L env a.2 ≠ ptrTru L W r a.1 (rowPt L pt a.1)

/-- The shared batch's shape: its segments' variables, its coins and its cost. -/
def segs0 : List (SSeg R (List R)) := segsOf (R := R) L [] [] [] [] 0 ((List.range L.K).map fun k => (k, 0))
def shN : Nat := sharedN (segs0 (R := R) L)
def shX : Nat := (2 + 2 * L.d) + (loopN (sdim (segs0 (R := R) L)) (segs0 (R := R) L) (sdim (segs0 (R := R) L)) +
  sdim (segs0 (R := R) L))

omit [LawfulField R] [DecidableEq R] in
theorem mixCount_map {P : Type} (n i : Nat) : ∀ segs : List (SSeg R P),
    mixCount n i segs = ((segs.map (·.f)).filter fun f => n - f = i).length
  | [] => rfl
  | g :: gs => by
    rw [mixCount_cons, List.map_cons, List.filter_cons, mixCount_map n i gs]
    split <;> simp_all <;> omega

omit [LawfulField R] [DecidableEq R] in
theorem loopN_congr {P : Type} (n : Nat) (segs segs' : List (SSeg R P)) (h : segs.map (·.f) = segs'.map (·.f)) :
    ∀ j, loopN n segs j = loopN n segs' j
  | 0 => by simp only [loopN, mixCount_map, h]
  | j + 1 => by simp only [loopN, mixCount_map, h, loopN_congr n segs segs' h j]

omit [DecidableEq R] in
theorem flat_groups_f (τb γ r pt : List R) : ∀ acc : List (Nat × Nat),
    (flat (acc.map fun a => groupOf L τb γ r a.1 (rowPt L pt a.1) a.2)).map (·.f)
      = (acc.map (·.1)).flatMap fun k => [(L.host k).st, 6]
  | [] => rfl
  | a :: acc => by
    simp only [List.map_cons, flat, List.flatMap_cons]
    rw [flat_groups_f τb γ r pt acc]
    rfl

omit [DecidableEq R] in
theorem segs_f (τb γ r pt : List R) (n0 : Nat) (acc : List (Nat × Nat)) :
    (segsOf L τb γ r pt n0 acc).map (·.f)
      = (List.range (nt L)).map (fun k => (L.part k).free) ++ (acc.map (·.1)).flatMap fun k => [(L.host k).st, 6] := by
  unfold segsOf partSegs
  rw [List.map_append, flat_groups_f, List.map_map]
  rfl

omit [DecidableEq R] in
theorem sharedN_full (τb γ r pt : List R) (n0 : Nat) (acc : List (Nat × Nat)) (h : acc.map (·.1) = List.range L.K) :
    sharedN (segsOf L τb γ r pt n0 acc) = shN (R := R) L ∧
      loopN (sdim (segsOf L τb γ r pt n0 acc)) (segsOf L τb γ r pt n0 acc) (sdim (segsOf L τb γ r pt n0 acc))
          + sdim (segsOf L τb γ r pt n0 acc)
        = loopN (sdim (segs0 (R := R) L)) (segs0 (R := R) L) (sdim (segs0 (R := R) L)) + sdim (segs0 (R := R) L) := by
  have hf : (segsOf L τb γ r pt n0 acc).map (·.f) = (segs0 (R := R) L).map (·.f) := by
    unfold segs0
    rw [segs_f, segs_f, h]
    simp [List.map_map, Function.comp_def]
  have hd : sdim (segsOf L τb γ r pt n0 acc) = sdim (segs0 (R := R) L) := by
    unfold sdim; rw [hf]
  have hl : (segsOf L τb γ r pt n0 acc).length = (segs0 (R := R) L).length := by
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
/-- **Segment `s` of the shared batch**: part `s`, or a host's host or pointer segment. -/
theorem segs_getElem? (τb γ r pt : List R) (n0 : Nat) (acc : List (Nat × Nat)) (s : Nat) :
    (segsOf L τb γ r pt n0 acc)[s]? =
      if s < nt L then some (partSeg L τb γ r n0 s)
      else (acc[(s - nt L) / 2]?).map fun a =>
        if (s - nt L) % 2 = 0 then (groupOf L τb γ r a.1 (rowPt L pt a.1) a.2).1
        else (groupOf L τb γ r a.1 (rowPt L pt a.1) a.2).2 := by
  unfold segsOf partSegs
  by_cases hs : s < nt L
  · rw [ite_eq_left hs, List.getElem?_append_left (by simpa using hs), List.getElem?_map,
      List.getElem?_range hs]
    rfl
  · rw [ite_eq_right hs, List.getElem?_append_right (by simp; omega), flat_getElem?]
    simp only [List.length_map, List.length_range, List.getElem?_map]
    cases acc[(s - nt L) / 2]? <;> rfl

omit [DecidableEq R] in
theorem host_cvals (τb γ r env : List R) (k : Nat) (pt : List R) (base : Nat) :
    (groupOf L τb γ r k pt base).1.cl.map (fun c => c.v.eval (wire zero env)) = hostVals env base := by
  simp [groupOf, hostVals, Lin.eval_at, wire]

omit [DecidableEq R] in
theorem ptr_cvals (τb γ r env : List R) (k : Nat) (pt : List R) (base : Nat) :
    (groupOf L τb γ r k pt base).2.cl.map (fun c => c.v.eval (wire zero env)) = ptrVals L env base := by
  simp [groupOf, ptrVals, Lin.eval_at, wire, List.map_flatMap]

omit [DecidableEq R] in
theorem group_claimVals (τb γ r env : List R) (k : Nat) (pt : List R) (base : Nat)
    (hb : base + (2 + 2 * L.d) ≤ env.length) (g : SSeg R (List R))
    (hg : g = (groupOf L τb γ r k pt base).1 ∨ g = (groupOf L τb γ r k pt base).2) :
    ClaimVals env g.cl (g.cl.map fun c => c.v.eval (wire zero env)) := by
  have h := ClaimVals.map (env := env) (fun c => c) (fun c => c.v.eval (wire zero env)) g.cl ?_
  · rwa [List.map_id'] at h
  intro c hc
  have hw : ∃ w, c.v = Lin.at' w ∧ w < env.length := by
    rcases hg with rfl | rfl
    · simp only [groupOf, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨base, rfl, by omega⟩
      · exact ⟨base + 1, rfl, by omega⟩
    · simp only [groupOf, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨t, ht, rfl | rfl⟩ := hc
      · exact ⟨base + 2 + t, rfl, by omega⟩
      · exact ⟨base + 2 + L.d + t, rfl, by omega⟩
  obtain ⟨w, hcw, hwl⟩ := hw
  show Val env c.v (c.v.eval (wire zero env))
  rw [hcw, Lin.eval_at]
  exact Val.at hwl

omit [DecidableEq R] in
theorem part_claimVals (τb γ r env : List R) (n0 k : Nat) (hk : k < nt L) (hn : n0 + nt L ≤ env.length) :
    ClaimVals env (partSeg L τb γ r n0 k).cl
      ((partSeg L τb γ r n0 k).cl.map fun c => c.v.eval (wire zero env)) := by
  have h := ClaimVals.map (env := env) (fun c => c) (fun c => c.v.eval (wire zero env))
    (partSeg L τb γ r n0 k).cl ?_
  · rwa [List.map_id'] at h
  intro c hc
  simp only [partSeg, partClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  show Val env (Lin.at' (n0 + k)) ((Lin.at' (n0 + k)).eval (wire zero env))
  rw [Lin.eval_at]
  exact Val.at (by omega)

/-- The table of segment `s` of the shared batch: a part at its entry point, or a host's host or pointer
segment at its row point. -/
def segTab (r pt : List R) (acc : List (Nat × Nat)) (s : Nat) : Nat → R :=
  if s < nt L then tgtTab L.nv (L.part s).wk (L.part s).ap (r.take (L.part s).wk) (One.bits W)
  else match acc[(s - nt L) / 2]? with
    | some a => if (s - nt L) % 2 = 0 then
        hostTab L.nv (L.host a.1).ah ((rowPt L pt a.1).drop (L.host a.1).pv) (One.bits W)
      else hostTab L.nv (L.host a.1).ap (rowPt L pt a.1) (One.bits W)
    | none => fun _ => zero

omit [DecidableEq R] in
theorem segTab_part (r pt : List R) (acc : List (Nat × Nat)) (s : Nat) (hs : s < nt L) :
    segTab L W r pt acc s = tgtTab L.nv (L.part s).wk (L.part s).ap (r.take (L.part s).wk) (One.bits W) := by
  unfold segTab; rw [ite_eq_left hs]

omit [DecidableEq R] in
theorem segTab_of (r pt : List R) (acc : List (Nat × Nat)) (s : Nat) (hs : ¬ s < nt L) (a : Nat × Nat)
    (ha : acc[(s - nt L) / 2]? = some a) :
    segTab L W r pt acc s = if (s - nt L) % 2 = 0 then
        hostTab L.nv (L.host a.1).ah ((rowPt L pt a.1).drop (L.host a.1).pv) (One.bits W)
      else hostTab L.nv (L.host a.1).ap (rowPt L pt a.1) (One.bits W) := by
  unfold segTab; rw [ite_eq_right hs, ha]

omit [DecidableEq R] in
theorem segTab_host (r pt : List R) (acc : List (Nat × Nat)) (q : Nat) (a : Nat × Nat) (ha : acc[q]? = some a) :
    segTab L W r pt acc (nt L + 2 * q)
      = hostTab L.nv (L.host a.1).ah ((rowPt L pt a.1).drop (L.host a.1).pv) (One.bits W) := by
  rw [segTab_of L W r pt acc _ (by omega) a (by rw [show (nt L + 2 * q - nt L) / 2 = q by omega]; exact ha),
    ite_eq_left (by omega)]

omit [DecidableEq R] in
theorem segTab_ptr (r pt : List R) (acc : List (Nat × Nat)) (q : Nat) (a : Nat × Nat) (ha : acc[q]? = some a) :
    segTab L W r pt acc (nt L + 2 * q + 1) = hostTab L.nv (L.host a.1).ap (rowPt L pt a.1) (One.bits W) := by
  rw [segTab_of L W r pt acc _ (by omega) a (by rw [show (nt L + 2 * q + 1 - nt L) / 2 = q by omega]; exact ha),
    ite_eq_right (by omega)]

/-- **A false part value or row value is caught by the shared batch.** -/
theorem shared_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid)
    (hpv : L.PartsValid) (z r pt : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w)
    (hpt : pt.length = L.rn) (n0 : Nat) (acc : List (Nat × Nat)) (env : List R) (hn0 : n0 + nt L ≤ env.length)
    (hacc : AccOk L acc L.K env)
    (hbad : BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0 ∨ BadAcc L W z r pt env acc)
    (i : Nat) (dr : List R) :
    Bound Q msg S (sharedProg node (segsOf L ((shape L).τb z) ((shape L).γ z) r pt n0 acc) env.length) i dr env
      (shN (R := R) L) (shX (R := R) L) := by
  have hτ : ((shape L).τb z : List R).length = 6 := (tabLink (R := R) L W).len_τb hz
  have hK : ∀ a ∈ acc, a.1 < L.K := fun a ha => by
    have : a.1 ∈ acc.map (·.1) := List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hacc.idx, List.mem_range] at this; exact this
  have hrp : ∀ a ∈ acc, (rowPt L pt a.1).length = (L.host a.1).n := fun a ha => by
    unfold rowPt
    rw [List.length_take, hpt]
    exact Nat.min_eq_left (L.n_le_rn (hK a ha))
  have hN := sharedN_full (R := R) L ((shape L).τb z) ((shape L).γ z) r pt n0 acc hacc.idx
  have hlook := segs_getElem? L ((shape L).τb z) ((shape L).γ z) r pt n0 acc
  generalize segsOf L ((shape L).τb z) ((shape L).γ z) r pt n0 acc = G at hlook hN ⊢
  have hQ' : ∀ s g, G[s]? = some g → ∀ x : List R, x.length = g.f → ∀ e, Q (g.pt x) e = true →
      mle (segTab L W r pt acc s) x = e := by
    intro s g hs x hx e he
    rw [hlook] at hs
    by_cases hlt : s < nt L
    · rw [ite_eq_left hlt] at hs
      cases hs
      have hk : s < L.parts.length := hlt
      have hsv := hpv.sv6 _ hk
      have hfit := hpv.fits _ hk
      have hwk := hpv.wkw _ hk
      rw [segTab_part L W r pt acc s hlt,
        ← tgtPt_mle L.nv (L.part s).wk (L.part s).ap (One.bits W) (by rw [List.length_take, hr]; omega)
          (by rw [hx]; show (L.part s).sv ≤ (L.part s).tv - (L.part s).wk; omega) (by rw [hx]; rfl)]
      exact hQ _ e he
    · rw [ite_eq_right hlt] at hs
      cases hacs : acc[(s - nt L) / 2]? with
      | none => rw [hacs] at hs; simp at hs
      | some a =>
        rw [hacs] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        subst hs
        have ha : a ∈ acc := List.mem_of_getElem? hacs
        have hl1 := hrp a ha
        have hk := hK a ha
        have := hQ _ e he
        rw [segTab_of L W r pt acc s hlt a hacs]
        by_cases hp : (s - nt L) % 2 = 0
        · simp only [hp, ↓reduceIte] at hx this ⊢
          rw [← hostPt_mle L.nv (L.host a.1).ah (One.bits W)
            (by simp only [PHost.n] at hl1; simp only [List.length_drop, PHost.ah]; omega)
            (by simp [groupOf] at hx; simp [hx, PHost.ah, AHost.stride]; have := hv.st6 _ hk; omega)]
          exact this
        · simp only [hp, ↓reduceIte] at hx this ⊢
          rw [← hostPt_mle L.nv (L.host a.1).ap (One.bits W) hl1
            (by simp [groupOf] at hx; simp [hx, PHost.ap, AHost.stride])]
          exact this
  let vals : Nat → List R := fun s => ((G[s]?).map fun g => g.cl.map fun c => c.v.eval (wire zero env)).getD []
  have hv' : ∀ s g, G[s]? = some g → ClaimVals env g.cl (vals s) := by
    intro s g hs
    show ClaimVals env g.cl (((G[s]?).map _).getD [])
    rw [hs]
    show ClaimVals env g.cl (g.cl.map fun c => c.v.eval (wire zero env))
    rw [hlook] at hs
    by_cases hlt : s < nt L
    · rw [ite_eq_left hlt] at hs
      cases hs
      exact part_claimVals L _ _ r env n0 s hlt hn0
    · rw [ite_eq_right hlt] at hs
      cases hacs : acc[(s - nt L) / 2]? with
      | none => rw [hacs] at hs; simp at hs
      | some a =>
        rw [hacs] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        have hg := hs.symm
        refine group_claimVals L ((shape L).τb z) ((shape L).γ z) r env a.1 (rowPt L pt a.1) a.2
          (hacc.lens a (List.mem_of_getElem? hacs)) g ?_
        by_cases hp : (s - nt L) % 2 = 0 <;> simp [hp] at hg <;> simp [hg]
  rw [← hN.1]
  rcases hbad with ⟨q, hq, hb⟩ | ⟨a, ha, hb⟩
  · have hq' : q < nt L := hq
    have hg₀ : G[q]? = some (partSeg L ((shape L).τb z) ((shape L).γ z) r n0 q) := by
      rw [hlook, ite_eq_left hq']
    have hcl : (partSeg L ((shape L).τb z) ((shape L).γ z) r n0 q).cl.length = 1 := rfl
    have hB := Bound.shared (Q := Q) (msg := msg) h2 hS node h0 h1 hnd G (segTab L W r pt acc) hQ' hv' q _ hg₀ (by
      show (((G[q]?).map _).getD []) ≠ _
      rw [hg₀, Option.map_some, Option.getD_some, segTab_part L W r pt acc q hq']
      show [(Lin.at' (n0 + q)).eval (wire zero env)]
        ≠ [sumTo (fun x => CommRingOps.mul (partW L ((shape L).τb z) ((shape L).γ z) q x)
          (tgtTab L.nv (L.part q).wk (L.part q).ap (r.take (L.part q).wk) (One.bits W) x)) (2 ^ (L.part q).free)]
      rw [Lin.eval_at, part_claim_truth L W hpv _ _ r hτ q hq]
      intro heq
      exact hb (List.cons.inj heq).1) i dr
    refine Bound.mono hB ?_
    rw [hcl, hN.2]; unfold shX; omega
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    have hqa : acc[q]? = some acc[q] := List.getElem?_eq_getElem hq
    have hl1 := hrp _ ha
    have hk := hK _ ha
    have hcl1 : (groupOf L ((shape L).τb z) ((shape L).γ z) r acc[q].1 (rowPt L pt acc[q].1) acc[q].2).1.cl.length = 2 := by
      simp [groupOf]
    have hcl2 : (groupOf L ((shape L).τb z) ((shape L).γ z) r acc[q].1 (rowPt L pt acc[q].1) acc[q].2).2.cl.length = 2 * L.d := by
      simp only [groupOf]; exact length_flatMap_pair _ _ _
    rcases hb with hb | hb
    · have hg₀ : G[nt L + 2 * q]?
          = some (groupOf L ((shape L).τb z) ((shape L).γ z) r acc[q].1 (rowPt L pt acc[q].1) acc[q].2).1 := by
        rw [hlook, ite_eq_right (by omega), show (nt L + 2 * q - nt L) / 2 = q by omega, hqa]
        simp
      have hB := Bound.shared (Q := Q) (msg := msg) h2 hS node h0 h1 hnd G (segTab L W r pt acc) hQ' hv'
        (nt L + 2 * q) _ hg₀ (by
        show (((G[nt L + 2 * q]?).map _).getD []) ≠ _
        rw [hg₀, Option.map_some, Option.getD_some, host_cvals, segTab_host L W r pt acc q _ hqa]
        show _ ≠ List.map _ _
        rw [show (groupOf L ((shape L).τb z) ((shape L).γ z) r acc[q].1 (rowPt L pt acc[q].1) acc[q].2).1.f
            = (L.host acc[q].1).st from rfl,
          host_truths L W z r hz _ hk hv _ hl1]
        exact hb) i dr
      refine Bound.mono hB ?_
      rw [hcl1, hN.2]; unfold shX; omega
    · have hg₀ : G[nt L + 2 * q + 1]?
          = some (groupOf L ((shape L).τb z) ((shape L).γ z) r acc[q].1 (rowPt L pt acc[q].1) acc[q].2).2 := by
        rw [hlook, ite_eq_right (by omega), show (nt L + 2 * q + 1 - nt L) / 2 = q by omega, hqa]
        simp [show (nt L + 2 * q + 1 - nt L) % 2 = 1 by omega]
      have hB := Bound.shared (Q := Q) (msg := msg) h2 hS node h0 h1 hnd G (segTab L W r pt acc) hQ' hv'
        (nt L + 2 * q + 1) _ hg₀ (by
        show (((G[nt L + 2 * q + 1]?).map _).getD []) ≠ _
        rw [hg₀, Option.map_some, Option.getD_some, ptr_cvals, segTab_ptr L W r pt acc q _ hqa]
        show _ ≠ List.map _ _
        rw [show (groupOf L ((shape L).τb z) ((shape L).γ z) r acc[q].1 (rowPt L pt acc[q].1) acc[q].2).2.f = 6 from rfl,
          ptr_truths L W _ _ r hr _ hv _ hl1]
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

omit [DecidableEq R] in
theorem hostVals_ext (env e : List R) (base : Nat) (h : base + (2 + 2 * L.d) ≤ env.length) :
    hostVals (env ++ e) base = hostVals env base ∧ ptrVals L (env ++ e) base = ptrVals L env base := by
  constructor
  · unfold hostVals
    rw [getD_append_lt' (by omega), getD_append_lt' (by omega)]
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

omit [DecidableEq R] in
theorem eq_of_add_zero (h2 : Char2 R) {a b : R} (h : add a b = zero) : a = b := by
  have : a = add (add a b) b := by rw [add_assoc, add_self_char2 h2, add_zero]
  rw [this, h, zero_add]

/-- Host `a.1`'s term of the row final check, on its value wires from `a.2`: `eq(τ_k, pt_k)` and the
selector of the zero suffix, times the row summand of the values. -/
def hostTerm (z pt : List R) (lam lam2 : R) (env : List R) (a : Nat × Nat) : R :=
  CommRingOps.mul (hostScale L z pt a.1)
    (rowSummandModel L.d ((shape L).μ z a.1) (env.getD a.2 zero) (env.getD (a.2 + 1) zero)
      ((List.range L.d).foldl (fun p i => CommRingOps.mul p (env.getD (a.2 + 2 + i) zero)) one)
      (fun i => ((shape L).α z a.1).getD i zero) (fun i => env.getD (a.2 + 2 + i) zero)
      (fun i => env.getD (a.2 + 2 + L.d + i) zero) lam lam2)

/-- The terms of the hosts so far. -/
def accSum (z pt : List R) (lam lam2 : R) (env : List R) (acc : List (Nat × Nat)) : R :=
  sumTo (fun q => hostTerm L z pt lam lam2 env (acc.getD q (0, 0))) acc.length

omit [DecidableEq R] in
theorem hostTerm_ext (z pt : List R) (lam lam2 : R) (env e : List R) (a : Nat × Nat)
    (h : a.2 + (2 + 2 * L.d) ≤ env.length) :
    hostTerm L z pt lam lam2 (env ++ e) a = hostTerm L z pt lam lam2 env a := by
  have e1 : (env ++ e).getD a.2 zero = env.getD a.2 zero := getD_append_lt' (by omega)
  have e2 : (env ++ e).getD (a.2 + 1) zero = env.getD (a.2 + 1) zero := getD_append_lt' (by omega)
  have e3 : (List.range L.d).foldl (fun p i => CommRingOps.mul p ((env ++ e).getD (a.2 + 2 + i) zero)) one
      = (List.range L.d).foldl (fun p i => CommRingOps.mul p (env.getD (a.2 + 2 + i) zero)) one :=
    One.foldl_congr' _ _ _ _ fun p i hi => by
      rw [getD_append_lt' (by have := List.mem_range.mp hi; omega)]
  have e4 : sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z a.1).getD i zero)
        ((env ++ e).getD (a.2 + 2 + i) zero)) ((env ++ e).getD (a.2 + 2 + L.d + i) zero)) L.d
      = sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z a.1).getD i zero)
        (env.getD (a.2 + 2 + i) zero)) (env.getD (a.2 + 2 + L.d + i) zero)) L.d :=
    sumTo_congr _ fun i hi => by rw [getD_append_lt' (by omega), getD_append_lt' (by omega)]
  unfold hostTerm rowSummandModel
  rw [e1, e2, e3, e4]

omit [DecidableEq R] in
theorem accSum_ext (z pt : List R) (lam lam2 : R) (env e : List R) (acc : List (Nat × Nat))
    (h : ∀ a ∈ acc, a.2 + (2 + 2 * L.d) ≤ env.length) :
    accSum L z pt lam lam2 (env ++ e) acc = accSum L z pt lam lam2 env acc := by
  unfold accSum
  refine sumTo_congr _ fun q hq => hostTerm_ext L z pt lam lam2 env e _ (h _ ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
  exact List.getElem_mem hq

omit [DecidableEq R] in
theorem accSum_snoc (z pt : List R) (lam lam2 : R) (env : List R) (acc : List (Nat × Nat)) (a : Nat × Nat) :
    accSum L z pt lam lam2 env (acc ++ [a])
      = add (accSum L z pt lam lam2 env acc) (hostTerm L z pt lam lam2 env a) := by
  unfold accSum
  rw [List.length_append, List.length_singleton]
  show add (sumTo _ acc.length) _ = _
  congr 1
  · exact sumTo_congr _ fun q hq => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq, ← List.getD_eq_getElem?_getD]
  · show hostTerm L z pt lam lam2 env ((acc ++ [a]).getD acc.length (0, 0)) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

omit [DecidableEq R] in
/-- **The program's term of a host is `hostTerm` on the host's wires.** -/
theorem hostTerm_eq (z pt : List R) (lam lam2 : R) (env : List R) (k base : Nat) (hd : 0 < L.d) :
    hostTerm L z pt lam lam2 env (k, base)
      = CommRingOps.mul (hostScale L z pt k) (add (CommRingOps.mul ((shape L).μ z k)
          (CommRingOps.mul (env.getD base zero) (add
            (((List.range (L.d - 1)).map (base + 2 + 1 + ·)).foldl (fun b w => CommRingOps.mul b (env.getD w zero))
              (env.getD (base + 2) zero))
            (CommRingOps.mul lam2 (env.getD (base + 1) zero)))))
        (CommRingOps.mul lam (add zero (sumTo (fun t => CommRingOps.mul (((shape L).α z k).getD (0 + t) zero)
          (CommRingOps.mul (env.getD (base + 2 + (0 + t)) zero) (env.getD (base + 2 + L.d + (0 + t)) zero))) L.d)))) := by
  have e3 : sumTo (fun t => CommRingOps.mul (((shape L).α z k).getD (0 + t) zero)
        (CommRingOps.mul (env.getD (base + 2 + (0 + t)) zero) (env.getD (base + 2 + L.d + (0 + t)) zero))) L.d
      = sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z k).getD i zero) (env.getD (base + 2 + i) zero))
        (env.getD (base + 2 + L.d + i) zero)) L.d :=
    sumTo_congr _ fun t _ => by rw [Nat.zero_add, mul_assoc]
  rw [prod_fold (fun w => env.getD w zero) (base + 2) L.d hd, e3]
  show CommRingOps.mul (hostScale L z pt k)
      (add (CommRingOps.mul (CommRingOps.mul ((shape L).μ z k) (env.getD base zero))
          (add ((List.range L.d).foldl (fun p i => CommRingOps.mul p (env.getD (base + 2 + i) zero)) one)
            (CommRingOps.mul lam2 (env.getD (base + 1) zero))))
        (CommRingOps.mul lam (sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z k).getD i zero)
          (env.getD (base + 2 + i) zero)) (env.getD (base + 2 + L.d + i) zero)) L.d))) = _
  field_alg

/-- **With true row values the hosts' terms are the row sum-check's summand at the point.** -/
theorem accSum_true (z r pt : List R) (lam lam2 : R) (env : List R) (acc : List (Nat × Nat)) (k : Nat)
    (hidx : acc.map (·.1) = List.range k)
    (htrue : ∀ a ∈ acc, hostVals env a.2 = hostTru L W z a.1 (rowPt L pt a.1) ∧
      ptrVals L env a.2 = ptrTru L W r a.1 (rowPt L pt a.1)) :
    accSum L z pt lam lam2 env acc
      = sumTo (fun k' => CommRingOps.mul (ZeroSuffix.suffix ((tabLink (R := R) L W).n k') pt)
          (evalMle ((tabLink L W).rowT z r lam lam2 k') (pt.take ((tabLink (R := R) L W).n k')))) k := by
  have hlen : acc.length = k := by
    have := congrArg List.length hidx
    simpa using this
  unfold accSum
  rw [hlen]
  refine sumTo_congr _ fun q hq => ?_
  have hq' : q < acc.length := by omega
  have hget : acc.getD q (0, 0) = acc[q] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some]
  have h1 : acc[q].1 = q := by
    have := congrArg (fun l => l[q]?) hidx
    simpa [List.getElem?_map, List.getElem?_eq_getElem hq', List.getElem?_range hq] using this
  obtain ⟨hh, hp⟩ := htrue acc[q] (List.getElem_mem hq')
  rw [hget]
  generalize acc[q] = a at h1 hh hp
  obtain ⟨k', base⟩ := a
  dsimp only at h1 hh hp
  subst h1
  unfold hostVals hostTru at hh
  obtain ⟨hen, hco⟩ := List.cons.inj hh
  have hval := (List.cons.inj hco).1
  have hcm := flatMap_pair_eq _ _ _ _ L.d hp
  rw [PLink.rowT_end]
  have e3 : (List.range L.d).foldl (fun p i => CommRingOps.mul p (env.getD (base + 2 + i) zero)) one
      = (List.range L.d).foldl (fun a i => CommRingOps.mul a (mle ((tabLink L W).chE r k' i) (rowPt L pt k'))) one :=
    One.foldl_congr' _ _ _ _ fun p i hi => by rw [(hcm i (List.mem_range.mp hi)).1]
  have e4 : sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z k').getD i zero)
        (env.getD (base + 2 + i) zero)) (env.getD (base + 2 + L.d + i) zero)) L.d
      = sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z k').getD i zero)
        (mle ((tabLink L W).chE r k' i) (rowPt L pt k'))) (mle ((tabLink L W).miE r k' i) (rowPt L pt k'))) L.d :=
    sumTo_congr _ fun i hi => by rw [(hcm i hi).1, (hcm i hi).2]
  show CommRingOps.mul (CommRingOps.mul (ZeroSuffix.suffix (L.host k').n pt) (mle (eqTab ((shape L).τ z k')) (rowPt L pt k')))
      (add (CommRingOps.mul (CommRingOps.mul ((shape L).μ z k') (env.getD base zero))
          (add ((List.range L.d).foldl (fun p i => CommRingOps.mul p (env.getD (base + 2 + i) zero)) one)
            (CommRingOps.mul lam2 (env.getD (base + 1) zero))))
        (CommRingOps.mul lam (sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z k').getD i zero)
          (env.getD (base + 2 + i) zero)) (env.getD (base + 2 + L.d + i) zero)) L.d)))
    = CommRingOps.mul (ZeroSuffix.suffix (L.host k').n pt) (CommRingOps.mul (mle (eqTab ((shape L).τ z k')) (rowPt L pt k'))
      (add (CommRingOps.mul (CommRingOps.mul ((shape L).μ z k') (mle ((tabLink L W).enR k') (rowPt L pt k')))
          (add ((List.range L.d).foldl (fun a i => CommRingOps.mul a (mle ((tabLink L W).chE r k' i) (rowPt L pt k'))) one)
            (CommRingOps.mul lam2 (mle ((tabLink L W).vR z k') (rowPt L pt k')))))
        (CommRingOps.mul lam (sumTo (fun i => CommRingOps.mul (CommRingOps.mul (((shape L).α z k').getD i zero)
          (mle ((tabLink L W).chE r k' i) (rowPt L pt k'))) (mle ((tabLink L W).miE r k' i) (rowPt L pt k'))) L.d))))
  rw [hen, hval, e3, e4]
  field_alg

/-- **The hosts' values.** After the one row sum-check ended at `pt` with the claim `c'`: if `c'` is not the
summand of every host at `pt`, or a part's value is false, or a row value so far is false, the hosts' values
from `k` on, the final check and the shared batch are accepted on at most `shX / |S|` of their coins. -/
theorem hosts_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3)
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid) (hpv : L.PartsValid)
    (z r pt : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (hpt : pt.length = L.rn)
    (lam lam2 : R) (n0 : Nat) (c' : R) :
    ∀ (j k : Nat) (env : List R) (sum : Lin R) (acc : List (Nat × Nat)) (i : Nat) (dr : List R),
      j + k = L.K → n0 + nt L ≤ env.length → AccOk L acc k env →
      Val env sum (add c' (accSum L z pt lam lam2 env acc)) →
      (c' ≠ evalMle ((tabLink L W).rowTAll z r lam lam2) pt ∨
        BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0 ∨ BadAcc L W z r pt env acc) →
      Bound Q msg S (hostsProg L node z r pt lam lam2 n0 j k env.length sum acc) i dr env
        (shN (R := R) L) (shX (R := R) L)
  | 0, k, env, sum, acc, i, dr, hjk, hn0, hacc, hsum, hbad => by
    have hk : k = L.K := by omega
    subst hk
    show Bound Q msg S (.check sum (sharedProg node (segsOf L ((shape L).τb z) ((shape L).γ z) r pt n0 acc) env.length))
      i dr env _ _
    refine Bound.check fun hc0 => ?_
    rw [hsum.here] at hc0
    by_cases hb : BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0 ∨ BadAcc L W z r pt env acc
    · exact shared_bad (msg := msg) L W h2 hS node h0 h1 hnd hQ hv hpv z r pt hz hr hpt n0 acc env hn0 hacc hb i dr
    · exfalso
      have hne : c' ≠ evalMle ((tabLink L W).rowTAll z r lam lam2) pt := hbad.resolve_right hb
      apply hne
      have htrue : ∀ a ∈ acc, hostVals env a.2 = hostTru L W z a.1 (rowPt L pt a.1) ∧
          ptrVals L env a.2 = ptrTru L W r a.1 (rowPt L pt a.1) := fun a ha =>
        ⟨Classical.byContradiction fun h => hb (Or.inr ⟨a, ha, Or.inl h⟩),
          Classical.byContradiction fun h => hb (Or.inr ⟨a, ha, Or.inr h⟩)⟩
      rw [eq_of_add_zero h2 hc0, accSum_true L W z r pt lam lam2 env acc L.K hacc.idx htrue,
        (tabLink L W).rowTAll_end z r pt lam lam2 hpt]
      rfl
  | j + 1, k, env, sum, acc, i, dr, hjk, hn0, hacc, hsum, hbad => by
    have hk : k < L.K := by omega
    have hd0 := hv.chunks
    show Bound Q msg S (recvs (2 + 2 * L.d) (
        prodChain (Lin.at' (env.length + 2)) ((List.range (L.d - 1)).map (env.length + 2 + 1 + ·))
          (env.length + (2 + 2 * L.d)) fun prod n1 =>
        ohChain ((shape L).α z k) (env.length + 2) (env.length + 2 + L.d) (Lin.const zero) L.d 0 n1 fun oh n2 =>
        .mul (Lin.at' env.length)
          (prod.plus ((Lin.at' (env.length + 1)).smul lam2))
          (hostsProg L node z r pt lam lam2 n0 j (k + 1) (n2 + 1)
            (sum.plus ((((Lin.at' n2).smul ((shape L).μ z k)).plus (oh.smul lam)).smul (hostScale L z pt k)))
            (acc ++ [(k, env.length)])))) i dr env _ _
    refine Bound.recvs (s := 2 + 2 * L.d) ?_
    generalize hms : (List.range (2 + 2 * L.d)).map (fun t => msg (i + t) dr) = ms
    have hmsl : ms.length = 2 + 2 * L.d := by rw [← hms]; simp
    have hl2 : (env ++ ms).length = env.length + (2 + 2 * L.d) := by simp [hmsl]
    show Bound Q msg S (prodChain _ _ (env.length + (2 + 2 * L.d)) _) _ _ (env ++ ms) _ _
    rw [← hl2]
    refine prodChain_bound (fun w => (env ++ ms).getD w zero) _ _ _ (env ++ ms) (Val.at (by omega))
      (fun w hw => ⟨by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        rw [List.mem_range] at ht; omega, rfl⟩) fun e f hf => ?_
    refine ohChain_bound ((shape L).α z k) (env.length + 2) (env.length + 2 + L.d)
      (fun t => (env ++ ms).getD (env.length + 2 + t) zero)
      (fun t => (env ++ ms).getD (env.length + 2 + L.d + t) zero) L.d 0 (Lin.const zero) zero
      (env ++ ms ++ e) (Val.const _ _) (fun t ht => ⟨by simp; omega, by simp; omega,
        getD_append_lt' (by omega), getD_append_lt' (by omega)⟩) fun e' f'' hf'' => ?_
    refine Bound.mul ?_
    have hen := (((Val.at (env := env ++ ms) (i := env.length) (by omega)).ext e).ext e').here
    have hvs := (((Val.at (env := env ++ ms) (i := env.length + 1) (by omega)).ext e).ext e')
    rw [hen, ((hf.ext e').plus (hvs.smul lam2)).here]
    have hterm := hostTerm_eq L z pt lam lam2 (env ++ ms) k env.length hd0
    generalize hx : CommRingOps.mul ((env ++ ms).getD env.length zero) (add
      ((List.map (env.length + 2 + 1 + ·) (List.range (L.d - 1))).foldl
        (fun b w => CommRingOps.mul b ((env ++ ms).getD w zero))
        ((env ++ ms).getD (env.length + 2) zero))
      (CommRingOps.mul lam2 ((env ++ ms).getD (env.length + 1) zero))) = x at hterm ⊢
    have hl5 : (env ++ ms ++ e ++ e' ++ [x]).length = (env ++ ms ++ e ++ e').length + 1 := by simp; omega
    rw [← hl5]
    have hsplit : env ++ ms ++ e ++ e' ++ [x] = env ++ (ms ++ e ++ e' ++ [x]) := by simp
    have hsplit2 : env ++ ms ++ e ++ e' ++ [x] = (env ++ ms) ++ (e ++ e' ++ [x]) := by simp
    have hval : Val (env ++ ms ++ e ++ e' ++ [x])
        (sum.plus ((((Lin.at' (env ++ ms ++ e ++ e').length).smul ((shape L).μ z k)).plus (f''.smul lam)).smul
          (hostScale L z pt k)))
        (add c' (accSum L z pt lam lam2 (env ++ ms ++ e ++ e' ++ [x]) (acc ++ [(k, env.length)]))) := by
      have hv1 := (((hsum.ext ms).ext e).ext e').ext [x]
      have hv := hv1.plus ((((val_last (env ++ ms ++ e ++ e') x).smul ((shape L).μ z k)).plus
        ((hf''.ext [x]).smul lam)).smul (hostScale L z pt k))
      have he : add c' (accSum L z pt lam lam2 (env ++ ms ++ e ++ e' ++ [x]) (acc ++ [(k, env.length)]))
          = add (add c' (accSum L z pt lam lam2 env acc)) (hostTerm L z pt lam lam2 (env ++ ms) (k, env.length)) := by
        rw [accSum_snoc]
        conv => lhs; rw [hsplit, accSum_ext L z pt lam lam2 env _ acc hacc.lens, ← hsplit, hsplit2,
          hostTerm_ext L z pt lam lam2 (env ++ ms) _ (k, env.length) (by simp [hmsl])]
        rw [add_assoc]
      rw [he, hterm]
      exact hv
    refine hosts_bound h2 hS node h0 h1 hnd hQ hv hpv z r pt hz hr hpt lam lam2 n0 c' j (k + 1) _ _ _ _ _
      (by omega) (by simp; omega)
      ⟨by rw [List.map_append, hacc.idx, List.range_succ]; rfl, fun a ha => ?_⟩ hval ?_
    · rcases List.mem_append.mp ha with ha | ha
      · have g2 := hacc.lens a ha
        simp at g2 ⊢; omega
      · rw [List.mem_singleton] at ha; subst ha
        simp [hmsl] <;> omega
    · rcases hbad with hne | ⟨q, hq, hb⟩ | ⟨a, ha, hb⟩
      · exact Or.inl hne
      · refine Or.inr (Or.inl ⟨q, hq, ?_⟩)
        rw [hsplit, getD_append_lt' (by unfold nt at hn0; omega)]
        exact hb
      · refine Or.inr (Or.inr ⟨a, List.mem_append_left _ ha, ?_⟩)
        have g2 := hacc.lens a ha
        rw [hsplit, (hostVals_ext L _ _ _ g2).1, (hostVals_ext L _ _ _ g2).2]
        exact hb

end Tail

/-! ## 10. `λ, λ2` and the one row sum-check -/

section Rows

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}
variable (L : PLay) (W : Nat → Nat)

omit [DecidableEq R] in
theorem tabLink_valid (hv : L.RowValid) : (tabLink (R := R) L W).Valid := ⟨fun k hk => hv.fit k hk, hv.chunks⟩

/-- **The row side.** If the one target is not the hosts' row sum, or a part's value is false, the row
sum-check, the hosts' values and the shared batch are accepted on at most `(D · rn + shX) / |S|` of their
coins. -/
theorem rows_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid) (hpv : L.PartsValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (lam lam2 : R)
    (env : List R) (wa wr n0 : Nat) (hwa : wa < env.length) (hwr : wr < env.length) (hn0 : n0 + nt L ≤ env.length)
    (i : Nat) (dr : List R)
    (hbad : (tabLink L W).targetAll z r lam lam2 (env.getD wa zero) (env.getD wr zero)
        ≠ cubeSum ((tabLink L W).rowTAll z r lam lam2) L.rn ∨
      BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0) :
    Bound Q msg S (rounds node L.D L.rn env.length (targetForm L z r lam lam2 wa wr) [] fun nw pt red =>
        hostsProg L node z r pt lam lam2 n0 L.K 0 nw red []) i dr env
      (L.rn + shN (R := R) L) (L.rn * L.D + shX (R := R) L) := by
  have hD : 0 < L.D := by unfold PLay.D; omega
  have htv : Val env (targetForm L z r lam lam2 wa wr)
      ((tabLink L W).targetAll z r lam lam2 (env.getD wa zero) (env.getD wr zero)) :=
    ((Val.at hwa).plus ((Val.at hwr).smul lam2)).plus (Val.const env _)
  have hcont : ∀ ρ ∈ tuples S L.rn, ∀ (ext : List R) (f' : Lin R) (c' : R), ext.length = L.D * L.rn →
      Val (env ++ ext) f' c' →
      (c' ≠ evalMle ((tabLink L W).rowTAll z r lam lam2) ρ ∨
        BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0) →
      Bound Q msg S (hostsProg L node z r ρ lam lam2 n0 L.K 0 (env ++ ext).length f' []) (i + L.D * L.rn) (dr ++ ρ)
        (env ++ ext) (shN (R := R) L) (shX (R := R) L) := by
    intro ρ hρ ext f' c' _ hf' hcase
    refine hosts_bound L W h2 hS node h0 h1 hnd hQ hv hpv z r ρ hz hr (tuples_length S _ ρ hρ) lam lam2 n0 c'
      L.K 0 (env ++ ext) f' [] _ _ (by omega) (by simp; omega) ⟨rfl, fun _ h => by simp at h⟩ ?_ ?_
    · have e : add c' (accSum L z ρ lam lam2 (env ++ ext) []) = c' := add_zero c'
      rw [e]; exact hf'
    · rcases hcase with h | ⟨q, hq, hne⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, hq, by rw [getD_append_lt' (by unfold nt at hn0; omega)]; exact hne⟩)
  rcases hbad with hb | hb
  · exact Bound.rounds (Q := Q) (msg := msg) h2 hS node h0 h1 (deg := L.D) (v := L.rn) hD hndD htv
      ((tabLink L W).rowTAll z r lam lam2) ((tabLink L W).rowTAll_valid z r lam lam2)
      ((tabLink L W).rowTAll_deg z r lam lam2) hb
      fun ρ hρ ext f' c' hl hf' hne => hcont ρ hρ ext f' c' hl hf' (Or.inl hne)
  · exact Bound.mono (Bound.rounds_any (Q := Q) (msg := msg) h2 node (deg := L.D) (v := L.rn) hD htv
      fun ρ hρ ext f' c' hl hf' => hcont ρ hρ ext f' c' hl hf' (Or.inr hb)) (Nat.le_add_left _ _)

/-- **`λ, λ2` separate a wrong `access`, a wrong `rv` and a row that is not one-hot.** If `access` is not
`Σ_k A_k(r)`, or `rv` is not `Σ_k R_k`, or the hosts' mirror sums do not add up to zero, or a part's value is
false, then `λ, λ2` and the row side are accepted on at most `(2 + D · rn + shX) / |S|` of their coins. -/
theorem lam_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid) (hpv : L.PartsValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (env : List R)
    (wa wr n0 : Nat) (hwa : wa < env.length) (hwr : wr < env.length) (hn0 : n0 + nt L ≤ env.length)
    (i : Nat) (dr : List R)
    (hbad : env.getD wa zero ≠ sumTo (fun k => (tabLink L W).Ak z r k) L.K ∨
      env.getD wr zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ (tabLink L W).OkSum z r ≠ zero ∨
      BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0) :
    Bound Q msg S (.coin fun lam => .coin fun lam2 =>
        rounds node L.D L.rn env.length (targetForm L z r lam lam2 wa wr) [] fun nw pt red =>
          hostsProg L node z r pt lam lam2 n0 L.K 0 nw red []) i dr env
      (2 + (L.rn + shN (R := R) L)) (2 + (L.rn * L.D + shX (R := R) L)) := by
  show Bound Q msg S (coins 2 fun l =>
      rounds node L.D L.rn env.length (targetForm L z r (l.getD 0 zero) (l.getD 1 zero) wa wr) [] fun nw pt red =>
        hostsProg L node z r pt (l.getD 0 zero) (l.getD 1 zero) n0 L.K 0 nw red []) i dr env _ _
  by_cases hp : BadPart L W ((shape L).τb z) ((shape L).γ z) r env n0
  · refine Bound.mono (Bound.coins_any (a := 2) fun l _ => ?_) (Nat.le_add_left _ _)
    exact rows_bound L W h2 hS node h0 h1 hnd hndD hQ hv hpv z r hz hr _ _ env wa wr n0 hwa hwr hn0 i _ (Or.inr hp)
  · have hb3 : env.getD wa zero ≠ sumTo (fun k => (tabLink L W).Ak z r k) L.K ∨
        env.getD wr zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ (tabLink L W).OkSum z r ≠ zero := by
      rcases hbad with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd h hp
    have hsep := lambda_separation S hS (sumTo (fun k => (tabLink L W).Ak z r k) L.K)
      (sumTo (fun k => (tabLink L W).Rk z k) L.K) ((tabLink L W).OkSum z r) (env.getD wa zero) (env.getD wr zero) hb3
    refine Bound.coins (a := 2) (fun l => decide (rowGap (sumTo (fun k => (tabLink L W).Ak z r k) L.K)
      (sumTo (fun k => (tabLink L W).Rk z k) L.K) ((tabLink L W).OkSum z r) (env.getD wa zero) (env.getD wr zero) l = zero))
      hsep fun l hl hA => ?_
    obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, l = [l0, l1] := by
      have := tuples_length S 2 l hl
      match l, this with
      | [l0, l1], _ => exact ⟨l0, l1, rfl⟩
    have hgap := (tabLink L W).all_gap (tabLink_valid L W hv) z r hz l0 l1 (env.getD wa zero) (env.getD wr zero)
    refine rows_bound L W h2 hS node h0 h1 hnd hndD hQ hv hpv z r hz hr l0 l1 env wa wr n0 hwa hwr hn0 i
      (dr ++ [l0, l1]) (Or.inl fun he => ?_)
    have : rowGap (sumTo (fun k => (tabLink L W).Ak z r k) L.K) (sumTo (fun k => (tabLink L W).Rk z k) L.K)
        ((tabLink L W).OkSum z r) (env.getD wa zero) (env.getD wr zero) [l0, l1] = zero :=
      hgap.symm.trans (by rw [he]; exact LawfulCommRing.sub_self _)
    exact absurd ((decide_eq_true this).symm.trans hA) (by decide)

end Rows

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
theorem partsForm_val (r : List R) (n0 : Nat) (env : List R) (hn : n0 + nt L ≤ env.length) :
    ∀ pl : List (Nat × Nat), (∀ k f, (k, f) ∈ pl → k < L.parts.length) →
      Val env (partsForm L r n0 pl) (selSum L r (fun k => env.getD (n0 + k) zero) pl)
  | [], _ => Val.const env zero
  | (k, f) :: pl, h => by
    have hk := h k f List.mem_cons_self
    refine (Val.smul _ (Val.at (by unfold nt at hn; omega))).plus
      (partsForm_val r n0 env hn pl fun k' f' h' => h k' f' (List.mem_cons_of_mem _ h'))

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

omit [DecidableEq R] in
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
`rv` is not `Σ_k R_k`, or the hosts' mirror sums do not add up to zero, the parts' values, `access`, the
index final and everything after are accepted on at most `(2 + D · rn + shX) / |S|` of their coins. -/
theorem index_tail (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (hndD : NodesDistinct node (L.D + 1))
    (hQ : ∀ x e, Q x e = true → mle (One.bits W) x = e) (hv : L.RowValid) (hpv : L.PartsValid) (hev : L.EntryValid)
    (z r : List R) (hz : z.length = (tabLink (R := R) L W).N0) (hr : r.length = L.w) (env : List R) (henv : 0 < env.length)
    (red : Lin R) (c' : R) (hred : Val env red c') (i : Nat) (dr : List R)
    (hbad : c' ≠ CommRingOps.mul (mle ((tabLink L W).aTab z) r) (mle ((tabLink L W).mTab z) r) ∨
      env.getD 0 zero ≠ sumTo (fun k => (tabLink L W).Rk z k) L.K ∨ (tabLink L W).OkSum z r ≠ zero) :
    Bound Q msg S (tailProg L node z r env.length red) i dr env
      (2 + (L.rn + shN (R := R) L)) (2 + (L.rn * L.D + shX (R := R) L)) := by
  have hτ : ((shape L).τb z : List R).length = 6 := (tabLink (R := R) L W).len_τb hz
  unfold tailProg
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
      (add (selSum L r (fun k => (env ++ ms ++ [acc]).getD (env.length + k) zero) L.place)
      (if L.indexed then CommRingOps.mul (((shape L).γ z).getD L.nc zero)
        (sumTo (fun b => CommRingOps.mul (eqTab ((shape L).τb z) b) (r.getD b zero)) L.w) else zero)) :=
    (partsForm_val L r env.length (env ++ ms ++ [acc]) (by omega) L.place (place_keys L)).plus
      (Val.const (env ++ ms ++ [acc]) _)
  refine Bound.mul ?_
  rw [hacc.here, hM.here]
  refine Bound.check fun hc0 => ?_
  generalize hMv : add (selSum L r (fun k => (env ++ ms ++ [acc]).getD (env.length + k) zero) L.place)
    (if L.indexed then CommRingOps.mul (((shape L).γ z).getD L.nc zero)
      (sumTo (fun b => CommRingOps.mul (eqTab ((shape L).τb z) b) (r.getD b zero)) L.w) else zero) = Mv at hc0 ⊢
  have hchk := ((((hred.ext ms).ext [acc]).ext [CommRingOps.mul acc Mv]).plus
    (by have := val_last (env ++ ms ++ [acc]) (CommRingOps.mul acc Mv); rwa [hE3] at this))
  rw [hchk.here] at hc0
  have hE4 : (env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]).length = env.length + nt L + 2 := by simp [hmsl]; omega
  rw [← hE4]
  have hgacc : (env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]).getD (env.length + nt L) zero = acc := by
    simp [List.getD_eq_getElem?_getD, hmsl]
  have hsplit : env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv] = env ++ (ms ++ [acc] ++ [CommRingOps.mul acc Mv]) := by
    simp
  have hg0 : (env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]).getD 0 zero = env.getD 0 zero := by
    rw [hsplit]; exact getD_append_lt' henv
  have hlam := lam_bound (Q := Q) (msg := msg) L W h2 hS node h0 h1 hnd hndD hQ hv hpv z r hz hr
    (env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]) (env.length + nt L) 0 env.length (by rw [hE4]; omega)
    (by rw [hE4]; omega) (by rw [hE4]; omega) (i + nt L + 1) dr
  rw [hgacc, hg0] at hlam
  rcases hbad with hb | hb | hb
  · by_cases htrue : ∀ q, q < L.parts.length →
        (env ++ ms ++ [acc]).getD (env.length + q) zero = partTru L W ((shape L).τb z) ((shape L).γ z) r q
    · refine hlam (Or.inl fun he => hb ?_)
      have hMv' : Mv = mle ((tabLink L W).mTab z) r := by
        rw [← hMv, mle_mTab L W z r hz hr hev]
        congr 1
        exact selSum_congr L r _ _ L.place fun k f hkf => by
          rw [htrue k (place_keys L k f hkf)]
          unfold partTru
          exact sumTo_congr _ fun c hc => by
            rw [part_truth L W hpv k (place_keys L k f hkf) _ r hτ hr c hc]
            rfl
      rw [(tabLink (R := R) L W).mle_aTab z r hr]
      show c' = CommRingOps.mul (sumTo (fun k => (tabLink L W).Ak z r k) L.K) _
      rw [← he, ← hMv']
      exact (eq_of_add_zero h2 hc0)
    · obtain ⟨q, hq⟩ := Classical.not_forall.mp htrue
      obtain ⟨hq, hne⟩ := Classical.not_imp.mp hq
      refine hlam (Or.inr (Or.inr (Or.inr ⟨q, hq, ?_⟩)))
      rw [show (env ++ ms ++ [acc] ++ [CommRingOps.mul acc Mv]).getD (env.length + q) zero
          = (env ++ ms ++ [acc]).getD (env.length + q) zero from
        getD_append_lt' (by simp [hmsl]; unfold nt at *; omega)]
      exact hne
  · exact hlam (Or.inr (Or.inl hb))
  · exact hlam (Or.inr (Or.inr (Or.inl hb)))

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

/-- The coins of the pointer link's run: `bind`'s, the index point, `λ, λ2`, the row point of the one row
sum-check, and the shared batch's. -/
def PLay.coins : Nat := L.N0 + (L.w + (2 + (L.rn + shN (R := R) L)))

/-- Its bound: the bind coins' and the index point's bad events, the index rounds, `λ, λ2`, the rounds of
the one row sum-check (`rn` of them, the most row variables a host has) and the shared batch of the parts,
host segments and pointer segments. -/
def PLay.X : Nat := ((6 + L.C) + (L.rn + L.K)) + ((2 * L.w + (L.rn + L.d)) +
  (L.w * 2 + (2 + (L.rn * L.D + shX (R := R) L))))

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
  show _ = 7 + ((L.hosts.map (·.n)).sum + L.K) + L.K * L.d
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
  have htb := toTab_bij S 7 L.d (L.hosts.map (·.n))
  have hmapN : 7 + ((L.hosts.map (·.n)).map fun n => n + 1 + L.d).sum = L.N0 := by
    simp [PLay.N0, List.map_map, Function.comp_def]
  rw [hmapN] at htb
  have hzlen : ∀ zR ∈ tuples S L.N0, (toTab 7 L.d (L.hosts.map (·.n)) zR).length = TL.N0 := fun zR h => by
    rw [tuples_length S _ _ (htb.1 zR h), hN0]
  have hrowle := L.n_le_rn hk
  have htail : ∀ (z r : List R), z.length = TL.N0 → r.length = L.w → ∀ (env : List R), 0 < env.length →
      ∀ (red : Lin R) (c' : R), Val env red c' → ∀ (i : Nat) (dr : List R),
      (c' ≠ CommRingOps.mul (mle (TL.aTab z) r) (mle (TL.mTab z) r) ∨
        env.getD 0 zero ≠ sumTo (fun k => TL.Rk z k) L.K ∨ TL.OkSum z r ≠ zero) →
      Bound Q msg S (tailProg L node z r env.length red) i dr env
        (2 + (L.rn + shN (R := R) L)) (2 + (L.rn * L.D + shX (R := R) L)) :=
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
          simp only [dite_eq_left hi']; exact (Classical.choose_spec (hall k hk' p hp' u hu' i hi')).1)
      refine ⟨σ, hσ, fun i hi v hv => ?_⟩
      have := hd i hi
      simp only [dite_eq_left hi] at this
      show _ = ind (σ / 2 ^ (L.ws.take i).sum % 2 ^ L.ws.getD i 0) v
      rw [this]
      exact (Classical.choose_spec (hall k hk' p hp' u hu' i hi)).2 v hv
    let σ : Nat → Nat → Nat → Nat := fun k p u =>
      if h : k < L.K ∧ p < (L.host k).P ∧ u < 2 ^ (L.host k).m then Classical.choose (hdec k p u h.1 h.2.1 h.2.2) else 0
    have hσ : ∀ k p u (h : k < L.K ∧ p < (L.host k).P ∧ u < 2 ^ (L.host k).m),
        σ k p u = Classical.choose (hdec k p u h.1 h.2.1 h.2.2) := fun k p u h => dite_eq_left h
    have hEnc : TL.Encodes σ := fun k p u hk' hp' hu' => by
      rw [hσ k p u ⟨hk', hp', hu'⟩]
      exact Classical.choose_spec (hdec k p u hk' hp' hu')
    have hrows := rows_lookup_rejects_pows S hS TL.K TL.pv TL.m TL.P TL.C TL.en (TL.σr σ) TL.port TL.entry k₀ p₀ u₀ hk hp
      (hv.fit k₀ hk) hu hen hlp (hle _) hwp (hwe _ (Classical.choose_spec (hdec k₀ p₀ u₀ hk hp hu)).1 |> fun h => by
        have : TL.σr σ k₀ p₀ u₀ = Classical.choose (hdec k₀ p₀ u₀ hk hp hu) := by
          show (if p₀ < (L.host k₀).P ∧ u₀ < 2 ^ (L.host k₀).m then σ k₀ p₀ u₀ else 0) = _
          rw [ite_eq_left ⟨hp, hu⟩, hσ k₀ p₀ u₀ ⟨hk, hp, hu⟩]
        rw [this]; exact h) (by
        have hs := Classical.choose_spec (hdec k₀ p₀ u₀ hk hp hu)
        have : TL.σr σ k₀ p₀ u₀ = Classical.choose (hdec k₀ p₀ u₀ hk hp hu) := by
          show (if p₀ < (L.host k₀).P ∧ u₀ < 2 ^ (L.host k₀).m then σ k₀ p₀ u₀ else 0) = _
          rw [ite_eq_left ⟨hp, hu⟩, hσ k₀ p₀ u₀ ⟨hk, hp, hu⟩]
        rw [this]
        exact hbad _ hs.1 hs.2)
    let P0 : List R → Bool := fun z => decide (rowsDefect TL.K TL.pv TL.m TL.P TL.en (TL.σr σ) TL.port TL.entry
      ((z.take 7).take 6) (pows ((z.take 7).getD 6 zero) TL.C) ((z.drop 7).take TL.rv.sum)
      ((z.drop 7).drop TL.rv.sum) = zero)
    have hA1 := Dsig.Piop.PointerLink.count_take S TL.N1 (TL.K * TL.d) _ P0 hrows
    have hA2 := count_toTab S hS 7 L.d (L.hosts.map (·.n)) (fun z => P0 (z.take TL.N1))
    rw [hmapN] at hA2
    have hA : ((tuples S L.N0).filter fun zR => P0 ((toTab 7 L.d (L.hosts.map (·.n)) zR).take TL.N1)).length
        * S.length ≤ ((6 + L.C) + ((L.host k₀).pv + (L.host k₀).m + L.K)) * S.length ^ L.N0 := by
      rw [hA2, hN0]; exact hA1
    refine Bound.mono (Bound.coins (a := L.N0) (n := L.w + (2 + (L.rn + shN (R := R) L)))
      (Y := L.w * 2 + (2 + (L.rn * L.D + shX (R := R) L))) _ hA fun zR hzR hAz => ?_) (by
        unfold PLay.X; simp only [PHost.n] at hrowle; omega)
    let z := toTab 7 L.d (L.hosts.map (·.n)) zR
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
    have hOk := TL.OkSum_rejects h2 S hS (tabLink_valid L W hv) k₁ i₁ p₁ u₁ hk₁ hi₁ hp₁ hu₁ hno
    have hJ := count_joint S hS 7 L.d (L.hosts.map (·.n)) L.w
      (fun v => decide (TL.OkSum (v.drop L.w) (v.take L.w) = zero))
    rw [hmapN] at hJ
    let E : List R → Bool := fun u => decide (TL.OkSum (toTab 7 L.d (L.hosts.map (·.n)) (u.take L.N0))
      (u.drop L.N0) = zero)
    have hE : ((tuples S (L.N0 + L.w)).filter E).length * S.length
        ≤ (2 * L.wd i₁ + ((L.host k₁).n + L.d)) * S.length ^ (L.N0 + L.w) := by
      have hc : (tuples S (L.N0 + L.w)).filter E = (tuples S (L.N0 + L.w)).filter fun u =>
          decide (TL.OkSum ((u.drop L.N0 ++ toTab 7 L.d (L.hosts.map (·.n)) (u.take L.N0)).drop L.w)
            ((u.drop L.N0 ++ toTab 7 L.d (L.hosts.map (·.n)) (u.take L.N0)).take L.w) = zero) :=
        List.filter_congr fun u hu => by
          have hl := tuples_length S L.w _ (take_drop_mem hu).2
          rw [List.drop_left' hl, List.take_left' hl]
      rw [hc, hJ, Nat.add_comm L.N0 L.w, hN0]
      exact hOk
    have hwd := (tabLink (R := R) L W).sh_wd_le hi₁
    have hrow1 := L.n_le_rn hk₁
    refine Bound.mono (Bound.joint (Q := Q) (msg := msg) h2 node (deg := 2) (v := L.w) (a := L.N0) (by decide) E hE
      fun zR hzR ρ hρ hEz ext f' c' hl hf' => htail _ ρ (hzlen zR hzR) (tuples_length S _ ρ hρ) _ (by simp) f' c' hf' _ _
        (Or.inr (Or.inr (fun h0 => by
          have hzl := tuples_length S L.N0 zR hzR
          have : E (zR ++ ρ) = true := by
            show decide (TL.OkSum (toTab 7 L.d (L.hosts.map (·.n)) ((zR ++ ρ).take L.N0)) ((zR ++ ρ).drop L.N0) = zero) = true
            rw [← hzl, List.take_left' rfl, List.drop_left' rfl]
            exact decide_eq_true h0
          rw [this] at hEz; exact absurd hEz (by decide))))) ?_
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
  ptr_point ptr_truths prodChain_bound ohChain_bound part_claim_truth sharedN_full segs_getElem? shared_bad
  hostTerm_eq accSum_true hosts_bound rows_bound lam_bound partsForm_val mle_compress_index
  compress_entryAt mle_mTab part_truth index_tail decode_exists Bound.joint count_joint n0_eq pointer_bound
  pointer_checked exec_checked arena_checked hash_checked

end PanZk.Zkvm.HiddenPointer
