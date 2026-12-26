-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxLinear

/-!
# The ordered public families of `dsig_agg::wiring::analyze_calls`

In `layout_of` the lane keys (lane number, nonzero byte mask) are enumerated in
ascending order. Keys anchored by the same set of permutations share a family,
at the position of the first such key. This is the template grouping expanded to
its permutation lists. The remaining families are the digest lanes in order.
The order matters to the powers of gamma in `verify_layout`.

`merged_agrees` proves the factorization for all initial points of the right size.
The proof works at Boolean anchors and then extends the two factors in disjoint
sets of variables. The factors use only the public calls, pad byte and table size.
-/

namespace Solana.QAx.Wiring

open Dsig.Emit (WiringPermInfo testBit_byteOfBits)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

namespace Families

variable {F : Type} [LawfulIntegralDomain F]

/-- A key's support is precisely the input permutations that use it. -/
def support (M : Table Nat) (N l v : Nat) : List Nat :=
  (List.range N).filter fun p => M p l == v

def groups (M : Table Nat) (N : Nat) : List (List Nat) :=
  ((List.range 25).flatMap fun l =>
    let masks := ((List.range N).map fun p => M p l).eraseDups
    ((masks.filter (· != 0)).mergeSort).map (support M N l)).eraseDups

def groupOf (M : Table Nat) (N p l : Nat) : Nat :=
  (groups M N).idxOf (support M N l (M p l))

theorem support_mem (M : Table Nat) (N p l : Nat)
    (hp : p < N) (hl : l < 25) (hv : M p l ≠ 0) :
    support M N l (M p l) ∈ groups M N := by
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  refine ⟨l, List.mem_range.mpr hl, List.mem_map.mpr ⟨M p l, ?_, rfl⟩⟩
  apply List.mem_mergeSort.mpr
  exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨p, List.mem_range.mpr hp, rfl⟩), by simp [hv]⟩

theorem group_spec (M : Table Nat) (N p l k : Nat) (hp : p < N) (hl : l < 25)
    (hv : (M p l).testBit k = true) :
    groupOf M N p l < (groups M N).length ∧
    ∀ h, h ∈ (groups M N).getD (groupOf M N p l) [] ↔ h < N ∧ M h l = M p l := by
  have hm := support_mem M N p l hp hl (by intro e; simp [e] at hv)
  have hi := List.idxOf_lt_length_of_mem hm
  refine ⟨hi, fun h => ?_⟩
  unfold groupOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_idxOf]
  simp [support]

/-- The low support of a merged lane family. -/
def covers (M : Table Nat) (N g x : Nat) : Bool :=
  decide (x < 1600) && (List.range N).any fun p =>
    (M p (x / 64)).testBit (x / 8 % 8) && decide (groupOf M N p (x / 64) = g)

theorem joint (M : Table Nat) (N h g x : Nat) :
    h ∈ (groups M N).getD g [] ∧ covers M N g x = true ↔
      (h < N ∧ x < 1600 ∧ (M h (x / 64)).testBit (x / 8 % 8) = true) ∧
        groupOf M N h (x / 64) = g := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hm, hx, p, hp, hv, rfl⟩
    obtain ⟨hh, he⟩ := (group_spec M N p _ _ hp (by omega) hv).2 h |>.mp hm
    exact ⟨⟨hh, hx, he.symm ▸ hv⟩, by unfold groupOf; rw [he]⟩
  · rintro ⟨⟨hh, hx, hv⟩, rfl⟩
    exact ⟨((group_spec M N h _ _ hh (by omega) hv).2 h).mpr ⟨hh, rfl⟩, hx, h, hh, hv, rfl⟩

def laneX (M : Table Nat) (N : Nat) (C : Table F) (g i h : Nat) : F :=
  if h ∈ (groups M N).getD g [] then C h i else zero

def laneY (M : Table Nat) (N g j x : Nat) : F :=
  if x = j ∧ covers M N g x then one else zero

theorem lanes (M : Table Nat) (N : Nat) (C : Table F) (i j h x : Nat) :
    sumTo (fun g => mul (laneX M N C g i h) (laneY M N g j x)) (groups M N).length =
      if h < N ∧ x < 1600 ∧ (M h (x / 64)).testBit (x / 8 % 8) ∧ x = j then C h i else zero := by
  have term : ∀ g, mul (laneX M N C g i h) (laneY M N g j x) =
      if ((h < N ∧ x < 1600 ∧ (M h (x / 64)).testBit (x / 8 % 8)) ∧
          groupOf M N h (x / 64) = g) ∧ x = j then C h i else zero := by
    intro g
    simp only [← joint M N h g x]
    by_cases he : x = j
    · subst j
      cases hc : covers M N g x <;> simp [laneX, laneY, hc, mul_zero, mul_one]
    · simp [laneY, he, mul_zero]
  simp only [term]
  split
  · rename_i ha
    have ht := group_spec M N h _ _ ha.1 (by have := ha.2.1; omega) ha.2.2.1
    rw [Shared.sumTo_single _ _ (fun g hg => ite_eq_right (fun e => hg e.1.2.symm)) _ ht.1]
    exact ite_eq_left ⟨⟨⟨ha.1, ha.2.1, ha.2.2.1⟩, rfl⟩, ha.2.2.2⟩
  · rename_i ha
    exact sumTo_eq_zero _ fun _ _ => ite_eq_right fun e =>
      ha ⟨e.1.1.1, e.1.1.2.1, e.1.1.2.2, e.2⟩


/-! ## Digest families

A high address for a digest family includes the destination lane. Each read
records an output row and source lane. All 64 offsets use this same list. -/

def copies (N l : Nat) : List (Nat × Nat × Nat) → List Pos
  | [] => []
  | e :: es => if e.1 = l then (N + e.2.1, e.2.2) :: copies N l es else copies N l es

def reads (dom : UInt8) (cs : List Call) (N a : Nat) : List Pos :=
  let h := a / 32
  let l := a % 32
  match infoAt dom cs (if h < N then h else h - N) with
  | none => []
  | some w =>
    if h < N then copies N l w.copies
    else if w.expect.isSome && decide (l < w.expectLanes) then [(N + w.perm, l)] else []

def withOffset (u : Nat) (ps : List Pos) : List Pos :=
  ps.map fun q => (q.1, 64 * q.2 + u)

theorem offset_copies (N x : Nat) : ∀ es,
    withOffset (x % 64) (copies N (x / 64) es) = sources N (x / 8) (x % 8) es
  | [] => rfl
  | e :: es => by
    have ih := offset_copies N x es
    unfold withOffset at *
    rw [copies, sources, show x / 8 / 8 = x / 64 by omega]
    split
    · rw [List.map_cons, ih]
      dsimp only
      rw [show 64 * e.2.2 + x % 64 = 8 * (8 * e.2.2 + x / 8 % 8) + x % 8 by omega]
    · exact ih

/-- Digest lanes are numbered from 0 through the largest lane read. -/
def width (r : Nat → List Pos) (N : Nat) : Nat :=
  ((List.range (32 * (2 * N))).flatMap r).foldr (fun q w => max (q.2 + 1) w) 0

theorem below_width (r : Nat → List Pos) (N a : Nat) (ha : a < 32 * (2 * N)) :
    ∀ q ∈ r a, q.2 < width r N := by
  intro q hq
  have h : q ∈ (List.range (32 * (2 * N))).flatMap r :=
    List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, hq⟩
  unfold width
  generalize (List.range (32 * (2 * N))).flatMap r = ps at *
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with he | hm
    · subst p; exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (ih hm) (Nat.le_max_right _ _)

def digestY (g j u : Nat) : F := if j = 64 * g + u then one else zero

theorem digests (G i j u : Nat) : ∀ ps, (∀ q ∈ ps, q.2 < G) →
    sumTo (fun g => mul (coeff ps i g) (digestY g j u)) G =
      (coeff (withOffset u ps) i j : F)
  | [], _ => by simp only [coeff, withOffset, List.map_nil, zero_mul]; exact sumTo_eq_zero _ fun _ _ => rfl
  | (p,l) :: ps, hp => by
    have hl : l < G := hp (p,l) List.mem_cons_self
    have ih := digests G i j u ps (fun q h => hp q (List.mem_cons_of_mem _ h))
    simp only [coeff, right_distrib, sumTo_add, withOffset, List.map_cons] at ih ⊢
    rw [ih, Shared.sumTo_single _ l (fun g hg => by simp [hg, zero_mul]) G hl]
    by_cases e : i = p <;> simp [e, digestY, zero_mul, one_mul]

/-- Whole-lane copies ensure there is no digest contribution in an unanchored byte. -/
theorem inactive (dom : UInt8) (cs : List Call) (hw : ∀ c ∈ cs, CallWired c)
    (N p x : Nat) (w : WiringPermInfo) (hi : infoAt dom cs p = some w)
    (off : ¬ (x < 1600 ∧ (w.masks (x / 64)).testBit (x / 8 % 8))) :
    sources N (x / 8) (x % 8) w.copies = [] := by
  obtain ⟨i, h, b, _, rfl, _⟩ := infoAt_spec hi
  have hc : CallWired (cs.getD i noCall) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact hw _ (List.getElem_mem h)
  have hn : ∀ a t, stateSrc dom (cs.getD i noCall) b (x/8) ≠ .copy a t := by
    intro a t he
    apply off
    have hx : x/8 < 136 := by
      unfold stateSrc at he
      split at he
      · assumption
      · cases he
    refine ⟨by omega, ?_⟩
    change (Dsig.Emit.byteOfBits fun k =>
      (stateSrc dom (cs.getD i noCall) b (8 * (x/64) + k)).anchored).testBit _ = true
    rw [testBit_byteOfBits _ _ (by omega), show 8 * (x/64) + x/8%8 = x/8 by omega, he]
    rfl
  have hn' := copies_none dom cs (cs.getD i noCall) hc b (x / 8) hn
  change sources N (x / 8) (x % 8) ((List.range 17).filterMap (laneCopyOf dom cs (cs.getD i noCall) b)) = []
  generalize (List.range 17).filterMap (laneCopyOf dom cs (cs.getD i noCall) b) = es at hn' ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [sources, ite_eq_right (hn' e List.mem_cons_self)]
    exact ih (fun e he => hn' e (List.mem_cons_of_mem _ he))

def masks (dom : UInt8) (cs : List Call) (h l : Nat) : Nat :=
  match infoAt dom cs h with
  | none => 0
  | some w => w.masks l

/-- The anchor high row, and on continuations its previous output as well. -/
def rows (dom : UInt8) (cs : List Call) (N h i : Nat) : F :=
  match infoAt dom cs h with
  | none => zero
  | some w => add (if i = w.perm then one else zero)
      (if w.chain ∧ i = N + (w.perm - 1) then one else zero)

theorem at_anchor (dom : UInt8) (cs : List Call) (hw : ∀ c ∈ cs, CallWired c)
    (N i j a : Nat) :
    let h := a / 2048
    let x := a % 2048
    add (if h < N ∧ x < 1600 ∧ (masks dom cs h (x / 64)).testBit (x / 8 % 8) ∧ x = j
         then rows dom cs N h i else zero)
      (coeff (withOffset (a % 64) (reads dom cs N (a / 64))) i j) =
      (coeff (equations dom cs N a).terms i j : F) := by
  have hv : a/64/32 = a/2048 := by omega
  have hl : a/64%32 = a%2048/64 := by omega
  have hb : a%64 = a%2048%64 := by omega
  simp only [reads, equations, hv, hl, hb, decide_eq_true_eq]
  by_cases hi : a/2048 < N
  · simp only [hi, true_and, ite_true, masks, rows]
    cases e : infoAt dom cs (a/2048) with
    | none => simp [withOffset, coeff, zero_add]
    | some w =>
      simp only [offset_copies, inputEq]
      by_cases ha : a%2048 < 1600 ∧ (w.masks (a%2048/64)).testBit (a%2048/8%8)
      · rw [ite_eq_left ha]
        by_cases hj : j = a%2048
        · subst j; cases hc : w.chain <;> simp [ha.1, ha.2, coeff, add_assoc, add_zero]
        · cases hc : w.chain <;> simp [ha.1, ha.2, coeff, hj, Ne.symm hj, zero_add]
      · rw [ite_eq_right ha, ite_eq_right (fun e => ha ⟨e.1, e.2.1⟩),
          inactive dom cs hw N _ _ w e ha, zero_add]
  · simp only [hi, false_and, ite_false, zero_add]
    cases e : infoAt dom cs (a/2048 - N) with
    | none => rfl
    | some w =>
      simp only [outputEq]
      cases he : w.expect with
      | none => rfl
      | some v =>
        have hh : a%2048/8 < 8*w.expectLanes ↔ a%2048/64 < w.expectLanes := by omega
        by_cases hlt : a%2048/64 < w.expectLanes <;>
          simp [withOffset, hh, hlt, show 64*(a%2048/64) + a%64 = a%2048 by omega]

/-! ## Extension in disjoint sets of variables -/

def append (A B : Layout F) : Layout F :=
  ⟨A.count + B.count,
    fun s g => if g < A.count then A.X s g else B.X s (g - A.count),
    fun s g => if g < A.count then A.Y s g else B.Y s (g - A.count)⟩

theorem append_entry (A B : Layout F) (s : List F) (i j : Nat) :
    (append A B).entry s i j = add (A.entry s i j) (B.entry s i j) := by
  unfold Layout.entry append
  dsimp only
  rw [Shared.sumTo_split]
  congr 1
  · apply sumTo_congr
    intro g hg
    rw [ite_eq_left hg, ite_eq_left hg]
  · apply sumTo_congr
    intro g _
    simp [show ¬ A.count + g < A.count by omega]

def factors (G k : Nat) (X Y : Nat → Nat → Nat → F) : Layout F :=
  ⟨G, fun s g i => mle (X g i) (s.drop k), fun s g j => mle (Y g j) (s.take k)⟩

theorem factors_entry (G k : Nat) (X Y : Nat → Nat → Nat → F) (s : List F)
    (hk : k ≤ s.length) (i j : Nat) :
    (factors G k X Y).entry s i j = mle (fun a => sumTo (fun g =>
      mul (X g i (a / 2^k)) (Y g j (a % 2^k))) G) s := by
  rw [mle_sumTo (fun g a => mul (X g i (a / 2^k)) (Y g j (a % 2^k)))]
  apply sumTo_congr
  intro g _
  have e := Shared.mle_mul_split (s.take k) (s.drop k) (Y g j) (X g i)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk, mul_comm] at e
  refine e.symm.trans ?_
  exact mle_congr s fun _ _ => mul_comm _ _

end Families

open Families

/-- The two public factors for each family in Rust order. For digest families
only six low variables remain, since a copied lane can be relocated. -/
def Layout.merged {F : Type} [LawfulIntegralDomain F] (dom : UInt8) (cs : List Call) (m : Nat) :
    Layout F :=
  let N := 2^m
  let M := masks dom cs
  let r := reads dom cs N
  Families.append
    (factors (groups M N).length 11 (laneX M N (rows dom cs N)) (laneY M N))
    (factors (width r N) 6 (fun g i a => coeff (r a) i g) digestY)

/-- The compressed families reconstruct every public coefficient. This identity
is independent of the committed table and of all sumcheck messages. -/
theorem merged_agrees {F : Type} [LawfulIntegralDomain F] (dom : UInt8) (cs : List Call) (m : Nat)
    (hw : ∀ c ∈ cs, CallWired c) (s : List F) (hs : s.length = 11+(m+1)) :
    (Layout.merged dom cs m).Agrees dom cs m s := by
  intro i _ j _
  unfold Layout.merged weight
  dsimp only
  rw [append_entry, factors_entry _ _ _ _ _ (by omega), factors_entry _ _ _ _ _ (by omega), ← mle_add]
  apply mle_congr
  intro a ha
  have hb : a/64 < 32 * (2 * 2^m) := by
    rw [hs, Nat.pow_add _ 11, Nat.pow_succ 2 m] at ha
    change a < 2048 * (2^m * 2) at ha
    omega
  rw [lanes, digests _ _ _ _ _ (below_width (reads dom cs (2^m)) (2^m) (a/64) hb)]
  exact at_anchor dom cs hw (2^m) i j a


theorem chained_wired : ∀ c ∈ chained, CallWired c := by
  intro c hc
  simp only [chained, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [CallWired, SegsWired, Seg.len]

set_option maxHeartbeats 1500000 in
/-- The rate lanes of permutations 0 and 2 share one family. The capacity
also includes permutation 1. Digest lane evaluations occupy slots 2 and 3. -/
theorem merged_chained_count {F : Type} [LawfulIntegralDomain F] :
    groups (masks 1 chained) 4 = [[0, 2], [0, 1, 2]] ∧
    reads 1 chained 4 64 = [(4, 0)] ∧ reads 1 chained 4 65 = [(4, 1)] ∧
    (Layout.merged (F := F) 1 chained 2).count = 4 := by
  change _ ∧ _ ∧ _ ∧ (groups (masks 1 chained) 4).length +
    Families.width (reads 1 chained 4) 4 = 4
  decide +kernel

end Solana.QAx.Wiring
#assert_std_axioms Solana.QAx.Wiring.merged_agrees
  Solana.QAx.Wiring.merged_chained_count Solana.QAx.Wiring.chained_wired
