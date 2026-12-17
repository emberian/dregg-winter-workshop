-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Program
import Dreggference.Evm.P3ExitGraph
import Dreggference.Evm.P3RoundClosed

/-!
# The ExitP gates as a `Program`, with both laws

The ExitP counterpart of `P3S03Program`, over a table of 2^14 words.

* `rowAt k g` is gate `g` of `P3ExitGraph.gates k`, found by its index.
* `system basis pub` reads each of the 2^20 gate bits as three affine forms in
  the bits of the table, and the 65 mask fields from table words `maskAt`
  (15872) onward, each a `basis`-weighted sum of 192 bits. Twenty gate
  variables: the gate sumcheck runs twenty rounds, the first with five free
  coefficients and the others with three.
* `laws` proves `Laws (system basis pub).program z 20` at every table.
* `sat_of_defect` says that a bit table on which every gate bit vanishes is a
  table of words satisfying `P3ExitGraph.Sat`.
* `sound` puts these together with `exit_or_pcs`: the bound is
  at most `125 |S|^62` of the `|S|^63` challenge tuples of the twenty-round
  prefix pass for a table that does not satisfy the graph.

No fact about the concrete graph is assumed. `gates_fit` proves from the
graph's structure that every gate index is below 2^14 and every gate reads
table words below 2^14, and `gates_nodup` that the gate indices are
distinct (`lane_inj`: the cells of the round states are distinct, and the
two dummy ports sit in the spare words 25 to 29 of other ports' cells), for
every statement. `P3ExitGraph.fits` still checks the emitted graph on every
build for the Rust reader's sake.
-/
namespace Dreggference.Evm.P3ExitProgram
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear
open Dreggference.Evm.P3S03Program (opBit opBit_lt bits termBit linBit constBit lin_bits)
open Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.P3OrdinaryTape (bLin_lt)

/-! ## What a gate reads, apart from the statement -/

/-- Index and the terms of the three sides. -/
def strip (g : Nat × SlabAndRow) : Nat × List (Nat × SlabShiftOp) × List (Nat × SlabShiftOp) ×
    List (Nat × SlabShiftOp) := (g.1, g.2.a.terms, g.2.b.terms, g.2.c.terms)

def stripRow (r : SlabAndRow) : List (Nat × SlabShiftOp) × List (Nat × SlabShiftOp) ×
    List (Nat × SlabShiftOp) := (r.a.terms, r.b.terms, r.c.terms)

theorem limbRow_strip (k k' : Nat → BitVec 64) (x : Nat) (l : SlabLin) (s : Option Nat) :
    stripRow (limbRow k x l s) = stripRow (limbRow k' x l s) := by
  cases s <;> rfl

theorem absorb_strip (k k' : Nat → BitVec 64) (p : Nat) (f : Nat → SlabLin) (s : Nat → Option Nat) :
    (absorb k p f s).map stripRow = (absorb k' p f s).map stripRow := by
  unfold absorb
  simp only [List.map_map]
  exact List.map_congr_left fun j _ => limbRow_strip k k' _ _ _

theorem outRows_strip (k k' : Nat → BitVec 64) :
    (outRows k).map stripRow = (outRows k').map stripRow := by
  unfold outRows
  simp only [List.map_flatMap, List.map_map]
  rfl

theorem ordinary_strip (k k' : Nat → BitVec 64) :
    (ordinary k).map stripRow = (ordinary k').map stripRow := by
  unfold ordinary
  simp only [List.map_append, absorb_strip k k', outRows_strip k k']

theorem zipIdx_strip (l : List SlabAndRow) (n : Nat) :
    (l.zipIdx n).map (fun r => strip (ordinaryAt + r.2, r.1)) =
      ((l.map stripRow).zipIdx n).map (fun r => (ordinaryAt + r.2, r.1)) := by
  rw [List.zipIdx_map, List.map_map]
  rfl

/-- **The gate indices and the words every gate reads are the same for every
statement.** -/
theorem gates_shape (k k' : Nat → BitVec 64) : (gates k).map strip = (gates k').map strip := by
  unfold gates
  rw [List.map_append, List.map_append, List.map_map, List.map_map]
  have e := zipIdx_strip (ordinary k) 0
  have e' := zipIdx_strip (ordinary k') 0
  rw [ordinary_strip k k'] at e
  simp only [Function.comp_def]
  rw [e, e']

/-! ## Every gate reads table words

The bounds follow from the graph's structure: every lane
of a Keccak state is a table word (`lane_fits`), every round row reads lanes
of its state and the next (`roundRow_fits`), and every ordinary row reads
lanes, path-level cells and the key, guardian and salt words
(`ordinary_fits`). -/

/-- Every word a side reads is one of the 2^14 table words. -/
def SideFits (l : SlabLin) : Prop := ∀ x ∈ l.terms, x.1 < 16384
def RowFits (r : SlabAndRow) : Prop := SideFits r.a ∧ SideFits r.b ∧ SideFits r.c

theorem stateList_lt (i : Nat) : [508, 509, 506, 507, 510, 511].getD i 0 < 512 := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp

/-- Every lane of a Keccak state of the graph, the output states included,
is a table word. -/
theorem lane_fits {p r j : Nat} (hp : p < 24) (hr : r ≤ roundsOf p) (hj : j < 25) :
    lane p r j < 16384 := by
  have h1 : r ≤ 24 := by unfold roundsOf at hr; split at hr <;> omega
  unfold lane state sparse
  by_cases a : p < 16
  · simp only [show p < 22 by omega, a, ite_true]
    split <;> omega
  by_cases b : p < 22
  · simp only [b, a, ite_true, ite_false]
    have := stateList_lt (p - 16)
    have hR1 : 18 ≤ p → roundsOf p = 12 := fun h => by unfold roundsOf short; simp [h, b]
    have hR2 : p < 18 → roundsOf p = 24 := fun h => by
      unfold roundsOf short; simp [show ¬ 18 ≤ p by omega]
    split
    · omega
    · rename_i hne
      split <;> split <;> omega
  · simp only [b, ite_false]
    split <;> omega

theorem bAt_fits {src : Nat → Nat} (h : ∀ x, x < 25 → src x < 16384) (i : Nat) : SideFits (bAt src i) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact h _ (bLin_lt i t' ht')

theorem roundRow_fits {p r j : Nat} (hp : p < 24) (hr : r < roundsOf p) (hj : j < 25) :
    RowFits (roundRow p r j) := by
  have hs : ∀ x, x < 25 → lane p r x < 16384 := fun x hx => lane_fits hp (Nat.le_of_lt hr) hx
  refine ⟨bAt_fits hs _, bAt_fits hs _, ?_⟩
  intro t ht
  simp only [roundRow, SlabLin.xor, SlabLin.word, SlabLin.const, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | ht
  · exact lane_fits hp hr hj
  · exact bAt_fits hs j t ht

theorem fieldTerms_mem (j : Nat) : ∀ (p : Nat) (vars : List (List Nat)) (t : Nat × SlabShiftOp),
    t ∈ fieldTerms j p vars → t.1 ∈ vars.flatten
  | _, [], t, ht => by simp [fieldTerms] at ht
  | p, m :: ms, t, ht => by
    simp only [fieldTerms, List.mem_append] at ht
    rw [List.flatten_cons, List.mem_append]
    rcases ht with (h | h) | h
    · split at h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact Or.inl hx
      · cases h
    · split at h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact Or.inl hx
      · cases h
    · exact Or.inr (fieldTerms_mem j (p + 8) ms t h)

theorem frame_fits (pfx : List UInt8) (lits : List (BitVec 64)) (vars : List (List Nat)) (d : UInt8)
    (h : ∀ x ∈ vars.flatten, x < 16384) (j : Nat) : SideFits (frame pfx lits vars d j) :=
  fun t ht => h _ (fieldTerms_mem j _ vars t ht)

theorem digest_fits {p : Nat} (hp : p < 24) : ∀ x ∈ (digest p).flatten, x < 16384 := by
  intro x hx
  simp only [digest, List.mem_flatten, List.mem_map, List.mem_range] at hx
  obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hx
  rw [List.mem_singleton] at hx
  subst hx
  exact lane_fits hp (Nat.le_refl _) (by omega)

theorem words_fits {a n : Nat} (h : a + n ≤ 16384) : ∀ x ∈ (words a n).flatten, x < 16384 := by
  intro x hx
  simp only [words, List.mem_flatten, List.mem_map, List.mem_range] at hx
  obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hx
  rw [List.mem_singleton] at hx
  omega

theorem nil_fits (n : Nat) : ∀ x ∈ (List.replicate n ([] : List Nat)).flatten, x < 16384 := by
  intro x hx
  simp at hx

theorem append_fits {a b : List (List Nat)} (ha : ∀ x ∈ a.flatten, x < 16384) (hb : ∀ x ∈ b.flatten, x < 16384) :
    ∀ x ∈ (a ++ b).flatten, x < 16384 := by
  intro x hx
  rw [List.flatten_append, List.mem_append] at hx
  exact hx.elim (ha x) (hb x)

theorem cellAt_lt {l n : Nat} (hl : l < 16) (hn : n < 12) : cellAt l n < 16384 := by
  unfold cellAt
  omega

theorem indexWord_fits : ∀ x ∈ [indexWord].flatten, x < 16384 := by
  intro x hx
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, indexWord, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨l, hl, rfl | rfl⟩ := hx <;> exact cellAt_lt hl (by decide)

theorem frames_fit (j : Nat) :
    SideFits (pkFrame j) ∧ SideFits (ownerFrame j) ∧ SideFits (realNote j) ∧ SideFits (dummyNote j) ∧
      SideFits (realNullifier j) ∧ SideFits (dummyNullifier j) := by
  have hk := words_fits (a := keyAt) (n := 4) (by decide)
  refine ⟨frame_fits _ _ _ _ hk j,
    frame_fits _ _ _ _ (append_fits (digest_fits (by decide)) (words_fits (by decide))) j,
    frame_fits _ _ _ _ (append_fits (append_fits (append_fits (nil_fits 6) (digest_fits (by decide)))
      (nil_fits 4)) (words_fits (by decide))) j,
    frame_fits _ _ _ _ (append_fits (append_fits (append_fits (nil_fits 6) (digest_fits (by decide)))
      (nil_fits 4)) (words_fits (by decide))) j,
    frame_fits _ _ _ _ (append_fits (append_fits (append_fits hk (digest_fits (by decide))) indexWord_fits)
      (nil_fits 4)) j,
    frame_fits _ _ _ _ (append_fits (append_fits hk (digest_fits (by decide))) (nil_fits 5)) j⟩

theorem firstBlock_fits {f : Nat → SlabLin} (h : ∀ j, SideFits (f j)) (j : Nat) : SideFits (firstBlock f j) := by
  unfold firstBlock
  split
  · exact h j
  · intro t ht; cases ht

theorem secondBlock_fits {p : Nat} (hp : p < 24) (hr : 24 ≤ roundsOf p) {f : Nat → SlabLin}
    (h : ∀ j, SideFits (f j)) {j : Nat} (hj : j < 25) : SideFits (secondBlock p f j) := by
  unfold secondBlock
  split
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact lane_fits hp hr hj
    · exact h _ t ht
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact lane_fits hp hr hj
    · cases ht

theorem const_fits (c : BitVec 64) : SideFits (SlabLin.const c) := fun t ht => by
  simp [SlabLin.const] at ht

theorem word_fits {x : Nat} (hx : x < 16384) : SideFits (SlabLin.word x) := fun t ht => by
  simp only [SlabLin.word, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact hx

theorem eqRow_fits {x : Nat} (hx : x < 16384) {l : SlabLin} (hl : SideFits l) : RowFits (eqRow x l) :=
  ⟨const_fits _, word_fits hx, hl⟩

theorem absorb_fits (k : Nat → BitVec 64) {p : Nat} (hp : p < 24) {limb : Nat → SlabLin}
    (hl : ∀ j, j < 25 → SideFits (limb j)) (slot : Nat → Option Nat) :
    ∀ r ∈ absorb k p limb slot, RowFits r := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
  have hj := List.mem_range.1 hj
  have hx := lane_fits (r := 0) hp (Nat.zero_le _) hj
  unfold limbRow
  split
  · exact eqRow_fits hx (hl j hj)
  · exact ⟨const_fits _, word_fits hx, hl j hj⟩

theorem shift_fits {x : Nat} (hx : x < 16384) (op : SlabShiftOp) : SideFits (SlabLin.shift x op) :=
  fun t ht => by
    simp only [SlabLin.shift, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact hx

theorem lin_fits {ts : List (Nat × SlabShiftOp)} (h : ∀ t ∈ ts, t.1 < 16384) : SideFits (lin ts) := h

theorem child_fits {l j : Nat} (hl : l < 16) (hj : j < 16) : ∀ t ∈ child l j, t.1 < 16384 := by
  intro t ht
  simp only [child, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> (show _ < 16384; omega)

theorem levelRows_fits {l : Nat} (hl : l < 16) : ∀ r ∈ levelRows l, RowFits r := by
  have c : ∀ n, n < 12 → cellAt l n < 16384 := fun n hn => cellAt_lt hl hn
  have hb : ∀ k, k < 4 → below l k < 16384 := by
    intro k hk
    unfold below
    split
    · exact lane_fits (by decide) (by decide) (by omega)
    · exact lane_fits (by omega) (by unfold roundsOf short; simp; split <;> omega) (by omega)
  intro r hr
  simp only [levelRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_range', List.mem_replicate] at hr
  rcases hr with ((((h | h | h | h | h | h) | ⟨k, hk, h | h | h⟩) | ⟨j, ⟨i, hi, rfl⟩, h⟩) | ⟨-, h⟩) <;>
    subst h
  · exact eqRow_fits (c 0 (by decide)) (shift_fits (c 0 (by decide)) _)
  · exact ⟨word_fits (c 0 (by decide)), const_fits _, word_fits (c 1 (by decide))⟩
  · exact eqRow_fits (c 2 (by decide)) (shift_fits (c 2 (by decide)) _)
  · exact ⟨word_fits (c 2 (by decide)), const_fits _, word_fits (c 3 (by decide))⟩
  · exact ⟨word_fits (by omega), const_fits _, const_fits _⟩
  · exact ⟨word_fits (by omega), const_fits _, const_fits _⟩
  · refine ⟨word_fits (c 0 (by decide)), lin_fits fun t ht => ?_, word_fits (c _ (by omega))⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact child_fits hl (by omega) t ht
    · exact child_fits hl (by omega) t ht
  · refine ⟨word_fits (c 0 (by decide)), lin_fits fun t ht => ?_, word_fits (c _ (by omega))⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact child_fits hl (by omega) t ht
    · exact child_fits hl (by omega) t ht
  · refine ⟨word_fits (c 2 (by decide)), lin_fits fun t ht => ?_, lin_fits fun t ht => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ((h | h) | h) | h
      · exact child_fits hl (by omega) t h
      · subst h; exact c _ (by omega)
      · exact child_fits hl (by omega) t h
      · subst h; exact c _ (by omega)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (h | h) | h
      · exact child_fits hl (by omega) t h
      · subst h; exact c _ (by omega)
      · subst h; exact hb k hk
  · exact eqRow_fits (by omega) (const_fits 0#64)
  · exact ⟨const_fits 0#64, const_fits 0#64, const_fits 0#64⟩

theorem outRows_fits (k : Nat → BitVec 64) : ∀ r ∈ outRows k, RowFits r := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  have h1 := List.fst_mem_of_mem_zipIdx hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  exact eqRow_fits (lane_fits (by omega) (Nat.le_refl _) (by have := List.mem_range.1 hi; omega))
    (const_fits _)

/-- **Every ordinary row reads table words.** -/
theorem ordinary_fits (k : Nat → BitVec 64) : ∀ r ∈ ordinary k, RowFits r := by
  intro r hr
  have F := frames_fit
  simp only [ordinary, List.mem_append] at hr
  rcases hr with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
    exact levelRows_fits (List.mem_range.1 hl) r h
  · exact absorb_fits k (by decide) (fun j _ => firstBlock_fits (fun j => (F j).1) j) _ r h
  · exact absorb_fits k (by decide) (fun j _ => firstBlock_fits (fun j => (F j).2.1) j) _ r h
  · exact absorb_fits k (by decide) (fun j _ => firstBlock_fits (fun j => (F j).2.2.1) j) _ r h
  · exact absorb_fits k (by decide) (fun j hj => secondBlock_fits (by decide) (by decide)
      (fun j => (F j).2.2.1) hj) _ r h
  · exact absorb_fits k (by decide) (fun j _ => firstBlock_fits (fun j => (F j).2.2.2.2.1) j) _ r h
  · exact absorb_fits k (by decide) (fun j _ => firstBlock_fits (fun j => (F j).2.2.2.2.2) j) _ r h
  · exact outRows_fits k r h
  · exact absorb_fits k (by decide) (fun j _ => firstBlock_fits (fun j => (F j).2.2.2.1) j) _ r h
  · exact absorb_fits k (by decide) (fun j hj => secondBlock_fits (by decide) (by decide)
      (fun j => (F j).2.2.2.1) hj) _ r h

/-- **Every gate of the graph has its index below 2^14 and reads table
words**, for every statement, from the graph's structure. -/
theorem gates_fit (k : Nat → BitVec 64) : ∀ g ∈ gates k, g.1 < 16384 ∧ RowFits g.2 := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hp : p < 24 := by
      simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at hp
      omega
    have hr := List.mem_range.1 hr
    have hj := List.mem_range.1 hj
    exact ⟨lane_fits hp (Nat.le_of_lt hr) hj, roundRow_fits hp hr hj⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    have hi := List.snd_lt_of_mem_zipIdx hr
    rw [length_ordinary] at hi
    exact ⟨show 15360 + r.2 < 16384 by omega, ordinary_fits k r.1 (List.fst_mem_of_mem_zipIdx hr)⟩

/-! ## Distinct gate indices, from the cell layout -/

/-- The cell of state `r` of a port below 22, below its output. -/
theorem state_cases {p r : Nat} (hp : p < 22) (hr : r < roundsOf p) :
    (p < 16 ∧ r < 24 ∧ state p r = 16 * r + p) ∨
      (16 ≤ p ∧ p < 18 ∧ r < 24 ∧ state p r = 384 + 4 * r + (p - 16)) ∨
      (18 ≤ p ∧ p < 20 ∧ r < 12 ∧ state p r = 384 + 4 * r + (2 + p % 2)) ∨
      (20 ≤ p ∧ r < 12 ∧ state p r = 384 + 4 * (r + 12) + (2 + p % 2)) := by
  have hne : r ≠ roundsOf p := Nat.ne_of_lt hr
  by_cases a : p < 16
  · have h24 : r < 24 := by unfold roundsOf at hr; split at hr <;> omega
    refine Or.inl ⟨a, h24, ?_⟩
    unfold state
    rw [ite_eq_left a, ite_eq_left h24]
  · by_cases b : p < 18
    · have : roundsOf p = 24 := by unfold roundsOf short; simp [show ¬ 18 ≤ p by omega]
      refine Or.inr (Or.inl ⟨by omega, b, by omega, ?_⟩)
      unfold state
      rw [ite_eq_right a, ite_eq_right hne, ite_eq_right (show ¬ 20 ≤ p by omega), ite_eq_left b]
      omega
    · have : roundsOf p = 12 := by unfold roundsOf short; simp [show 18 ≤ p by omega, hp]
      by_cases c : 20 ≤ p
      · refine Or.inr (Or.inr (Or.inr ⟨c, by omega, ?_⟩))
        unfold state
        rw [ite_eq_right a, ite_eq_right hne, ite_eq_left c, ite_eq_right b]
      · refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))
        unfold state
        rw [ite_eq_right a, ite_eq_right hne, ite_eq_right c, ite_eq_right b]
        omega

theorem sparse_eq (q r j : Nat) (hr : r < 24) :
    sparse q r j = 32 * (128 * (1 + j / 5 / 2) + 4 * r + 2 * (j / 5 % 2) + q) + 25 + j % 5 := by
  unfold sparse
  rw [ite_eq_right (show ¬ r = 24 by omega)]

/-- The fields of a dummy lane's index. -/
theorem sparse_field (a r b q c : Nat) (hb : b < 2) (hq : q < 2) (hc : c < 5) (hr : r < 32) :
    (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) % 32 = 25 + c ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 32 % 2 = q ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 64 % 2 = b ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 128 % 32 = r ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 4096 = a :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem sparse_inj {q r j q' r' j' : Nat} (hq : q < 2) (hr : r < 24) (hj : j < 25) (hq' : q' < 2)
    (hr' : r' < 24) (hj' : j' < 25) (h : sparse q r j = sparse q' r' j') : q = q' ∧ r = r' ∧ j = j' := by
  rw [sparse_eq _ _ _ hr, sparse_eq _ _ _ hr'] at h
  have ej : j = 5 * (2 * (j / 5 / 2) + j / 5 % 2) + j % 5 := by omega
  have ej' : j' = 5 * (2 * (j' / 5 / 2) + j' / 5 % 2) + j' % 5 := by omega
  generalize j / 5 / 2 = A at h ej
  generalize j' / 5 / 2 = A' at h ej'
  generalize hB : j / 5 % 2 = B at h ej
  generalize hB' : j' / 5 % 2 = B' at h ej'
  generalize hC : j % 5 = C at h ej
  generalize hC' : j' % 5 = C' at h ej'
  obtain ⟨f1, f2, f3, f4, f5⟩ := sparse_field (1 + A) r B q C (by omega) hq (by omega) (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := sparse_field (1 + A') r' B' q' C' (by omega) hq' (by omega) (by omega)
  rw [h] at f1 f2 f3 f4 f5
  rw [f1] at g1
  rw [f2] at g2
  rw [f3] at g3
  rw [f4] at g4
  rw [f5] at g5
  clear h f1 f2 f3 f4 f5
  subst ej ej'
  refine ⟨g2, g4, ?_⟩
  omega

/-- **Distinct round lanes have distinct indices.** -/
theorem lane_inj {p r j p' r' j' : Nat} (hp : p < 24) (hr : r < roundsOf p) (hj : j < 25) (hp' : p' < 24)
    (hr' : r' < roundsOf p') (hj' : j' < 25) (h : lane p r j = lane p' r' j') :
    p = p' ∧ r = r' ∧ j = j' := by
  have r24 : r < 24 := by unfold roundsOf at hr; split at hr <;> omega
  have r24' : r' < 24 := by unfold roundsOf at hr'; split at hr' <;> omega
  unfold lane at h
  by_cases a : p < 22 <;> by_cases a' : p' < 22 <;> simp only [a, a', ite_true, ite_false] at h
  · have hs := state_cases a hr
    have hs' := state_cases a' hr'
    generalize state p r = s at h hs
    generalize state p' r' = s' at h hs'
    omega
  · rw [sparse_eq _ _ _ r24'] at h
    omega
  · rw [sparse_eq _ _ _ r24] at h
    omega
  · obtain ⟨e1, e2, e3⟩ := sparse_inj (by omega) r24 hj (by omega) r24' hj' h
    exact ⟨by omega, e2, e3⟩


/-- A lane of a Keccak state below the output of any port sits in a cell of
at most 479, below the ordinary gates. -/
theorem lane_lt {p r j : Nat} (hp : p < 24) (hr : r < roundsOf p) (hj : j < 25) :
    lane p r j < ordinaryAt := by
  have h1 : r < 24 := by unfold roundsOf at hr; split at hr <;> omega
  have h2 : 18 ≤ p → p < 22 → r < 12 := by
    intro a b
    unfold roundsOf short at hr
    simpa [a, b] using hr
  have h3 : r ≠ roundsOf p := Nat.ne_of_lt hr
  show lane p r j < 15360
  unfold lane state sparse
  by_cases a : p < 16
  · simp only [show p < 22 by omega, a, h1, ite_true]
    omega
  by_cases b : p < 22
  · simp only [b, a, h3, ite_true, ite_false]
    split <;> split <;> omega
  · simp only [b, ite_false, show r ≠ 24 by omega]
    omega

/-- Every Keccak round gate sits below the ordinary gates. -/
theorem roundGates_lt : ∀ g ∈ roundGates, g.1 < ordinaryAt := by
  intro g hg
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hp : p < 24 := by
    simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at hp
    omega
  exact lane_lt hp (List.mem_range.1 hr) (List.mem_range.1 hj)

theorem mem_roundList {x : Nat × Nat} (h : x ∈ roundList) : x.1 < 24 ∧ x.2 < roundsOf x.1 := by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at hp
  exact ⟨by omega, List.mem_range.1 hr⟩

theorem roundList_nodup : roundList.Nodup := by
  unfold roundList
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun h e => h (congrArg Prod.snd e)
  · have hn : ([18, 19, 16, 17] ++ List.range 16 ++ [20, 21, 22, 23]).Nodup := by decide
    refine (List.nodup_iff_pairwise_ne.1 hn).imp fun h x hx y hy e => h ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact congrArg Prod.fst e

/-- **The round gates have distinct indices.** -/
theorem roundGates_nodup : (roundGates.map (·.1)).Nodup := by
  have e : roundGates.map (·.1) = roundList.flatMap fun x => (List.range 25).map (lane x.1 x.2) := by
    simp only [roundGates, List.map_flatMap, List.map_map]
    rfl
  rw [e, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hp, hr⟩ := mem_roundList hx
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp_of_mem fun ha hb h e =>
      h (lane_inj hp hr (List.mem_range.1 ha) hp hr (List.mem_range.1 hb) e).2.2
  · refine (List.nodup_iff_pairwise_ne.1 roundList_nodup).imp_of_mem fun hx hy h a ha b hb e => h ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hb
    obtain ⟨hp, hr⟩ := mem_roundList hx
    obtain ⟨hp', hr'⟩ := mem_roundList hy
    obtain ⟨e1, e2, -⟩ := lane_inj hp hr (List.mem_range.1 hj) hp' hr' (List.mem_range.1 hj') e
    exact Prod.ext e1 e2

/-- **The gates of the graph have distinct indices**, for every statement. -/
theorem gates_nodup (k : Nat → BitVec 64) : ((gates k).map (·.1)).Nodup := by
  unfold gates
  rw [List.map_append, List.nodup_append]
  have e : ((ordinary k).zipIdx.map fun r => (ordinaryAt + r.2, r.1)).map (·.1) =
      ((ordinary k).zipIdx.map Prod.snd).map (ordinaryAt + ·) := by
    simp only [List.map_map]
    rfl
  refine ⟨roundGates_nodup, ?_, fun a ha b hb => ?_⟩
  · rw [e, List.zipIdx_map_snd, List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range').imp fun h e => h (Nat.add_left_cancel e)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    rw [e] at hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    have := roundGates_lt g hg
    omega

/-! ## Gates by index -/

/-- Gate `g` of the ExitP graph for the statement projections `k`. -/
def rowAt (k : Nat → BitVec 64) (g : Nat) : SlabAndRow :=
  match (gates k).find? (·.1 == g) with
  | some x => x.2
  | none => zeroRow

theorem find_key {l : List (Nat × SlabAndRow)} (hl : (l.map (·.1)).Nodup) {g : Nat × SlabAndRow}
    (hg : g ∈ l) : l.find? (·.1 == g.1) = some g := by
  induction l with
  | nil => cases hg
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.find?_cons]
    rcases List.mem_cons.1 hg with rfl | hg
    · simp
    · by_cases e : x.1 = g.1
      · exact absurd (e ▸ List.mem_map_of_mem (f := (·.1)) hg) hl.1
      · rw [show (x.1 == g.1) = false from beq_false_of_ne e]
        exact ih hl.2 hg

theorem rowAt_mem {k : Nat → BitVec 64} {g : Nat × SlabAndRow} (hg : g ∈ gates k) :
    rowAt k g.1 = g.2 ∧ g.1 < 16384 := by
  refine ⟨?_, (gates_fit k g hg).1⟩
  unfold rowAt
  rw [find_key (gates_nodup k) hg]

theorem zeroRow_fits : RowFits zeroRow := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> simp [zeroRow, SlabLin.zero] at hx

theorem rowAt_fits (k : Nat → BitVec 64) (g : Nat) : RowFits (rowAt k g) := by
  unfold rowAt
  split
  · rename_i x e
    exact (gates_fit k x (List.mem_of_find?_eq_some e)).2
  · exact zeroRow_fits

/-! ## Bit forms -/

variable {R : Type} [LawfulIntegralDomain R]

theorem linBit_linear {l : SlabLin} (h : SideFits l) (b : Nat) (hb : b < 64) :
    Linear (2 ^ 20) (linBit (R := R) l b) := by
  refine Linear.total l.terms fun x hx => ?_
  unfold termBit
  cases e : opBit x.2 b with
  | none => exact Linear.null
  | some s =>
    have := opBit_lt x.2 b hb s e
    have := h x hx
    exact Linear.coord (by omega)

/-- Mask field `j`: 192 table bits from word `maskAt + 4 j`, weighted by the basis. -/
def maskField (basis : Nat → R) (j : Nat) (t : Nat → R) : R :=
  ((List.range 192).map fun k =>
    mul (basis k) (t (64 * (maskAt + 4 * j + k / 64) + k % 64))).foldr add zero

theorem maskField_linear (basis : Nat → R) {j : Nat} (hj : j < 65) :
    Linear (2 ^ 20) (maskField basis j) := by
  refine Linear.total (f := fun k t => mul (basis k) (t (64 * (maskAt + 4 * j + k / 64) + k % 64)))
    (List.range 192) fun k hk => ?_
  have hk := List.mem_range.1 hk
  have hm : maskAt = 15872 := rfl
  have lt : 64 * (maskAt + 4 * j + k / 64) + k % 64 < 2 ^ 20 := by
    rw [hm, show (2 : Nat) ^ 20 = 1048576 from rfl]
    omega
  exact (Linear.coord lt).times (basis k)

/-- Round zero sends five free coefficients and later rounds three. Their
masks are fields 3 to 7, then three per round, up to field 64. -/
def roundMask (basis : Nat → R) (i : Nat) : Mask R :=
  if i = 0 then
    (maskField basis 3, [maskField basis 4, maskField basis 5, maskField basis 6, maskField basis 7])
  else if i < 20 then
    (maskField basis (5 + 3 * i), [maskField basis (6 + 3 * i), maskField basis (7 + 3 * i)])
  else (fun _ => zero, [])

theorem roundMask_linear (basis : Nat → R) (i : Nat) : (roundMask basis i).Linear (2 ^ 20) := by
  have field : ∀ j, j < 65 → Linear (2 ^ 20) (maskField basis j) :=
    fun j hj => maskField_linear basis hj
  unfold roundMask
  by_cases z : i = 0
  · rw [ite_eq_left z]
    refine ⟨field 3 (by decide), fun f hf => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact field 4 (by decide)
    · exact field 5 (by decide)
    · exact field 6 (by decide)
    · exact field 7 (by decide)
  · rw [ite_eq_right z]
    by_cases hi : i < 20
    · rw [ite_eq_left hi]
      refine ⟨field (5 + 3 * i) (by omega), fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact field (6 + 3 * i) (by omega)
      · exact field (7 + 3 * i) (by omega)
    · rw [ite_eq_right hi]
      exact ⟨Linear.null, fun f hf => by cases hf⟩

/-! ## The program -/

/-- The ExitP gate bits and masks for a statement. Bit `i` belongs to gate
`i / 64`. Fields 0, 1 and 2 mask the three endpoint readings. -/
def system (basis : Nat → R) (pub : List (BitVec 64)) : Affine R where
  ca i := constBit (rowAt (projections pub) (i / 64)).a (i % 64)
  cb i := constBit (rowAt (projections pub) (i / 64)).b (i % 64)
  cc i := constBit (rowAt (projections pub) (i / 64)).c (i % 64)
  la i := linBit (rowAt (projections pub) (i / 64)).a (i % 64)
  lb i := linBit (rowAt (projections pub) (i / 64)).b (i % 64)
  lc i := linBit (rowAt (projections pub) (i / 64)).c (i % 64)
  mua := maskField basis 0
  mub := maskField basis 1
  muc := maskField basis 2
  masks := roundMask basis

theorem lawful (basis : Nat → R) (pub : List (BitVec 64)) :
    (system basis pub).Lawful 20 where
  la i := linBit_linear (rowAt_fits _ _).1 _ (Nat.mod_lt _ (by decide))
  lb i := linBit_linear (rowAt_fits _ _).2.1 _ (Nat.mod_lt _ (by decide))
  lc i := linBit_linear (rowAt_fits _ _).2.2 _ (Nat.mod_lt _ (by decide))
  mua := show Linear _ (maskField basis 0) from maskField_linear basis (by decide)
  mub := show Linear _ (maskField basis 1) from maskField_linear basis (by decide)
  muc := show Linear _ (maskField basis 2) from maskField_linear basis (by decide)
  masks := roundMask_linear basis
  degree i hi := by
    show (roundMask basis i).2.length + 1 ≤ gateDeg i
    unfold roundMask gateDeg
    by_cases z : i = 0
    · rw [ite_eq_left z, ite_eq_left z]
      simp
    · rw [ite_eq_right z, ite_eq_left hi, ite_eq_right z]
      simp

/-- **`Laws` for the ExitP program** with twenty gate variables, at every
table and for every statement. -/
theorem laws (two : ∀ x : R, add x x = zero) (basis : Nat → R)
    (pub : List (BitVec 64)) (z : Nat → R) : Laws (system basis pub).program z 20 :=
  Affine.laws two _ 20 (lawful basis pub) z

/-! ## From gate bits back to the graph -/

private theorem bool_gate (a b c : Bool)
    (h : add (mul (bitVal a) (bitVal b)) (bitVal c) = (zero : R)) : ((a && b) ^^ c) = false := by
  have ne : (one : R) ≠ zero := fun e => LawfulIntegralDomain.zero_ne_one e.symm
  cases a <;> cases b <;> cases c <;>
    first
      | rfl
      | (exfalso; apply ne; simpa [bitVal, mul_zero, zero_mul, LawfulCommRing.mul_one, add_zero, zero_add] using h)

/-- **If every gate bit vanishes on a table of bits, the table of words
satisfies the ExitP graph.** `hz` says the committed shares add up to the
bits of `w`. -/
theorem sat_of_defect (two : ∀ x : R, add x x = zero) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w)
    (h : ∀ i, i < 2 ^ 20 → defect (system basis pub).program z i = zero) : Sat pub w := by
  refine ⟨hp, fun g hg => ?_⟩
  obtain ⟨e, lt⟩ := rowAt_mem hg
  show (g.2.a.eval w &&& g.2.b.eval w) ^^^ g.2.c.eval w = 0#64
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have d := h (64 * g.1 + b) (by omega)
  have q : (64 * g.1 + b) / 64 = g.1 := by omega
  have r : (64 * g.1 + b) % 64 = b := by omega
  unfold defect at d
  simp only [Affine.program, system, hz, q, r, e, lin_bits two _ w b hb] at d
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, bool_gate _ _ _ d]
  simp

variable [DecidableEq R]

/-- **Interactive soundness of the ExitP prefix for the emitted graph.** Draw
the 63 challenges from a duplicate-free list `S` in a field of characteristic
two. If the committed bit table does not satisfy the ExitP gates for the
statement, at most `125 |S|^62` challenge tuples pass every check with an
authenticated opening, plus those on which the opening itself is false.

Hypotheses and who owes them: `hz`, that the committed table is a table of bits, is a property of the
binary commitment. `O` is any opening procedure, and its error is the last
term. That the verifier's final evaluation is the multilinear extension of
`(system basis pub).program.weight` is a statement about the Rust and EVM
evaluators. `P3ExitRounds.exit_close_closed` states the constant and the
weights' extension as the regular rounds' closed forms
(`regularConst_closed`, `regularMatrix_closed`), two registers of the extra
kernel for the dummy ports (`P3ExitDummy.exit_close_kernel`), two registers of
the ordinary tape (`P3ExitSound.exit_close_values`) and the masks' closed
form (`P3MaskClosed.exitMaskMatrix_closed`), with no hypothesis about the
concrete graph. The deployed evaluators compute them: the regular evaluator
returns the regular rounds' closed forms plus the kernel's two registers
(`P3ExitRegularRun.exit_frame`), the ordinary evaluator the ordinary tape's
(`P3OrdinaryEvm.exitp_frame`), and the words the AIR contract combines from the
two are the constant and the weights' extension minus the masks' closed form
(`P3PaymentClosing.exit_closing`). Not proved: that the AIR contract's mask
word is the masks' closed form, the Rust evaluators, and the rest of the
verifier. -/
theorem sound (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w) (A : Strategy R) (O : Opening R)
    (bad : ¬ Sat pub w) :
    ((tuples S 63).filter (authenticated (system basis pub).program A O 20)).length * S.length ≤
      125 * S.length ^ 63 + ((tuples S 63).filter (falseOpening z O 20)).length * S.length :=
  exit_or_pcs two hS (laws two basis pub z) A O (Classical.byContradiction fun none =>
    bad (sat_of_defect two basis hp w z hz fun i hi =>
      Classical.byContradiction fun ne => none ⟨i, hi, ne⟩))

end Dreggference.Evm.P3ExitProgram

open Dreggference.Evm.P3ExitProgram in
#assert_std_axioms laws sat_of_defect sound gates_shape lane_fits roundRow_fits ordinary_fits gates_fit
  lane_inj gates_nodup
