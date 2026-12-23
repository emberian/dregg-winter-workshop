-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ConsensusSound

/-!
# The chain of boundary records

A summary cannot say where its chain left another one. It can hold one digest that those who kept a little more can
open: `boundaries`, a hash chain with one record for every sub-window boundary that a later block has passed. The block
that passes boundaries adds the record of the block before it: that block's hash, the chain's length there and its slot
(`step`). Nothing is added for a sub-window without a block, and nothing is asked of the producer but two hashes.

* `recordsFrom`: the records a list of blocks adds, and `replay_boundaries`: the summary's digest is the hash chain of
  exactly those.
* `marksFrom`: the records, and last the tip's own. They are in order of sub-window (`marks_sorted`), and the last of
  them at or before boundary `j` holds the number of the chain's blocks up to that boundary (`countAt_marks`): so the
  blocks between two boundaries are a difference of two recorded lengths (`blocks_between`).
* `chainFrom_suffix`: a hash chain from some digest `x` that ends in the summary's digest is a suffix of the chain's own
  records, and `x` is the digest of the records before it, unless the blocks hashed are `Broken`. So a reader is shown
  the records after any point without the ones before.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken chainFrom chain ChainIn block_inj block_ne_zero chain_eq)

set_option autoImplicit false

/-- What a chain records of a boundary: the last block before it, by its hash, with the chain's length and slot there. -/
structure Record where
  name : Dg
  length : Nat
  slot : Nat
  deriving DecidableEq, Repr

/-- The second block of a record's hash. -/
def Record.block (r : Record) : Dg := ⟨BitVec.ofNat 64 r.length, BitVec.ofNat 64 r.slot, 0#64, 0#64⟩

def Record.leaf (H : Comp) (r : Record) : Dg := boundaryLeaf H r.name r.length r.slot

/-- Its numbers are words. -/
def Record.fits (r : Record) : Bool := decide (r.length < 2 ^ 64) && decide (r.slot < 2 ^ 64)

theorem Record.leaf_eq (H : Comp) (r : Record) : r.leaf H = H r.name r.block := rfl

/-- The records the blocks `bs` add to a chain of `n` blocks whose last is at slot `t`. -/
def recordsFrom (p : Params) (n t : Nat) : List Block → List Record
  | [] => []
  | b :: bs =>
    if p.subWindow t < p.subWindow b.slot then ⟨b.parentHash, n, t⟩ :: recordsFrom p (n + 1) b.slot bs
    else recordsFrom p (n + 1) b.slot bs

/-- The records, and last the one of the tip, whose hash is `h`. -/
def marksFrom (p : Params) (h : Dg) (n t : Nat) : List Block → List Record
  | [] => [⟨h, n, t⟩]
  | b :: bs =>
    if p.subWindow t < p.subWindow b.slot then ⟨b.parentHash, n, t⟩ :: marksFrom p h (n + 1) b.slot bs
    else marksFrom p h (n + 1) b.slot bs

/-! ## The summary's digest -/

/-- **The digest is the hash chain of the records.** -/
theorem replay_boundaries (p : Params) (mix : Dg → Dg → Dg) : ∀ (bs : List Block) (s : SamasikaSummary),
    (replay p mix s bs).boundaries =
      chainFrom mix s.boundaries ((recordsFrom p s.chainLength s.globalSlot bs).map (Record.leaf mix))
  | [], _ => rfl
  | b :: bs, s => by
    have ih := replay_boundaries p mix bs (step p mix s b)
    have e : replay p mix s (b :: bs) = replay p mix (step p mix s b) bs := rfl
    have e1 : (step p mix s b).chainLength = s.chainLength + 1 := rfl
    have e2 : (step p mix s b).globalSlot = b.slot := rfl
    have e3 : (step p mix s b).boundaries = if p.passes s b.slot then
        mix s.boundaries (boundaryLeaf mix b.parentHash s.chainLength s.globalSlot) else s.boundaries := rfl
    rw [e, ih, e1, e2, e3, recordsFrom]
    by_cases h : p.subWindow s.globalSlot < p.subWindow b.slot
    · simp [h, Params.passes, chainFrom, Record.leaf]
    · simp [h, Params.passes]

theorem marksFrom_eq (p : Params) (mix : Dg → Dg → Dg) (h : Dg) : ∀ (bs : List Block) (s : SamasikaSummary),
    marksFrom p h s.chainLength s.globalSlot bs = recordsFrom p s.chainLength s.globalSlot bs ++
      [⟨h, (replay p mix s bs).chainLength, (replay p mix s bs).globalSlot⟩]
  | [], _ => rfl
  | b :: bs, s => by
    have ih := marksFrom_eq p mix h bs (step p mix s b)
    have e : replay p mix s (b :: bs) = replay p mix (step p mix s b) bs := rfl
    have e1 : (step p mix s b).chainLength = s.chainLength + 1 := rfl
    have e2 : (step p mix s b).globalSlot = b.slot := rfl
    rw [e1, e2] at ih
    rw [marksFrom, recordsFrom, e, ih]
    split <;> rfl

/-- A record is of an earlier block than the tip. -/
theorem records_lt (p : Params) (mix : Dg → Dg → Dg) : ∀ (bs : List Block) (s : SamasikaSummary),
    Ascending s.globalSlot bs → ∀ r ∈ recordsFrom p s.chainLength s.globalSlot bs,
      r.length < (replay p mix s bs).chainLength ∧ r.slot < (replay p mix s bs).globalSlot
  | [], _, _, r, hr => by simp [recordsFrom] at hr
  | b :: bs, s, asc, r, hr => by
    have ih := records_lt p mix bs (step p mix s b) asc.2
    have e : replay p mix s (b :: bs) = replay p mix (step p mix s b) bs := rfl
    have e1 : (step p mix s b).chainLength = s.chainLength + 1 := rfl
    have e2 : (step p mix s b).globalSlot = b.slot := rfl
    have len := replay_length p mix (step p mix s b) bs
    have late := replay_slot_le (p := p) (mix := mix) (s := step p mix s b) asc.2
    rw [e1] at len
    rw [e2] at late
    rw [e1, e2] at ih
    have t := asc.1
    rw [e]
    rw [recordsFrom] at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨by show s.chainLength < _; omega, by show s.globalSlot < _; omega⟩
      · exact ih r hr
    · exact ih r hr

/-! ## What the records say -/

/-- The last record at or before boundary `j`, the end of sub-window `j`. -/
def recAt (p : Params) (l : List Record) (j : Nat) : Option Record :=
  (l.filter fun r => decide (p.subWindow r.slot ≤ j)).getLast?

/-- The chain's length it holds. -/
def countAt (p : Params) (l : List Record) (j : Nat) : Nat := ((recAt p l j).map Record.length).getD 0

theorem marks_slot_ge (p : Params) (h : Dg) : ∀ (bs : List Block) (n t : Nat), Ascending t bs →
    ∀ r ∈ marksFrom p h n t bs, t ≤ r.slot
  | [], n, t, _, r, hr => by
    simp only [marksFrom, List.mem_singleton] at hr
    rw [hr]; exact Nat.le_refl _
  | b :: bs, n, t, asc, r, hr => by
    have ih := marks_slot_ge p h bs (n + 1) b.slot asc.2
    have := asc.1
    rw [marksFrom] at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · have := ih r hr; omega
    · have := ih r hr; omega

/-- The first of them is of the sub-window the chain was in. -/
theorem marks_head (p : Params) (h : Dg) : ∀ (bs : List Block) (n t : Nat), Ascending t bs →
    ∃ r l, marksFrom p h n t bs = r :: l ∧ p.subWindow r.slot = p.subWindow t
  | [], n, t, _ => ⟨_, [], rfl, rfl⟩
  | b :: bs, n, t, asc => by
    obtain ⟨r, l, e, hr⟩ := marks_head p h bs (n + 1) b.slot asc.2
    have := subWindow_mono p (Nat.le_of_lt asc.1)
    rw [marksFrom]
    split
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨r, l, e, by omega⟩

/-- **The records are in order of sub-window**, no two of one. -/
theorem marks_sorted (p : Params) (h : Dg) : ∀ (bs : List Block) (n t : Nat), Ascending t bs →
    (marksFrom p h n t bs).Pairwise fun r r' => p.subWindow r.slot < p.subWindow r'.slot
  | [], n, t, _ => by simp [marksFrom]
  | b :: bs, n, t, asc => by
    have ih := marks_sorted p h bs (n + 1) b.slot asc.2
    rw [marksFrom]
    split
    · rename_i c
      refine List.pairwise_cons.mpr ⟨fun r hr => ?_, ih⟩
      have := subWindow_mono p (marks_slot_ge p h bs (n + 1) b.slot asc.2 r hr)
      show p.subWindow t < _
      omega
    · exact ih

theorem recAt_cons_of_head {p : Params} {x r : Record} {l : List Record} {j : Nat} (hr : p.subWindow r.slot ≤ j) :
    recAt p (x :: r :: l) j = recAt p (r :: l) j := by
  have fr : (r :: l).filter (fun r => decide (p.subWindow r.slot ≤ j)) =
      r :: l.filter (fun r => decide (p.subWindow r.slot ≤ j)) := by simp [hr]
  unfold recAt
  rw [List.filter_cons, fr]
  split
  · rw [List.getLast?_cons_cons]
  · rfl

theorem blocksIn_cons (t : Nat) (l : List Nat) (a b : Nat) :
    blocksIn (t :: l) a b = (if a ≤ t ∧ t < b then 1 else 0) + blocksIn l a b := by
  simp only [blocksIn, List.countP_cons, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **A record counts the blocks up to its boundary.** For a chain of `n` blocks whose last is at slot `t`, continued by
`bs`: the last record at or before boundary `j` holds `n` and the number of blocks of `bs` in the sub-windows up to
`j`. -/
theorem countAt_marks (p : Params) (h : Dg) : ∀ (bs : List Block) (n t j : Nat), Ascending t bs → p.subWindow t ≤ j →
    countAt p (marksFrom p h n t bs) j = n + blocksIn (bs.map Block.slot) 0 ((j + 1) * p.subWindowSlots)
  | [], n, t, j, _, hj => by
    simp [countAt, recAt, marksFrom, hj, blocksIn]
  | b :: bs, n, t, j, asc, hj => by
    have lt := asc.1
    rw [List.map_cons, blocksIn_cons]
    by_cases c : p.subWindow b.slot ≤ j
    · have ih := countAt_marks p h bs (n + 1) b.slot j asc.2 c
      obtain ⟨r, l, e, hr⟩ := marks_head p h bs (n + 1) b.slot asc.2
      have inside : b.slot < (j + 1) * p.subWindowSlots :=
        (Nat.div_lt_iff_lt_mul p.subWindowSlots_pos).mp (Nat.lt_succ_of_le c)
      rw [ite_eq_left ⟨Nat.zero_le _, inside⟩]
      have same : countAt p (marksFrom p h n t (b :: bs)) j = countAt p (marksFrom p h (n + 1) b.slot bs) j := by
        rw [marksFrom]
        split
        · unfold countAt
          rw [e, recAt_cons_of_head (by omega)]
        · rfl
      rw [same, ih]; omega
    · have pass : p.subWindow t < p.subWindow b.slot := by omega
      have out : ¬ b.slot < (j + 1) * p.subWindowSlots := fun x =>
        c (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p.subWindowSlots_pos).mpr x))
      have none : blocksIn (bs.map Block.slot) 0 ((j + 1) * p.subWindowSlots) = 0 := by
        simp only [blocksIn, List.countP_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
        intro u hu
        have := (List.pairwise_cons.mp (ascending_pairwise asc.2)).1 u hu
        omega
      have later : (marksFrom p h (n + 1) b.slot bs).filter (fun r => decide (p.subWindow r.slot ≤ j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        have := subWindow_mono p (marks_slot_ge p h bs (n + 1) b.slot asc.2 r hr)
        simp only [decide_eq_true_eq]
        omega
      rw [ite_eq_right (fun x => out x.2), none, marksFrom, ite_eq_left pass]
      simp [countAt, recAt, later, hj]

theorem blocksIn_split (l : List Nat) {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    blocksIn l a c = blocksIn l a b + blocksIn l b c := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [blocksIn_cons, blocksIn_cons, blocksIn_cons, ih]
    by_cases x : a ≤ t ∧ t < b
    · rw [ite_eq_left x, ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · by_cases y : b ≤ t ∧ t < c
      · rw [ite_eq_right x, ite_eq_left y, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right x, ite_eq_right y, ite_eq_right (by omega)]; omega

/-- **The blocks between two boundaries are the difference of two recorded lengths.** -/
theorem blocks_between (p : Params) (h : Dg) {bs : List Block} {n t i j : Nat} (asc : Ascending t bs)
    (hi : p.subWindow t ≤ i) (hj : i ≤ j) :
    countAt p (marksFrom p h n t bs) j - countAt p (marksFrom p h n t bs) i =
      blocksIn (bs.map Block.slot) ((i + 1) * p.subWindowSlots) ((j + 1) * p.subWindowSlots) := by
  have a := countAt_marks p h bs n t j asc (Nat.le_trans hi hj)
  have b := countAt_marks p h bs n t i asc hi
  have c := blocksIn_split (bs.map Block.slot) (Nat.zero_le ((i + 1) * p.subWindowSlots))
    (Nat.mul_le_mul_right p.subWindowSlots (Nat.add_le_add_right hj 1))
  omega

/-! ## A suffix of the records, shown -/

variable {H : Comp} {Q : Asked}

/-- **A hash chain that ends in a chain's digest is the end of that chain's list**, and starts from the digest of the
part before it. -/
theorem chainFrom_suffix (nb : ¬ Broken H Q) : ∀ (n : Nat) {s L : List Dg} {x : Dg}, s.length ≤ n → ChainIn H Q x s →
    ChainIn H Q Dg.zero L → chainFrom H x s = chain H L → ∃ P, L = P ++ s ∧ chain H P = x := by
  intro n
  induction n with
  | zero =>
    intro s L x hn _ _ e
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    exact ⟨L, by simp, e.symm⟩
  | succ n ih =>
    intro s L x hn hs hL e
    rcases List.eq_nil_or_concat s with rfl | ⟨s', y, rfl⟩
    · exact ⟨L, by simp, e.symm⟩
    · rw [List.concat_eq_append] at hs e hn
      obtain ⟨hs₁, hs₂⟩ := ChainIn.append.1 hs
      rw [PanZk.Zkvm.SolanaSquared.Book.chainFrom_append] at e
      rcases List.eq_nil_or_concat L with rfl | ⟨L', z, rfl⟩
      · exact absurd e (block_ne_zero nb hs₂.1)
      · rw [List.concat_eq_append] at hL e
        obtain ⟨hL₁, hL₂⟩ := ChainIn.append.1 hL
        simp only [chain, PanZk.Zkvm.SolanaSquared.Book.chainFrom_append] at e
        obtain ⟨e₁, rfl⟩ := block_inj nb hs₂.1 hL₂.1 e
        obtain ⟨P, rfl, hP⟩ := ih (by simp only [List.length_append, List.length_singleton] at hn; omega) hs₁ hL₁ e₁
        exact ⟨P, by simp, hP⟩

/-- The records `l` were hashed, onto the digest `x`, and their numbers are words. -/
structure Recorded (H : Comp) (Q : Asked) (x : Dg) (l : List Record) : Prop where
  chained : ChainIn H Q x (l.map (Record.leaf H))
  hashed : ∀ r ∈ l, Q r.name r.block
  fit : ∀ r ∈ l, r.fits = true

theorem Record.leaf_inj (nb : ¬ Broken H Q) {r r' : Record} (f : r.fits = true) (f' : r'.fits = true)
    (q : Q r.name r.block) (q' : Q r'.name r'.block) (e : r.leaf H = r'.leaf H) : r = r' := by
  obtain ⟨e₁, e₂⟩ := block_inj nb q q' e
  simp only [Record.fits, Bool.and_eq_true, decide_eq_true_eq] at f f'
  simp only [Record.block, Dg.mk.injEq, and_true] at e₂
  have l := congrArg BitVec.toNat e₂.1
  have s := congrArg BitVec.toNat e₂.2
  simp only [BitVec.toNat_ofNat] at l s
  rw [Nat.mod_eq_of_lt f.1, Nat.mod_eq_of_lt f'.1] at l
  rw [Nat.mod_eq_of_lt f.2, Nat.mod_eq_of_lt f'.2] at s
  cases r; cases r'
  simp_all

theorem leaves_inj (nb : ¬ Broken H Q) : ∀ {l m : List Record}, (∀ r ∈ l, Q r.name r.block ∧ r.fits = true) →
    (∀ r ∈ m, Q r.name r.block ∧ r.fits = true) → l.map (Record.leaf H) = m.map (Record.leaf H) → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp at e
  | _ :: _, [], _, _, e => by simp at e
  | r :: l, r' :: m, hl, hm, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have a := hl r (by simp)
    have b := hm r' (by simp)
    rw [Record.leaf_inj nb a.2 b.2 a.1 b.1 e.1,
      leaves_inj nb (fun x hx => hl x (by simp [hx])) (fun x hx => hm x (by simp [hx])) e.2]

/-- **Records shown onto `x` up to a chain's digest are the last of that chain's records**, and `x` is the digest of the
ones before. -/
theorem records_suffix (nb : ¬ Broken H Q) {x : Dg} {shown all : List Record} (hs : Recorded H Q x shown)
    (ha : Recorded H Q Dg.zero all) (e : chainFrom H x (shown.map (Record.leaf H)) = chain H (all.map (Record.leaf H))) :
    ∃ before, all = before ++ shown ∧ chain H (before.map (Record.leaf H)) = x := by
  obtain ⟨P, eP, hP⟩ := chainFrom_suffix nb _ (Nat.le_refl _) hs.chained ha.chained e
  obtain ⟨l₁, l₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp eP
  have := leaves_inj nb (fun r hr => ⟨ha.hashed r (by simp [hr]), ha.fit r (by simp [hr])⟩)
    (fun r hr => ⟨hs.hashed r hr, hs.fit r hr⟩) e₂
  exact ⟨l₁, by rw [this], by rw [e₁]; exact hP⟩

/-- Records onto the zero digest are a whole chain's. -/
theorem recorded_zero (nb : ¬ Broken H Q) {l : List Record} (h : Recorded H Q Dg.zero l)
    (e : chain H (l.map (Record.leaf H)) = Dg.zero) : l = [] := by
  have := chain_eq (m := []) nb h.chained trivial e
  simpa using this

#assert_std_axioms replay_boundaries marksFrom_eq records_lt marks_sorted countAt_marks blocks_between chainFrom_suffix
  records_suffix recorded_zero

end PanZk.Zkvm.Samasika
