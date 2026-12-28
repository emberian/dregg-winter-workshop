/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.CycleJournal

/-!
# Spans of the ledger in the cycle: the join of two

A span is a run of batches of one ledger as a proof of a batch states it: the instance, the root before, the root after, and the
thirteen outputs, which are the number of actions and the digests of the claims, of the entries and of the exits, each the chain
of a list of four-word blocks from zero. The leaf that checks a batch's proof (`CycleLeafEmit`) states one.

`joinSpan` is the Join program. The two spans are of one instance and the second begins at the root where the first ends. The
joined span has the first's root before, the second's root after and the sum of their actions. Each of its three digests is the
first span's with the blocks of the second's list hashed in: the program holds the blocks, hashes them from zero to the second's
digest and from the first's digest to the joined one, `most` of them at the most, as the fold in the VM does (`Fold.itemsM`).

`joinSpan_sound` is that, for any function in place of the hash. What makes the lists the batches' own, that two lists with one
digest are one list or a collision, is `Kids`' business and not the program's.

`keepSpan` is the Step program of a tree that takes no steps: a Step leaves the span as it is.
-/

namespace PanZk.Zkvm.CycleSpan

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleCounter (Word)
open PanZk.Zkvm.CycleSound (Ports)
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)
open PanZk.Zkvm.CycleLanes (HashPort Hashed)

set_option autoImplicit false

/-! ## Spans -/

/-- The words of a span. -/
def width : Nat := 25

/-- Four words from `i` on. -/
def four (s : List Word) (i : Nat) : List Word := [s.getD i 0, s.getD (i + 1) 0, s.getD (i + 2) 0, s.getD (i + 3) 0]

def inst (s : List Word) : List Word := four s 0
def pre (s : List Word) : List Word := four s 4
def post (s : List Word) : List Word := four s 8
def acts (s : List Word) : Word := s.getD 12 0
/-- The digests of the claims (0), the entries (1) and the exits (2). -/
def digest (l : Nat) (s : List Word) : List Word := four s (13 + 4 * l)

/-- The blocks `bs` hashed into `d` one after another. -/
def chain (h : List Word → List Word) (d : List Word) (bs : List (List Word)) : List Word :=
  bs.foldl (fun d b => (h (d ++ b)).take 4) d

def zero4 : List Word := [0, 0, 0, 0]

/-- `t` is the span `l` and then the span `r`. -/
structure Joined (h : List Word → List Word) (l r t : List Word) : Prop where
  shape : t.length = width
  instR : inst r = inst l
  instT : inst t = inst l
  meets : pre r = post l
  first : pre t = pre l
  last : post t = post r
  acts : (acts t).toNat = (acts l).toNat + (acts r).toNat
  lists : ∀ i, i < 3 → ∃ bs : List (List Word), (∀ b ∈ bs, b.length = 4) ∧
    chain h zero4 bs = digest i r ∧ chain h (digest i l) bs = digest i t

/-! ## The program -/

/-- The blocks of one list that a join takes in. Each is two hash ports, whose padding is 24 rows apiece of one region over the
2^15 lanes of the Keccak table: with 41 ports or more that region has 2^11 rows and 32 rounds, and a key has at most 31. -/
def most : Nat := 6

/-- Words 0 to 24 are the left span, 25 to 49 the right one, 50 to 74 the joined one, 75 to 78 zero; then a slot of 21 words for each
block: the block (4), whose sign says that it is there (1), what the two chains hash to with it (4, 4), and what they are after it (4, 4). -/
def slot (l i : Nat) : Nat := 79 + 21 * (most * l + i)

/-- Where the chain from zero is before block `i` of list `l`, and the chain from the left span's digest. -/
def fromZero (l : Nat) : Nat → Nat
  | 0 => 75
  | i + 1 => slot l i + 13
def fromLeft (l : Nat) : Nat → Nat
  | 0 => 13 + 4 * l
  | i + 1 => slot l i + 17

def wd (i : Nat) : WordLin := WordLin.word i
def equal (a b : Nat) : WordAndRow := WordAndRow.eqLin (wd a) (wd b)

/-- Word `out` is `new` where the sign of `s` is set and `old` elsewhere. -/
def pick (s old new out : Nat) : WordAndRow :=
  ⟨WordLin.shift s (.sar 63), (wd old).xor (wd new), (wd old).xor (wd out)⟩

def equal4 (a b : Nat) : List WordAndRow := (List.range 4).map fun j => equal (a + j) (b + j)
def pick4 (s old new out : Nat) : List WordAndRow := (List.range 4).map fun j => pick s (old + j) (new + j) (out + j)

def blockRows (l i : Nat) : List WordAndRow :=
  pick4 (slot l i + 4) (fromZero l i) (slot l i + 5) (fromZero l (i + 1)) ++
    pick4 (slot l i + 4) (fromLeft l i) (slot l i + 9) (fromLeft l (i + 1))

def listRows (l : Nat) : List WordAndRow :=
  (List.range most).flatMap (blockRows l) ++
    equal4 (fromZero l most) (25 + 13 + 4 * l) ++ equal4 (fromLeft l most) (50 + 13 + 4 * l)

def words4 (a : Nat) : List Nat := [a, a + 1, a + 2, a + 3]

def blockPorts (l i : Nat) : List HashPort :=
  [⟨words4 (fromZero l i) ++ words4 (slot l i), words4 (slot l i + 5)⟩,
   ⟨words4 (fromLeft l i) ++ words4 (slot l i), words4 (slot l i + 9)⟩]

def joinRows : List WordAndRow :=
  equal4 25 0 ++ equal4 50 0 ++ equal4 (25 + 4) 8 ++ equal4 (50 + 4) 4 ++ equal4 (50 + 8) (25 + 8) ++
    addRows 12 (25 + 12) (50 + 12) ++ (List.range 4).map (fun j => WordAndRow.eqLin (wd (75 + j)) WordLin.zero) ++
    (List.range 3).flatMap listRows

def joinSpan : WordCircuit :=
  { numWords := slot 3 0, inputWords := 2 * width, outputOffset := 2 * width, outputWords := width, andRows := joinRows, mulRows := [] }

def joinPorts : List HashPort := (List.range 3).flatMap fun l => (List.range most).flatMap (blockPorts l)

/-- The ports the join lowering derives from the header: two spans in, one out. -/
def joinSpanPorts : Ports := ⟨List.range (2 * width), List.range' (2 * width) width, [], []⟩

/-- The span as it was. -/
def keepSpan : WordCircuit :=
  { numWords := 2 * width, inputWords := width, outputOffset := width, outputWords := width
    andRows := (List.range width).map fun j => equal (width + j) j, mulRows := [] }
def keepSpanPorts : Ports := ⟨List.range width, List.range' width width, [], []⟩

/-! ## What they say -/

theorem equal_iff (a b : Nat) (w : Nat → Word) : (equal a b).Sat w ↔ w a = w b := by
  simp [equal, wd, WordAndRow.sat_eqLin_iff]

theorem equal4_iff (a b : Nat) (w : Nat → Word) (h : ∀ r ∈ equal4 a b, r.Sat w) : (words4 a).map w = (words4 b).map w := by
  have g : ∀ j, j < 4 → w (a + j) = w (b + j) := fun j hj =>
    (equal_iff _ _ w).1 (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide)
  simp only [words4, List.map_cons, List.map_nil, Nat.add_zero] at *
  rw [g0, g1, g2, g3]

/-- A word's sign, spread. -/
theorem sign_spread (s : Word) : s.sshiftRight 63 = 0#64 ∨ s.sshiftRight 63 = BitVec.allOnes 64 := by
  cases hm : s.msb with
  | false =>
    left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
    by_cases h0 : 63 + i < 64
    · have : i = 0 := by omega
      subst this
      rw [BitVec.msb_eq_getLsbD_last] at hm
      simpa using hm
    · simp [h0, hm]
  | true =>
    right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes]
    by_cases h0 : 63 + i < 64
    · have : i = 0 := by omega
      subst this
      rw [BitVec.msb_eq_getLsbD_last] at hm
      simpa using hm
    · simp [h0, hm, hi]

theorem pick_iff (s old new out : Nat) (w : Nat → Word) (h : (pick s old new out).Sat w) :
    w out = if (w s).sshiftRight 63 = 0#64 then w old else w new := by
  rw [WordAndRow.sat_iff] at h
  simp only [pick, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, ShiftOp.eval] at h
  have e : (w s).sshiftRight (min (63 : UInt8).toNat 63) = (w s).sshiftRight 63 := rfl
  have cancel : ∀ x y : Word, x ^^^ (x ^^^ y) = y := fun x y => by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rcases sign_spread (w s) with hz | ho
  · rw [ite_eq_left hz]
    first
      | rw [hz] at h
      | (rw [e, hz] at h)
    rw [BitVec.zero_and] at h
    have := congrArg (w old ^^^ ·) h
    simpa [cancel] using this.symm
  · have hne : ¬ (w s).sshiftRight 63 = 0#64 := by rw [ho]; decide
    rw [ite_eq_right hne]
    first
      | rw [ho] at h
      | (rw [e, ho] at h)
    rw [BitVec.allOnes_and] at h
    have := congrArg (w old ^^^ ·) h
    simpa [cancel] using this.symm

theorem pick4_iff (s old new out : Nat) (w : Nat → Word) (h : ∀ r ∈ pick4 s old new out, r.Sat w) :
    (words4 out).map w = if (w s).sshiftRight 63 = 0#64 then (words4 old).map w else (words4 new).map w := by
  have g : ∀ j, j < 4 → w (out + j) = if (w s).sshiftRight 63 = 0#64 then w (old + j) else w (new + j) := fun j hj =>
    pick_iff _ _ _ _ w (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide)
  simp only [words4, List.map_cons, List.map_nil, Nat.add_zero] at *
  rw [g0, g1, g2, g3]
  split <;> rfl

/-- After `n` slots the two chains have the same blocks. -/
theorem blocks_sound (h : List Word → List Word) (w : Nat → Word) (l : Nat) :
    ∀ n, (∀ i, i < n → (∀ r ∈ blockRows l i, r.Sat w) ∧
        ∀ q ∈ blockPorts l i, q.output.map w = (h (q.input.map w)).take q.output.length) →
      ∃ bs : List (List Word), (∀ b ∈ bs, b.length = 4) ∧
        chain h ((words4 (fromZero l 0)).map w) bs = (words4 (fromZero l n)).map w ∧
        chain h ((words4 (fromLeft l 0)).map w) bs = (words4 (fromLeft l n)).map w
  | 0, _ => ⟨[], by simp, rfl, rfl⟩
  | n + 1, H => by
    obtain ⟨bs, hb, hz, hg⟩ := blocks_sound h w l n fun i hi => H i (Nat.lt_succ_of_lt hi)
    obtain ⟨hr, hp⟩ := H n (Nat.lt_succ_self n)
    have pz := pick4_iff _ _ _ _ w fun r m => hr r (List.mem_append_left _ m)
    have pg := pick4_iff _ _ _ _ w fun r m => hr r (List.mem_append_right _ m)
    by_cases on : (w (slot l n + 4)).sshiftRight 63 = 0#64
    · rw [ite_eq_left on] at pz pg
      exact ⟨bs, hb, hz.trans pz.symm, hg.trans pg.symm⟩
    · rw [ite_eq_right on] at pz pg
      have iz := hp _ (List.mem_cons_self ..)
      have ig := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine ⟨bs ++ [(words4 (slot l n)).map w], ?_, ?_, ?_⟩
      · intro b hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hb b hm
        · rw [List.mem_singleton.1 hm]; rfl
      · rw [pz, chain, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show (h (chain h _ bs ++ _)).take 4 = _
        rw [hz, ← List.map_append]
        exact iz.symm
      · rw [pg, chain, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show (h (chain h _ bs ++ _)).take 4 = _
        rw [hg, ← List.map_append]
        exact ig.symm

/-- Four words of a list that is a trace's words in a row. -/
theorem four_eq (w : Nat → Word) (s : List Word) (at_ n i : Nat) (hs : (List.range' at_ n).map w = s) (hi : i + 4 ≤ n) :
    four s i = (words4 (at_ + i)).map w := by
  subst hs
  have g : ∀ j, j < n → ((List.range' at_ n).map w).getD j 0 = w (at_ + j) := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  simp only [four, words4, List.map_cons, List.map_nil]
  rw [g i (by omega), g (i + 1) (by omega), g (i + 2) (by omega), g (i + 3) (by omega)]
  simp only [Nat.add_assoc]

/-- **Every trace of the join program joins the two spans.** -/
theorem joinSpan_sound (h : List Word → List Word) (l r x t : List Word) (len : l.length = width)
    (rel : Hashed.Relation h joinSpan joinSpanPorts joinPorts (l ++ r) x t) : x = [] ∧ Joined h l r t := by
  obtain ⟨w, ⟨sat, _, port⟩, hin, rfl, ht⟩ := rel
  have hrow : ∀ q ∈ joinRows, q.Sat w := sat.1
  have split : (List.range' 0 width).map w ++ (List.range' 25 width).map w = l ++ r := by
    rw [← hin, ← List.map_append]; rfl
  obtain ⟨hl, hr⟩ := List.append_inj split (by simp [len])
  have ht' : (List.range' 50 width).map w = t := ht
  have part : ∀ (rows : List WordAndRow), (∀ q ∈ rows, q ∈ joinRows) → ∀ q ∈ rows, q.Sat w := fun _ s q m => hrow q (s q m)
  have L := fun i hi => four_eq w l 0 width i hl hi
  have R := fun i hi => four_eq w r 25 width i hr hi
  have T := fun i hi => four_eq w t 50 width i ht' hi
  have one : ∀ (s : List Word) (at_ : Nat), (List.range' at_ width).map w = s → s.getD 12 0 = w (at_ + 12) := by
    intro s at_ hs; subst hs; simp [width, List.getD_eq_getElem?_getD]
  refine ⟨rfl, ?_⟩
  have e1 := equal4_iff _ _ w (part (equal4 25 0) fun q m => by simp only [joinRows, List.mem_append, m, true_or, or_true])
  have e2 := equal4_iff _ _ w (part (equal4 50 0) fun q m => by simp only [joinRows, List.mem_append, m, true_or, or_true])
  have e3 := equal4_iff _ _ w (part (equal4 (25 + 4) 8) fun q m => by simp only [joinRows, List.mem_append, m, true_or, or_true])
  have e4 := equal4_iff _ _ w (part (equal4 (50 + 4) 4) fun q m => by simp only [joinRows, List.mem_append, m, true_or, or_true])
  have e5 := equal4_iff _ _ w (part (equal4 (50 + 8) (25 + 8)) fun q m => by simp only [joinRows, List.mem_append, m, true_or, or_true])
  have sum := (addRows_iff 12 (25 + 12) (50 + 12) w).1
    (part (addRows 12 (25 + 12) (50 + 12)) fun q m => by simp only [joinRows, List.mem_append, m, true_or, or_true])
  have z : (words4 75).map w = zero4 := by
    have g : ∀ j, j < 4 → w (75 + j) = 0 := fun j hj => by
      have := (WordAndRow.sat_eqLin_iff _ _ w).1 (hrow (WordAndRow.eqLin (wd (75 + j)) WordLin.zero) (by
        simp only [joinRows, List.mem_append]
        exact Or.inl (Or.inr (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
      simpa [wd] using this
    have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide)
    simp only [words4, List.map_cons, List.map_nil, Nat.add_zero, zero4] at *
    rw [g0, g1, g2, g3]
  constructor
  · rw [← ht']; simp
  · exact (R 0 (by decide)).trans (e1.trans (L 0 (by decide)).symm)
  · exact (T 0 (by decide)).trans (e2.trans (L 0 (by decide)).symm)
  · exact (R 4 (by decide)).trans (e3.trans (L 8 (by decide)).symm)
  · exact (T 4 (by decide)).trans (e4.trans (L 4 (by decide)).symm)
  · exact (T 8 (by decide)).trans (e5.trans (R 8 (by decide)).symm)
  · rw [acts, acts, acts, one t 50 ht', one l 0 hl, one r 25 hr]; exact sum
  · intro i hi
    have hli : ∀ q ∈ listRows i, q.Sat w := part _ fun q m => by
      simp only [joinRows, List.mem_append]
      exact Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩)
    obtain ⟨bs, hb, hz, hg⟩ := blocks_sound h w i most fun j hj =>
      ⟨fun q m => hli q (by
          simp only [listRows, List.mem_append]
          exact Or.inl (Or.inl (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, m⟩))),
        fun q m => port q (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, m⟩⟩)⟩
    have f1 := equal4_iff _ _ w fun q m => hli q (by simp only [listRows, List.mem_append]; exact Or.inl (Or.inr m))
    have f2 := equal4_iff _ _ w fun q m => hli q (by simp only [listRows, List.mem_append]; exact Or.inr m)
    refine ⟨bs, hb, ?_, ?_⟩
    · rw [← z]
      exact hz.trans (f1.trans (by rw [digest, R (13 + 4 * i) (by unfold width; omega)]; simp only [Nat.add_assoc]))
    · rw [digest, L (13 + 4 * i) (by unfold width; omega), Nat.zero_add]
      exact hg.trans (f2.trans (by rw [digest, T (13 + 4 * i) (by unfold width; omega)]; simp only [Nat.add_assoc]))

theorem keepSpan_sound (h : List Word → List Word) (s x t : List Word)
    (rel : Hashed.Relation h keepSpan keepSpanPorts [] s x t) : x = [] ∧ t = s := by
  obtain ⟨w, ⟨sat, _⟩, rfl, rfl, rfl⟩ := rel
  refine ⟨rfl, ?_⟩
  show (List.range' 25 25).map w = (List.range 25).map w
  apply List.ext_getElem (by simp)
  intro j h1 _
  have hj : j < 25 := by simpa using h1
  simpa [width] using (equal_iff _ _ w).1 (sat.1 _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

#assert_std_axioms joinSpan_sound keepSpan_sound

end PanZk.Zkvm.CycleSpan
