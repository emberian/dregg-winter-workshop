import Dsig.Logic.WfsCompleteDefs
import Dsig.Logic.WfsChunks
import Dsig.Tactics.StdAxioms

/-!
# Completing the flat rule rows of the well-founded semantics circuit

The emitter allocates scratch words monotonically. We maintain a prefix whose
constraints hold under *every* extension. This lets each subsequent allocation
preserve all earlier rows without re-examining their linear forms.
-/
namespace Dsig.Logic.WfsDualRank
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

set_option autoImplicit false
namespace FlatWitness

private abbrev Word := BitVec 64
private abbrev Witness := Nat → Word

/-- The array is computational. Its invariant quantifies over all
extensions so that allocating the next word preserves every older row. -/
private structure Filled (s : RuleEmitState) (A : Witness → Prop) where
  data : Array Word
  size : data.size = s.nextWord
  ok : ∀ w : Witness, (∀ i < s.nextWord, w i = data.getD i 0) →
    A w ∧ ∀ row ∈ s.rows, row.Sat w

variable {s : RuleEmitState} {A B : Witness → Prop}

private def Filled.weaken (h : Filled s A) (f : ∀ w, A w → B w) : Filled s B :=
  ⟨h.data, h.size, fun w hw => ⟨f w (h.ok w hw).1, (h.ok w hw).2⟩⟩

private def Filled.fresh (h : Filled s A) (v : Word) :
    Filled s.alloc.2 (fun w => A w ∧ w s.nextWord = v) := by
  refine ⟨h.data.push v, by simp [RuleEmitState.alloc,h.size], fun w hw => ?_⟩
  have hold := h.ok w (by
    intro i hi
    rw [hw i (Nat.lt_succ_of_lt hi)]
    have lt : i < h.data.size := by rwa [h.size]
    simp [Array.getD_eq_getD_getElem?,Array.getElem?_push,lt,Nat.ne_of_lt lt])
  refine ⟨⟨hold.1, ?_⟩, hold.2⟩
  rw [hw _ (Nat.lt_succ_self _), ← h.size]
  simp [Array.getD_eq_getD_getElem?]

private def Filled.rows (h : Filled s A) (s' : RuleEmitState)
    (hne : s'.nextWord = s.nextWord)
    (hs : ∀ w, A w → ∀ row ∈ s'.rows, row ∉ s.rows → row.Sat w) :
    Filled s' A := by
  refine ⟨h.data, h.size.trans hne.symm, fun w hw => ?_⟩
  rw [hne] at hw
  have hold := h.ok w hw
  refine ⟨hold.1, fun row hr => ?_⟩
  by_cases hm : row ∈ s.rows
  · exact hold.2 _ hm
  · exact hs w hold.1 row hr hm

private def Filled.push (h : Filled s A) (row : SlabAndRow)
    (hs : ∀ w, A w → row.Sat w) : Filled (s.push row) A := by
  apply h.rows (s.push row) rfl
  intro w hw r hr hn
  simp only [RuleEmitState.push, List.mem_append, List.mem_singleton, hn, false_or] at hr
  exact hr.symm ▸ hs w hw

private theorem bit_and (x y : Bool) : bitW x &&& bitW y = bitW (x && y) := by
  cases x <;> cases y <;> rfl

private theorem bit_not (x : Bool) : bitW x ^^^ 1#64 = bitW (!x) := by
  cases x <;> rfl

private theorem bit_require {x y : Bool} (h : x = true → y = true) :
    bitW x &&& (bitW y ^^^ 1#64) = 0#64 := by
  cases x <;> cases y <;> first | rfl | contradiction | exact absurd (h rfl) (by decide)

private theorem bit_forbid {x y : Bool} (h : x = true → y = false) :
    bitW x &&& bitW y = 0#64 := by
  cases x <;> cases y <;> first | rfl | exact absurd (h rfl) (by decide)

private theorem borrow_top (x y : Word) :
    computeBorrow64 x y >>> 63 = bitW (decide (x.toNat < y.toNat)) := by
  rw [borrow64Eq_topBit (computeBorrow64_spec x y)]
  simp only [bitW, decide_eq_true_eq]

/-- A wire for the conjunction, including the case of the empty list. -/
private def Filled.conj {s : RuleEmitState} {A : Witness → Prop} (h : Filled s A) (xs : List SlabLin) (init : SlabLin)
    (ys : List Bool) (b : Bool)
    (hi : ∀ w, A w → init.eval w = bitW b)
    (hx : ∀ w, A w → xs.map (fun x => x.eval w) = ys.map bitW) :
    Filled (emitAndFold xs init s).2 (fun w => A w ∧
      (emitAndFold xs init s).1.eval w = bitW (b && ys.all id)) := by
  cases xs with
  | nil =>
    let u := fun i => h.data.getD i 0
    have hlen := hx u (h.ok u (fun _ _ => rfl)).1
    cases ys with
    | nil => exact h.weaken (fun w hw => ⟨hw, by simpa [emitAndFold] using hi w hw⟩)
    | cons => simp at hlen
  | cons x xs =>
    cases ys with
    | nil =>
      let u := fun i => h.data.getD i 0
      have hlen := hx u (h.ok u (fun _ _ => rfl)).1
      simp at hlen
    | cons y ys =>
      have hxy (w : Witness) (hw : A w) := List.cons.inj (hx w hw)
      have h1 := (h.fresh (bitW (b && y))).push ⟨init, x, SlabLin.word s.nextWord⟩ (by
        intro w hw
        simp only [SlabAndRow.Sat, hi w hw.1, (hxy w hw.1).1, eval_word, hw.2,
          bit_and, BitVec.xor_self])
      have h2 := Filled.conj h1 xs (SlabLin.word s.nextWord) ys (b && y)
        (fun w hw => (eval_word _ _).trans hw.2) (fun w hw => (hxy w hw.1).2)
      exact h2.weaken (fun w hw => ⟨hw.1.1, by
        rw [List.all_cons, ← Bool.and_assoc]; exact hw.2⟩)

termination_by structural xs

private def posBlock (f : AtomSet) (sigma : Nat → Word) (head b : Nat) : Bool :=
  f b && !decide ((sigma head).toNat < (sigma b).toNat)

private def negBlock (t : AtomSet) (sigma : Nat → Word) (head c : Nat) : Bool :=
  t c && decide ((sigma c).toNat < (sigma head).toNat)

variable {P : GroundProgram} {t f : AtomSet} {sigma ellS : Nat → Word}
    {r : GroundRule} {vT vS : Nat}

private structure Flags (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → Word)
    (r : GroundRule) (vT vS : Nat) (w : Witness) : Prop where
  data : PrefixData P t f sigma ellS w
  vt : w vT = bitW (validT t f sigma r)
  vs : w vS = bitW (validS t f ellS r)


private abbrev Acc := List Nat × RuleEmitState

/-- The newly appended wire carries precisely the literal's blocking bit. -/
private def Writes (emit : Acc → Nat → Acc) (block : Nat → Bool)
    (Q : Witness → Prop) (x : Nat) : Type :=
  ∀ {s : RuleEmitState} {A : Witness → Prop} (blks : List Nat), Filled s A →
    (∀ w, A w → Q w) →
    Filled (emit (blks,s) x).2 (fun w =>
      A w ∧ (emit (blks,s) x).1.map w = blks.map w ++ [bitW (block x)])

private def Filled.literals {s : RuleEmitState} {A : Witness → Prop} (h : Filled s A) (emit : Acc → Nat → Acc) (block : Nat → Bool)
    (Q : Witness → Prop) (hq : ∀ w, A w → Q w)
    (xs : List Nat) (hxs : ∀ x ∈ xs, Writes emit block Q x) (blks : List Nat) :
    Filled (xs.foldl emit (blks,s)).2 (fun w =>
      A w ∧ (xs.foldl emit (blks,s)).1.map w = blks.map w ++ (xs.map block).map bitW) := by
  cases xs with
  | nil => exact h.weaken (fun w hw => ⟨hw, by simp⟩)
  | cons x xs =>
    have h1 := hxs x List.mem_cons_self blks h hq
    have h2 := Filled.literals h1 emit block Q (fun w hw => hq w hw.1) xs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      (emit (blks,s) x).1
    refine h2.weaken (fun w hw => ⟨hw.1.1, ?_⟩)
    rw [List.foldl_cons]
    exact hw.2.trans (by rw [hw.1.2]; simp)

termination_by structural xs

private def pos_writes (hh : r.head < P.numAtoms) (b : Nat) (hb : b ∈ r.pos)
    (hbound : b < P.numAtoms) :
    Writes (emitPosLit r.head vT vS) (posBlock f sigma r.head)
      (Flags P t f sigma ellS r vT vS) b := by
  have htrue (ht : validT t f sigma r = true) :
      t b = true ∧ decide ((sigma b).toNat < (sigma r.head).toNat) = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).1 b hb)
  have hposs (hs : validS t f ellS r = true) :
      f b = false ∧ decide ((ellS b).toNat < (ellS r.head).toNat) = true := by
    have ho := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 b hb)
    exact ⟨Bool.not_eq_true' _ |>.mp ho.1, ho.2⟩
  intro s A blks h hq
  have h1 := (((h.fresh (computeBorrow64 (sigma b) (sigma r.head))).fresh
      (computeBorrow64 (ellS b) (ellS r.head))).fresh
      (computeBorrow64 (sigma r.head) (sigma b))).fresh (bitW (posBlock f sigma r.head b))
  have h2 := h1.rows (emitPosLit r.head vT vS (blks,s) b).2 rfl (by
    intro w hw row hr hn
    rcases hw with ⟨⟨⟨⟨hw, hc⟩, hd⟩, he⟩, hk⟩
    have hf := hq w hw
    obtain ⟨_, _, hsg, hel⟩ := hf.data.atom _ hh
    obtain ⟨ht, hfb, hsb, heb⟩ := hf.data.atom _ hbound
    simp only [RuleEmitState.alloc] at hc hd he hk hn
    simp only [emitPosLit, RuleEmitState.alloc, RuleEmitState.push, List.mem_append,
      List.mem_singleton, hn, false_or] at hr
    rcases hr with (((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr) <;> subst row
    · rw [borrow64Row_sat_iff, eval_word, eval_word, hsg, hsb, hc]
      exact computeBorrow64_spec _ _
    · rw [andZero_sat_iff, eval_word, eval_xor, eval_word, eval_const, hf.vt, ht]
      exact bit_require (fun h => (htrue h).1)
    · rw [andZero_sat_iff, eval_word, eval_xor, eval_shift, eval_srl _ _ (by decide),
        show (63 : UInt8).toNat = 63 from rfl, eval_const, hf.vt, hc, borrow_top]
      exact bit_require (fun h => (htrue h).2)
    · rw [borrow64Row_sat_iff, eval_word, eval_word, hel, heb, hd]
      exact computeBorrow64_spec _ _
    · rw [andZero_sat_iff, eval_word, eval_word, hf.vs, hfb]
      exact bit_forbid (fun h => (hposs h).1)
    · rw [andZero_sat_iff, eval_word, eval_xor, eval_shift, eval_srl _ _ (by decide),
        show (63 : UInt8).toNat = 63 from rfl, eval_const, hf.vs, hd, borrow_top]
      exact bit_require (fun h => (hposs h).2)
    · rw [borrow64Row_sat_iff, eval_word, eval_word, hsg, hsb, he]
      exact computeBorrow64_spec _ _
    · simp only [SlabAndRow.Sat, eval_word, eval_xor, eval_shift, eval_srl 63 _ (by decide),
        show (63 : UInt8).toNat = 63 from rfl, eval_const, hfb, he, hk, borrow_top, bit_not,
        bit_and, posBlock, BitVec.xor_self])
  exact h2.weaken (fun w hw => ⟨hw.1.1.1.1, by
    simp only [emitPosLit, List.map_append, List.map_cons, List.map_nil]
    exact congrArg (fun x => blks.map w ++ [x]) hw.2⟩)

private def neg_writes (hh : r.head < P.numAtoms) (c : Nat) (hc : c ∈ r.neg)
    (hbound : c < P.numAtoms) :
    Writes (emitNegLit r.head vT vS) (negBlock t sigma r.head)
      (Flags P t f sigma ellS r vT vS) c := by
  have htrue (ht : validT t f sigma r = true) :
      f c = true ∧ decide ((sigma c).toNat < (sigma r.head).toNat) = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 c hc)
  have hposs (hs : validS t f ellS r = true) : t c = false := by
    have ho := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).1 c hc
    simpa using ho
  intro s A blks h hq
  have h1 := (h.fresh (computeBorrow64 (sigma c) (sigma r.head))).fresh
    (bitW (negBlock t sigma r.head c))
  have h2 := h1.rows (emitNegLit r.head vT vS (blks,s) c).2 rfl (by
    intro w hw row hr hn
    rcases hw with ⟨⟨hw, hd⟩, hk⟩
    have hf := hq w hw
    obtain ⟨_, _, hsg, _⟩ := hf.data.atom _ hh
    obtain ⟨ht, hfc, hsc, _⟩ := hf.data.atom _ hbound
    simp only [RuleEmitState.alloc] at hd hk hn
    simp only [emitNegLit, RuleEmitState.alloc, RuleEmitState.push, List.mem_append,
      List.mem_singleton, hn, false_or] at hr
    rcases hr with ((((hr | hr) | hr) | hr) | hr) <;> subst row
    · rw [borrow64Row_sat_iff, eval_word, eval_word, hsg, hsc, hd]
      exact computeBorrow64_spec _ _
    · rw [andZero_sat_iff, eval_word, eval_xor, eval_word, eval_const, hf.vt, hfc]
      exact bit_require (fun h => (htrue h).1)
    · rw [andZero_sat_iff, eval_word, eval_xor, eval_shift, eval_srl _ _ (by decide),
        show (63 : UInt8).toNat = 63 from rfl, eval_const, hf.vt, hd, borrow_top]
      exact bit_require (fun h => (htrue h).2)
    · rw [andZero_sat_iff, eval_word, eval_word, hf.vs, ht]
      exact bit_forbid hposs
    · simp only [SlabAndRow.Sat, eval_word, eval_shift, eval_srl 63 _ (by decide),
        show (63 : UInt8).toNat = 63 from rfl, ht, hd, hk, borrow_top, bit_and, negBlock,
        BitVec.xor_self])
  exact h2.weaken (fun w hw => ⟨hw.1.1, by
    simp only [emitNegLit, List.map_append, List.map_cons, List.map_nil]
    exact congrArg (fun x => blks.map w ++ [x]) hw.2⟩)


/-- Negating the wires for the blocking literals leaves a true conjunction only
if the head is not false. This includes rules with no body literals. -/
private theorem blocked (cert : DualRankCert P t f sigma ellS) (hr : r ∈ P.rules) :
    (f r.head &&
      ((r.pos.map (posBlock f sigma r.head) ++ r.neg.map (negBlock t sigma r.head)).map
        Bool.not).all id) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp he
  have hnone (b : Bool) (hb : b ∈ r.pos.map (posBlock f sigma r.head) ++
      r.neg.map (negBlock t sigma r.head)) : b = false := by
    have h := List.all_eq_true.mp ha (!b) (List.mem_map_of_mem hb)
    simpa using h
  rcases cert.f_unfounded _ hf r hr rfl with ⟨b,hb,hf',_,hbo,he'⟩ | ⟨c,hc,ht,_,hbo,he'⟩
  · have h := hnone _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hb)))
    have hle := (borrow64Eq_le_iff hbo).mp he'
    simp [posBlock, hf', Nat.not_lt_of_ge hle] at h
  · have h := hnone _ (List.mem_append.mpr (.inr (List.mem_map_of_mem hc)))
    have hlt := (borrow64Eq_lt_iff hbo).mp he'
    simp [negBlock, ht, hlt] at h

private def Filled.check (h : Filled s A) (xs : List SlabLin) (init : SlabLin)
    (ys : List Bool) (b : Bool) (out : SlabLin → SlabAndRow)
    (hi : ∀ w, A w → init.eval w = bitW b)
    (hx : ∀ w, A w → xs.map (fun x => x.eval w) = ys.map bitW)
    (ho : ∀ w, A w → ∀ x : SlabLin, x.eval w = bitW (b && ys.all id) → (out x).Sat w) :
    Filled ((emitAndFold xs init s).2.push (out (emitAndFold xs init s).1)) A := by
  have hh := (h.conj xs init ys b hi hx).push (out (emitAndFold xs init s).1)
    (fun w hw => ho w hw.1 _ hw.2)
  exact hh.weaken (fun _ hw => hw.1)

private theorem map_not (w : Witness) (blks : List Nat) (ys : List Bool)
    (h : blks.map w = ys.map bitW) :
    (blks.map (fun blk => (SlabLin.word blk).xor (SlabLin.const 1#64))).map
      (fun x => x.eval w) = (ys.map Bool.not).map bitW := by
  have hh := congrArg (List.map (fun v : Word => v ^^^ 1#64)) h
  simpa only [List.map_map, Function.comp_def, eval_xor, eval_const, eval_word, bit_not] using hh

private theorem map_pair (w : Witness) (xs zs : List Nat) (p q : Nat → SlabLin)
    (b c : AtomSet)
    (hp : ∀ i ∈ xs, (p i).eval w = bitW (b i))
    (hq : ∀ i ∈ zs, (q i).eval w = bitW (c i)) :
    (xs.map p ++ zs.map q).map (fun x => x.eval w) = (xs.map b ++ zs.map c).map bitW := by
  simp only [List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left hp
  · exact List.map_congr_left hq

private def start (off i : Nat) (r : GroundRule) (s : RuleEmitState) : RuleEmitState :=
  let vT := s.nextWord
  let vS := s.nextWord + 1
  let packed := ((SlabLin.const (BitVec.ofNat 64 r.head)).xor (SlabLin.shift vT (.sll 32))).xor
    (SlabLin.shift vS (.sll 33))
  { nextWord := s.nextWord + 2
    rows := s.rows ++ [⟨SlabLin.word vT, SlabLin.const (~~~1#64), SlabLin.zero⟩] ++
      [⟨SlabLin.word vS, SlabLin.const (~~~1#64), SlabLin.zero⟩] ++
      [SlabAndRow.eqLin (SlabLin.word (off + i)) packed] }

private def Filled.start_rule (h : Filled s A)
    (hd : ∀ w, A w → PrefixData P t f sigma ellS w)
    (i : Nat) (hi : (r,i) ∈ P.rules.zipIdx) :
    Filled (start (ruleArenaOff P) i r s) (fun w =>
      A w ∧ Flags P t f sigma ellS r s.nextWord (s.nextWord+1) w) := by
  have hv := (h.fresh (bitW (validT t f sigma r))).fresh (bitW (validS t f ellS r))
  have hb (b : Bool) : bitW b &&& ~~~1#64 = 0#64 := by cases b <;> rfl
  have hs := hv.rows (start (ruleArenaOff P) i r s) rfl (by
    intro w hw row hr hn
    obtain ⟨⟨hw, ht⟩, hf⟩ := hw
    simp only [RuleEmitState.alloc] at hn hf
    simp only [start, List.mem_append, List.mem_singleton, hn, false_or] at hr
    rcases hr with ((hr | hr) | hr) <;> subst row
    · rw [andZero_sat_iff, eval_word, ht, eval_const, hb]
    · rw [andZero_sat_iff, eval_word, hf, eval_const, hb]
    · rw [eqLin_sat_iff, eval_word, (hd w hw).arena _ _ hi, eval_xor, eval_xor, eval_shift,
        eval_shift, eval_const, ht, hf, eval_sll _ _ (by decide), eval_sll _ _ (by decide)]
      rfl)
  exact hs.weaken (fun w hw => ⟨hw.1.1, hd w hw.1.1, hw.1.2, hw.2⟩)


private def Filled.rule (h : Filled s A) (hd : ∀ w, A w → PrefixData P t f sigma ellS w)
    (hwf : P.WF) (cert : DualRankCert P t f sigma ellS)
    (i : Nat) (hi : (r,i) ∈ P.rules.zipIdx) (hr : r ∈ P.rules) :
    Filled (emitOneRule (ruleArenaOff P) i r s) A := by
  have hh := (hwf.2.2 r hr).1
  have hp := (hwf.2.2 r hr).2.1
  have hn := (hwf.2.2 r hr).2.2
  let vt := s.nextWord
  let vs := s.nextWord + 1
  let q := Flags P t f sigma ellS r vt vs
  let pos := r.pos.foldl (emitPosLit r.head vt vs) ([], start (ruleArenaOff P) i r s)
  let neg := r.neg.foldl (emitNegLit r.head vt vs) ([], pos.2)
  let blkP := posBlock f sigma r.head
  let blkN := negBlock t sigma r.head
  have h1 := h.start_rule hd i hi
  have h2 := h1.literals (emitPosLit r.head vt vs) blkP q (fun _ hw => hw.2) r.pos
    (fun b hb => pos_writes hh b hb (hp b hb)) []
  have h3 := h2.literals (emitNegLit r.head vt vs) blkN q (fun _ hw => hw.1.2) r.neg
    (fun c hc => neg_writes hh c hc (hn c hc)) []
  have h4 : Filled neg.2 (fun w => A w ∧
      (pos.1 ++ neg.1).map w = (r.pos.map blkP ++ r.neg.map blkN).map bitW) := by
    refine h3.weaken (fun w hw => ⟨hw.1.1.1, ?_⟩)
    rw [List.map_append, List.map_append]
    have hpos : pos.1.map w = (r.pos.map blkP).map bitW := hw.1.2
    have hneg : neg.1.map w = (r.neg.map blkN).map bitW := hw.2
    rw [hpos, hneg]
  let notBlks := (pos.1 ++ neg.1).map (fun j => (SlabLin.word j).xor (SlabLin.const 1#64))
  have h5 := h4.check notBlks (SlabLin.word (atomF r.head))
    ((r.pos.map blkP ++ r.neg.map blkN).map Bool.not) (f r.head)
    (fun x => SlabAndRow.eqLin x SlabLin.zero)
    (fun w hw => (eval_word _ _).trans ((hd w hw.1).atom _ hh).2.1)
    (fun w hw => map_not w _ _ hw.2) (by
      intro w _ x hx
      rw [eqLin_sat_iff, eval_zero, hx]
      unfold blkP blkN
      rw [blocked cert hr]
      rfl)
  have h6 := h5.weaken (B := A) (fun _ hw => hw.1)
  let litsT := r.pos.map (fun b => SlabLin.word (atomT b)) ++ r.neg.map (fun c => SlabLin.word (atomF c))
  have h7 := h6.check litsT (SlabLin.const 1#64) (r.pos.map t ++ r.neg.map f) true
    (fun x => ⟨x, (SlabLin.word (atomT r.head)).xor (SlabLin.const 1#64), SlabLin.zero⟩)
    (fun w _ => rfl) (by
      intro w hw
      apply map_pair
      · intro b hb
        rw [eval_word, ((hd w hw).atom b (hp b hb)).1]
      · intro c hc
        rw [eval_word, ((hd w hw).atom c (hn c hc)).2.1])
    (by
      intro w hw x hx
      rw [andZero_sat_iff, eval_xor, eval_word, ((hd w hw).atom _ hh).1, eval_const, hx]
      apply bit_require
      intro hb
      simp only [Bool.true_and, List.all_append, Bool.and_eq_true, List.all_map, Function.comp_def,
        id_eq, List.all_eq_true] at hb
      exact cert.closed_t r hr hb.1 hb.2)
  let litsS := r.pos.map (fun b => (SlabLin.word (atomF b)).xor (SlabLin.const 1#64)) ++
    r.neg.map (fun c => (SlabLin.word (atomT c)).xor (SlabLin.const 1#64))
  have h8 := h7.check litsS (SlabLin.const 1#64)
    (r.pos.map (fun b => !f b) ++ r.neg.map (fun c => !t c)) true
    (fun x => ⟨x, SlabLin.word (atomF r.head), SlabLin.zero⟩)
    (fun w _ => rfl) (by
      intro w hw
      apply map_pair
      · intro b hb
        rw [eval_xor, eval_word, eval_const, ((hd w hw).atom b (hp b hb)).2.1, bit_not]
      · intro c hc
        rw [eval_xor, eval_word, eval_const, ((hd w hw).atom c (hn c hc)).1, bit_not])
    (by
      intro w hw x hx
      rw [andZero_sat_iff, eval_word, ((hd w hw).atom _ hh).2.1, hx]
      apply bit_forbid
      intro hb
      simp only [Bool.true_and, List.all_append, Bool.and_eq_true, List.all_map, Function.comp_def,
        id_eq, List.all_eq_true, Bool.not_eq_true'] at hb
      exact cert.closed_s r hr hb.1 hb.2)
  exact h8


private theorem in_zip {p : GroundRule × Nat} (h : p ∈ P.rules.zipIdx) :
    p.1 ∈ P.rules ∧ p.2 < P.rules.length := by
  rcases List.mem_iff_getElem?.mp h with ⟨i, hi⟩
  have hl : i < P.rules.length := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hl] at hi
  simp only [Option.map_some, Option.some.injEq] at hi
  subst hi
  exact ⟨List.getElem_mem hl, by simpa using hl⟩

private def Filled.rules {s : RuleEmitState} {A : Witness → Prop} (h : Filled s A) (hd : ∀ w, A w → PrefixData P t f sigma ellS w)
    (hwf : P.WF) (cert : DualRankCert P t f sigma ellS)
    (rs : List (GroundRule × Nat)) (hm : ∀ p ∈ rs, p ∈ P.rules.zipIdx) :
    Filled (rs.foldl (fun st p => emitOneRule (ruleArenaOff P) p.2 p.1 st) s) A := by
  cases rs with
  | nil => exact h
  | cons p rs =>
    have hp := hm p List.mem_cons_self
    -- Move the rows just proved into the invariant. The next call
    -- operates on an empty row list, keeping only its word cursor.
    let one := emitOneRule (ruleArenaOff P) p.2 p.1 s
    let a := h.rule hd hwf cert p.2 hp (in_zip hp).1
    let B := fun w : Witness => A w ∧ ∀ row ∈ one.rows, row.Sat w
    let clean : RuleEmitState := ⟨one.nextWord,[]⟩
    let b : Filled clean B := ⟨a.data,a.size,fun w hw => ⟨a.ok w hw,by simp [clean]⟩⟩
    let c := Filled.rules b (fun w hw => hd w hw.1) hwf cert rs
      (fun q hq => hm q (List.mem_cons_of_mem p hq))
    have eq : Chunks.rules (ruleArenaOff P) rs one =
        Chunks.before one.rows (Chunks.rules (ruleArenaOff P) rs clean) := by
      rw [← Chunks.many, show Chunks.before one.rows clean = one by simp [Chunks.before,clean]]
    change Filled (Chunks.rules (ruleArenaOff P) rs one) A
    rw [eq]
    refine ⟨c.data,c.size,fun w hw => ?_⟩
    obtain ⟨⟨ha, hprev⟩,hnext⟩ := c.ok w hw
    exact ⟨ha, fun r hr => (List.mem_append.mp hr).elim (hprev r) (hnext r)⟩

termination_by structural rs

private theorem extend_prefix {w₀ w : Witness} (hm : P.rules.length < 2^32)
    (hd : PrefixData P t f sigma ellS w₀)
    (he : ∀ i < ruleArenaOff P + ruleArenaLen P, w i = w₀ i) :
    PrefixData P t f sigma ellS w := by
  constructor
  · intro a ha
    have h (j : Nat) (hj : j < 4) : w (ATOM_STRIDE * a + j) = w₀ (ATOM_STRIDE * a + j) :=
      he _ (by unfold ruleArenaOff ATOM_STRIDE; omega)
    unfold atomT atomF atomSigma atomEllS
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    exact hd.atom a ha
  · intro r i hi
    have hlen : max 1 P.rules.length ≤ ruleArenaLen P :=
      (natLog2CeilPos_spec (n := max 1 P.rules.length) (by omega)).2
    have hl : i < P.rules.length := (in_zip hi).2
    rw [he _ (by omega)]
    exact hd.arena r i hi

end FlatWitness

open FlatWitness in
/-- Extend the given atom and summary words to every flat rule row, preserving
the entire prefix, including any table padding and the block's lookup data. -/
def fillRules {P : GroundProgram} {t f : AtomSet} {sigma ellS : Nat → BitVec 64}
    (hwf : P.WF) (hm : P.rules.length < 2^32) (cert : DualRankCert P t f sigma ellS)
    {w₀ : Nat → BitVec 64} (hd : PrefixData P t f sigma ellS w₀) :
    { w : Nat → BitVec 64 // (∀ i < ruleArenaOff P + ruleArenaLen P, w i = w₀ i) ∧
      ∀ row ∈ (P.rules.zipIdx.foldl (fun s p => emitOneRule (ruleArenaOff P) p.2 p.1 s)
        ⟨ruleArenaOff P + ruleArenaLen P, []⟩).rows, row.Sat w } := by
  let st : RuleEmitState := ⟨ruleArenaOff P + ruleArenaLen P, []⟩
  let init := Array.ofFn fun i : Fin st.nextWord => w₀ i
  let h : Filled st (fun w => ∀ i < ruleArenaOff P + ruleArenaLen P, w i = w₀ i) :=
    ⟨init, by simp [init], fun w hw => ⟨fun i hi => by
      rw [hw i hi]
      have lt : i < st.nextWord := hi
      simp [init,Array.getD_eq_getD_getElem?,lt], fun _ hr => by cases hr⟩⟩
  let out := h.rules (fun _ hw => extend_prefix hm hd hw) hwf cert P.rules.zipIdx (fun _ hp => hp)
  exact ⟨fun i => out.data.getD i 0, out.ok _ (fun _ _ => rfl)⟩

open FlatWitness in
/-- Extend the given atom and summary words to every flat rule row, preserving
the entire prefix, including any table padding and the block's lookup data. -/
theorem rules_complete {P : GroundProgram} {t f : AtomSet} {sigma ellS : Nat → BitVec 64}
    (hwf : P.WF) (hm : P.rules.length < 2^32) (cert : DualRankCert P t f sigma ellS)
    {w₀ : Nat → BitVec 64} (hd : PrefixData P t f sigma ellS w₀) :
    ∃ w, (∀ i < ruleArenaOff P + ruleArenaLen P, w i = w₀ i) ∧
      ∀ row ∈ (P.rules.zipIdx.foldl (fun s p => emitOneRule (ruleArenaOff P) p.2 p.1 s)
        ⟨ruleArenaOff P + ruleArenaLen P, []⟩).rows, row.Sat w := by
  exact ⟨_, (fillRules hwf hm cert hd).property⟩

#assert_std_axioms fillRules rules_complete

end Dsig.Logic.WfsDualRank
