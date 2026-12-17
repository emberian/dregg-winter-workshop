import Dsig.Sheetpan.WorkSound
import Dsig.Emit.MlDsa.Spec
import PanZk.Zkvm.CycleLanes
import PanZk.Zkvm.CycleJournal

/-! # The work segment a cycle key registers is the lane relation

`work.rs` registers a cycle program by installing `Dsig.Sheetpan.Work.template`
(Step, Join) or `Work.Base.template` (Base) at the parameters of the
registration `reg c p hs …`: the rows of the word circuit `c`, the ports
`p`, the hash ports `hs`, the copy count and the layout numbers.
`Dsig.Sheetpan.WorkSound` states what any table satisfying those templates
holds, for any reading of shift codes and any permutation. Here the
reading is `ShiftOp.eval` of the packed codes and the words are `Word`s.

`step_sound`: a table satisfying the Step template satisfies
`CycleLanes.Lanes.Step h L H g f`, where `g` is the child's frame read from
its pins, `f` the statement's frame, `h` the sponge of `perm` (rate seventeen
words, domain byte `0x1f`) and `H` the 16-word block chain `digest` with
domain byte `0x1f`. Through `CycleLanes.step_iff` this is `copies`
applications of the registered relation, which with one copy is the
`R`/`H` part of `CycleSound.Residual.step`.

`comb_sound`: a table satisfying the Join template at `k` copies joins
its `k + 1` children's pinned frames into the statement's frame by the
left comb `CycleSound.Comb J G` of the joined relation (`J`: the
registered relation from the left state followed by the right) and `G`,
the block chain from the left digest over the right digest, the published
words and the new state, with domain byte `0x1e`: application `i` is lane
`i`, joining the result of application `i - 1` (child 0 for `i = 0`) with
child `i + 1`. This is the `Comb` conjunct of `CycleSound.Residual.join`
and `.shared`. `join_sound` is its one-copy case, two children.

`base_sound`: a table satisfying the Base template publishes the start its
leaf states (the registered constant or any state), zero words, and the leaf digest `leafDigest perm` of the
start, which a registered checkpoint fixes: the `f.state`/`f.digest` part
of `CycleSound.Residual.base`.

Every theorem holds for every permutation `perm`. The key's Keccak
coprocessor over the tree segment checks `perm = keccakP12` on every
instance (`Piece.Permuted`); that check, the word rows (`StructuredWordCo`),
the links (`StructuredLinkCo`) and the statement binding are the
hypotheses each theorem names.
-/
namespace PanZk.Zkvm.CycleWork

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Work Dsig.Sheetpan.WorkSound
open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleLanes PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.WordCompile (WordCircuit WordLin WordAndRow ShiftOp)

set_option autoImplicit false

/-! ## The registration of a program -/

/-- A form of a loaded row: its constant and its `(word, ShiftOp::pack)` terms. -/
def form (l : WordLin) : Work.Form := ⟨l.constWord.toNat, l.terms.map fun t => (t.1, t.2.pack.toNat)⟩

def row (x : WordAndRow) : Work.Row := ⟨form x.a, form x.b, form x.c⟩

/-- The layout numbers `work.rs` passes besides the program: copies, the
    work segment's word and lane variables, the statement position of the
    work words, the first Keccak instance above this key's, the tree
    segment's instances and lane variables, the children's first pin word
    and the statement padding. -/
structure Layout where
  copies : Nat
  wordVars : Nat
  laneVars : Nat
  pos : Nat
  base : Nat
  instances : Nat
  treeLaneVars : Nat
  pinWord : Nat
  pad : Nat

/-- `Program::params`: the parameters of circuit `c` under ports `p` with
    hash ports `hs`, as `work.rs` writes them from the decoded `WPRG`. -/
def reg (c : WordCircuit) (p : Ports) (hs : List HashPort) (join : Bool) (y : Layout) : Work.Reg where
  copies := y.copies
  wordVars := y.wordVars
  laneVars := y.laneVars
  join := join
  pos := y.pos
  base := y.base
  instances := y.instances
  treeLaneVars := y.treeLaneVars
  pinWord := y.pinWord
  words := c.numWords
  pad := y.pad
  stateIn := p.stateIn
  stateOut := p.stateOut
  pub := p.pub
  fixed := p.fixed.map fun q => (q.1, q.2.toNat)
  hashes := hs.map fun h => (h.input, h.output)
  rows := c.andRows.map row

/-! ## Readings -/

/-- Shift code `n` applied to a word: `ShiftOp::unpack`, then `ShiftOp.eval`. -/
def ops (n : Nat) (x : UInt64) : UInt64 :=
  match ShiftOp.unpack (UInt32.ofNat n) with
  | some op => UInt64.ofBitVec (op.eval x.toBitVec)
  | none => x

theorem ops_zero (x : UInt64) : ops 0 x = x := by
  simp [ops, ShiftOp.unpack, ShiftOp.eval]

theorem ops_pack (op : ShiftOp) (x : UInt64) : ops op.pack.toNat x = UInt64.ofBitVec (op.eval x.toBitVec) := by
  simp [ops, ShiftOp.unpack_pack]

/-- Keccak-p[1600,12] on 25 words: the last twelve rounds of
    `Dsig.Emit.MlDsa.keccakRound`, folded as `TransparentHash.keccakPZero`
    folds them for the zero state. -/
def keccakP12 (s : List UInt64) : List UInt64 :=
  ((Dsig.Emit.MlDsa.keccakRC.extract 12 24).foldl Dsig.Emit.MlDsa.keccakRound s.toArray).toList

/-- Words of a table as `Word`s. -/
def word (x : UInt64) : Word := x.toBitVec

def toHash (l : List UInt64) : Hash := fun i => word (l.getD i 0)
def ofHash (d : Hash) : List UInt64 := [d 0, d 1, d 2, d 3].map UInt64.ofBitVec

/-- A hash port's squeezed state: the state after the sponge of `perm`
    absorbs `xs` (`WorkSound.sponge`, `HashPort::digest`). A port's output
    words are its first words. -/
def portHash (perm : List UInt64 → List UInt64) (xs : List Word) : List Word :=
  (sponge perm (xs.map UInt64.ofBitVec)).map word

/-- The Step digest: the block chain of the published words and the new state. -/
def stepDigest (perm : List UInt64 → List UInt64) : Compress := fun d x t =>
  toHash (digestChain perm 0x1f (ofHash d) ((x ++ t).map UInt64.ofBitVec))

/-- The Join digest: the block chain from the left digest over the right
    digest, the published words and the new state. -/
def joinDigest (perm : List UInt64 → List UInt64) : Combine := fun dl dr x t =>
  toHash (digestChain perm 0x1e (ofHash dl) (ofHash dr ++ (x ++ t).map UInt64.ofBitVec))

/-- The frame a child's pins (main segment `w`) hold from statement word `pos`. -/
def pinFrame (w : Seg) (pinWord pos s own pad : Nat) : Frame where
  state := (List.range s).map fun j => word (w (pinAt pinWord (pos + j)))
  pub := (List.range own).map fun j => word (w (pinAt pinWord (pos + s + j)))
  digest := fun i => word (w (pinAt pinWord (pos + s + own + pad + i)))

/-- The frame a statement holds from word `pos`. -/
def statementFrame (x : Nat → UInt64) (pos s own pad : Nat) : Frame where
  state := (List.range s).map fun j => word (x (pos + j))
  pub := (List.range own).map fun j => word (x (pos + s + j))
  digest := fun i => word (x (pos + s + own + pad + i))

/-! ## Rows read as `WordCircuit` rows -/

theorem foldl_form (w : Nat → UInt64) : ∀ (ts : List (Nat × ShiftOp)) (acc : UInt64),
    ((ts.map fun t => (t.1, t.2.pack.toNat)).foldl (fun a t => a ^^^ ops t.2 (w t.1)) acc).toBitVec =
      ts.foldl (fun a t => a ^^^ t.2.eval (word (w t.1))) acc.toBitVec
  | [], _ => rfl
  | t :: ts, acc => by
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_form w ts]
    congr 1
    simp [ops_pack, word]

theorem formEval_form (w : Nat → UInt64) (l : WordLin) :
    (formEval ops w (form l)).toBitVec = l.eval fun i => word (w i) := by
  simp only [formEval, form, WordLin.eval]
  rw [foldl_form]
  congr 1
  simp

theorem rowSat_row (w : Nat → UInt64) (x : WordAndRow) :
    RowSat ops w (row x) → x.Sat fun i => word (w i) := by
  intro h
  have := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, row, formEval_form] at this
  simpa [WordAndRow.Sat] using this

/-! ## Lists and frames -/

theorem word_ofBitVec (v : Word) : word (UInt64.ofBitVec v) = v := rfl

theorem map_word_ofBitVec : ∀ xs : List Word, (xs.map UInt64.ofBitVec).map word = xs
  | [] => rfl
  | a :: xs => by simp only [List.map_cons, map_word_ofBitVec xs]; rfl

theorem ofBitVec_word : ∀ xs : List UInt64, (xs.map word).map UInt64.ofBitVec = xs
  | [] => rfl
  | a :: xs => by simp only [List.map_cons, ofBitVec_word xs]; rfl

theorem ofHash_toHash (l : List UInt64) (h : l.length = 4) : ofHash (toHash l) = l := by
  match l, h with
  | [a, b, c, d], _ => rfl

theorem map_range_getD' {α : Type} (f : Nat → α) (l : List Nat) :
    (List.range l.length).map (fun j => f (l.getD j 0)) = l.map f :=
  map_range_getD f 0 l

theorem getD_of_lt {α : Type} {l : List α} {j : Nat} {d : α} (h : j < l.length) : l.getD j d = l[j] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem getD_mem {α : Type} {l : List α} {x : α} (d : α) (h : x ∈ l) : ∃ j < l.length, l.getD j d = x := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
  exact ⟨j, hj, by simp [List.getD, List.getElem?_eq_getElem hj, e]⟩

/-! ## Lanes -/

/-- Every lane below `copies` of a table the work template accepts is a
    trace of the registered circuit with its fixed words and hash ports. -/
theorem hashed_lane (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (join : Bool) (y : Layout) (seg : Nat → Seg)
    (hmul : c.mulRows = []) (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (Mrows : ∀ l < (reg c p hs join y).copies, ∀ i < (reg c p hs join y).rows.length,
      RowSat ops (lane (reg c p hs join y).wordVars (seg 0) l) ((reg c p hs join y).rows.getD i noRow))
    (Mfixed : ∀ l < (reg c p hs join y).copies, ∀ j < (reg c p hs join y).fixed.length,
      lane (reg c p hs join y).wordVars (seg 0) l ((reg c p hs join y).fixed.getD j (0, 0)).1 =
        UInt64.ofNat ((reg c p hs join y).fixed.getD j (0, 0)).2)
    (Mhash : ∀ q < (reg c p hs join y).hashes.length, ∀ c' < (reg c p hs join y).copies,
      (portOut (reg c p hs join y) q).length ≤ 25 →
      (portOut (reg c p hs join y) q).map (lane (reg c p hs join y).wordVars (seg 0) c') =
        (sponge perm ((portIn (reg c p hs join y) q).map
          (lane (reg c p hs join y).wordVars (seg 0) c'))).take (portOut (reg c p hs join y) q).length) :
    ∀ l < y.copies, Hashed (portHash perm) c p hs fun i => word (lane (reg c p hs join y).wordVars (seg 0) l i) := by
  let w : Nat → Nat → Word := fun l i => word (lane (reg c p hs join y).wordVars (seg 0) l i)
  intro l hl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- program rows
    intro q hq
    obtain ⟨i, hi, e⟩ := getD_mem (default : WordAndRow) hq
    have := Mrows l hl i (by simpa [reg] using hi)
    have hrow : (reg c p hs join y).rows.getD i noRow = row q := by
      simp only [reg]
      rw [← e]; simp [List.getD, List.getElem?_eq_getElem hi]
    rw [hrow] at this
    exact rowSat_row _ q this
  · intro q hq; simp [hmul] at hq
  · -- fixed words
    intro q hq
    obtain ⟨j, hj, e⟩ := getD_mem ((0 : Nat), (0 : Word)) hq
    have := Mfixed l hl j (by simpa [reg] using hj)
    have hfx : (reg c p hs join y).fixed.getD j (0, 0) = (q.1, q.2.toNat) := by
      simp only [reg]; rw [← e]; simp [List.getD, List.getElem?_eq_getElem hj]
    rw [hfx] at this
    show word _ = _
    simp only at this
    rw [this]; simp [word]
  · -- hash ports
    intro q hq
    obtain ⟨j, hj, e⟩ := getD_mem (⟨[], []⟩ : HashPort) hq
    have hpq : q.output.length ≤ 17 := hports q hq
    have hin : portIn (reg c p hs join y) j = q.input := by
      simp only [portIn, reg]; rw [← e]; simp [List.getD, List.getElem?_eq_getElem hj]
    have hout : portOut (reg c p hs join y) j = q.output := by
      simp only [portOut, reg]; rw [← e]; simp [List.getD, List.getElem?_eq_getElem hj]
    have := Mhash j (by simpa [reg] using hj) l hl (by rw [hout]; omega)
    rw [hin, hout] at this
    show q.output.map (fun i => word (lane (reg c p hs join y).wordVars (seg 0) l i)) = _
    have e1 : q.output.map (fun i => word (lane (reg c p hs join y).wordVars (seg 0) l i)) =
        (q.output.map (lane (reg c p hs join y).wordVars (seg 0) l)).map word := by
      simp [List.map_map, Function.comp_def]
    have e2 : (q.input.map (w l)).map UInt64.ofBitVec = q.input.map (lane (reg c p hs join y).wordVars (seg 0) l) := by
      rw [show q.input.map (w l) = (q.input.map (lane (reg c p hs join y).wordVars (seg 0) l)).map word by
        simp [List.map_map, Function.comp_def, w]]
      exact ofBitVec_word _
    rw [e1, this, portHash, e2, List.map_take]

/-! ## Rows a key enforces besides the work template's

A key may enforce rows of the program through another template over the
same work segment (`Dsig.Sheetpan.Blocks`, the uniform blocks of a program).
`step_sound_with` and `join_sound_with` state the key's relation for the
circuit with such rows `E` added, given that `E` holds on every lane;
`step_sound` and `join_sound` are the case of no such rows. -/

/-- `c` with the rows `E` added. -/
def withRows (c : WordCircuit) (E : List WordAndRow) : WordCircuit := { c with andRows := c.andRows ++ E }

theorem withRows_nil (c : WordCircuit) : withRows c [] = c := by
  simp [withRows]

theorem hashed_withRows {h : List Word → List Word} {c : WordCircuit} {p : Ports} {hs : List HashPort}
    {w : Nat → Word} (H : Hashed h c p hs w) (E : List WordAndRow) (hE : ∀ q ∈ E, q.Sat w) :
    Hashed h (withRows c E) p hs w :=
  ⟨⟨fun r hr => (List.mem_append.1 hr).elim (H.1.1 r) (hE r), H.1.2⟩, H.2⟩

/-! ## The Step key -/

/-- **A Step key relates the child's frame to the statement as the lane
    registration says.** For every circuit `c` without multiply rows, ports
    `p` with as many state-in as state-out words (at least one), hash
    ports of at most seventeen output words, at least one copy,
    every permutation `perm`, and every table whose word rows, links,
    Keccak instances and statement words satisfy `Work.template` at
    `reg c p hs false y`: `Lanes.Step` holds between the frame in the
    child's pins and the frame in the statement, with `h` the squeezed
    sponge state `portHash perm` and `H` the block chain `stepDigest perm`, and the
    statement's padding words are zero.

    Hypotheses: `hmul`, `hs0`, `hlen`, `hports` and `hk` are what
    `Program::from_bundle`, `Program::new` (a `HashPort` has at most
    seventeen output words) and `Program::repeated` check. `hW` is discharged by
    `StructuredWordCo`, `hL` by `StructuredLinkCo`, `hX` by the statement's
    binding of `dynamic_positions`, and `hP` by the Keccak coprocessor over
    the tree segment, with `perm := keccakP12`.

    Besides them: `E` are rows the key enforces through another template
    over the work segment, and `hE`, that they hold on every lane, is
    discharged by that template's theorem
    (`CycleBlocks.blocks_lanes` for uniform blocks). -/
theorem step_sound_with (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (E : List WordAndRow)
    (hE : ∀ l < y.copies, ∀ q ∈ E, q.Sat fun i => word (lane y.wordVars (seg 0) l i))
    (hmul : c.mulRows = []) (hk : 0 < y.copies) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs false y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs false y).params).Linked seg)
    (hP : (template.piece (reg c p hs false y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs false y).params).Published seg x) :
    Lanes.Step (portHash perm) ⟨withRows c E, p, hs, y.copies⟩ (stepDigest perm)
      (pinFrame (seg 2) y.pinWord y.pos p.stateOut.length p.pub.length y.pad)
      (statementFrame x y.pos p.stateOut.length p.pub.length y.pad) ∧
    ∀ j < y.pad, x (y.pos + p.stateOut.length + p.pub.length + j) = 0 := by
  have M := apply_holds ops perm (reg c p hs false y) seg x ops_zero hk hs0
    (by simpa [reg, Work.Reg.s] using hlen) hW hL hP hX
  obtain ⟨Mrows, Mfixed, Mcarry, Mstate, Mdigest, Mhash, Mout, Mpub, Mpad, Mdig⟩ := M
  let w : Nat → Nat → Word := fun l i => word (lane (reg c p hs false y).wordVars (seg 0) l i)
  let d : Nat → Hash := fun l => toHash (entering (reg c p hs false y) seg l)
  have hsr : (reg c p hs false y).s = p.stateOut.length := rfl
  have hown : (reg c p hs false y).own = p.pub.length := rfl
  refine ⟨⟨w, d, ⟨fun l hl => hashed_withRows (hashed_lane perm c p hs false y seg hmul hports Mrows Mfixed Mhash l hl)
      E (hE l hl), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, Mpad⟩
  · -- carried state
    intro l hl q hq
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hq
    rw [List.getElem_zip] at e
    subst e
    have hj' : j < p.stateOut.length := by simp at hj; omega
    have := Mcarry l hl j hj'
    rw [getD_of_lt (show j < (reg c p hs false y).stateIn.length by simp [reg]; omega),
      getD_of_lt (show j < (reg c p hs false y).stateOut.length by simp [reg]; omega)] at this
    exact congrArg word this
  · -- the child's state
    show p.stateIn.map (w 0) = (List.range p.stateOut.length).map _
    rw [← hlen, ← map_range_getD' (w 0) p.stateIn]
    apply List.map_congr_left
    intro j hj
    have := Mstate 0 (by simp [reg, Work.Reg.children]) j (by simp at hj; simp [Work.Reg.s, reg]; omega)
    simp only [Nat.zero_sub, Nat.zero_min, Nat.zero_mul, Nat.zero_add] at this
    exact congrArg word this
  · -- the child's digest
    funext i
    show toHash (childDigest (reg c p hs false y) seg 0) i = _
    simp only [toHash, childDigest_get (reg c p hs false y) seg 0 i i.isLt, pinFrame]
    rfl
  · -- the digest chain
    intro l hl
    show toHash (entering (reg c p hs false y) seg (l + 1)) = stepDigest perm (toHash (entering (reg c p hs false y) seg l)) _ _
    have hdom : (reg c p hs false y).dom = 0x1f := rfl
    have hmsg : laneMessage (reg c p hs false y) seg l =
        (p.pub.map (w l) ++ p.stateOut.map (w l)).map UInt64.ofBitVec := by
      simp only [laneMessage, reg, Bool.false_eq_true, ite_false, List.nil_append, List.map_append,
        List.map_map]
      rfl
    rw [Mdigest l hl, hdom, hmsg]
    simp only [stepDigest, ofHash_toHash _ (entering_length (reg c p hs false y) seg l)]
  · -- the new state
    show (List.range p.stateOut.length).map _ = p.stateOut.map (w (y.copies - 1))
    rw [← map_range_getD' (w (y.copies - 1)) p.stateOut]
    apply List.map_congr_left
    intro j hj
    exact congrArg word (Mout j (by simpa [Work.Reg.s, reg] using hj))
  · -- the published words
    show (List.range p.pub.length).map _ = p.pub.map (w (y.copies - 1))
    rw [← map_range_getD' (w (y.copies - 1)) p.pub]
    apply List.map_congr_left
    intro j hj
    exact congrArg word (Mpub j (by simpa [Work.Reg.own, reg] using hj))
  · -- the digest
    funext i
    show word (x (y.pos + p.stateOut.length + p.pub.length + y.pad + i)) = toHash (entering (reg c p hs false y) seg y.copies) i
    rw [show y.pos + p.stateOut.length + p.pub.length + y.pad = (reg c p hs false y).pinned from rfl, Mdig i i.isLt]
    rfl

/-- `step_sound_with` for a key that enforces the program's rows through
    the work template alone. Hypotheses as there. -/
theorem step_sound (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk : 0 < y.copies) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs false y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs false y).params).Linked seg)
    (hP : (template.piece (reg c p hs false y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs false y).params).Published seg x) :
    Lanes.Step (portHash perm) ⟨c, p, hs, y.copies⟩ (stepDigest perm)
      (pinFrame (seg 2) y.pinWord y.pos p.stateOut.length p.pub.length y.pad)
      (statementFrame x y.pos p.stateOut.length p.pub.length y.pad) ∧
    ∀ j < y.pad, x (y.pos + p.stateOut.length + p.pub.length + j) = 0 := by
  have h := step_sound_with perm c p hs y seg x [] (fun _ _ _ hq => by cases hq) hmul hk hs0 hlen hports hW hL hP hX
  rwa [withRows_nil] at h

/-- **One copy: the `R`/`H` part of `CycleSound.Residual.step`.** With one
    copy, a table satisfying the Step template relates the child's pinned
    state to the statement by the registered relation (with hash ports) and
    extends the child's pinned digest by `stepDigest perm`. Hypotheses as in
    `step_sound`. -/
theorem step_one (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk1 : y.copies = 1) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs false y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs false y).params).Linked seg)
    (hP : (template.piece (reg c p hs false y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs false y).params).Published seg x) :
    let g := pinFrame (seg 2) y.pinWord y.pos p.stateOut.length p.pub.length y.pad
    let f := statementFrame x y.pos p.stateOut.length p.pub.length y.pad
    Hashed.Relation (portHash perm) c p hs g.state f.pub f.state ∧
      stepDigest perm g.digest f.pub f.state = f.digest := by
  intro g f
  have h := (step_sound perm c p hs y seg x hmul (by omega) hs0 hlen hports hW hL hP hX).1
  have b := (step_iff (portHash perm) ⟨c, p, hs, y.copies⟩ (stepDigest perm) hlen (by simp; omega) g f).1 h
  simp only [hk1] at b
  exact (Block.one _ _ g f).1 b

/-! ## The Join key -/

theorem ofHash_pin (w : Seg) (pw pos s own pad : Nat) :
    ofHash (pinFrame w pw pos s own pad).digest = (List.range 4).map fun i => w (pinAt pw (pos + s + own + pad + i)) := rfl

/-- **A left comb from its applications.** Frames `kid 0, …, kid k` are
    joined into `f` by a comb of `J`/`G` when application `i < k` joins
    `left i` with `kid (i + 1)` into `out i`, where `left 0` is `kid 0`
    and `left (i + 1)` the result `out i` of the application before, and
    the last result `out (k - 1)` is `f`. -/
theorem comb_of_apps {J : List Word → List Word → List Word → List Word → Prop} {G : Combine}
    (k : Nat) (kid out left : Nat → Frame) (f : Frame)
    (hl0 : left 0 = kid 0) (hls : ∀ i, left (i + 1) = out i)
    (app : ∀ i < k,
      J (left i).state (kid (i + 1)).state (out i).pub (out i).state ∧
      G (left i).digest (kid (i + 1)).digest (out i).pub (out i).state = (out i).digest)
    (hf : out (k - 1) = f) (hk : 0 < k) :
    Comb J G ((List.range (k + 1)).map kid) f := by
  have step : ∀ m i, 0 < m → i + m = k → Comb J G (left i :: (List.range' (i + 1) m).map kid) f := by
    intro m
    induction m with
    | zero => intro _ h; exact absurd h (by omega)
    | succ m ih =>
      intro i _ him
      obtain ⟨hj, hg⟩ := app i (by omega)
      rw [List.range'_succ, List.map_cons]
      cases m with
      | zero =>
        have e : out i = f := by rw [← hf]; congr 1; omega
        rw [e] at hj hg
        simp only [List.range'_zero, List.map_nil]
        exact .last hj hg
      | succ m =>
        have tail := ih (i + 1) (by omega) (by omega)
        rw [hls i] at tail
        exact .next hj hg tail
  have h := step k 0 hk (by omega)
  rw [hl0] at h
  rw [List.range_eq_range', List.range'_succ, List.map_cons]
  exact h

/-- **A Join key joins its children by a left comb of the registered
    relation.** For every circuit `c` without multiply rows, ports `p` whose
    state-in words are two states (`2 s`, at least one word each), hash
    ports of at most seventeen output words, `k ≥ 1` copies, every
    permutation `perm` and every table whose word rows, links, Keccak
    instances and statement words satisfy `Work.template` at
    `reg c p hs true y`: the `k + 1` children's pinned frames, in order,
    are joined into the statement's frame by `CycleSound.Comb` of
    `J := fun l r x t => Hashed.Relation (portHash perm) c p hs (l ++ r) x t`
    (the registered relation, with hash ports, from a left state followed
    by a right state) and `G := joinDigest perm`, and the statement's
    padding words are zero. Application `i` is lane `i` of the work
    segment. This is the `Comb J G (cs.map Child.frame) f` conjunct of
    `CycleSound.Residual.join` and `.shared` for a Join key with `k + 1`
    children, whose frames are the ones their pins hold.

    Hypotheses: `hmul`, `hs0`, `hlen`, `hports` are checked by
    `Program::join_from_lean_wprg`/`Program::new`, `hk` by
    `Program::repeated` (`work::join` checks that `copies` is the number of
    children less one); `hW` by `StructuredWordCo`, `hL` by
    `StructuredLinkCo`, `hX` by the statement binding, `hP` by the Keccak
    coprocessor over the tree segment with `perm := keccakP12`. `E` and
    `hE` are as in `step_sound_with`: rows the key enforces through another
    template, holding on every lane. -/
theorem comb_sound_with (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (E : List WordAndRow)
    (hE : ∀ l < y.copies, ∀ q ∈ E, q.Sat fun i => word (lane y.wordVars (seg 0) l i))
    (hmul : c.mulRows = []) (hk : 0 < y.copies) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = 2 * p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs true y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs true y).params).Linked seg)
    (hP : (template.piece (reg c p hs true y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs true y).params).Published seg x) :
    Comb (fun l r x t => Hashed.Relation (portHash perm) (withRows c E) p hs (l ++ r) x t) (joinDigest perm)
      ((List.range (y.copies + 1)).map fun ch =>
        pinFrame (seg (2 + ch)) y.pinWord y.pos p.stateOut.length p.pub.length y.pad)
      (statementFrame x y.pos p.stateOut.length p.pub.length y.pad) ∧
    ∀ j < y.pad, x (y.pos + p.stateOut.length + p.pub.length + j) = 0 := by
  have M := apply_holds ops perm (reg c p hs true y) seg x ops_zero hk hs0
    (by simp [reg, Work.Reg.s, hlen] <;> omega) hW hL hP hX
  obtain ⟨Mrows, Mfixed, Mcarry, Mstate, Mdigest, Mhash, Mout, Mpub, Mpad, Mdig⟩ := M
  let s := p.stateOut.length
  have hsd : s = p.stateOut.length := rfl
  -- The facts of `apply_holds` at this registration.
  have hS : ∀ ch < 1 + y.copies, ∀ t < s,
      lane y.wordVars (seg 0) (ch - 1) (p.stateIn.getD (min ch 1 * s + t) 0) =
        seg (2 + ch) (pinAt y.pinWord (y.pos + t)) :=
    fun ch hc t ht => Mstate ch (by simpa [reg, Work.Reg.children] using hc) t ht
  have hC : ∀ l, l + 1 < y.copies → ∀ t < s,
      lane y.wordVars (seg 0) (l + 1) (p.stateIn.getD t 0) = lane y.wordVars (seg 0) l (p.stateOut.getD t 0) :=
    Mcarry
  have hD : ∀ i < y.copies, entering (reg c p hs true y) seg (i + 1) =
      digestChain perm 0x1e (entering (reg c p hs true y) seg i) (laneMessage (reg c p hs true y) seg i) :=
    Mdigest
  have hO : ∀ j < s, x (y.pos + j) = lane y.wordVars (seg 0) (y.copies - 1) (p.stateOut.getD j 0) := Mout
  have hU : ∀ j < p.pub.length,
      x (y.pos + s + j) = lane y.wordVars (seg 0) (y.copies - 1) (p.pub.getD j 0) := Mpub
  have hG : ∀ i < 4, x (y.pos + s + p.pub.length + y.pad + i) =
      (entering (reg c p hs true y) seg y.copies).getD i 0 := Mdig
  let w : Nat → Nat → Word := fun l i => word (lane y.wordVars (seg 0) l i)
  let kid : Nat → Frame := fun ch => pinFrame (seg (2 + ch)) y.pinWord y.pos s p.pub.length y.pad
  let out : Nat → Frame := fun i =>
    ⟨p.stateOut.map (w i), p.pub.map (w i), toHash (entering (reg c p hs true y) seg (i + 1))⟩
  let left : Nat → Frame := fun i => Nat.casesOn (motive := fun _ => Frame) i (kid 0) fun i => out i
  have hl0 : left 0 = kid 0 := rfl
  have hls : ∀ i, left (i + 1) = out i := fun _ => rfl
  refine ⟨comb_of_apps y.copies kid out left _ hl0 hls (fun i hi => ?_) ?_ hk, Mpad⟩
  · -- application `i` is lane `i`
    have hr : (kid (i + 1)).state.length = s := by simp [kid, pinFrame]
    have hl : (left i).state.length = s := by
      cases i with
      | zero => rw [hl0]; simp [kid, pinFrame]
      | succ i => rw [hls]; simp [out, s]
    have hin : p.stateIn.map (w i) = (left i).state ++ (kid (i + 1)).state := by
      apply List.ext_getElem (by simp [hl, hr, hlen, hsd]; omega)
      intro t h0 h2
      have h1 : t < p.stateIn.length := by simpa using h0
      rw [List.getElem_map]
      by_cases ht : t < s
      · rw [List.getElem_append_left (by omega)]
        cases i with
        | zero =>
          have := hS 0 (by omega) t ht
          simp only [Nat.zero_sub, Nat.zero_min, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
            getD_of_lt h1] at this
          simp only [hl0, kid, pinFrame, List.getElem_map, List.getElem_range]
          exact congrArg word this
        | succ i =>
          have := hC i hi t ht
          rw [getD_of_lt h1, getD_of_lt (show t < p.stateOut.length from ht)] at this
          simp only [hls, out, List.getElem_map]
          exact congrArg word this
      · rw [List.getElem_append_right (by omega)]
        have := hS (i + 1) (by omega) (t - s) (by omega)
        simp only [Nat.add_sub_cancel, show min (i + 1) 1 = 1 by omega, Nat.one_mul,
          show s + (t - s) = t by omega, getD_of_lt h1] at this
        simp only [hl, kid, pinFrame, List.getElem_map, List.getElem_range]
        exact congrArg word this
    have hent : ofHash (left i).digest = entering (reg c p hs true y) seg i := by
      cases i with
      | zero => rw [hl0]; rfl
      | succ i => rw [hls]; exact ofHash_toHash _ (entering_length _ seg (i + 1))
    have hmsg : laneMessage (reg c p hs true y) seg i =
        ofHash (kid (i + 1)).digest ++ ((out i).pub ++ (out i).state).map UInt64.ofBitVec := by
      simp only [laneMessage, reg, out, ite_true, List.map_append, List.map_map, List.append_assoc]
      rfl
    refine ⟨⟨w i, hashed_withRows (hashed_lane perm c p hs true y seg hmul hports Mrows Mfixed Mhash i hi) E
      (hE i hi), hin, rfl, rfl⟩, ?_⟩
    show toHash (digestChain perm 0x1e (ofHash (left i).digest)
      (ofHash (kid (i + 1)).digest ++ ((out i).pub ++ (out i).state).map UInt64.ofBitVec)) =
        toHash (entering (reg c p hs true y) seg (i + 1))
    rw [hent, ← hmsg, hD i hi]
  · -- the last application's result is the statement's frame
    show (⟨_, _, _⟩ : Frame) = ⟨_, _, _⟩
    congr 1
    · rw [← map_range_getD' (w (y.copies - 1)) p.stateOut]
      apply List.map_congr_left
      intro j hj
      exact congrArg word (hO j (by simpa using hj)).symm
    · rw [← map_range_getD' (w (y.copies - 1)) p.pub]
      apply List.map_congr_left
      intro j hj
      exact congrArg word (hU j (by simpa using hj)).symm
    · funext i
      show toHash (entering (reg c p hs true y) seg (y.copies - 1 + 1)) i =
        word (x (y.pos + s + p.pub.length + y.pad + i))
      rw [show y.copies - 1 + 1 = y.copies by omega, hG i i.isLt]
      rfl

/-- `comb_sound_with` for a key that enforces the program's rows through
    the work template alone. Hypotheses as there. -/
theorem comb_sound (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk : 0 < y.copies) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = 2 * p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs true y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs true y).params).Linked seg)
    (hP : (template.piece (reg c p hs true y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs true y).params).Published seg x) :
    Comb (fun l r x t => Hashed.Relation (portHash perm) c p hs (l ++ r) x t) (joinDigest perm)
      ((List.range (y.copies + 1)).map fun ch =>
        pinFrame (seg (2 + ch)) y.pinWord y.pos p.stateOut.length p.pub.length y.pad)
      (statementFrame x y.pos p.stateOut.length p.pub.length y.pad) ∧
    ∀ j < y.pad, x (y.pos + p.stateOut.length + p.pub.length + j) = 0 := by
  have h := comb_sound_with perm c p hs y seg x [] (fun _ _ _ hq => by cases hq) hmul hk hs0 hlen hports
    hW hL hP hX
  rwa [withRows_nil] at h

/-- **One application: a Join key of two children.** `comb_sound_with` at
    one copy, read by `Comb.pair_iff`: the registered relation (with hash
    ports `h := portHash perm`) holds from the left child's pinned state
    followed by the right child's to the statement's published words and
    state, and the statement's digest is `joinDigest perm` of the two
    pinned digests, the published words and the state. Hypotheses as in
    `comb_sound_with`, with `hk1` (one copy) checked by `work::join` for
    two children, and `hE` on the one lane. -/
theorem join_sound_with (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (E : List WordAndRow)
    (hE : ∀ q ∈ E, q.Sat fun i => word (lane y.wordVars (seg 0) 0 i))
    (hmul : c.mulRows = []) (hk1 : y.copies = 1) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = 2 * p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs true y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs true y).params).Linked seg)
    (hP : (template.piece (reg c p hs true y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs true y).params).Published seg x) :
    let s := p.stateOut.length
    let own := p.pub.length
    let gL := pinFrame (seg 2) y.pinWord y.pos s own y.pad
    let gR := pinFrame (seg 3) y.pinWord y.pos s own y.pad
    let f := statementFrame x y.pos s own y.pad
    Hashed.Relation (portHash perm) (withRows c E) p hs (gL.state ++ gR.state) f.pub f.state ∧
    joinDigest perm gL.digest gR.digest f.pub f.state = f.digest ∧
    ∀ j < y.pad, x (y.pos + s + own + j) = 0 := by
  intro s own gL gR f
  obtain ⟨comb, pad⟩ := comb_sound_with perm c p hs y seg x E
    (fun l hl => by rw [show l = 0 by omega]; exact hE) hmul (by omega) hs0 hlen hports hW hL hP hX
  rw [hk1] at comb
  exact ⟨(Comb.pair_iff.1 comb).1, (Comb.pair_iff.1 comb).2, pad⟩

/-- `join_sound_with` for a key that enforces the program's rows through
    the work template alone. Hypotheses as there. -/
theorem join_sound (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk1 : y.copies = 1) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = 2 * p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17)
    (hW : (template.piece (reg c p hs true y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs true y).params).Linked seg)
    (hP : (template.piece (reg c p hs true y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs true y).params).Published seg x) :
    let s := p.stateOut.length
    let own := p.pub.length
    let gL := pinFrame (seg 2) y.pinWord y.pos s own y.pad
    let gR := pinFrame (seg 3) y.pinWord y.pos s own y.pad
    let f := statementFrame x y.pos s own y.pad
    Hashed.Relation (portHash perm) c p hs (gL.state ++ gR.state) f.pub f.state ∧
    joinDigest perm gL.digest gR.digest f.pub f.state = f.digest ∧
    ∀ j < y.pad, x (y.pos + s + own + j) = 0 := by
  have h := join_sound_with perm c p hs y seg x [] (fun _ hq => by cases hq) hmul hk1 hs0 hlen hports hW hL hP hX
  rwa [withRows_nil] at h

/-! ## The Base key -/

/-- `work::base`'s parameters: the step program's state-out and published
    words, its trace length, the statement padding and position, the work
    segment's word variables, the tree segment's Keccak instances (the
    first leaf digest block `first`), the constant start (`[]` for a start
    the leaf states freely) and the checkpoint (`[]` for none). -/
def baseReg (c : WordCircuit) (p : Ports) (start checkpoint : List Word)
    (pad pos wordVars instances first treeLaneVars : Nat) : Base.Reg where
  words := c.numWords
  pad := pad
  pos := pos
  wordVars := wordVars
  instances := instances
  first := first
  treeLaneVars := treeLaneVars
  stateOut := p.stateOut
  pub := p.pub
  start := start.map (·.toNat)
  checkpoint := checkpoint.map (·.toNat)

/-- The leaf digest `L` of `CycleSound`: the block chain of the start from
    the zero digest under the leaf domain byte `0x1d` (`BaseSound.leafDigest`,
    `Program::leaf_digest`). -/
def leafDigest (perm : List UInt64 → List UInt64) : Leaf := fun s =>
  toHash (BaseSound.leafDigest perm (s.map UInt64.ofBitVec))

theorem word_ofNat_toNat (w : Word) : word (UInt64.ofNat w.toNat) = w := by
  simp [word]

/-- **A Base key publishes the start its leaf states and the leaf digest
    of it.** For every table whose word rows, links, Keccak instances and
    statement words satisfy `Work.Base.template` at `baseReg …`: the
    statement's digest is `leafDigest perm` of its state; the state is
    `start` when the registration fixes one; the digest is the checkpoint
    when the registration has one; the published words and padding are
    zero. This is the `f.state`/`f.digest` part of
    `CycleSound.Residual.base` at `L := leafDigest perm`. `hs` is checked by
    `work::base`; `hW`, `hL`, `hP`, `hX` by `StructuredWordCo`,
    `StructuredLinkCo`, the key's Keccak coprocessor and the statement
    binding. -/
theorem base_sound (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (start checkpoint : List Word) (pad pos wordVars instances first treeLaneVars : Nat)
    (seg : Nat → Seg) (x : Nat → UInt64) (hs : 0 < p.stateOut.length)
    (hW : (Base.template.piece (baseReg c p start checkpoint pad pos wordVars
      instances first treeLaneVars).params).WordsHold ops seg)
    (hL : (Base.template.piece (baseReg c p start checkpoint pad pos wordVars
      instances first treeLaneVars).params).Linked seg)
    (hP : (Base.template.piece (baseReg c p start checkpoint pad pos wordVars
      instances first treeLaneVars).params).Permuted perm seg)
    (hX : (Base.template.piece (baseReg c p start checkpoint pad pos wordVars
      instances first treeLaneVars).params).Published seg x) :
    let f := statementFrame x pos p.stateOut.length p.pub.length pad
    f.digest = leafDigest perm f.state ∧
    (start.length = p.stateOut.length → f.state = start) ∧
    (checkpoint.length = 4 → f.digest = fun i : Fin 4 => checkpoint.getD i.val 0) ∧
    f.pub = List.replicate p.pub.length 0 ∧
    ∀ j < pad, x (pos + p.stateOut.length + p.pub.length + j) = 0 := by
  intro f
  let r := baseReg c p start checkpoint pad pos wordVars instances first treeLaneVars
  obtain ⟨Bstate, Bstart, Bpub, Bpad, Bdig, Bchk⟩ :=
    BaseSound.base_holds r ops perm seg x ops_zero (by simpa [r, baseReg] using hs) hW hL hP hX
  simp only [r, baseReg, List.length_map] at Bstate Bstart Bpub Bpad Bdig Bchk
  have hstated : f.state.map UInt64.ofBitVec =
      BaseSound.stated (baseReg c p start checkpoint pad pos wordVars instances first treeLaneVars)
        seg := by
    apply List.ext_getElem (by simp [f, statementFrame, BaseSound.stated, baseReg])
    intro j h1 h2
    have hj : j < p.stateOut.length := by simpa [f, statementFrame] using h1
    have := Bstate j hj
    simp only [f, statementFrame, List.getElem_map, List.getElem_range, word]
    rw [this]
    simp only [baseReg] at h2 ⊢
    simp [List.getD, List.getElem?_eq_getElem h2]
  have hdig : f.digest = leafDigest perm f.state := by
    funext i
    show word (x (pos + p.stateOut.length + p.pub.length + pad + i)) = _
    rw [Bdig i i.isLt, leafDigest, hstated]
    rfl
  refine ⟨hdig, ?_, ?_, ?_, fun j hj => Bpad j hj⟩
  · intro hlen
    apply List.ext_getElem (by simp [f, statementFrame, hlen])
    intro j h1 h2
    have hj : j < p.stateOut.length := by simpa [f, statementFrame] using h1
    simp only [f, statementFrame, List.getElem_map, List.getElem_range]
    rw [Bstate j hj, Bstart j (by simpa [hlen] using hj) hj]
    simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem h2, word]
  · intro h4
    funext i
    show word (x (pos + p.stateOut.length + p.pub.length + pad + i)) = _
    rw [Bchk i (by simpa [h4] using i.isLt) i.isLt]
    have hi : i.val < checkpoint.length := by rw [h4]; exact i.isLt
    simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi, word]
  · show (List.range p.pub.length).map _ = _
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [Bpub j (by simpa using h1)]; rfl

#assert_std_axioms step_sound_with step_sound step_one comb_of_apps comb_sound_with comb_sound join_sound_with
  join_sound base_sound

/-! ## `Program::params` is `reg`'s `Reg.params`

`work.rs` writes `Program::params` by hand. The test
`params_are_lean_reg_params` there checks that it returns `journalParams`
for the journal program (`cycle_journal.wprg` and `.ports`, emitted from
`CycleJournal`) with a second, two-block port and two copies; the guard
below checks that `journalParams` is `Reg.params` of `reg` for the same
registration. -/

/-- A second port over the journal's words: twenty input words (two
    blocks) and five output words. -/
def wideJournalPort : HashPort := ⟨(List.range 20).map (· % 15), [10, 11, 12, 13, 0]⟩

/-- Two copies at statement word 5, tree rows 100 of 128, a 14-variable
    tree segment and `uni::PIN_WORD`. -/
def journalLayout : Layout :=
  { copies := 2, wordVars := 6, laneVars := 1, pos := 5, base := 100, instances := 128,
    treeLaneVars := 3, pinWord := 1024, pad := 0 }

def journalParams : List Nat :=
  [2, 6, 1, 0, 5, 100, 128, 3, 1024, 15, 0, 2, 3, 3, 74, 5, 79, 5, 84, 4, 88, 0, 88, 0, 88, 9, 97, 8,
    105, 4, 109, 1, 110, 20, 130, 5, 135, 1, 136, 0, 136, 0, 136, 0, 136, 0, 136, 1, 137, 1, 138, 2,
    140, 2, 142, 2, 144, 2, 146, 6, 152, 6, 158, 2, 160, 2, 162, 2, 164, 2, 166, 3, 169, 3, 0, 1, 2,
    3, 4, 10, 11, 12, 13, 14, 5, 6, 7, 8, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 5, 6, 7, 8, 10, 11,
    12, 13, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2, 3, 4, 10, 11, 12, 13, 0, 1,
    9, 0, 9, 14, 257, 257, 4, 14, 257, 257, 4, 9, 14, 4, 9, 14, 257, 257, 257, 0, 0, 0, 4, 14, 16130,
    16130, 9, 14, 16130, 16130, 4, 9, 14, 16130, 16130, 16130]

#guard (reg CycleJournal.journalStep CycleJournal.journalPorts
  [CycleJournal.journalPort, wideJournalPort] false journalLayout).params == journalParams

end PanZk.Zkvm.CycleWork
