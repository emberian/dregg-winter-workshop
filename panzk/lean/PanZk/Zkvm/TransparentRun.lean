import PanZk.Zkvm.SemVmRefine

/-! # Straight-line verifier programs over a child's transcript streams

A transparent SemVM child proof is verified by replaying a word duplex: every
value the prover sent is absorbed as words, every challenge is drawn as words,
and the schedule of absorbs and draws is fixed by the child's program and
shape (`dsig_binfield::BinTranscript` has no labels and no lengths). A
coprocessor's verifier is then a function of two word streams, the absorbed
words and the drawn words, that computes in the proof's challenge field and
states checks. The field is a parameter `F : ChallengeField`: `bin320`, whose
values are five words, or `bin192`, whose values are three.

This file fixes that function's form and its compilation to a SemVM region:

* `VOp F` is one step of a verifier program: take a field value from a stream
  at a fixed word offset, a constant, an affine combination, a product, a check
  that a value is zero, a check that a stream word is a fixed public word.
* `accepts prog S` is the reference meaning on streams `S`, in `F`.
* `compileOps ncarry prog` is the list of region operations Rust loads, for a
  program over `bin320`, the field SemVM's extension values are in.
  Stream `s` is read from the heap at the cell pointer held in value `s` of
  the lane (`arg0`, `arg1`, then the carried inputs); word `w` of a stream is
  half `w % 2` of cell `base + w / 2`.
* `runSrc` is the region with exactly those operations.

`TransparentRunSound` proves, for every program, heap and lane input, that an
accepting run of the compiled operations implies `accepts` on the streams the
heap holds at the lane's pointers. What ties those streams to one duplex run
is the replay region's statement, not this file's. -/

namespace PanZk.Zkvm.TransparentRun

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open Dsig.BinField

set_option autoImplicit false

/-- One step of a verifier program. Value-producing steps append one field
value each; a step names earlier values by their position in that list. -/
inductive VOp (F : ChallengeField) where
  /-- The field value whose limbs are words `off .. off + F.words - 1` of `stream`. -/
  | input (stream off : Nat)
  | const (c : F.E)
  /-- `c + Σ κ_i · x_i`. -/
  | lin (c : F.E) (ts : List (Nat × F.E))
  | mul (a b : Nat)
  /-- The check that value `a` is zero. -/
  | zero (a : Nat)
  /-- The check that word `off` of `stream` is the public word `w`. -/
  | word (stream off : Nat) (w : BitVec 64)
  deriving DecidableEq, Repr

/-- Word `off` of each stream. -/
abbrev Streams := Nat → Nat → BitVec 64

/-- A field whose modulus is `GF(2^320)`'s is `bin320`, and one with `GF(2^192)`'s `bin192`: where a value of `F.E` is
expected and one of `BinExt320` or `K192` is given, the value names the field. The patterns are the moduli as the
unifier meets them: by name where it unfolds reducible definitions only (`rw`, `simp`), and unfolded to their
coefficients where it unfolds all. -/
unif_hint (F : ChallengeField) where
  F =?= bin320 ⊢ ChallengeField.m F =?= mExt

unif_hint (F : ChallengeField) where
  F =?= bin192 ⊢ ChallengeField.m F =?= mK192

unif_hint (F : ChallengeField) (h : 0 < extLow.length) where
  F =?= bin320 ⊢ ChallengeField.m F =?= Modulus.mk extLow h

unif_hint (F : ChallengeField)
    (h : 0 < [(Dsig.Piop.CommRingOps.one : GF2_64), Dsig.Piop.CommRingOps.one, Dsig.Piop.CommRingOps.zero].length) where
  F =?= bin192 ⊢
    ChallengeField.m F =?= Modulus.mk [Dsig.Piop.CommRingOps.one, Dsig.Piop.CommRingOps.one, Dsig.Piop.CommRingOps.zero] h

variable {F : ChallengeField}

/-- The field value at word offset `off` of stream `s`: its `F.words` words from there. -/
def extAt (S : Streams) (s off : Nat) : F.E :=
  F.ofLimbs ((List.range F.words).map fun l => (S s (off + l)).toNat)

/-- Over `bin320`, the value of five words. -/
theorem extAt_bin320 (S : Streams) (s off : Nat) :
    extAt (F := bin320) S s off = BinExt320.ofWords (S s off).toNat (S s (off + 1)).toNat (S s (off + 2)).toNat
      (S s (off + 3)).toNat (S s (off + 4)).toNat := rfl

/-- Over `bin192`, the value of three words. -/
theorem extAt_bin192 (S : Streams) (s off : Nat) :
    extAt (F := bin192) S s off = K192.ofWords (S s off).toNat (S s (off + 1)).toNat (S s (off + 2)).toNat := rfl

-- The type of a value names its field.
example (S : Streams) : BinExt320 := extAt S 0 0
example (S : Streams) : K192 := extAt S 0 0

/-- A value read `k s` words further on is the value of the streams moved by `k`. -/
theorem extAt_add (S : Streams) (k : Nat → Nat) (s off : Nat) :
    extAt (F := F) S s (off + k s) = extAt (fun s w => S s (w + k s)) s off := by
  unfold extAt
  congr 1
  refine List.map_congr_left fun l _ => ?_
  show (S s (off + k s + l)).toNat = (S s (off + l + k s)).toNat
  rw [Nat.add_right_comm]

/-- The values computed so far and whether every check so far held. -/
structure VSt (F : ChallengeField) where
  regs : List F.E
  ok : Bool

def VSt.x (st : VSt F) (i : Nat) : F.E := st.regs.getD i 0

def vstep (S : Streams) (st : VSt F) : VOp F → VSt F
  | .input s off => { st with regs := st.regs ++ [extAt S s off] }
  | .const c => { st with regs := st.regs ++ [c] }
  | .lin c ts => { st with regs := st.regs ++ [ts.foldl (fun acc t => acc + t.2 * st.x t.1) c] }
  | .mul a b => { st with regs := st.regs ++ [st.x a * st.x b] }
  | .zero a => { st with ok := st.ok && decide (st.x a = 0) }
  | .word s off w => { st with ok := st.ok && decide (S s off = w) }

def run (prog : List (VOp F)) (S : Streams) : VSt F := prog.foldl (vstep S) ⟨[], true⟩

/-- **The reference meaning**: every check of `prog` holds on the streams `S`. -/
def accepts (prog : List (VOp F)) (S : Streams) : Prop := (run prog S).ok = true

instance (prog : List (VOp F)) (S : Streams) : Decidable (accepts prog S) := by
  unfold accepts; infer_instance

/-- A step's stream index is below `n`. -/
def VOp.wf (n : Nat) : VOp F → Bool
  | .input s _ => decide (s < n)
  | .word s _ _ => decide (s < n)
  | _ => true

/-- Every stream index of `prog` names `arg0`, `arg1` or one of the `ncarry`
carried inputs of the lane. -/
def wellFormed (ncarry : Nat) (prog : List (VOp F)) : Bool := prog.all (VOp.wf (2 + ncarry))

/-- Every word the step reads from stream `s` is below word `n`. -/
def VOp.readsBelow (s n : Nat) : VOp F → Bool
  | .input s' off => s' != s || decide (off + F.words ≤ n)
  | .word s' off _ => s' != s || decide (off < n)
  | _ => true

/-- Every word `prog` reads from stream `s` is below word `n`. The emitter
checks it for stream 1 against the call table's drawn words, so a step reads
no drawn word the replay chain leaves unconstrained. -/
def readsBelow (s n : Nat) (prog : List (VOp F)) : Bool := prog.all (VOp.readsBelow s n)

/-! ## The region of a program over `bin320`

SemVM's extension values are in `GF(2^320)` (`SOp.extFromWords` takes five words), so a program compiles to a region
when its field is `bin320`. -/

/-- Word values a step's compiled operations append. -/
def VOp.words : VOp bin320 → Nat
  | .input .. => 12
  | .zero .. => 10
  | .word .. => 7
  | _ => 0

/-- The read of cell `base_s + c` under the lane's constant-one value `one`,
with the three operations' first fresh value id `nw`: the cell's two words are
values `nw + 2` and `nw + 3`. -/
def readCellOps (one s c nw : Nat) : List SOp :=
  [.const (BitVec.ofNat 64 c), .add s nw, .consRead one (nw + 1)]

/-- The operations of one step. `one` is the id of the lane's constant one and
`nw` the next fresh word value id. -/
def compileOp (one nw : Nat) : VOp bin320 → List SOp
  | .input s off =>
    let c := off / 2
    let ws := [nw + 2, nw + 3, nw + 6, nw + 7, nw + 10, nw + 11]
    readCellOps one s c nw ++ readCellOps one s (c + 1) (nw + 4) ++ readCellOps one s (c + 2) (nw + 8) ++
      [.extFromWords ((ws.drop (off % 2)).take 5)]
  | .const c => [.extLin c []]
  | .lin c ts => [.extLin c (ts.map fun t => (t.1, 0, t.2))]
  | .mul a b => [.extMul a b]
  | .zero a =>
    [.extToWords a, .or nw (nw + 1), .or (nw + 5) (nw + 2), .or (nw + 6) (nw + 3), .or (nw + 7) (nw + 4),
      .neZero (nw + 8), .trap (nw + 9)]
  | .word s off w =>
    readCellOps one s (off / 2) nw ++
      [.const w, .xor (nw + 2 + off % 2) (nw + 4), .neZero (nw + 5), .trap (nw + 6)]

def compileFrom (one : Nat) : Nat → List (VOp bin320) → List SOp
  | _, [] => []
  | nw, op :: rest => compileOp one nw op ++ compileFrom one (nw + op.words) rest

/-- The operations of a verifier region with `ncarry` carried inputs: the
constant one (value `2 + ncarry`), then the program's steps. -/
def compileOps (ncarry : Nat) (prog : List (VOp bin320)) : List SOp :=
  .const 1#64 :: compileFrom (2 + ncarry) (3 + ncarry) prog

/-- Word `w` of the stream at cell pointer `base` of a heap. -/
def heapStream (heap : BitVec 64 → BitVec 64 × BitVec 64) (base : BitVec 64) (w : Nat) : BitVec 64 :=
  let cell := heap (base + BitVec.ofNat 64 (w / 2))
  if w % 2 = 0 then cell.1 else cell.2

/-- The streams a lane names: stream `s` starts at the cell pointer in its
value `s` (`arg0`, `arg1`, then the carried inputs). -/
def laneStreams (heap : BitVec 64 → BitVec 64 × BitVec 64) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) :
    Streams :=
  fun s w => heapStream heap (([a0, a1] ++ cs).getD s 0#64) w

/-- The region that runs `prog`. Its return value is the constant one. -/
def runSrc (regionId : Nat) (name : String) (ncarry : Nat) (prog : List (VOp bin320)) : SemSrc :=
  SP.regionC regionId name 1 ncarry do
    modify fun st => { st with
      nvals := st.nvals + 1 + (prog.map VOp.words).sum
      nexts := st.nexts + (prog.filter fun op => op.words = 0 || op matches .input ..).length
      ops := (compileOps ncarry prog).reverse ++ st.ops }
    pure (2 + ncarry)

/-! ## Programs relative to an origin

Two runs of one coprocessor with one shape have programs that differ only in
the stream offsets they read at. A region holds the program with each step's
origin subtracted (`relProg`), and the driver calls it on the stream pointers
advanced by the origin, so equal runs call one region. An origin is a whole
number of cells per stream, so advancing a pointer is an addition, and since
`heapStream` adds in `BitVec 64`, reading from the advanced pointer is reading
further along the stream with no condition on the pointer
(`heapStream_advance`, `accepts_shift`). -/

/-- A step's origin: the cells `(a, q, e)` the driver advances the absorbed,
drawn and exports pointers by before it calls the step's region. -/
abbrev Origin := Nat × Nat × Nat

/-- The words origin `o` skips of stream `s`; none of a stream past the third. -/
def Origin.words (o : Origin) : Nat → Nat
  | 0 => 2 * o.1
  | 1 => 2 * o.2.1
  | 2 => 2 * o.2.2
  | _ => 0

/-- The step reading each stream word `Origin.words` further on. -/
def VOp.shift (o : Origin) : VOp F → VOp F
  | .input s off => .input s (off + o.words s)
  | .word s off w => .word s (off + o.words s) w
  | op => op

/-- The step reading each stream word `Origin.words` further back. -/
def VOp.unshift (o : Origin) : VOp F → VOp F
  | .input s off => .input s (off - o.words s)
  | .word s off w => .word s (off - o.words s) w
  | op => op

/-- The first word of stream `s` the step reads, if it reads `s`. -/
def VOp.offIn (s : Nat) : VOp F → Option Nat
  | .input s' off => if s' = s then some off else none
  | .word s' off _ => if s' = s then some off else none
  | _ => none

def lowStep (s : Nat) (m : Option Nat) (op : VOp F) : Option Nat :=
  match op.offIn s with
  | some o => some (match m with
    | some m => min m o
    | none => o)
  | none => m

/-- The lowest first word of stream `s` the program reads. -/
def lowOff (s : Nat) (prog : List (VOp F)) : Option Nat := prog.foldl (lowStep s) none

/-- The cells below every word the program reads, per stream. -/
def origin (prog : List (VOp F)) : Origin :=
  ((lowOff 0 prog).getD 0 / 2, (lowOff 1 prog).getD 0 / 2, (lowOff 2 prog).getD 0 / 2)

/-- The program a region holds for a step: its offsets less its origin. -/
def relProg (prog : List (VOp F)) : List (VOp F) := prog.map (VOp.unshift (origin prog))

theorem heapStream_advance (heap : BitVec 64 → BitVec 64 × BitVec 64) (b : BitVec 64) (k w : Nat) :
    heapStream heap (b + BitVec.ofNat 64 k) w = heapStream heap b (w + 2 * k) := by
  unfold heapStream
  rw [show (w + 2 * k) / 2 = w / 2 + k by omega, show (w + 2 * k) % 2 = w % 2 by omega, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k)]

theorem laneStreams_advance (heap : BitVec 64 → BitVec 64 × BitVec 64) (A Q E : BitVec 64) (o : Origin)
    (s w : Nat) :
    laneStreams heap (A + BitVec.ofNat 64 o.1) (Q + BitVec.ofNat 64 o.2.1) [E + BitVec.ofNat 64 o.2.2] s w =
      laneStreams heap A Q [E] s (w + o.words s) := by
  match s with
  | 0 => exact heapStream_advance heap A o.1 w
  | 1 => exact heapStream_advance heap Q o.2.1 w
  | 2 => exact heapStream_advance heap E o.2.2 w
  | _ + 3 => rfl

theorem vstep_shift (o : Origin) (S : Streams) (st : VSt F) (op : VOp F) :
    vstep S st (op.shift o) = vstep (fun s w => S s (w + o.words s)) st op := by
  cases op with
  | input s off =>
    simp only [VOp.shift, vstep]
    rw [extAt_add S o.words s off]
  | word s off w => rfl
  | const => rfl
  | lin => rfl
  | mul => rfl
  | zero => rfl

/-- **A program read from advanced pointers** is the program shifted by the
origin read from the pointers themselves. -/
theorem accepts_shift (o : Origin) (heap : BitVec 64 → BitVec 64 × BitVec 64) (A Q E : BitVec 64)
    (prog : List (VOp F)) :
    accepts (prog.map (VOp.shift o)) (laneStreams heap A Q [E]) ↔
      accepts prog (laneStreams heap (A + BitVec.ofNat 64 o.1) (Q + BitVec.ofNat 64 o.2.1)
        [E + BitVec.ofNat 64 o.2.2]) := by
  have hS : (fun s w => laneStreams heap A Q [E] s (w + o.words s)) =
      laneStreams heap (A + BitVec.ofNat 64 o.1) (Q + BitVec.ofNat 64 o.2.1) [E + BitVec.ofNat 64 o.2.2] :=
    funext fun s => funext fun w => (laneStreams_advance heap A Q E o s w).symm
  unfold accepts run
  rw [List.foldl_map]
  simp only [vstep_shift, hS]

theorem lowStep_some (s : Nat) (a : Nat) (op : VOp F) : ∃ a', lowStep s (some a) op = some a' ∧ a' ≤ a := by
  unfold lowStep
  split
  · exact ⟨_, rfl, Nat.min_le_left _ _⟩
  · exact ⟨a, rfl, Nat.le_refl a⟩

theorem lowStep_off (s : Nat) (m : Option Nat) (op : VOp F) (off : Nat) (h : op.offIn s = some off) :
    ∃ a', lowStep s m op = some a' ∧ a' ≤ off := by
  unfold lowStep
  rw [h]
  cases m with
  | none => exact ⟨off, rfl, Nat.le_refl off⟩
  | some m => exact ⟨_, rfl, Nat.min_le_right _ _⟩

theorem lowFold (s : Nat) : ∀ (prog : List (VOp F)) (acc : Option Nat),
    (∀ a, acc = some a → ∃ m, prog.foldl (lowStep s) acc = some m ∧ m ≤ a) ∧
      (∀ op ∈ prog, ∀ off, op.offIn s = some off → ∃ m, prog.foldl (lowStep s) acc = some m ∧ m ≤ off)
  | [], _ => ⟨fun a h => ⟨a, h, Nat.le_refl a⟩, fun _ h => absurd h List.not_mem_nil⟩
  | op :: rest, acc => by
    rw [List.foldl_cons]
    have ih := lowFold s rest (lowStep s acc op)
    refine ⟨fun a ha => ?_, fun op' hop off hoff => ?_⟩
    · subst ha
      obtain ⟨a', h1, h2⟩ := lowStep_some s a op
      obtain ⟨m, hm, hle⟩ := ih.1 a' h1
      exact ⟨m, hm, Nat.le_trans hle h2⟩
    · rcases List.mem_cons.mp hop with rfl | hop
      · obtain ⟨a', h1, h2⟩ := lowStep_off s acc op' off hoff
        obtain ⟨m, hm, hle⟩ := ih.1 a' h1
        exact ⟨m, hm, Nat.le_trans hle h2⟩
      · exact ih.2 op' hop off hoff

/-- The origin of a program is below every word it reads. -/
theorem origin_words_le (prog : List (VOp F)) (op : VOp F) (hop : op ∈ prog) (s off : Nat) (h : op.offIn s = some off) :
    (origin prog).words s ≤ off := by
  have low : ∀ t, op.offIn t = some off → 2 * ((lowOff t prog).getD 0 / 2) ≤ off := fun t ht => by
    obtain ⟨m, hm, hle⟩ := (lowFold t prog none).2 op hop off ht
    unfold lowOff
    rw [hm, Option.getD_some]
    omega
  match s with
  | 0 => exact low 0 h
  | 1 => exact low 1 h
  | 2 => exact low 2 h
  | _ + 3 => exact Nat.zero_le _

theorem VOp.shift_unshift (o : Origin) (op : VOp F) (h : ∀ s off, op.offIn s = some off → o.words s ≤ off) :
    (op.unshift o).shift o = op := by
  cases op with
  | input s off =>
    have := h s off (by simp [VOp.offIn])
    simp only [VOp.unshift, VOp.shift, VOp.input.injEq, true_and]
    omega
  | word s off w =>
    have := h s off (by simp [VOp.offIn])
    simp only [VOp.unshift, VOp.shift, VOp.word.injEq, true_and, and_true]
    omega
  | const => rfl
  | lin => rfl
  | mul => rfl
  | zero => rfl

/-- **A region's program read from its origin is the step's program.** -/
theorem relProg_shift (prog : List (VOp F)) : (relProg prog).map (VOp.shift (origin prog)) = prog := by
  unfold relProg
  rw [List.map_map]
  conv => rhs; rw [← List.map_id prog]
  exact List.map_congr_left fun op hop =>
    VOp.shift_unshift _ op fun s off h => origin_words_le prog op hop s off h

theorem wellFormed_relProg (n : Nat) (prog : List (VOp F)) : wellFormed n (relProg prog) = wellFormed n prog := by
  unfold wellFormed relProg
  rw [List.all_map]
  congr 1
  funext op
  cases op <;> rfl

end PanZk.Zkvm.TransparentRun
