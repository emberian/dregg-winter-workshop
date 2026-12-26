import PanZk.Zkvm.WordCompile
import PanZk.Zkvm.WordFuse
import PanZk.Zkvm.BinExtRecursion
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Compiler.SlabKeccak
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap

/-! # `PanZk.Zkvm.SemVmRegionsEmit` — the semantic zkVM's region compiler, its books, and the `SVB7`/`SVE1`/`WPRG` emitter

Authors every 64-bit word constraint system `panzk-zkvm`'s `sem_vm.rs` loads and emits them as
canonical `WPRG` v1 circuits (`PanZk.Zkvm.WordCompile`), `SVE1` entry layouts and `SVB7` region
books. Rust builds no
constraint system by hand and holds no copy of the compiler: it solves a region's rows in stages
between the region's effects, and reads every port and layout word from the artifacts.

1. **Infrastructure circuits:** the one-block 64-byte Keccak-256 and TurboSHAKE12 sponges
   (`keccakSponge64_sound`) and the entry settlement circuit in its four modes
   (`entryCircuit_sound`), with its record, root words and ports (`entry_ports_sound`).
2. **Region compiler (`SemReg.compile`):** a region is a source program (`SemSrc`, a list of `SOp`
   over value ids, authored with the `SP` monad; Lean loops unroll at authoring time). A value is
   a `WordLin`: constants, `xor`, `not` and one shift of a word cost nothing, and a word is
   committed only for the output of a nonlinear row, an oracle, or a port coordinate (memoized per
   value). A nonlinear row is a gate of its operands (`Gate`), and the same gate of the same operands
   is one word (`gate`). Booleans are masks (all-zero or all-one, `IsMaskV`), and a comparison is one
   scan word (`borrowRow`). A test that only stops the lane has no word of its own: the scan that makes
   it is the next `ok` (`stopRow`; `tight` finds these in the source). Every effect (call, arena read, arena allocation, hash, multiplication) names its
   enable, input and oracle words; a disabled effect's oracles are pinned (`pinRow`). Theorems:
   `SemReg.preamble_rows_sound`, `SemReg.compile_epilogue_sound`,
   `SemReg.compile_calls_fuel_strict`, `SemReg.compile_call_en`, `SemReg.compile_disabled`, all
   `SemReg.compile_ports_sound`, all read off the invariant `SemReg.Inv`, which every operation
   keeps (`SemReg.good_step`). A region's ports (`CompiledSemRegion.execPorts`, `arenaPorts`,
   `hashPorts`) are functions of its effects (`mem_execPorts`, ...). What a satisfying assignment
   means for the source program is `PanZk.Zkvm.SemVmRefine`. A region may also compute in
   `GF(2^320)`: field values are affine forms over 8-word slots in an aligned block of the lane,
   products are rows of the region's field system (`encodeFieldSystem`, proved by `SimdBinExtMulCo`), and a
   field value's limbs are words to the word rows (`SOp.extFromWords`, `SOp.extToWords`).
3. **Books and codec:** the `SemBook`s, `encodeSemBook` (`SVB7`: per region its circuit,
   record words, effects, ports by kind, slot base and field system) and `encodeSemEntry` (`SVE1`).
4. **Port kinds.** A call port is a lookup (through a committed pointer) or adjacent
   (`CallPort.adj`: answered by the next lane of the caller's region, `SP.callNext`); a hash port is
   a lookup or aligned (`Effect.hashAl`: performed in every lane, its instance entry `u` of a
   companion table in lane `u`; `SP.hashAl`, `SP.perm` for the 25-word Keccak-p permutation). The
   kind is fixed per port by the program (`execPorts_kinds`, `hashPorts_kinds`). A region may take
   carried inputs (`SemSrc.ncarry`, words `wCarry i`), part of its record: loop state of any width
   crosses an adjacent call in the row's words.
5. **Static reads.** A region may read a lane's record without calling it (`Effect.look`): the
   lane is row `u + s` of a source region's table for the reader's row `u`, or one fixed row `r`
   (`StaticAt`), certified by `dsig_slab::adjacent_link`'s static links. An enabled read names a
   lane that ended with more fuel than its reader has at the read (`FuelAfter`,
   `compile_fuel_out`): a lane that ran before. Two forms. A *keyed* read (`SOp.look`, `SP.look`)
   gives the inputs the reader means, `arg0`, `arg1` and the carried inputs: the port holds the
   reader's own words where the record holds its inputs, its oracles are the record's
   `fuel_in, ret0, fuel_out, status`, and to the semantics it is a call that spends nothing,
   answered by a derived record of the source region *on those inputs*. A read *by position*
   (`SOp.peek`, `SP.peek`) takes the whole record from the row: every word of it is an oracle, and
   its reply is some derived record of the source region, on whatever inputs the lane at that
   row ran with. The row names the lane the reader means only where something pins it: a keyed
   read of the row, or the adjacent links from a row a keyed read pins.
6. **Public tables.** A region may read a row of a table that is a constant of the program
   (`SOp.tread`, `Effect.tread`, `SP.tread`), named by a key word and checked by the same static
   link at the row its position names, against the record `(!0, j, row_j..)` (`tableRec`), which
   nothing commits. To the semantics the reply is the row the key names. -/

namespace PanZk.Zkvm.SemVmRegionsEmit

open PanZk.Zkvm.WordCompile
open Dsig.Compiler.SlabCircuit (SlabShiftOp SlabLin SlabAndRow)
open Dsig.Compiler.SlabKeccak (keccakRoundBV rc12 keccakP12 chiRow roundRows chiRow_sat_iff
  keccakRound_bridge)
open Dsig.Emit.MlDsa (keccakRC)
open Dsig.Compiler.PanCatenaWeld (Region BOp evalBOp W64)
open Dsig.BinField (BinExt320)
open PanZk.Zkvm.BinExtRecursion (BinExtLin BinExtRow BinExtTerm evalLin TailZero frob)

set_option autoImplicit false

/-! ## 1. Canonical `WordLin` Operations & Basic BitVec Lemmas -/

/-- Bitwise NOT of a `WordLin` (flips all 64 bits of `constWord`). -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.notC (x : WordLin) : WordLin :=
  x.xorC (WordLin.const (BitVec.allOnes 64))

/-- Shift every term and the constant of an unshifted (`ShiftOp.id`-only) `WordLin`. -/
def shiftLinId (lin : WordLin) (op : ShiftOp) : WordLin :=
  ⟨op.eval lin.constWord, lin.terms.map fun t => (t.1, op)⟩

/-- Predicate asserting every term in `lin` uses `ShiftOp.id`. -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.AllId (lin : WordLin) : Prop :=
  ∀ t ∈ lin.terms, t.2 = .id

theorem _root_.PanZk.Zkvm.WordCompile.WordLin.eval_notC (x : WordLin) (w : Nat → BitVec 64) :
    x.notC.eval w = ~~~(x.eval w) := by
  rw [WordLin.notC, WordLin.eval_xorC, WordLin.eval_const, BitVec.xor_allOnes]

theorem _root_.PanZk.Zkvm.WordCompile.WordLin.allId_zero : WordLin.zero.AllId := fun _ h => nomatch h
theorem _root_.PanZk.Zkvm.WordCompile.WordLin.allId_const (c : BitVec 64) : (WordLin.const c).AllId := fun _ h => nomatch h
theorem _root_.PanZk.Zkvm.WordCompile.WordLin.allId_word (idx : Nat) : (WordLin.word idx).AllId := by
  intro t ht; simp [WordLin.word] at ht; subst ht; rfl

theorem _root_.PanZk.Zkvm.WordCompile.WordLin.allId_xorC {x y : WordLin} (hx : x.AllId) (hy : y.AllId) : (x.xorC y).AllId := by
  suffices ∀ (ys xs : List (Nat × ShiftOp)),
      (∀ t ∈ xs, t.2 = .id) → (∀ t ∈ ys, t.2 = .id) →
      ∀ t ∈ ys.foldl (fun acc u => toggleTerm u acc) xs, t.2 = .id from
    this y.terms x.terms hx hy
  intro ys
  induction ys with
  | nil => intro xs hxs _ t ht; exact hxs t ht
  | cons hd tl ih =>
    intro xs hxs hys t ht
    refine ih (toggleTerm hd xs) ?_ (fun u hu => hys u (List.mem_cons_of_mem hd hu)) t ht
    intro u hu
    rcases mem_toggleTerm hu with rfl | hmem
    · exact hys u List.mem_cons_self
    · exact hxs u hmem

theorem _root_.PanZk.Zkvm.WordCompile.WordLin.allId_notC {x : WordLin} (hx : x.AllId) : x.notC.AllId :=
  WordLin.allId_xorC hx (WordLin.allId_const _)

theorem shiftOp_sll1_xor (a b : BitVec 64) :
    (ShiftOp.sll 1).eval (a ^^^ b) = (ShiftOp.sll 1).eval a ^^^ (ShiftOp.sll 1).eval b := by
  change (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 1 <;> simp [h1]

theorem shiftOp_srl63_xor (a b : BitVec 64) :
    (ShiftOp.srl 63).eval (a ^^^ b) = (ShiftOp.srl 63).eval a ^^^ (ShiftOp.srl 63).eval b := by
  change (a ^^^ b) >>> 63 = (a >>> 63) ^^^ (b >>> 63)
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem shiftOp_sar63_xor (a b : BitVec 64) :
    (ShiftOp.sar 63).eval (a ^^^ b) = (ShiftOp.sar 63).eval a ^^^ (ShiftOp.sar 63).eval b := by
  change (a ^^^ b).sshiftRight 63 = a.sshiftRight 63 ^^^ b.sshiftRight 63
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_sshiftRight]
  have hnot : ¬ (64 ≤ i) := by omega
  simp only [hnot, decide_false, Bool.not_false, Bool.true_and]
  split
  · simp [BitVec.getLsbD_xor]
  · simp [BitVec.msb_eq_getLsbD_last]

theorem shiftLinId_eval {op : ShiftOp}
    (hop : ∀ a b : BitVec 64, op.eval (a ^^^ b) = op.eval a ^^^ op.eval b)
    {lin : WordLin} (hid : lin.AllId) (w : Nat → BitVec 64) :
    (shiftLinId lin op).eval w = op.eval (lin.eval w) := by
  unfold shiftLinId WordLin.eval
  suffices ∀ (ts : List (Nat × ShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, t.2 = .id) →
      (ts.map fun t => (t.1, op)).foldl (fun a u => a ^^^ u.2.eval (w u.1)) (op.eval acc) =
        op.eval (ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc) from
    this lin.terms lin.constWord hid
  intro ts
  induction ts with
  | nil => intro acc _; rfl
  | cons t ts ih =>
    intro acc hts
    have ht : t.2 = .id := hts t List.mem_cons_self
    simp only [List.map_cons, List.foldl_cons, ht]
    change (ts.map fun u => (u.1, op)).foldl (fun a u => a ^^^ u.2.eval (w u.1)) (op.eval acc ^^^ op.eval (w t.1)) =
      op.eval (ts.foldl (fun a u => a ^^^ u.2.eval (w u.1)) (acc ^^^ w t.1))
    rw [← hop acc (w t.1)]
    exact ih (acc ^^^ w t.1) (fun u hu => hts u (List.mem_cons_of_mem t hu))


/-! ## 2. Verified 64-Bit Word Gadgets (`add64Row`, `muxRow`, `borrowRow`, `pinRow`) and Masks -/

/-- Single-row 64-bit wrapping addition `w sumWord = x + y + carryIn` (0 carry words). -/
def add64Row (x y : WordLin) (sumWord : Nat) (carryIn : Bool) : WordAndRow :=
  let s := WordLin.word sumWord
  let xy := x.xorC y
  let xys := xy.xorC s
  let cin := WordLin.const (if carryIn then 1#64 else 0#64)
  ⟨shiftLinId (y.xorC s) (.sll 1),
   shiftLinId (x.xorC s) (.sll 1),
   (xys.xorC cin).xorC (shiftLinId xys (.sll 1))⟩

/-- Single-row bitwise multiplexer `w dst = (mask &&& (t ^^^ f)) ^^^ f`. -/
def muxRow (mask t f : WordLin) (dst : Nat) : WordAndRow :=
  ⟨mask, t.xorC f, (WordLin.word dst).xorC f⟩

theorem muxRow_sat_iff (mask t f : WordLin) (dst : Nat) (w : Nat → BitVec 64) :
    (muxRow mask t f dst).Sat w ↔
      w dst = ((mask.eval w &&& (t.eval w ^^^ f.eval w)) ^^^ f.eval w) := by
  rw [WordAndRow.sat_iff]
  simp only [muxRow, WordLin.eval_xorC, WordLin.eval_word]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hi ⊢
    revert hi
    cases (mask.eval w).getLsbD i <;> cases (t.eval w).getLsbD i <;>
      cases (f.eval w).getLsbD i <;> cases (w dst).getLsbD i <;> decide
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases (mask.eval w).getLsbD i <;> cases (t.eval w).getLsbD i <;>
      cases (f.eval w).getLsbD i <;> rfl

/-- Soundness of `add64Row` with `carryIn = false` (`w sumWord = x + y`). -/
theorem add64Row_false_sound {x y : WordLin} (hx : x.AllId) (hy : y.AllId)
    (sumWord : Nat) (w : Nat → BitVec 64) (hsat : (add64Row x y sumWord false).Sat w) :
    w sumWord = x.eval w + y.eval w := by
  have hys : (y.xorC (WordLin.word sumWord)).AllId := WordLin.allId_xorC hy (WordLin.allId_word _)
  have hxs : (x.xorC (WordLin.word sumWord)).AllId := WordLin.allId_xorC hx (WordLin.allId_word _)
  have hxys : ((x.xorC y).xorC (WordLin.word sumWord)).AllId :=
    WordLin.allId_xorC (WordLin.allId_xorC hx hy) (WordLin.allId_word _)
  simp only [WordAndRow.Sat, add64Row, Bool.false_eq_true, ↓reduceIte,
    shiftLinId_eval shiftOp_sll1_xor hys, shiftLinId_eval shiftOp_sll1_xor hxs,
    WordLin.eval_xorC, WordLin.eval_const, WordLin.eval_word,
    shiftLinId_eval shiftOp_sll1_xor hxys, BitVec.xor_zero] at hsat
  apply add64_sound
  unfold Add64Eq
  have hcomm : (x.eval w ^^^ y.eval w ^^^ w sumWord) ^^^ (x.eval w ^^^ y.eval w ^^^ w sumWord) <<< 1 =
      (x.eval w ^^^ y.eval w ^^^ w sumWord) <<< 1 ^^^ (x.eval w ^^^ y.eval w ^^^ w sumWord) :=
    BitVec.xor_comm _ _
  change (((y.eval w ^^^ w sumWord) <<< 1 &&& (x.eval w ^^^ w sumWord) <<< 1) ^^^
      ((x.eval w ^^^ y.eval w ^^^ w sumWord) ^^^ (x.eval w ^^^ y.eval w ^^^ w sumWord) <<< 1)) = 0#64 at hsat
  rw [hcomm, ← BitVec.xor_assoc] at hsat
  exact hsat

private theorem bit1_getLsbD_succ (i : Nat) : (1#64 : BitVec 64).getLsbD (i + 1) = false := by
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : 1 / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp [hdiv]

private theorem add64Carry1_carry {x y s : BitVec 64}
    (h : (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^
      (((x ^^^ y ^^^ s) ^^^ 1#64) ^^^ ((x ^^^ y ^^^ s) <<< 1)) = 0#64) :
    ∀ i, i < 64 → (x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i) = BitVec.carry i x y true := by
  have hbit : ∀ i, i < 64 →
      ((((y ^^^ s) <<< 1).getLsbD i && ((x ^^^ s) <<< 1).getLsbD i) ^^
        (((x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i) ^^ (1#64 : BitVec 64).getLsbD i) ^^
          ((x ^^^ y ^^^ s) <<< 1).getLsbD i)) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using h0
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hbit 0 (by decide)
    simp only [BitVec.getLsbD_shiftLeft, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and,
      show (0 : Nat) < 1 by decide, Bool.not_true, Bool.false_and, Bool.false_xor, Bool.xor_false,
      show (1#64 : BitVec 64).getLsbD 0 = true from by decide] at h0
    rw [BitVec.carry_zero]
    revert h0
    cases (x.getLsbD 0 ^^ y.getLsbD 0 ^^ s.getLsbD 0) <;> decide
  | succ j ih =>
    intro hj
    have h1 := hbit (j + 1) hj
    have hng : ¬ (j + 1 < 1) := by omega
    have hs1 : ((y ^^^ s) <<< 1).getLsbD (j + 1) = (y.getLsbD j ^^ s.getLsbD j) := by
      simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hng, decide_false,
        Bool.not_false, Nat.add_sub_cancel, BitVec.getLsbD_xor]
    have hs2 : ((x ^^^ s) <<< 1).getLsbD (j + 1) = (x.getLsbD j ^^ s.getLsbD j) := by
      simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hng, decide_false,
        Bool.not_false, Nat.add_sub_cancel, BitVec.getLsbD_xor]
    have hs3 : ((x ^^^ y ^^^ s) <<< 1).getLsbD (j + 1) = (x.getLsbD j ^^ y.getLsbD j ^^ s.getLsbD j) := by
      simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hng, decide_false,
        Bool.not_false, Nat.add_sub_cancel, BitVec.getLsbD_xor]
    rw [hs1, hs2, hs3, bit1_getLsbD_succ j, Bool.xor_false] at h1
    rw [BitVec.carry_succ, ← ih (by omega)]
    revert h1
    cases x.getLsbD j <;> cases y.getLsbD j <;> cases s.getLsbD j <;>
      cases (x.getLsbD (j + 1) ^^ y.getLsbD (j + 1) ^^ s.getLsbD (j + 1)) <;> decide

private theorem add64Carry1_eq {x y s : BitVec 64}
    (h : (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^
      (((x ^^^ y ^^^ s) ^^^ 1#64) ^^^ ((x ^^^ y ^^^ s) <<< 1)) = 0#64) :
    s = x + y + 1#64 := by
  have hc := add64Carry1_carry h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hadd : (x + y + 1#64).getLsbD i =
      (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y true) := by
    have h1 : (1#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.ofBool true) := rfl
    rw [h1, BitVec.getLsbD_add_add_bool hi, Bool.xor_assoc]
  rw [hadd, ← hc i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl

/-- Soundness of `add64Row` with `carryIn = true` (`w sumWord = x + y + 1`). -/
theorem add64Row_true_sound {x y : WordLin} (hx : x.AllId) (hy : y.AllId)
    (sumWord : Nat) (w : Nat → BitVec 64) (hsat : (add64Row x y sumWord true).Sat w) :
    w sumWord = x.eval w + y.eval w + 1#64 := by
  have hys : (y.xorC (WordLin.word sumWord)).AllId := WordLin.allId_xorC hy (WordLin.allId_word _)
  have hxs : (x.xorC (WordLin.word sumWord)).AllId := WordLin.allId_xorC hx (WordLin.allId_word _)
  have hxys : ((x.xorC y).xorC (WordLin.word sumWord)).AllId :=
    WordLin.allId_xorC (WordLin.allId_xorC hx hy) (WordLin.allId_word _)
  simp only [WordAndRow.Sat, add64Row, ↓reduceIte,
    shiftLinId_eval shiftOp_sll1_xor hys, shiftLinId_eval shiftOp_sll1_xor hxs,
    WordLin.eval_xorC, WordLin.eval_const, WordLin.eval_word,
    shiftLinId_eval shiftOp_sll1_xor hxys] at hsat
  exact add64Carry1_eq hsat

/-- Subtraction specialization: `add64Row x y.notC d true` implies `w d = x - y`. -/
theorem sub64Row_sound {x y : WordLin} (hx : x.AllId) (hy : y.AllId)
    (diffWord : Nat) (w : Nat → BitVec 64) (hsat : (add64Row x y.notC diffWord true).Sat w) :
    w diffWord = x.eval w - y.eval w := by
  have h := add64Row_true_sound hx (WordLin.allId_notC hy) diffWord w hsat
  rw [WordLin.eval_notC] at h
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
  have hxlt := (x.eval w).isLt
  have hylt := (y.eval w).isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  omega

/-- A word that is all-zero or all-one: the compiler's boolean. -/
def IsMaskV (v : BitVec 64) : Prop := v = 0#64 ∨ v = BitVec.allOnes 64

theorem isMaskV_xor {a b : BitVec 64} (ha : IsMaskV a) (hb : IsMaskV b) : IsMaskV (a ^^^ b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold IsMaskV <;> decide

theorem isMaskV_and {a b : BitVec 64} (ha : IsMaskV a) (hb : IsMaskV b) : IsMaskV (a &&& b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold IsMaskV <;> decide

theorem isMaskV_not {a : BitVec 64} (ha : IsMaskV a) : IsMaskV (~~~a) := by
  rcases ha with rfl | rfl <;> unfold IsMaskV <;> decide

theorem eval_sar63 (v : BitVec 64) : (ShiftOp.sar 63).eval v = v.sshiftRight 63 := rfl

theorem eval_srl63 (v : BitVec 64) : (ShiftOp.srl 63).eval v = v >>> 63 := rfl

theorem eval_sll1 (v : BitVec 64) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl

theorem eval_sll63 (v : BitVec 64) : (ShiftOp.sll 63).eval v = v <<< 63 := rfl

theorem isMaskV_sar63 (v : BitVec 64) : IsMaskV (v.sshiftRight 63) := by
  rw [sar63_eq_mask]; unfold IsMaskV; split <;> simp

theorem sar63_of_mask {v : BitVec 64} (h : IsMaskV v) : v.sshiftRight 63 = v := by
  rcases h with rfl | rfl <;> decide

/-- A linear form that is a mask at every assignment: a mask constant XOR `sar 63` terms. -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.isMask (l : WordLin) : Bool :=
  (l.constWord == 0#64 || l.constWord == BitVec.allOnes 64) && l.terms.all (fun t => t.2 == ShiftOp.sar 63)

/-- Every term uses `ShiftOp.id`. -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.allIdB (l : WordLin) : Bool :=
  l.terms.all (fun t => t.2 == ShiftOp.id)

theorem isMask_parts {l : WordLin} (h : l.isMask = true) :
    IsMaskV l.constWord ∧ ∀ t ∈ l.terms, t.2 = .sar 63 := by
  simp only [WordLin.isMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

theorem allIdB_allId {l : WordLin} (h : l.allIdB = true) : l.AllId := by
  simp only [WordLin.allIdB, List.all_eq_true, beq_iff_eq] at h
  exact h

theorem isMask_eval {l : WordLin} (h : l.isMask = true) (w : Nat → BitVec 64) : IsMaskV (l.eval w) := by
  obtain ⟨hc, ht⟩ := isMask_parts h
  unfold WordLin.eval
  suffices ∀ (ts : List (Nat × ShiftOp)) (acc : BitVec 64), IsMaskV acc → (∀ t ∈ ts, t.2 = .sar 63) →
      IsMaskV (ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc) from this _ _ hc ht
  intro ts
  induction ts with
  | nil => intro acc h _; exact h
  | cons t ts ih =>
    intro acc hacc hts
    simp only [List.foldl_cons]
    apply ih _ _ (fun u hu => hts u (List.mem_cons_of_mem _ hu))
    rw [hts t List.mem_cons_self, eval_sar63]
    exact isMaskV_xor hacc (isMaskV_sar63 _)

theorem terms_xorC {P : Nat × ShiftOp → Prop} {x y : WordLin} (hx : ∀ t ∈ x.terms, P t)
    (hy : ∀ t ∈ y.terms, P t) : ∀ t ∈ (x.xorC y).terms, P t := by
  suffices ∀ (ys xs : List (Nat × ShiftOp)), (∀ t ∈ xs, P t) → (∀ t ∈ ys, P t) →
      ∀ t ∈ ys.foldl (fun acc u => toggleTerm u acc) xs, P t from this y.terms x.terms hx hy
  intro ys
  induction ys with
  | nil => intro xs hxs _ t ht; exact hxs t ht
  | cons hd tl ih =>
    intro xs hxs hys t ht
    refine ih (toggleTerm hd xs) ?_ (fun u hu => hys u (List.mem_cons_of_mem hd hu)) t ht
    intro u hu
    rcases mem_toggleTerm hu with rfl | hmem
    · exact hys u List.mem_cons_self
    · exact hxs u hmem

theorem isMask_xorC {x y : WordLin} (hx : x.isMask = true) (hy : y.isMask = true) :
    (x.xorC y).isMask = true := by
  obtain ⟨hxc, hxt⟩ := isMask_parts hx
  obtain ⟨hyc, hyt⟩ := isMask_parts hy
  have hc := isMaskV_xor hxc hyc
  have ht := terms_xorC (P := fun t => t.2 = .sar 63) hxt hyt
  simp only [WordLin.isMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨hc, ht⟩

theorem isMask_notC {x : WordLin} (hx : x.isMask = true) : x.notC.isMask = true :=
  isMask_xorC hx (by decide)

theorem isMask_sar (i : Nat) : (WordLin.shift i (.sar 63)).isMask = true := by
  simp [WordLin.isMask, WordLin.shift]

/-- `sar 63` of a form of unshifted words, term by term. -/
def spread (l : WordLin) : WordLin :=
  ⟨if l.constWord.getLsbD 63 then BitVec.allOnes 64 else 0#64, l.terms.map fun t => (t.1, .sar 63)⟩

theorem isMask_spread (l : WordLin) : (spread l).isMask = true := by
  unfold spread WordLin.isMask
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map]
  refine ⟨by split <;> simp, ?_⟩
  rintro t ⟨u, _, rfl⟩
  rfl

theorem spread_eval {l : WordLin} (h : l.allIdB = true) (w : Nat → BitVec 64) :
    (spread l).eval w = (l.eval w).sshiftRight 63 := by
  have hid := allIdB_allId h
  obtain ⟨c, ts⟩ := l
  have hxor : ∀ a b : BitVec 64, (a ^^^ b).sshiftRight 63 = a.sshiftRight 63 ^^^ b.sshiftRight 63 :=
    fun a b => BitVec.sshiftRight_xor_distrib a b 63
  have go : ∀ (ts : List (Nat × ShiftOp)) (a : BitVec 64), (∀ t ∈ ts, t.2 = .id) →
      (ts.map fun t => (t.1, ShiftOp.sar 63)).foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) (a.sshiftRight 63) =
        (ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) a).sshiftRight 63 := by
    intro ts
    induction ts with
    | nil => exact fun _ _ => rfl
    | cons t ts ih =>
      intro a ht
      simp only [List.map_cons, List.foldl_cons]
      rw [ht t List.mem_cons_self, eval_sar63, ← hxor]
      exact ih _ fun u hu => ht u (List.mem_cons_of_mem _ hu)
  have := go ts c hid
  rw [sar63_eq_mask c] at this
  exact this

/-- `RowsSat rows w`: every row holds. -/
def RowsSat (rows : List WordAndRow) (w : Nat → BitVec 64) : Prop := ∀ r ∈ rows, r.Sat w

/-- The borrow scan of `x - y`: one committed word `c` with `Borrow64Eq x y c`. Its bit 63 is
`x < y` and `x ^ y ^ (c << 1)` is `x - y`. -/
def borrowRow (x y : WordLin) (c : Nat) : WordAndRow :=
  ⟨x.xorC y, y.xorC (WordLin.shift c (.sll 1)), (WordLin.shift c (.sll 1)).xorC (WordLin.word c)⟩

/-- A disabled port's oracle `o` holds `v`: `~en & (o ^ v) = 0`. -/
def pinRow (enL : WordLin) (o : Nat) (v : WordLin) : WordAndRow :=
  ⟨enL.notC, (WordLin.word o).xorC v, WordLin.zero⟩

theorem borrowRow_sat {x y : WordLin} {c : Nat} {w : Nat → BitVec 64} (h : (borrowRow x y c).Sat w) :
    Borrow64Eq (x.eval w) (y.eval w) (w c) := by
  unfold WordAndRow.Sat borrowRow at h
  simp only [WordLin.eval_xorC, WordLin.eval_shift, WordLin.eval_word, eval_sll1] at h
  unfold Borrow64Eq
  rw [BitVec.xor_assoc]
  exact h

theorem pinRow_sat {enL v : WordLin} {o : Nat} {w : Nat → BitVec 64} (h : (pinRow enL o v).Sat w)
    (hen : enL.eval w = 0#64) : w o = v.eval w := by
  rw [WordAndRow.sat_iff] at h
  simp only [pinRow, WordLin.eval_notC, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_zero, hen] at h
  have h0 : (~~~(0#64 : BitVec 64)) = BitVec.allOnes 64 := by decide
  rw [h0, BitVec.allOnes_and] at h
  exact (bitvec_xor_eq_zero_iff _ _).mp h

theorem pinRow_sat0 {enL : WordLin} {o : Nat} {w : Nat → BitVec 64} (h : (pinRow enL o WordLin.zero).Sat w)
    (hen : enL.eval w = 0#64) : w o = 0#64 := pinRow_sat h hen

theorem borrow_mask {x y c : BitVec 64} (h : Borrow64Eq x y c) :
    c.sshiftRight 63 = if x.toNat < y.toNat then BitVec.allOnes 64 else 0#64 := by
  rw [sar63_eq_mask, borrow64_sound h]
  by_cases hlt : x.toNat < y.toNat <;> simp [hlt]

theorem borrow_ge {x y c : BitVec 64} (h : Borrow64Eq x y c) (h0 : c >>> 63 = 0#64) :
    y.toNat ≤ x.toNat := by
  rw [borrow64_srl63 h] at h0
  by_cases hlt : x.toNat < y.toNat
  · simp only [hlt, ↓reduceIte] at h0; exact absurd h0 (by decide)
  · omega

theorem nz_mask {z c : BitVec 64} (h : Borrow64Eq 0#64 z c) :
    c.sshiftRight 63 = if z = 0#64 then 0#64 else BitVec.allOnes 64 := by
  rw [borrow_mask h]
  by_cases hz : z = 0#64
  · subst hz; simp
  · have : 0 < z.toNat := by
      rcases Nat.eq_zero_or_pos z.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hz
      · exact h0
    simp [hz, this]

theorem borrow64_diff {x y c : BitVec 64} (h : Borrow64Eq x y c) :
    x ^^^ y ^^^ (c <<< 1) = x - y := by
  have hbit : ∀ i, i < 64 → c.getLsbD i =
      (((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^ (c <<< 1).getLsbD i) := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
    revert h0
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases (c <<< 1).getLsbD i <;> cases c.getLsbD i <;> decide
  have hb : ∀ i, i < 64 → (c <<< 1).getLsbD i = !BitVec.carry i x (~~~y) true := by
    intro i
    induction i with
    | zero => intro _; simp [BitVec.carry_zero]
    | succ j ih =>
      intro hj
      have hs : (c <<< 1).getLsbD (j + 1) = c.getLsbD j := by
        simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
      rw [hs, hbit j (by omega), ih (by omega), BitVec.carry_succ, BitVec.getLsbD_not]
      simp only [show j < 64 by omega, decide_true, Bool.true_and]
      cases x.getLsbD j <;> cases y.getLsbD j <;> cases BitVec.carry j x (~~~y) true <;> rfl
  have hsub : x - y = x + ~~~y + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
    have hxlt := x.isLt
    have hylt := y.isLt
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (1#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.ofBool true) := rfl
  rw [hsub, h1, BitVec.getLsbD_add_add_bool hi]
  simp only [BitVec.getLsbD_xor, hb i hi, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x (~~~y) true <;> rfl

theorem mask_bit0 {v : BitVec 64} (h : IsMaskV v) : (v.getLsbD 0 = true ↔ v = BitVec.allOnes 64) := by
  rcases h with rfl | rfl <;> decide

theorem mask_bit0_false {v : BitVec 64} (h : IsMaskV v) : (v.getLsbD 0 = false ↔ v = 0#64) := by
  rcases h with rfl | rfl <;> decide

/-! ## 3. Fixed Runtime Infrastructure Circuits (`Keccak`, `entry`)

The `port_bridge_{3,13}` circuits (`en ∈ {0, 1}` on the arena/hash channel bridge segments) are
gone: `sem_vm.rs` checks arena reads with pointer links (`dsig-slab` `PointerLinkCo` /
`PointerLinkZkCo`) in every mode and has no bridge segments. -/

/-! ### 3b. Single-Instance 64-Byte Keccak-256 & TurboSHAKE12 Sponge Circuits -/

/-- Round constant `rc` for round `k` of `Keccak-p[1600, rounds]` (`rounds ≤ 24`). -/
def keccakPRc (rounds k : Nat) : BitVec 64 :=
  (keccakRC.getD (24 - rounds + k) 0).toBitVec

/-- `n` rounds of `Keccak-p[1600, rounds]` on 25 64-bit limbs. -/
def keccakPRounds (rounds : Nat) (n : Nat) (s : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st k => keccakRoundBV (keccakPRc rounds k) st) s

theorem keccakPRounds_succ (rounds n : Nat) (s : Nat → BitVec 64) :
    keccakPRounds rounds (n + 1) s = keccakRoundBV (keccakPRc rounds n) (keccakPRounds rounds n s) := by
  unfold keccakPRounds
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Expected padded limb `j ∈ 8..24` for a 64-byte (8-word) message with domain byte `dom`. -/
def sponge64PadLimb (dom : UInt8) (j : Nat) : BitVec 64 :=
  if j = 8 then BitVec.ofNat 64 dom.toNat
  else if j = 16 then (1#64 <<< 63)
  else 0#64

/-- Initial 25-limb sponge state for 8 message words `msg 0..7` and domain byte `dom`. -/
def sponge64InitState (dom : UInt8) (msg : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j < 8 then msg j else sponge64PadLimb dom j

/-- 17 padding rows pinning words `8..24` to `sponge64PadLimb dom`. -/
def sponge64PadRows (dom : UInt8) : List WordAndRow :=
  (List.range 17).map fun k =>
    WordAndRow.eqLin (WordLin.word (8 + k)) (WordLin.const (sponge64PadLimb dom (8 + k)))

/-- `25 * rounds` Keccak chi rows over states `0..rounds` (words `0 .. 25*(rounds+1) - 1`). -/
def keccakPRoundWordRows (rounds : Nat) : List WordAndRow :=
  ((List.range rounds).flatMap fun k => roundRows (25 * k) (keccakPRc rounds k)).map slabRowToWord

/-- Single-instance 64-byte 1-block Keccak-p sponge `WordCircuit` (`rounds ∈ {12, 24}`). -/
def keccakSponge64Circuit (rounds : Nat) (dom : UInt8) : WordCircuit :=
  { numWords := 25 * (rounds + 1)
    inputWords := 8
    outputOffset := 25 * rounds
    outputWords := 4
    andRows := sponge64PadRows dom ++ keccakPRoundWordRows rounds
    mulRows := [] }

def keccak256Sponge64Circuit : WordCircuit := keccakSponge64Circuit 24 0x01
def turboShake12Sponge64Circuit : WordCircuit := keccakSponge64Circuit 12 0x1F

/-- **Soundness of `keccakSponge64Circuit` (`keccakSponge64_sound`).**
For any satisfying trace `w`, state 0 equals the domain-separated 64-byte padded sponge state,
and the final state at `25 * rounds .. 25 * rounds + 24` equals `Keccak-p[1600, rounds]` of it
(matching FIPS 202 `Dsig.Emit.MlDsa.keccakRound` via `Dsig.Compiler.SlabKeccak.keccakRound_bridge`). -/
theorem keccakSponge64_sound (rounds : Nat) (dom : UInt8) (w : Nat → BitVec 64)
    (hsat : (keccakSponge64Circuit rounds dom).Sat w) :
    (∀ j, j < 25 → w j = sponge64InitState dom w j) ∧
    (∀ i, i < 25 → w (25 * rounds + i) = keccakPRounds rounds rounds (sponge64InitState dom w) i) := by
  have hpad : ∀ j, j < 25 → w j = sponge64InitState dom w j := by
    intro j hj
    unfold sponge64InitState
    by_cases h8 : j < 8
    · simp [h8]
    · simp only [h8, ↓reduceIte]
      have hk : j - 8 < 17 := by omega
      have hmem : WordAndRow.eqLin (WordLin.word (8 + (j - 8)))
            (WordLin.const (sponge64PadLimb dom (8 + (j - 8)))) ∈
          (keccakSponge64Circuit rounds dom).andRows :=
        List.mem_append_left _ (List.mem_map.mpr ⟨j - 8, List.mem_range.mpr hk, rfl⟩)
      have hr := (WordAndRow.sat_eqLin_iff _ _ w).mp (hsat.1 _ hmem)
      simp only [WordLin.eval_word, WordLin.eval_const, show 8 + (j - 8) = j by omega] at hr
      exact hr
  have hstep : ∀ k, k < rounds → ∀ i, i < 25 →
      w (25 * (k + 1) + i) = keccakRoundBV (keccakPRc rounds k) (fun j => w (25 * k + j)) i := by
    intro k hk i hi
    have hmemS : chiRow (25 * k) (keccakPRc rounds k) i ∈
        (List.range rounds).flatMap fun r => roundRows (25 * r) (keccakPRc rounds r) :=
      List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩
    have hmem : slabRowToWord (chiRow (25 * k) (keccakPRc rounds k) i) ∈
        (keccakSponge64Circuit rounds dom).andRows :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hmemS, rfl⟩)
    have hsr := (slabRowToWord_sat_iff _ w).mp (hsat.1 _ hmem)
    have heq : 25 * (k + 1) + i = 25 * k + 25 + i := by omega
    rw [heq]
    exact (chiRow_sat_iff w (25 * k) (keccakPRc rounds k) i).mp hsr
  have hind : ∀ n, n ≤ rounds → ∀ i, i < 25 →
      w (25 * n + i) = keccakPRounds rounds n (sponge64InitState dom w) i := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      simp only [Nat.mul_zero, Nat.zero_add, keccakPRounds, List.range_zero, List.foldl_nil]
      exact hpad i hi
    | succ m ih =>
      intro hm i hi
      rw [keccakPRounds_succ, hstep m (by omega) i hi]
      exact Dsig.Compiler.SlabKeccak.keccakRoundBV_congr _ (fun j hj => ih (by omega) j hj) i
  exact ⟨hpad, hind rounds (Nat.le_refl _)⟩

theorem keccak256Sponge64_sound (w : Nat → BitVec 64) (hsat : keccak256Sponge64Circuit.Sat w) :
    ∀ i, i < 25 → w (600 + i) = keccakPRounds 24 24 (sponge64InitState 0x01 w) i :=
  (keccakSponge64_sound 24 0x01 w hsat).2

theorem turboShake12Sponge64_sound (w : Nat → BitVec 64) (hsat : turboShake12Sponge64Circuit.Sat w) :
    ∀ i, i < 25 → w (300 + i) = keccakP12 (sponge64InitState 0x1F w) i := by
  have h := (keccakSponge64_sound 12 0x1F w hsat).2
  intro i hi
  exact h i hi


/-! ### 3c. Top-Level Entry Settlement Boundary Circuits (`entryCircuit`, all 4 modes) -/

/-- How the top-level entry settlement boundary derives `post_root` when `status = 0` (`Ok`).
**Existential heap regime (`DRIFT_LEDGER` V2-8):** the arena commits a single immutable heap
consistent with every read and allocation in the trace (`∃ heap, BookSem ...`), and `pre_root` is
a public revert fallback value wired solely into the entry revert mux
(`settled_root = if status = 0 then post_root else pre_root`). Neither mode authenticates
`initial_arena` against `pre_root`; books whose inputs live in the arena must authenticate them
explicitly if a pre-state transition claim is desired. -/
inductive SemRootMode where
  | retWord
  | arenaHashPtr
  deriving DecidableEq, Repr

/-- A port: one lookup of a lane's words into a link's target, checked when bit 0 of the `en`
word is set. `addr` is the indexed coordinate (the arena's cell), `vals` the looked-up words in the
order of the target's columns. Rust loads ports from the artifacts and derives none. -/
structure Port where
  en : Nat
  addr : Option Nat
  vals : List Nat
  deriving DecidableEq, Repr

/-- Word indices of the entry settlement boundary circuit (emitted in its `SVE1` layout). The
first eight are the root call's record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)`. -/
def entryWEn : Nat := 0
def entryWRegion : Nat := 1
def entryWArg0 : Nat := 2
def entryWArg1 : Nat := 3
def entryWFuelIn : Nat := 4
def entryWRet0 : Nat := 5
def entryWFuelOut : Nat := 6
def entryWStatus : Nat := 7
def entryWPreRoot (j : Nat) : Nat := 8 + j
def entryWPostRoot (j : Nat) : Nat := 12 + j
def entryWSettledRoot (j : Nat) : Nat := 16 + j
def entryWFuelEnv : Nat := 20

def entryBase (obl : Bool) : Nat := if obl then 21 else 20
/-- OR-scan of `status`: its `sar 63` is the mask `status ≠ 0`. -/
def entryWNzScan (obl : Bool) : Nat := entryBase obl
/-- Borrow scan of `status - 3`. -/
def entryWLt3Scan (obl : Bool) : Nat := entryBase obl + 1
def entryWIsOkBit (obl : Bool) : Nat := entryBase obl + 2
/-- `ArenaHashPtr`: the second cell of the root's hash record, `ret0 ^ 1`. -/
def entryWRet1 (obl : Bool) : Nat := entryBase obl + 3

def entryAfterRootNext (rm : SemRootMode) (obl : Bool) : Nat :=
  match rm with
  | .retWord => entryBase obl + 3
  | .arenaHashPtr => entryBase obl + 4

/-- Borrow scan of `fuel_in - fuel_out` (oblivious mode). -/
def entryWSpentScan (rm : SemRootMode) : Nat := entryAfterRootNext rm true
/-- Borrow scan of `fuel_envelope - (fuel_in - fuel_out)` (oblivious mode). -/
def entryWEnvScan (rm : SemRootMode) : Nat := entryAfterRootNext rm true + 1

def entryNumWords (rm : SemRootMode) (obl : Bool) : Nat :=
  entryAfterRootNext rm obl + if obl then 2 else 0

def entryStatusRows (obl : Bool) : List WordAndRow :=
  [ borrowRow WordLin.zero (WordLin.word entryWStatus) (entryWNzScan obl),
    borrowRow (WordLin.word entryWStatus) (WordLin.const 3#64) (entryWLt3Scan obl),
    WordAndRow.eqLin (WordLin.shift (entryWLt3Scan obl) (.srl 63)) (WordLin.const 1#64),
    WordAndRow.eqLin (WordLin.word (entryWIsOkBit obl))
      ((WordLin.shift (entryWNzScan obl) (.srl 63)).xorC (WordLin.const 1#64)) ]

def entryRootRows (rm : SemRootMode) (obl : Bool) : List WordAndRow :=
  match rm with
  | .retWord =>
    [ WordAndRow.eqLin (WordLin.word (entryWPostRoot 0)) (WordLin.word entryWRet0),
      WordAndRow.eqLin (WordLin.word (entryWPostRoot 1)) WordLin.zero,
      WordAndRow.eqLin (WordLin.word (entryWPostRoot 2)) WordLin.zero,
      WordAndRow.eqLin (WordLin.word (entryWPostRoot 3)) WordLin.zero ]
  | .arenaHashPtr =>
    [ WordAndRow.eqLin (WordLin.word (entryWRet1 obl)) ((WordLin.word entryWRet0).xorC (WordLin.const 1#64)) ]

def entrySettleRows (obl : Bool) : List WordAndRow :=
  (List.range 4).map fun j =>
    muxRow (WordLin.shift (entryWNzScan obl) (.sar 63)).notC (WordLin.word (entryWPostRoot j))
      (WordLin.word (entryWPreRoot j)) (entryWSettledRoot j)

def entryOblRows (rm : SemRootMode) : List WordAndRow :=
  [ borrowRow (WordLin.word entryWFuelIn) (WordLin.word entryWFuelOut) (entryWSpentScan rm),
    WordAndRow.eqLin (WordLin.shift (entryWSpentScan rm) (.srl 63)) WordLin.zero,
    borrowRow (WordLin.word entryWFuelEnv)
      (((WordLin.word entryWFuelIn).xorC (WordLin.word entryWFuelOut)).xorC
        (WordLin.shift (entryWSpentScan rm) (.sll 1))) (entryWEnvScan rm),
    WordAndRow.eqLin (WordLin.shift (entryWEnvScan rm) (.srl 63)) WordLin.zero ]

/-- The top-level `"entry"` settlement `WordCircuit` for `(rootMode, oblivious)`. In
`ArenaHashPtr` mode the root's hash record is read by two pair ports at `ret0` and `ret0 ^ 1`
(`entryArenaPorts`); the arena link bounds `ret0` to the arena. -/
def entryCircuit (rm : SemRootMode) (obl : Bool) : WordCircuit :=
  { numWords := entryNumWords rm obl
    inputWords := 0
    outputOffset := 0
    outputWords := 0
    andRows := entryStatusRows obl ++ entryRootRows rm obl ++ entrySettleRows obl ++
      (if obl then entryOblRows rm else [])
    mulRows := [] }

/-- **Soundness of `entryCircuit` (`entryCircuit_sound`).**
For every `(rm, obl)` and every satisfying trace `w`:
1. `status < 3` (a valid `SemOutcome`);
2. `is_ok_bit = if status = 0 then 1 else 0`;
3. atomic revert: `settled_root[j] = if status = 0 then post_root[j] else pre_root[j]`;
4. `RetWord` binds `post_root = [ret0, 0, 0, 0]`; `ArenaHashPtr` names the root record's second
   cell `ret0 ^ 1`;
5. oblivious fuel envelope: `fuel_out ≤ fuel_in` and `fuel_in - fuel_out ≤ fuel_envelope` over the
   naturals. -/
theorem entryCircuit_sound (rm : SemRootMode) (obl : Bool) (w : Nat → BitVec 64)
    (hsat : (entryCircuit rm obl).Sat w) :
    (w entryWStatus).toNat < 3 ∧
    w (entryWIsOkBit obl) = (if w entryWStatus = 0#64 then 1#64 else 0#64) ∧
    (∀ j, j < 4 →
      w (entryWSettledRoot j) =
        if w entryWStatus = 0#64 then w (entryWPostRoot j) else w (entryWPreRoot j)) ∧
    (match rm with
      | .retWord =>
        w (entryWPostRoot 0) = w entryWRet0 ∧
        w (entryWPostRoot 1) = 0#64 ∧
        w (entryWPostRoot 2) = 0#64 ∧
        w (entryWPostRoot 3) = 0#64
      | .arenaHashPtr => w (entryWRet1 obl) = w entryWRet0 ^^^ 1#64) ∧
    (obl = true →
      (w entryWFuelOut).toNat ≤ (w entryWFuelIn).toNat ∧
      (w entryWFuelIn).toNat - (w entryWFuelOut).toNat ≤ (w entryWFuelEnv).toNat) := by
  have hall := hsat.1
  have hS : ∀ r ∈ entryStatusRows obl, r.Sat w := fun r hr =>
    hall r (by simp only [entryCircuit, List.mem_append]; exact Or.inl (Or.inl (Or.inl hr)))
  have hR : ∀ r ∈ entryRootRows rm obl, r.Sat w := fun r hr =>
    hall r (by simp only [entryCircuit, List.mem_append]; exact Or.inl (Or.inl (Or.inr hr)))
  have hM : ∀ r ∈ entrySettleRows obl, r.Sat w := fun r hr =>
    hall r (by simp only [entryCircuit, List.mem_append]; exact Or.inl (Or.inr hr))
  simp only [entryStatusRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at hS
  obtain ⟨s0, s1, s2, s3⟩ := hS
  have hNz := borrowRow_sat s0
  simp only [WordLin.eval_zero, WordLin.eval_word] at hNz
  have hLt := borrowRow_sat s1
  simp only [WordLin.eval_word, WordLin.eval_const] at hLt
  have e2 := (WordAndRow.sat_eqLin_iff _ _ w).mp s2
  simp only [WordLin.eval_shift, eval_srl63, WordLin.eval_const] at e2
  have e3 := (WordAndRow.sat_eqLin_iff _ _ w).mp s3
  simp only [WordLin.eval_word, WordLin.eval_xorC, WordLin.eval_shift, eval_srl63,
    WordLin.eval_const] at e3
  have hpos : (0 < (w entryWStatus).toNat) ↔ w entryWStatus ≠ 0#64 := by
    constructor
    · intro h h0; rw [h0] at h; exact absurd h (by decide)
    · intro h
      rcases Nat.eq_zero_or_pos (w entryWStatus).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq h0) h
      · exact h0
  have hLt3 : (w entryWStatus).toNat < 3 := by
    rw [borrow64_srl63 hLt] at e2
    by_cases hlt : (w entryWStatus).toNat < (3#64 : BitVec 64).toNat
    · exact hlt
    · simp only [hlt, ↓reduceIte] at e2; exact absurd e2 (by decide)
  have hOk : w (entryWIsOkBit obl) = (if w entryWStatus = 0#64 then 1#64 else 0#64) := by
    rw [e3, borrow64_srl63 hNz]
    by_cases hz : w entryWStatus = 0#64
    · simp [hz]
    · have h0 : (w entryWStatus).toNat ≠ 0 := by have := hpos.mpr hz; omega
      simp [hz, h0]
  have hSettle : ∀ j, j < 4 →
      w (entryWSettledRoot j) =
        if w entryWStatus = 0#64 then w (entryWPostRoot j) else w (entryWPreRoot j) := by
    intro j hj
    have hm := (muxRow_sat_iff _ _ _ _ w).mp (hM _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    simp only [WordLin.eval_notC, WordLin.eval_shift, eval_sar63, WordLin.eval_word, nz_mask hNz] at hm
    rw [hm]
    by_cases hz : w entryWStatus = 0#64
    · simp only [hz, ↓reduceIte]
      have h1 : (~~~(0#64 : BitVec 64)) = BitVec.allOnes 64 := by decide
      rw [h1, BitVec.allOnes_and]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (w (entryWPostRoot j)).getLsbD i <;> cases (w (entryWPreRoot j)).getLsbD i <;> rfl
    · simp [hz]
  refine ⟨hLt3, hOk, hSettle, ?_, ?_⟩
  · cases rm with
    | retWord =>
      simp only [entryRootRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hR
      obtain ⟨r0, r1, r2, r3⟩ := hR
      have e0 := (WordAndRow.sat_eqLin_iff _ _ w).mp r0
      have e1 := (WordAndRow.sat_eqLin_iff _ _ w).mp r1
      have e2' := (WordAndRow.sat_eqLin_iff _ _ w).mp r2
      have e3' := (WordAndRow.sat_eqLin_iff _ _ w).mp r3
      simp only [WordLin.eval_word, WordLin.eval_zero] at e0 e1 e2' e3'
      exact ⟨e0, e1, e2', e3'⟩
    | arenaHashPtr =>
      simp only [entryRootRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hR
      have e0 := (WordAndRow.sat_eqLin_iff _ _ w).mp hR
      simpa [WordLin.eval_xorC] using e0
  · intro hobl
    subst hobl
    have hO : ∀ r ∈ entryOblRows rm, r.Sat w := fun r hr =>
      hall r (by simp only [entryCircuit, List.mem_append, ↓reduceIte]; exact Or.inr hr)
    simp only [entryOblRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hO
    obtain ⟨o0, o1, o2, o3⟩ := hO
    have hB1 := borrowRow_sat o0
    simp only [WordLin.eval_word] at hB1
    have z1 := (WordAndRow.sat_eqLin_iff _ _ w).mp o1
    simp only [WordLin.eval_shift, eval_srl63, WordLin.eval_zero] at z1
    have hle1 := borrow_ge hB1 z1
    have hB2 := borrowRow_sat o2
    simp only [WordLin.eval_word, WordLin.eval_xorC, WordLin.eval_shift, eval_sll1,
      borrow64_diff hB1] at hB2
    have z2 := (WordAndRow.sat_eqLin_iff _ _ w).mp o3
    simp only [WordLin.eval_shift, eval_srl63, WordLin.eval_zero] at z2
    have hle2 := borrow_ge hB2 z2
    rw [BitVec.toNat_sub] at hle2
    have h1 := (w entryWFuelIn).isLt
    have h2 := (w entryWFuelOut).isLt
    refine ⟨hle1, ?_⟩
    have : (2 ^ 64 - (w entryWFuelOut).toNat + (w entryWFuelIn).toNat) % 2 ^ 64 =
        (w entryWFuelIn).toNat - (w entryWFuelOut).toNat := by
      have hdecomp : 2 ^ 64 - (w entryWFuelOut).toNat + (w entryWFuelIn).toNat =
          ((w entryWFuelIn).toNat - (w entryWFuelOut).toNat) + 2 ^ 64 := by omega
      rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The entry's record: the root call's `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)`,
in the order of a region lane's record. -/
def entryRecord : List Nat :=
  [entryWEn, entryWRegion, entryWArg0, entryWArg1, entryWFuelIn, entryWRet0, entryWFuelOut, entryWStatus]

/-- The entry's exec port: the root call reads the record of the activation it starts. -/
def entryExecPorts : List Port := [⟨entryWEn, none, entryRecord⟩]

/-- The entry's arena ports: in `ArenaHashPtr` mode the root's hash record, cells `ret0` and
`ret0 ^ 1` holding `post_root`, read when `is_ok_bit` is set. -/
def entryArenaPorts (rm : SemRootMode) (obl : Bool) : List Port :=
  match rm with
  | .retWord => []
  | .arenaHashPtr =>
    [⟨entryWIsOkBit obl, some entryWRet0, [entryWPostRoot 0, entryWPostRoot 1]⟩,
     ⟨entryWIsOkBit obl, some (entryWRet1 obl), [entryWPostRoot 2, entryWPostRoot 3]⟩]

/-- The words the statement pins (`fuel_env` only in the oblivious mode). -/
def entryPreRoots : List Nat := (List.range 4).map entryWPreRoot
def entryPostRoots : List Nat := (List.range 4).map entryWPostRoot
def entrySettledRoots : List Nat := (List.range 4).map entryWSettledRoot
def entryFuelEnv (obl : Bool) : Option Nat := if obl then some entryWFuelEnv else none

/-- **The entry's ports read what the link needs.** At a satisfying assignment the exec port's
words are the root record, enabled by `en`; in `ArenaHashPtr` mode the two arena ports read cells
`ret0` and `ret0 ^ 1`, holding `post_root[0..2]` and `post_root[2..4]`, and are enabled exactly
when `status = 0` (`is_ok_bit` is `1`, else `0`). -/
theorem entry_ports_sound (rm : SemRootMode) (obl : Bool) (w : Nat → BitVec 64)
    (hsat : (entryCircuit rm obl).Sat w) :
    entryExecPorts = [⟨entryWEn, none, entryRecord⟩] ∧
    ∀ (i : Nat) (p : Port), (entryArenaPorts rm obl)[i]? = some p →
      rm = .arenaHashPtr ∧ i < 2 ∧
      (∃ a, p.addr = some a ∧ w a = w entryWRet0 ^^^ BitVec.ofNat 64 i) ∧
      p.vals = [entryWPostRoot (2 * i), entryWPostRoot (2 * i + 1)] ∧
      ((w p.en).getLsbD 0 = true ↔ w entryWStatus = 0#64) := by
  obtain ⟨_, hok, _, hroot, _⟩ := entryCircuit_sound rm obl w hsat
  refine ⟨rfl, fun i p hp => ?_⟩
  have hbit : ((w (entryWIsOkBit obl)).getLsbD 0 = true ↔ w entryWStatus = 0#64) := by
    rw [hok]; by_cases h : w entryWStatus = 0#64 <;> simp [h]
  cases rm with
  | retWord => simp [entryArenaPorts] at hp
  | arenaHashPtr =>
    simp only at hroot
    match i, hp with
    | 0, hp =>
      simp [entryArenaPorts] at hp; subst hp
      exact ⟨rfl, by decide, ⟨_, rfl, by simp⟩, rfl, hbit⟩
    | 1, hp =>
      simp [entryArenaPorts] at hp; subst hp
      exact ⟨rfl, by decide, ⟨_, rfl, by rw [hroot]⟩, rfl, hbit⟩
    | i + 2, hp => simp [entryArenaPorts] at hp

def entryRetWordPlain : WordCircuit := entryCircuit .retWord false
def entryRetWordOblivious : WordCircuit := entryCircuit .retWord true
def entryArenaHashPlain : WordCircuit := entryCircuit .arenaHashPtr false
def entryArenaHashOblivious : WordCircuit := entryCircuit .arenaHashPtr true

/-! ## 4. The Region Compiler (`SemReg.compile`)

A region's record is `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)`. Words `0..6`
are fixed: the inputs `en, arg0, arg1, fuel_in`, the region id, the fuel scan and `ok0`. The
compiler folds the source program over a state (`SemReg.RSt`) holding the rows, the values, the
memo of committed words, the running `ok` mask, status and fuel, and the effects; the epilogue
commits `status`, `fuel_out` and `ret0`. -/

/-- A call port: the callee's activation record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)`. -/
structure CallPort where
  en : Nat
  callee : Nat
  arg0 : Nat
  arg1 : Nat
  fuelIn : Nat
  ret : Nat
  fuelOut : Nat
  status : Nat
  /-- Words passed after the record's eight, the callee's carried inputs (`SemSrc.ncarry`). -/
  carry : List Nat
  /-- An adjacent port: the callee is the next lane of the caller's own region (a shift check
  certifies it), not a lane found through a pointer. -/
  adj : Bool
  /-- Optional fixed target region whose physical row `0` answers this call (`AdjacentLinkCo` static
  `.row 0` link, anchoring the callee's entry origin to physical row `0` while keeping full call
  and strict fuel-descent semantics). Mutually exclusive with `adj`. -/
  row0 : Option Nat := none
  deriving DecidableEq, Repr

/-- Where a static read finds its record, a fixed function of the reader's own row `u` in its
region's table: row `u + s` of the source region's table, or one fixed row `r` for every `u` (a
broadcast). -/
inductive StaticAt where
  | shift (s : Nat)
  | row (r : Nat)
  deriving DecidableEq, Repr

/-- The row of the source's table a static read in row `i` names. -/
def StaticAt.rowOf : StaticAt → Nat → Nat
  | .shift s, i => i + s
  | .row r, _ => r

/-- A static read: the record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status, carry..)`
of a lane of region `src`, read in the reader's lane without a call. `en` is its enable, `region`
a word pinned to `src`, `vals` the words of the other six coordinates and the carried inputs,
`pos` the row of the source's table it is found at (`dsig_slab::adjacent_link`'s static links
certify it). In a `keyed` read the words of `arg0`, `arg1` and the carried inputs are the
reader's own values for them and the other four are oracles; in a read by position all of `vals`
are oracles (the region semantics then only says it is some lane's record). -/
structure LookPort where
  en : Nat
  src : Nat
  region : Nat
  vals : List Nat
  pos : StaticAt
  keyed : Bool
  deriving DecidableEq, Repr

/-- The words a static read's port holds, in the record's order. -/
def LookPort.portVals (p : LookPort) : List Nat := [p.en, p.region] ++ p.vals

/-- A static read's oracle words: `fuel_in, ret0, fuel_out, status` of a keyed read, every value
word of a read by position. -/
def LookPort.oracles (p : LookPort) : List Nat := if p.keyed then (p.vals.drop 2).take 4 else p.vals

/-- A read of a public table: a constant of the program, rows of words, that nothing commits
(the verifier knows it). `key` is a word of the reader that names the row, `vals` the oracle words
of the row, `pos` the row of the table the link checks the port against for the reader's row in
its own region's table. The link checks `(en, key, vals)` against the record of that row,
`tableRec tbl j`, whose key is `j` itself: so the port says "the row named by my key", and the key
must be the row `pos` names. -/
structure TablePort where
  en : Nat
  key : Nat
  vals : List Nat
  tbl : List (List (BitVec 64))
  pos : StaticAt
  deriving DecidableEq, Repr

/-- The words a table read's port holds. -/
def TablePort.portVals (p : TablePort) : List Nat := [p.en, p.key] ++ p.vals

/-- Row `j` of a public table as the link's record: `!0`, the index `j`, the row's words. Past the
table's end the link's record is the zero tuple, which no enabled port holds. -/
def tableRec (tbl : List (List (BitVec 64))) (j : Nat) : List (BitVec 64) :=
  [BitVec.allOnes 64, BitVec.ofNat 64 j] ++ tbl.getD j []

/-- Row `row` truncated or zero-padded to rectangular width `n`. -/
def normRow (n : Nat) (row : List (BitVec 64)) : List (BitVec 64) :=
  (List.range n).map fun i => row.getD i 0#64

/-- Normalize a public table's rows to rectangular width `n` so both the region semantics and the
`SVB7` encoder (`nrows` rows of `n` words) see one canonical table. -/
def normTbl (n : Nat) (tbl : List (List (BitVec 64))) : List (List (BitVec 64)) :=
  tbl.map (normRow n)

theorem normRow_length (n : Nat) (row : List (BitVec 64)) : (normRow n row).length = n := by
  simp [normRow]

theorem normTbl_length (n : Nat) (tbl : List (List (BitVec 64))) : (normTbl n tbl).length = tbl.length := by
  simp [normTbl]

theorem normRow_idem (n : Nat) (row : List (BitVec 64)) : normRow n (normRow n row) = normRow n row := by
  unfold normRow
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

theorem normTbl_idem (n : Nat) (tbl : List (List (BitVec 64))) : normTbl n (normTbl n tbl) = normTbl n tbl := by
  simp [normTbl, List.map_map, Function.comp_def, normRow_idem]

/-- A mutable memory port of a region: `2 ^ logK` 64-bit words, zero before the region's first
lane, read and written by the region's lanes in the order of its table (`SOp.twistRd`,
`SOp.twistWr`; the one-address Twist argument of `dsig-twist` on the cells of the lanes). `digits`
are the one-hot digit widths of the argument's address, low first: the address is the `logK` low
bits of the access's address and, above them, the null flag of a disabled access. -/
structure TwistPort where
  id : Nat
  digits : List Nat
  deriving DecidableEq, Repr

/-- The memory of a port has `2 ^ logK` words. -/
def TwistPort.logK (p : TwistPort) : Nat := p.digits.sum - 1

/-- The words of an access's cell: the increment, the digits' stored indicators, the read value
and the gated address. A cell starts at a multiple of four. -/
def twInc (cell : Nat) : Nat := cell
def twOh (cell : Nat) : Nat := cell + 1
def twRv (cell : Nat) : Nat := cell + 2
def twT (cell : Nat) : Nat := cell + 3

/-- An effect of a region: what the native executor performs between stages of solving the rows,
and the ports the pointer links check. `en` is a mask word; `alloc`'s cells are `(addr, fst, snd)`. -/
inductive Effect where
  | call (p : CallPort)
  | read (en addr fst snd : Nat)
  | alloc (en ptr : Nat) (cells : List (Nat × Nat × Nat))
  | hash (en : Nat) (ins outs : List Nat)
  | mul (a b lo hi : Nat)
  /-- A field row: slot `slot` holds the value of row `row` of the region's field system, whose
  `C` side names `slot` (`A * B + C = 0`). Always performed. -/
  | field (row slot : Nat)
  /-- An aligned hash: the outputs are the sponge's reply to the inputs, always (no enable), and
  the instance is the companion table's entry at the lane's own index. -/
  | hashAl (ins outs : List Nat)
  /-- A static read (`LookPort`): its oracles are the record of a lane of the source region. -/
  | look (p : LookPort)
  /-- A public table read (`TablePort`): its oracles are the row its key names. -/
  | tread (p : TablePort)
  /-- A hosted circuit (`SOp.block`): its rows are the region's own, its input words are `ins`
  and its output words `outs`. Always performed; the executor performs nothing for it (the
  staged solver solves its words with the region's other rows), and no port reads it. -/
  | block (c : WordCircuit) (ins outs : List Nat)
  /-- The read of a memory access (`SOp.twistRd`): under `en`, the cell's read word is the word of
  port `p` at the address word `a`; the cell's gated address word holds `a` and the null flag. -/
  | twistRd (p : TwistPort) (cell en a : Nat)
  /-- The write of a memory access (`SOp.twistWr`): the cell's increment is the read word plus
  the word `v`, when its read was enabled, and zero otherwise. -/
  | twistWr (cell v : Nat)
  deriving DecidableEq, Repr

/-- The enable word of an effect (a multiplication or a field row has none: it always runs). -/
def Effect.enWord? : Effect → Option Nat
  | .call p => some p.en
  | .read en .. => some en
  | .alloc en .. => some en
  | .hash en .. => some en
  | .mul .. => none
  | .field .. => none
  | .hashAl .. => none
  | .look p => some p.en
  | .tread p => some p.en
  | .block .. => none
  | .twistRd _ _ en _ => some en
  | .twistWr .. => none

/-- The values a disabled effect's oracle words hold. -/
def Effect.Disabled (w : Nat → BitVec 64) : Effect → Prop
  | .call p => w p.ret = 0#64 ∧ w p.fuelOut = w p.fuelIn ∧ w p.status = 0#64
  | .read _ _ f s => w f = 0#64 ∧ w s = 0#64
  | .alloc _ ptr _ => w ptr = 0#64
  | .hash _ _ outs => ∀ o ∈ outs, w o = 0#64
  | .mul .. => True
  | .field .. => True
  | .hashAl .. => True
  | .look p => ∀ o ∈ p.oracles, w o = 0#64
  | .tread p => ∀ o ∈ p.vals, w o = 0#64
  | .block .. => True
  | .twistRd _ cell _ _ => w (twRv cell) = 0#64
  | .twistWr .. => True

/-- Fixed words of every region. -/
def wEn : Nat := 0

def wArg0 : Nat := 1

def wArg1 : Nat := 2

def wFuelIn : Nat := 3

def wRegion : Nat := 4

def wFuelScan : Nat := 5

def wOk0 : Nat := 6

/-- Carried input `i` of a region with carried inputs (`SemSrc.ncarry`): the words after `ok0`. -/
def wCarry (i : Nat) : Nat := 7 + i

/-- An enable word `en` is a mask, and set only in an enabled lane. -/
def EnOk (w : Nat → BitVec 64) (en : Nat) : Prop :=
  IsMaskV (w en) ∧ (w en = BitVec.allOnes 64 → w wEn = BitVec.allOnes 64)

/-- An allocation's cells are `ptr ^ i`: the first is the pointer, the second (a hash record's)
its pair cell `ptr ^ 1`. -/
def CellsAt (w : Nat → BitVec 64) (ptr : Nat) (cells : List (Nat × Nat × Nat)) : Prop :=
  ∀ (i : Nat) (c : Nat × Nat × Nat), cells[i]? = some c → w c.1 = w ptr ^^^ BitVec.ofNat 64 i

/-- What an effect's rows give at an assignment: the enable is a mask set only in an enabled lane,
and a disabled effect's oracles hold their disabled values. -/
def EffOk (w : Nat → BitVec 64) : Effect → Prop
  | .call p => EnOk w p.en ∧
      (w p.en = 0#64 → w p.ret = 0#64 ∧ w p.fuelOut = w p.fuelIn ∧ w p.status = 0#64)
  | .read en _ f s => EnOk w en ∧ (w en = 0#64 → w f = 0#64 ∧ w s = 0#64)
  | .alloc en ptr cells => EnOk w en ∧ (w en = 0#64 → w ptr = 0#64) ∧ CellsAt w ptr cells
  | .hash en _ outs => EnOk w en ∧ (w en = 0#64 → ∀ o ∈ outs, w o = 0#64)
  | .mul .. => True
  | .field .. => True
  | .hashAl .. => True
  | .look p => EnOk w p.en ∧ (w p.en = 0#64 → ∀ o ∈ p.oracles, w o = 0#64)
  | .tread p => EnOk w p.en ∧ (w p.en = 0#64 → ∀ o ∈ p.vals, w o = 0#64)
  | .block c ins outs => ∃ v, c.Sat v ∧ (∀ i < c.inputWords, v i = (ins.map w).getD i 0#64) ∧
      outs.map w = (List.range c.outputWords).map fun j => v (c.outputOffset + j)
  | .twistRd _ cell en a => EnOk w en ∧ (w en = 0#64 → w (twRv cell) = 0#64) ∧
      w (twT cell) = ((w en >>> 1) &&& w a) ^^^ ((~~~(w en)) <<< 63)
  | .twistWr cell v => w (twInc cell) = ~~~((w (twT cell)).sshiftRight 63) &&& (w (twRv cell) ^^^ w v)

/-- Every enabled call that got less fuel than its lane returned no more than it got. No row of the
caller says so: it is true of the callee's lane (`compile_fuel_le`), and `SemVmRefine.book_sound`
proves it of all lanes at once, by induction on the fuel a lane starts with. -/
def CallsReturn (w : Nat → BitVec 64) (es : List Effect) : Prop :=
  ∀ p, Effect.call p ∈ es → w p.en = BitVec.allOnes 64 → (w p.fuelIn).toNat < (w wFuelIn).toNat →
    (w p.fuelOut).toNat ≤ (w p.fuelIn).toNat

theorem CallsReturn.tail {w : Nat → BitVec 64} {es fs : List Effect} (h : CallsReturn w (es ++ fs)) :
    CallsReturn w fs := fun p hp => h p (List.mem_append_right _ hp)

/-- What an enabled call or static read says of the running fuel `f` of every later point of its
lane: a call got less fuel than its lane and its reply `fuel_out` is at least `f` (the running fuel
only falls), a static read's lane ended with more fuel than `f` (it ran before), and the lane paid
its own cost (its fuel scan is clear). They make the records a lane reads a finite derivation
(`SemVmRefine.book_sound`). -/
def FuelAfter (w : Nat → BitVec 64) (f : BitVec 64) : Effect → Prop
  | .call p => w p.en = BitVec.allOnes 64 →
      f.toNat ≤ (w p.fuelOut).toNat ∧ (w wFuelScan).sshiftRight 63 = 0#64 ∧
        (w p.fuelIn).toNat < (w wFuelIn).toNat
  | .look p => w p.en = BitVec.allOnes 64 →
      f.toNat < ((p.vals.map w).getD 4 0#64).toNat ∧ (w wFuelScan).sshiftRight 63 = 0#64
  | _ => True

theorem FuelAfter.mono {w : Nat → BitVec 64} {f g : BitVec 64} {e : Effect} (h : FuelAfter w f e)
    (hle : (w wFuelScan).sshiftRight 63 = 0#64 → g.toNat ≤ f.toNat) : FuelAfter w g e := by
  cases e with
  | call p => exact fun hen => ⟨Nat.le_trans (hle (h hen).2.1) (h hen).1, (h hen).2⟩
  | look p => exact fun hen => ⟨Nat.lt_of_le_of_lt (hle (h hen).2) (h hen).1, (h hen).2⟩
  | _ => trivial

instance : Repr BinExt320 := ⟨fun x _ => repr (x.1.map (·.val))⟩
deriving instance DecidableEq, Repr for BinExtTerm
deriving instance DecidableEq, Repr for BinExtLin
deriving instance DecidableEq, Repr for BinExtRow

/-! ### Field values

A field value (`GF(2^320)`, `BinExt320`) is an affine form over the region's slots with Frobenius
terms, `c + Σ κ · X_s^(2^f)` (`BinExtRecursion.BinExtLin`): constants, sums, Frobenius powers and
products by a constant `κ` cost nothing. Slot `s` is the eight words `slotBase + 8 s ..`: five limbs and three zero words. A slot
is committed for a product (`extMul`), for a value read from words (`extFromWords`, whose limbs are
pinned by word rows) and for a value whose limbs are read as words (`extToWords`) when it is not
already one slot. The field rows `A * B + C = 0` form the region's field system, proved by
`SimdBinExtMulCo` on the region's segment. -/

namespace ELin

def const (c : BinExt320) : BinExtLin := ⟨c, []⟩

def slot (s : Nat) : BinExtLin := ⟨0, [⟨s, 0, 1⟩]⟩

def add (x y : BinExtLin) : BinExtLin := ⟨x.constVal + y.constVal, x.terms ++ y.terms⟩

/-- `x^(2^f)`: exponents are kept below `320` (`x^(2^320) = x`); a term's coefficient goes to its
own power (`(κ X^(2^e))^(2^f) = κ^(2^f) X^(2^(e+f))`). -/
def frobBy (f : Nat) (x : BinExtLin) : BinExtLin :=
  ⟨frob (f % 320) x.constVal, x.terms.map fun t => ⟨t.slot, (t.frob + f % 320) % 320, frob (f % 320) t.coef⟩⟩

/-- `κ · x` for a constant `κ`. -/
def scale (k : BinExt320) (x : BinExtLin) : BinExtLin :=
  ⟨k * x.constVal, x.terms.map fun t => ⟨t.slot, t.frob, k * t.coef⟩⟩

/-- `scale` as compiled code runs it: a factor of one returns the form unchanged instead of
multiplying every coefficient by one in the list model of `BinExt320`. -/
def scaleFast (k : BinExt320) (x : BinExtLin) : BinExtLin :=
  if k = 1 then x else scale k x

@[csimp] theorem scale_eq_scaleFast : @scale = @scaleFast := by
  funext k x
  unfold scaleFast
  split
  · next h =>
    subst h
    obtain ⟨c, ts⟩ := x
    have h1 : ∀ a : BinExt320, (1 : BinExt320) * a = a := Dsig.Piop.LawfulCommRing.one_mul
    simp only [scale, h1]
    congr 1
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, ih]
  · rfl

/-- `c + Σ_i κ_i · env[a_i]^(2^{f_i})` for the terms `(a_i, f_i, κ_i)`. -/
def ofTerms (c : BinExt320) (env : List BinExtLin) (ts : List (Nat × Nat × BinExt320)) : BinExtLin :=
  ts.foldl (fun acc t => add acc (scale t.2.2 (frobBy t.2.1 (env.getD t.1 (const 0))))) (const c)

/-- `ofTerms` over an environment held as an array, as compiled code runs it: each term's form
once, the constant summed left to right as `ofTerms` does, the term lists joined once (`ofTerms`
copies the accumulated list at every term). -/
def ofTermsA (c : BinExt320) (env : Array BinExtLin) (ts : List (Nat × Nat × BinExt320)) : BinExtLin :=
  let parts := ts.map fun t => scale t.2.2 (frobBy t.2.1 (env.getD t.1 (const 0)))
  ⟨parts.foldl (fun acc p => acc + p.constVal) c, (parts.map (·.terms)).flatten⟩

private theorem foldl_add_map {α : Type} (g : α → BinExtLin) (acc : BinExtLin) (ts : List α) :
    ts.foldl (fun a t => add a (g t)) acc =
      ⟨(ts.map g).foldl (fun a p => a + p.constVal) acc.constVal, acc.terms ++ ((ts.map g).map (·.terms)).flatten⟩ := by
  induction ts generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp only [add, List.map_cons, List.flatten_cons, List.append_assoc, List.foldl_cons]

theorem ofTermsA_eq (c : BinExt320) (env : Array BinExtLin) (ts : List (Nat × Nat × BinExt320)) :
    ofTermsA c env ts = ofTerms c env.toList ts := by
  have hg : ∀ i, env.getD i (const 0) = env.toList.getD i (const 0) := fun i => by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  unfold ofTerms ofTermsA
  rw [foldl_add_map (α := Nat × Nat × BinExt320) (fun t => scale t.2.2 (frobBy t.2.1 (env.toList.getD t.1 (const 0))))]
  simp only [hg]
  rfl

/-- The slot of a value that is exactly one slot. -/
def bareSlot? (l : BinExtLin) : Option Nat :=
  match l.terms with
  | [t] => if l.constVal = 0 ∧ t.frob = 0 ∧ t.coef = 1 then some t.slot else none
  | _ => none

end ELin

/-- Word `k` of slot `s` in a lane whose slot block starts at word `sb`. -/
def slotWord (sb s k : Nat) : Nat := sb + 8 * s + k

/-- The 512 bits of every slot of a lane at assignment `w`. -/
def laneSlots (w : Nat → BitVec 64) (sb : Nat) : Nat → Fin 512 → Bool :=
  fun s b => (w (slotWord sb s (b.val / 64))).getLsbD (b.val % 64)

/-- A word circuit a region may host as a block of its rows (`SOp.block`): one with no integer
multiplication rows. None of the circuits hosted so far has any (`chacha20_enc_block`,
`sha256_compress`, `conservation_k4`, `tab_step`); a hosted product would need its words bound to
the integer multiplier as `SOp.mul`'s are, which nothing builds, so a circuit with one cannot be
hosted. -/
abbrev HostedCircuit := {c : WordCircuit // c.mulRows = []}

/-- One operation of a source program over value ids (`0` and `1` are `arg0` and `arg1`; each
operation appends `outs` values). Conditions and mux selectors are read as the mask of their
bit 0. -/
inductive SOp where
  | const (c : BitVec 64)
  | xor (a b : Nat)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  | shift (a : Nat) (op : ShiftOp)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | ltu (a b : Nat)
  | isZero (a : Nat)
  | neZero (a : Nat)
  | bit0 (a : Nat)
  | mux (m t f : Nat)
  | trap (c : Nat)
  | consRead (c p : Nat)
  | consAlloc (c f s : Nat)
  | hashRead (c p : Nat)
  | hashAlloc (c v0 v1 v2 v3 : Nat)
  | hash (c : Nat) (ins : List Nat)
  /-- A call of `callee` on `(a0, a1)` and the carried words `carry`; `adj` makes it an adjacent
  call (answered by the next lane of the caller's region). -/
  | call (c callee a0 a1 : Nat) (carry : List Nat) (adj : Bool)
  /-- A positional call directly targeting physical row `0` of region `src` on `(a0, a1)` and
  `carry`: same big-step call and fuel semantics as `.call`, certified by a static `.row 0` link
  so the callee chain's entry origin is anchored to physical row `0`. -/
  | callRow0 (c src a0 a1 : Nat) (carry : List Nat)
  /-- An aligned hash of `ins` with `nout` output words: performed in every lane, its instance the
  companion table's entry at the lane's index. -/
  | hashAl (ins : List Nat) (nout : Nat)
  /-- A keyed static read under condition `c`: the lane of region `src` that ran on `(a0, a1)`
  and the carried words `carry`, found at `pos`. Its values are the record's
  `fuel_in, ret0, fuel_out, status`. -/
  | look (c src : Nat) (pos : StaticAt) (a0 a1 : Nat) (carry : List Nat)
  /-- A static read by position under condition `c`: whatever lane of region `src` (with `ncarry`
  carried inputs) is found at `pos`. Its values are the record's
  `arg0, arg1, fuel_in, ret0, fuel_out, status` and carried inputs. -/
  | peek (c src : Nat) (pos : StaticAt) (ncarry : Nat)
  /-- A read under condition `c` of the row of the public table `tbl` that the word `key` names,
  its `n` words; the link checks it at the row `pos` names. -/
  | tread (c key : Nat) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat)
  /-- The field value `c + Σ_i κ_i · x_{a_i}^(2^{f_i})` over field values `(a_i, f_i, κ_i)`. -/
  | extLin (c : BinExt320) (ts : List (Nat × Nat × BinExt320))
  /-- The product of two field values. -/
  | extMul (a b : Nat)
  /-- The field value whose five 64-bit limbs are the words `ws`. -/
  | extFromWords (ws : List Nat)
  /-- The five limbs of a field value, as words. -/
  | extToWords (a : Nat)
  /-- The emitted circuit `c` hosted as a block of the region's rows: its input words
  `0 .. c.inputWords` are the values `ins` (missing ones `0`), its other words fresh words of the
  lane, and its `c.outputWords` output words the values it appends. Performed in every lane. -/
  | block (c : HostedCircuit) (ins : List Nat)
  /-- The read of an access of memory port `p` at the cell `cell` under condition `c`: its value is
  the port's word at `addr` (the low `p.logK` bits of it), `0` when the access does not run. -/
  | twistRd (p : TwistPort) (cell c addr : Nat)
  /-- The write of the access at `cell`: if its read ran, the word it read becomes `wv`. It runs
  whatever the status is by then; no value. -/
  | twistWr (cell wv : Nat)
  /-- Set `n` words of the lane aside: the operations after it take later words. A region's
  memory-access cells are words set aside at its start. No value, no row. -/
  | reserve (n : Nat)
  deriving DecidableEq, Repr

/-- Word values an operation appends. -/
def SOp.outs : SOp → Nat
  | .mul .. => 2
  | .consRead .. => 2
  | .hashRead .. => 4
  | .hash .. => 4
  | .hashAl _ n => n
  | .look .. => 4
  | .peek _ _ _ n => 6 + n
  | .tread _ _ _ _ n => n
  | .trap .. => 0
  | .extLin .. => 0
  | .extMul .. => 0
  | .extFromWords .. => 0
  | .extToWords .. => 5
  | .block c _ => c.val.outputWords
  | .twistWr .. => 0
  | .reserve .. => 0
  | _ => 1

structure SemSrc where
  regionId : Nat
  name : String
  cost : Nat
  ops : List SOp
  ret : Nat
  /-- Word offset of the slot block, aligned to its size (`0` without field values). -/
  slotBase : Nat
  /-- Carried inputs: words `wCarry i` (`i < ncarry`), value ids `2 ..`, part of the record. -/
  ncarry : Nat := 0
  deriving DecidableEq, Repr

/-- A compiled region: its source, the circuit, the header words past the fixed `0..4`
(`en, arg0, arg1, fuel_in, region`), and its effects in program order. -/
structure CompiledSemRegion where
  src : SemSrc
  circuit : WordCircuit
  statusWord : Nat
  fuelOutWord : Nat
  ret0Word : Nat
  effects : List Effect
  /-- The slot block holds `2 ^ slotVars` slots, `nslot` of them used. -/
  slotVars : Nat
  nslot : Nat
  /-- The field system's rows, in order (`Effect.field` names them by index). -/
  bx : List BinExtRow
  deriving DecidableEq, Repr

/-- The number of slots the field coprocessor checks: the block, or none without field values. -/
def CompiledSemRegion.blockSlots (r : CompiledSemRegion) : Nat := if r.nslot = 0 then 0 else 2 ^ r.slotVars

/-- A lane satisfies its region's field system: every row holds on the lane's slots and every
slot of the block has zero tail words (what `SimdBinExtMulCo` proves). -/
def CompiledSemRegion.FieldSat (r : CompiledSemRegion) (w : Nat → BitVec 64) : Prop :=
  (∀ row ∈ r.bx, evalLin (laneSlots w r.src.slotBase) row.a * evalLin (laneSlots w r.src.slotBase) row.b +
      evalLin (laneSlots w r.src.slotBase) row.c = 0) ∧
  ∀ s < r.blockSlots, TailZero (laneSlots w r.src.slotBase s)

/-- A lane's record: `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)`, the columns of
the exec link's target. -/
def CompiledSemRegion.record (r : CompiledSemRegion) : List Nat :=
  [wEn, wRegion, wArg0, wArg1, wFuelIn, r.ret0Word, r.fuelOutWord, r.statusWord] ++
    (List.range r.src.ncarry).map wCarry

/-- The words a call port reads: the callee's whole record, its carried inputs last. -/
def CallPort.vals (p : CallPort) : List Nat :=
  [p.en, p.callee, p.arg0, p.arg1, p.fuelIn, p.ret, p.fuelOut, p.status] ++ p.carry

/-- An effect's exec port: a call reads the callee's whole record, a static read the source lane's. -/
def Effect.execPorts : Effect → List Port
  | .call p => [⟨p.en, none, p.vals⟩]
  | .look p => [⟨p.en, none, p.portVals⟩]
  | _ => []

/-- The exec ports a lookup certifies (a call through a pointer). -/
def Effect.lookupExecPorts : Effect → List Port
  | .call p => if p.adj || p.row0.isSome then [] else [⟨p.en, none, p.vals⟩]
  | _ => []

/-- The exec ports the shift check certifies (a call answered by the next lane). -/
def Effect.adjPorts : Effect → List Port
  | .call p => if p.adj then [⟨p.en, none, p.vals⟩] else []
  | _ => []

/-- The exec ports a static link certifies (a static read, or a row-0 anchored call). -/
def Effect.staticPorts : Effect → List Port
  | .look p => [⟨p.en, none, p.portVals⟩]
  | .call p => if !p.adj && p.row0.isSome then [⟨p.en, none, p.vals⟩] else []
  | _ => []

/-- The table ports a static link checks against a public table (a table read). -/
def Effect.tablePorts : Effect → List Port
  | .tread p => [⟨p.en, none, p.portVals⟩]
  | _ => []

/-- An effect's arena ports: a read, and each cell an allocation writes, is a pair-record lookup
`(cell; fst, snd)`. -/
def Effect.arenaPorts : Effect → List Port
  | .read en addr f s => [⟨en, some addr, [f, s]⟩]
  | .alloc en _ cells => cells.map fun c => ⟨en, some c.1, [c.2.1, c.2.2]⟩
  | _ => []

/-- An effect's hash port: the sponge instance `(ins; outs)`. An aligned hash's port is enabled
with its lane (`wEn`): it is checked in every lane. -/
def Effect.hashPorts : Effect → List Port
  | .hash en ins outs => [⟨en, none, ins ++ outs⟩]
  | .hashAl ins outs => [⟨wEn, none, ins ++ outs⟩]
  | _ => []

/-- The hash ports a lookup certifies. -/
def Effect.lookupHashPorts : Effect → List Port
  | .hash en ins outs => [⟨en, none, ins ++ outs⟩]
  | _ => []

/-- The hash ports the aligned check certifies (entry `u` of a companion in lane `u`). -/
def Effect.alignedPorts : Effect → List Port
  | .hashAl ins outs => [⟨wEn, none, ins ++ outs⟩]
  | _ => []

def CompiledSemRegion.execPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.execPorts
def CompiledSemRegion.arenaPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.arenaPorts
def CompiledSemRegion.hashPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.hashPorts
def CompiledSemRegion.lookupExecPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.lookupExecPorts
def CompiledSemRegion.adjPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.adjPorts
def CompiledSemRegion.staticPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.staticPorts
def CompiledSemRegion.tablePorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.tablePorts
def CompiledSemRegion.lookupHashPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.lookupHashPorts
def CompiledSemRegion.alignedPorts (r : CompiledSemRegion) : List Port := r.effects.flatMap Effect.alignedPorts

/-- **Every exec port has one kind**: a lookup, an adjacent port or a static port (read or row-0
call), fixed by the program. -/
theorem execPorts_kinds (r : CompiledSemRegion) (p : Port) :
    p ∈ r.execPorts ↔ p ∈ r.lookupExecPorts ∨ p ∈ r.adjPorts ∨ p ∈ r.staticPorts := by
  simp only [CompiledSemRegion.execPorts, CompiledSemRegion.lookupExecPorts, CompiledSemRegion.adjPorts,
    CompiledSemRegion.staticPorts, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | call cp =>
      cases ha : cp.adj
      · cases hr : cp.row0
        · exact Or.inl ⟨_, he, by simpa [Effect.lookupExecPorts, ha, hr, Effect.execPorts] using hp⟩
        · exact Or.inr (Or.inr ⟨_, he, by simpa [Effect.staticPorts, ha, hr, Effect.execPorts] using hp⟩)
      · exact Or.inr (Or.inl ⟨_, he, by simpa [Effect.adjPorts, ha, Effect.execPorts] using hp⟩)
    | look lp => exact Or.inr (Or.inr ⟨_, he, by simpa [Effect.staticPorts, Effect.execPorts] using hp⟩)
    | _ => simp [Effect.execPorts] at hp
  · rintro (⟨e, he, hp⟩ | ⟨e, he, hp⟩ | ⟨e, he, hp⟩)
    · refine ⟨e, he, ?_⟩
      cases e with
      | call cp =>
        cases ha : cp.adj <;> cases hr : cp.row0 <;> simp_all [Effect.lookupExecPorts, Effect.execPorts]
      | _ => simp [Effect.lookupExecPorts] at hp
    · refine ⟨e, he, ?_⟩
      cases e with
      | call cp => cases ha : cp.adj <;> simp_all [Effect.adjPorts, Effect.execPorts]
      | _ => simp [Effect.adjPorts] at hp
    · refine ⟨e, he, ?_⟩
      cases e with
      | look lp => simpa [Effect.staticPorts, Effect.execPorts] using hp
      | call cp =>
        cases ha : cp.adj <;> cases hr : cp.row0 <;> simp_all [Effect.staticPorts, Effect.execPorts]
      | _ => simp [Effect.staticPorts] at hp

theorem mem_staticPorts {r : CompiledSemRegion} {p : Port} :
    p ∈ r.staticPorts ↔
      (∃ lp, Effect.look lp ∈ r.effects ∧ p = ⟨lp.en, none, lp.portVals⟩) ∨
      (∃ cp target, Effect.call cp ∈ r.effects ∧ cp.adj = false ∧ cp.row0 = some target ∧ p = ⟨cp.en, none, cp.vals⟩) := by
  simp only [CompiledSemRegion.staticPorts, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | look lp =>
      simp [Effect.staticPorts] at hp
      subst hp; exact Or.inl ⟨_, he, rfl⟩
    | call cp =>
      cases ha : cp.adj
      · cases hr : cp.row0 with
        | none => simp [Effect.staticPorts, ha, hr] at hp
        | some target =>
          simp [Effect.staticPorts, ha, hr] at hp
          subst hp; exact Or.inr ⟨cp, target, he, ha, hr, rfl⟩
      · simp [Effect.staticPorts, ha] at hp
    | _ => simp [Effect.staticPorts] at hp
  · rintro (⟨lp, he, rfl⟩ | ⟨cp, target, he, ha, hr, rfl⟩)
    · exact ⟨_, he, by simp [Effect.staticPorts]⟩
    · exact ⟨_, he, by simp [Effect.staticPorts, ha, hr]⟩

/-- **Every hash port has one kind**: a lookup or an aligned port, fixed by the program. -/
theorem hashPorts_kinds (r : CompiledSemRegion) (p : Port) :
    p ∈ r.hashPorts ↔ p ∈ r.lookupHashPorts ∨ p ∈ r.alignedPorts := by
  simp only [CompiledSemRegion.hashPorts, CompiledSemRegion.lookupHashPorts, CompiledSemRegion.alignedPorts,
    List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | hash en ins outs => exact Or.inl ⟨_, he, by simpa [Effect.lookupHashPorts, Effect.hashPorts] using hp⟩
    | hashAl ins outs => exact Or.inr ⟨_, he, by simpa [Effect.alignedPorts, Effect.hashPorts] using hp⟩
    | _ => simp [Effect.hashPorts] at hp
  · rintro (⟨e, he, hp⟩ | ⟨e, he, hp⟩)
    · refine ⟨e, he, ?_⟩
      cases e <;> simp_all [Effect.lookupHashPorts, Effect.hashPorts]
    · refine ⟨e, he, ?_⟩
      cases e <;> simp_all [Effect.alignedPorts, Effect.hashPorts]

theorem mem_execPorts {r : CompiledSemRegion} {p : Port} :
    p ∈ r.execPorts ↔ (∃ cp, Effect.call cp ∈ r.effects ∧ p = ⟨cp.en, none, cp.vals⟩) ∨
      ∃ lp, Effect.look lp ∈ r.effects ∧ p = ⟨lp.en, none, lp.portVals⟩ := by
  simp only [CompiledSemRegion.execPorts, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e <;> simp [Effect.execPorts] at hp
    · subst hp; exact Or.inl ⟨_, he, rfl⟩
    · subst hp; exact Or.inr ⟨_, he, rfl⟩
  · rintro (⟨cp, he, rfl⟩ | ⟨lp, he, rfl⟩)
    · exact ⟨_, he, by simp [Effect.execPorts]⟩
    · exact ⟨_, he, by simp [Effect.execPorts]⟩

theorem mem_arenaPorts {r : CompiledSemRegion} {p : Port} :
    p ∈ r.arenaPorts ↔
      (∃ en a f s, Effect.read en a f s ∈ r.effects ∧ p = ⟨en, some a, [f, s]⟩) ∨
      (∃ en ptr cells c, Effect.alloc en ptr cells ∈ r.effects ∧ c ∈ cells ∧
        p = ⟨en, some c.1, [c.2.1, c.2.2]⟩) := by
  simp only [CompiledSemRegion.arenaPorts, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | read en a f s => simp [Effect.arenaPorts] at hp; subst hp; exact Or.inl ⟨_, _, _, _, he, rfl⟩
    | alloc en ptr cells =>
      simp only [Effect.arenaPorts, List.mem_map] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      exact Or.inr ⟨_, _, _, _, he, hc, rfl⟩
    | call _ => simp [Effect.arenaPorts] at hp
    | hash _ _ _ => simp [Effect.arenaPorts] at hp
    | mul _ _ _ _ => simp [Effect.arenaPorts] at hp
    | field _ _ => simp [Effect.arenaPorts] at hp
    | hashAl _ _ => simp [Effect.arenaPorts] at hp
    | look _ => simp [Effect.arenaPorts] at hp
    | tread _ => simp [Effect.arenaPorts] at hp
    | block _ _ _ => simp [Effect.arenaPorts] at hp
    | twistRd _ _ _ _ => simp [Effect.arenaPorts] at hp
    | twistWr _ _ => simp [Effect.arenaPorts] at hp
  · rintro (⟨en, a, f, s, he, rfl⟩ | ⟨en, ptr, cells, c, he, hc, rfl⟩)
    · exact ⟨_, he, by simp [Effect.arenaPorts]⟩
    · exact ⟨_, he, by simp only [Effect.arenaPorts, List.mem_map]; exact ⟨c, hc, rfl⟩⟩

theorem mem_hashPorts {r : CompiledSemRegion} {p : Port} :
    p ∈ r.hashPorts ↔ (∃ en ins outs, Effect.hash en ins outs ∈ r.effects ∧ p = ⟨en, none, ins ++ outs⟩) ∨
      (∃ ins outs, Effect.hashAl ins outs ∈ r.effects ∧ p = ⟨wEn, none, ins ++ outs⟩) := by
  simp only [CompiledSemRegion.hashPorts, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | hash en ins outs => simp [Effect.hashPorts] at hp; subst hp; exact Or.inl ⟨_, _, _, he, rfl⟩
    | hashAl ins outs => simp [Effect.hashPorts] at hp; subst hp; exact Or.inr ⟨_, _, he, rfl⟩
    | _ => simp [Effect.hashPorts] at hp
  · rintro (⟨en, ins, outs, he, rfl⟩ | ⟨ins, outs, he, rfl⟩)
    · exact ⟨_, he, by simp [Effect.hashPorts]⟩
    · exact ⟨_, he, by simp [Effect.hashPorts]⟩

/-! ### Gates: the rows whose word is a function of two forms -/

/-- A row that commits one word from two forms: their AND, OR, the borrow scan of their difference,
their sum or their difference. -/
inductive Gate where
  | and | or | bor | add | sub
  deriving DecidableEq, Repr

namespace Gate

def row : Gate → WordLin → WordLin → Nat → WordAndRow
  | .and, a, b, d => ⟨a, b, WordLin.word d⟩
  | .or, a, b, d => ⟨a.notC, b.notC, (WordLin.word d).notC⟩
  | .bor, a, b, d => borrowRow a b d
  | .add, a, b, d => add64Row a b d false
  | .sub, a, b, d => add64Row a b.notC d true

/-- What the committed word is. -/
def Holds : Gate → BitVec 64 → BitVec 64 → BitVec 64 → Prop
  | .and, a, b, c => c = a &&& b
  | .or, a, b, c => c = a ||| b
  | .bor, a, b, c => Borrow64Eq a b c
  | .add, a, b, c => c = a + b
  | .sub, a, b, c => c = a - b

/-- The operands an addition's row takes: unshifted words. -/
def Takes : Gate → WordLin → WordLin → Prop
  | .add, a, b | .sub, a, b => a.AllId ∧ b.AllId
  | _, _, _ => True

def comm : Gate → Bool
  | .and | .or | .add => true
  | _ => false

theorem holds_comm {g : Gate} (h : g.comm = true) {a b c : BitVec 64} (hc : g.Holds a b c) : g.Holds b a c := by
  cases g <;> simp only [comm, Bool.false_eq_true] at h
  · exact hc.trans (BitVec.and_comm _ _)
  · exact hc.trans (BitVec.or_comm _ _)
  · exact hc.trans (BitVec.add_comm _ _)

theorem or_of_not {x a b : BitVec 64} (h : ~~~a &&& ~~~b = ~~~x) : x = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, hi, decide_true, Bool.true_and] at this ⊢
  revert this
  cases x.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> decide

theorem row_sound {g : Gate} {a b : WordLin} (ht : g.Takes a b) {d : Nat} {w : Nat → BitVec 64}
    (h : (g.row a b d).Sat w) : g.Holds (a.eval w) (b.eval w) (w d) := by
  cases g
  · have := (WordAndRow.sat_iff _ w).mp h
    simpa [Holds, row] using this.symm
  · have := (WordAndRow.sat_iff _ w).mp h
    simp only [row, WordLin.eval_notC, WordLin.eval_word] at this
    exact or_of_not this
  · exact borrowRow_sat h
  · exact add64Row_false_sound ht.1 ht.2 d w h
  · exact sub64Row_sound ht.1 ht.2 d w h

end Gate

/-- Bit 0 of a mask form, as a word that is `0` or `1`. -/
def lowBit (l : WordLin) : WordLin := (l.andC? 1#64).getD WordLin.zero

theorem lowBit_eval {l : WordLin} (h : l.isMask = true) (w : Nat → BitVec 64) :
    (lowBit l).eval w = l.eval w &&& 1#64 := by
  have hs : ∀ ts : List (Nat × ShiftOp), (∀ t ∈ ts, t.2 = .sar 63) → ∃ r, mapOps? (ShiftOp.andC? 1#64) ts = some r := by
    intro ts
    induction ts with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons t ts ih =>
      intro ht
      obtain ⟨r, hr⟩ := ih fun u hu => ht u (List.mem_cons_of_mem _ hu)
      exact ⟨(t.1, .srl 63) :: r, by simp [mapOps?, hr, ht t List.mem_cons_self, ShiftOp.andC?]⟩
  obtain ⟨r, hr⟩ := hs _ (isMask_parts h).2
  have he : l.andC? 1#64 = some ⟨l.constWord &&& 1#64, r⟩ := by
    unfold WordLin.andC?
    rw [ite_eq_right (by decide), ite_eq_right (by decide), hr]; rfl
  rw [lowBit, he]
  exact WordLin.andC?_eval he w

/-- `ok` and the test of `a` in one word: the OR-scan of `a` started at `~ok`. Its bit 63 is set when
`ok` is clear or `a` is not zero, so `~sar 63` of it is the next `ok` of a lane that stops at `a ≠ 0`. -/
def stopRow (ok a : WordLin) (c : Nat) : WordAndRow :=
  let s := (WordLin.shift c (.sll 1)).xorC (lowBit ok.notC)
  ⟨a, a.xorC s, s.xorC (WordLin.word c)⟩

theorem stopRow_sat {ok a : WordLin} (hm : ok.isMask = true) {c : Nat} {w : Nat → BitVec 64}
    (h : (stopRow ok a c).Sat w) :
    ((WordLin.shift c (.sar 63)).notC).eval w = if a.eval w = 0#64 then ok.eval w else 0#64 := by
  have hO := isMask_eval hm w
  have h' : a.eval w &&& (a.eval w ^^^ ((w c <<< 1) ^^^ (~~~(ok.eval w) &&& 1#64))) =
      ((w c <<< 1) ^^^ (~~~(ok.eval w) &&& 1#64)) ^^^ w c := by
    have := (WordAndRow.sat_iff _ w).mp h
    simpa only [stopRow, WordLin.eval_xorC, WordLin.eval_shift, eval_sll1, WordLin.eval_word,
      lowBit_eval (isMask_notC hm), WordLin.eval_notC] using this
  rw [WordLin.eval_notC, WordLin.eval_shift, eval_sar63]
  generalize a.eval w = x at h' ⊢
  generalize ok.eval w = o at h' hO ⊢
  generalize w c = y at h' ⊢
  have h1 : ∀ i, (1#64 : BitVec 64).getLsbD i = decide (i = 0) := fun i => by simp [BitVec.getLsbD_one]
  have hb : ∀ i, i < 64 → y.getLsbD i = (x.getLsbD i || (if i = 0 then !o.getLsbD 0 else y.getLsbD (i - 1))) := by
    intro i hi
    have := congrArg (fun v => v.getLsbD i) h'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, h1, hi,
      decide_true, Bool.true_and] at this
    by_cases h0 : i = 0
    · subst h0
      revert this
      simp only [Nat.lt_one_iff, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte, Bool.and_true]
      cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> cases o.getLsbD 0 <;> decide
    · revert this
      simp only [Nat.lt_one_iff, h0, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.and_false, Bool.xor_false]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases y.getLsbD (i - 1) <;> decide
  have sar : ∀ v : BitVec 64, v.getLsbD 63 = true → v.sshiftRight 63 = BitVec.allOnes 64 := by
    intro v hv; rw [sar63_eq_mask, hv]; rfl
  have sar' : ∀ v : BitVec 64, v.getLsbD 63 = false → v.sshiftRight 63 = 0#64 := by
    intro v hv; rw [sar63_eq_mask, hv]; rfl
  have up : ∀ i j, i ≤ j → j < 64 → y.getLsbD i = true → y.getLsbD j = true := by
    intro i j hij
    induction hij with
    | refl => exact fun _ h => h
    | step hle ih =>
      rename_i m
      intro hj hi
      rw [hb _ hj, ite_eq_right (by omega), Nat.succ_sub_one, ih (by omega) hi, Bool.or_true]
  by_cases hx : x = 0#64
  · rw [ite_eq_left hx]
    subst hx
    have all : ∀ i, i < 64 → y.getLsbD i = !o.getLsbD 0 := by
      intro i
      induction i with
      | zero => intro h; rw [hb 0 h]; simp
      | succ k ih => intro h; rw [hb _ h, ite_eq_right (by omega), Nat.add_sub_cancel, ih (by omega)]; simp
    rcases hO with rfl | rfl
    · rw [sar y (by rw [all 63 (by omega)]; decide)]; decide
    · rw [sar' y (by rw [all 63 (by omega)]; decide)]; decide
  · rw [ite_eq_right hx]
    obtain ⟨i, hi, hxi⟩ : ∃ i, i < 64 ∧ x.getLsbD i = true := by
      apply Classical.byContradiction
      intro hn
      apply hx
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_zero]
      cases hxi : x.getLsbD i with
      | false => rfl
      | true => exact absurd ⟨i, hi, hxi⟩ hn
    rw [sar y (up i 63 (by omega) (by omega) (by rw [hb i hi, hxi, Bool.true_or]))]
    decide

namespace SemReg

structure RSt where
  next : Nat
  rows : List WordAndRow
  muls : List IntMul64Row
  env : List WordLin
  mat : List (WordLin × Nat)
  /-- The gates committed so far, by their operands. -/
  memo : List (Gate × WordLin × WordLin × Nat)
  ok : WordLin
  /-- The XOR of the calls' statuses and the preamble's out-of-fuel bit. -/
  status : WordLin
  /-- The mask of "a trap has run": the XOR of `ok` before and after each trap. -/
  trapped : WordLin
  fuel : WordLin
  effects : List Effect

/-- The status at an assignment: the calls' and the preamble's, and `2` once a trap has run. -/
def RSt.statusV (st : RSt) (w : Nat → BitVec 64) : BitVec 64 := st.status.eval w ^^^ (st.trapped.eval w &&& 2#64)

/-- The invariant of the compiler. -/
def Inv (cost : Nat) (st : RSt) : Prop :=
  st.ok.isMask = true ∧ st.trapped.isMask = true ∧
  ∀ w, RowsSat st.rows w →
    (IsMaskV (w wEn) ∧
      (w wFuelScan).sshiftRight 63 = (if (w wFuelIn).toNat < cost then BitVec.allOnes 64 else 0#64)) ∧
    (∀ m ∈ st.mat, w m.2 = m.1.eval w) ∧
    (∀ e ∈ st.memo, e.1.Holds (e.2.1.eval w) (e.2.2.1.eval w) (w e.2.2.2)) ∧
    (st.ok.eval w = BitVec.allOnes 64 ↔ (w wEn = BitVec.allOnes 64 ∧ st.statusV w = 0#64)) ∧
    ((st.ok.eval w = BitVec.allOnes 64 → (w wFuelScan).sshiftRight 63 = 0#64) ∧
      (CallsReturn w st.effects → (w wFuelScan).sshiftRight 63 = 0#64 →
        (st.fuel.eval w).toNat < (w wFuelIn).toNat)) ∧
    (∀ e ∈ st.effects, EffOk w e ∧ (CallsReturn w st.effects → FuelAfter w (st.fuel.eval w) e))

variable {cost : Nat}

/-- `s'` only adds rows and keeps everything the invariant speaks of. -/
structure Grow (s s' : RSt) : Prop where
  rows : ∀ r ∈ s.rows, r ∈ s'.rows
  mat : ∀ m ∈ s.mat, m ∈ s'.mat
  memo : ∀ e ∈ s.memo, e ∈ s'.memo
  ok : s'.ok = s.ok
  status : s'.status = s.status
  trapped : s'.trapped = s.trapped
  fuel : s'.fuel = s.fuel
  effects : s'.effects = s.effects

theorem Grow.refl (s : RSt) : Grow s s := ⟨fun _ h => h, fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩

theorem Grow.trans {a b c : RSt} (h1 : Grow a b) (h2 : Grow b c) : Grow a c :=
  ⟨fun r h => h2.rows r (h1.rows r h), fun m h => h2.mat m (h1.mat m h), fun e h => h2.memo e (h1.memo e h),
   h2.ok.trans h1.ok, h2.status.trans h1.status, h2.trapped.trans h1.trapped, h2.fuel.trans h1.fuel, h2.effects.trans h1.effects⟩

theorem RowsSat.mono {s s' : RSt} (h : Grow s s') {w : Nat → BitVec 64} (hw : RowsSat s'.rows w) :
    RowsSat s.rows w := fun r hr => hw r (h.rows r hr)

/-- Adding rows, words and values (and nothing the invariant speaks of) keeps it. -/
theorem inv_of_rows {s s' : RSt} (hinv : Inv cost s) (hr : ∀ r ∈ s.rows, r ∈ s'.rows) (hmat : s'.mat = s.mat)
    (hmemo : s'.memo = s.memo) (hok : s'.ok = s.ok) (hst : s'.status = s.status) (htr : s'.trapped = s.trapped)
    (hf : s'.fuel = s.fuel) (he : s'.effects = s.effects) : Inv cost s' := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨hok ▸ h1, htr ▸ h2, fun w hw => ?_⟩
  unfold RSt.statusV
  rw [hmat, hmemo, hok, hst, htr, hf, he]
  exact h3 w (fun r hrr => hw r (hr r hrr))

def alloc (st : RSt) : Nat × RSt := (st.next, { st with next := st.next + 1 })

def pushRows (rs : List WordAndRow) (st : RSt) : RSt := { st with rows := rs ++ st.rows }

def pushVal (l : WordLin) (st : RSt) : RSt := { st with env := st.env ++ [l] }

def val (st : RSt) (i : Nat) : WordLin := st.env.getD i WordLin.zero

/-- The word index of a bare unshifted word. -/
def bareWord? (l : WordLin) : Option Nat :=
  match l with
  | ⟨c, [(i, .id)]⟩ => if c = 0#64 then some i else none
  | _ => none

theorem bareWord?_eval {l : WordLin} {i : Nat} (h : bareWord? l = some i) (w : Nat → BitVec 64) :
    w i = l.eval w := by
  unfold bareWord? at h
  split at h
  · rename_i c j
    split at h
    · rename_i hc
      cases h; subst hc
      simp [WordLin.eval, ShiftOp.eval]
    · cases h
  · cases h

/-- A fresh word pinned to `l`, remembered. -/
def addMat (l : WordLin) (st : RSt) : Nat × RSt :=
  (st.next, { st with next := st.next + 1, rows := WordAndRow.eqLin (WordLin.word st.next) l :: st.rows,
                      mat := (l, st.next) :: st.mat })

theorem addMat_spec (l : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (addMat l st).2 ∧ Grow st (addMat l st).2 ∧
    ∀ w, RowsSat (addMat l st).2.rows w → w (addMat l st).1 = l.eval w := by
  obtain ⟨h1, h2, h3⟩ := hinv
  have hg : Grow st (addMat l st).2 :=
    ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h,
      rfl, rfl, rfl, rfl, rfl⟩
  have hrow : ∀ w, RowsSat (addMat l st).2.rows w → w (addMat l st).1 = l.eval w := by
    intro w hw
    have := (WordAndRow.sat_eqLin_iff _ _ w).mp (hw _ List.mem_cons_self)
    simpa [addMat] using this
  refine ⟨⟨h1, h2, fun w hw => ?_⟩, hg, hrow⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 w (fun r hr => hw r (List.mem_cons_of_mem _ hr))
  refine ⟨a1, ?_, a3, a4, a5, a6⟩
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm'
  · exact hrow w hw
  · exact a2 m hm'

/-- A committed word equal to `l`: `l` itself when it is one word, else memoized. -/
def materialize (l : WordLin) (st : RSt) : Nat × RSt :=
  match bareWord? l with
  | some i => (i, st)
  | none =>
    match st.mat.find? (fun m => m.1 == l) with
    | some m => (m.2, st)
    | none => addMat l st

theorem materialize_spec (l : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (materialize l st).2 ∧ Grow st (materialize l st).2 ∧
    ∀ w, RowsSat (materialize l st).2.rows w → w (materialize l st).1 = l.eval w := by
  unfold materialize
  split
  · rename_i i hb
    exact ⟨hinv, Grow.refl _, fun w _ => bareWord?_eval hb w⟩
  · split
    · rename_i m hm
      have hmem := List.mem_of_find?_eq_some hm
      have hm1 : m.1 = l := by have := List.find?_some hm; simpa using this
      refine ⟨hinv, Grow.refl _, fun w hw => ?_⟩
      rw [← hm1]
      exact (hinv.2.2 w hw).2.1 m hmem
    · exact addMat_spec l st hinv

/-- A condition as a mask: a mask form is kept, and a constant becomes the mask of its bit 0. Otherwise
the bit is moved to bit 63 (`WordLin.topForm?`), where `sar 63` spreads it: for free when every term
has it there already (`srl 63` of a scan), else for one word, which `materialize` remembers. -/
def asMask (c : WordLin) (st : RSt) : WordLin × RSt :=
  if c.isMask then (c, st)
  else
    let k := WordLin.const (if c.constWord.getLsbD 0 then BitVec.allOnes 64 else 0#64)
    match c.topForm? with
    | some t =>
      if t.allIdB then ((spread t).xorC k, st)
      else
        let r := materialize t st
        ((WordLin.shift r.1 (.sar 63)).xorC k, r.2)
    | none =>
      let r := materialize c st
      let t := materialize (WordLin.shift r.1 (.sll 63)) r.2
      (WordLin.shift t.1 (.sar 63), t.2)

theorem isMask_bitC (b : Bool) : (WordLin.const (if b then BitVec.allOnes 64 else 0#64)).isMask = true := by
  cases b <;> decide

theorem asMask_spec (c : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (asMask c st).2 ∧ Grow st (asMask c st).2 ∧ (asMask c st).1.isMask = true := by
  unfold asMask
  split
  · rename_i h; exact ⟨hinv, Grow.refl _, h⟩
  · dsimp only
    split
    · split
      · exact ⟨hinv, Grow.refl _, isMask_xorC (isMask_spread _) (isMask_bitC _)⟩
      · obtain ⟨h1, h2, _⟩ := materialize_spec _ st hinv
        exact ⟨h1, h2, isMask_xorC (isMask_sar _) (isMask_bitC _)⟩
    · obtain ⟨h1, h2, _⟩ := materialize_spec c st hinv
      obtain ⟨h3, h4, _⟩ := materialize_spec (WordLin.shift (materialize c st).1 (.sll 63)) _ h1
      exact ⟨h3, h2.trans h4, isMask_sar _⟩

/-- **The mask is the condition's bit 0, spread.** -/
theorem asMask_eval (c : WordLin) (st : RSt) (hinv : Inv cost st) (w : Nat → BitVec 64)
    (hr : RowsSat (asMask c st).2.rows w) :
    (asMask c st).1.eval w = if (c.eval w).getLsbD 0 then BitVec.allOnes 64 else 0#64 := by
  unfold asMask at hr ⊢
  split at hr
  · rename_i h
    rw [ite_eq_left h]
    rcases isMask_eval h w with e | e <;> rw [e] <;> decide
  · rename_i h
    rw [ite_eq_right h]
    dsimp only at hr ⊢
    have fin : ∀ (t : WordLin) (v : BitVec 64), c.topForm? = some t → v.getLsbD 63 = (t.eval w).getLsbD 63 →
        v.sshiftRight 63 ^^^ (if c.constWord.getLsbD 0 then BitVec.allOnes 64 else 0#64) =
          if (c.eval w).getLsbD 0 then BitVec.allOnes 64 else 0#64 := by
      intro t v ht hv
      rw [← WordLin.topForm?_eval ht w, sar63_eq_mask, hv]
      cases c.constWord.getLsbD 0 <;> cases (t.eval w).getLsbD 63 <;> decide
    split at hr
    · rename_i t ht
      split at hr
      · rename_i hid
        simp only [hid, ↓reduceIte]
        rw [WordLin.eval_xorC, WordLin.eval_const, spread_eval hid]
        exact fin t _ ht rfl
      · rename_i hid
        simp only [hid, ↓reduceIte, Bool.false_eq_true]
        rw [WordLin.eval_xorC, WordLin.eval_const, WordLin.eval_shift, eval_sar63]
        exact fin t _ ht (by rw [(materialize_spec t st hinv).2.2 w hr])
    · rename_i ht
      simp only
      obtain ⟨h1, _, h2⟩ := materialize_spec c st hinv
      obtain ⟨_, h4, h5⟩ := materialize_spec (WordLin.shift (materialize c st).1 (.sll 63)) _ h1
      rw [WordLin.eval_shift, eval_sar63, h5 w hr, WordLin.eval_shift, eval_sll63, h2 w (RowsSat.mono h4 hr),
        sar63_eq_mask, BitVec.getLsbD_shiftLeft]
      simp

/-- An operand of an addition: unshifted words only (`add64Row` shifts it). -/
def asId (l : WordLin) (st : RSt) : WordLin × RSt :=
  if l.allIdB then (l, st) else (WordLin.word (materialize l st).1, (materialize l st).2)

theorem asId_spec (l : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (asId l st).2 ∧ Grow st (asId l st).2 ∧ (asId l st).1.AllId := by
  unfold asId
  split
  · rename_i h; exact ⟨hinv, Grow.refl _, allIdB_allId h⟩
  · obtain ⟨h1, h2, _⟩ := materialize_spec l st hinv
    exact ⟨h1, h2, WordLin.allId_word _⟩

def matList : List WordLin → RSt → List Nat × RSt
  | [], st => ([], st)
  | l :: ls, st =>
    let r := materialize l st
    let rs := matList ls r.2
    (r.1 :: rs.1, rs.2)

theorem matList_spec : ∀ (ls : List WordLin) (st : RSt), Inv cost st →
    Inv cost (matList ls st).2 ∧ Grow st (matList ls st).2
  | [], st, h => ⟨h, Grow.refl _⟩
  | l :: ls, st, h => by
    obtain ⟨h1, h2, _⟩ := materialize_spec l st h
    obtain ⟨h3, h4⟩ := matList_spec ls _ h1
    exact ⟨h3, h2.trans h4⟩

def findGate (memo : List (Gate × WordLin × WordLin × Nat)) (g : Gate) (a b : WordLin) : Option Nat :=
  (memo.find? fun e => e.1 == g && e.2.1 == a && e.2.2.1 == b).map (·.2.2.2)

/-- The word that already holds gate `g` of `a` and `b`, in either order when the gate commutes. -/
def seen (memo : List (Gate × WordLin × WordLin × Nat)) (g : Gate) (a b : WordLin) : Option Nat :=
  match findGate memo g a b with
  | some n => some n
  | none => if g.comm then findGate memo g b a else none

/-- The word of gate `g` of `a` and `b`: the one committed before for the same operands, else a fresh
word and its row. -/
def gate (g : Gate) (a b : WordLin) (st : RSt) : Nat × RSt :=
  match seen st.memo g a b with
  | some n => (n, st)
  | none => (st.next, { st with next := st.next + 1, rows := g.row a b st.next :: st.rows,
                                memo := (g, a, b, st.next) :: st.memo })

theorem findGate_mem {memo : List (Gate × WordLin × WordLin × Nat)} {g : Gate} {a b : WordLin} {n : Nat}
    (h : findGate memo g a b = some n) : (g, a, b, n) ∈ memo := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨g', a', b', n'⟩ := e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact hm

theorem gate_spec (g : Gate) (a b : WordLin) (ht : g.Takes a b) (st : RSt) (hinv : Inv cost st) :
    Inv cost (gate g a b st).2 ∧ Grow st (gate g a b st).2 ∧
      ∀ w, RowsSat (gate g a b st).2.rows w → g.Holds (a.eval w) (b.eval w) (w (gate g a b st).1) := by
  unfold gate
  split
  · rename_i n hn
    refine ⟨hinv, Grow.refl _, fun w hw => ?_⟩
    unfold seen at hn
    split at hn
    · rename_i hf; cases hn
      exact (hinv.2.2 w hw).2.2.1 _ (findGate_mem hf)
    · split at hn
      · rename_i hc
        exact Gate.holds_comm hc ((hinv.2.2 w hw).2.2.1 _ (findGate_mem hn))
      · cases hn
  · have hrow : ∀ w, RowsSat (g.row a b st.next :: st.rows) w → g.Holds (a.eval w) (b.eval w) (w st.next) :=
      fun w hw => Gate.row_sound ht (hw _ List.mem_cons_self)
    refine ⟨⟨hinv.1, hinv.2.1, fun w hw => ?_⟩, ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h,
      fun _ h => List.mem_cons_of_mem _ h, rfl, rfl, rfl, rfl, rfl⟩, hrow⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hinv.2.2 w (fun r hr => hw r (List.mem_cons_of_mem _ hr))
    refine ⟨a1, a2, ?_, a4, a5, a6⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hrow w hw
    · exact a3 e he'

/-- The enable of an effect under condition `c`: the AND of `ok` and `c` (a gate, so one word per
distinct `(ok, c)`), or the materialized `ok` itself when `c` is true. Returns the word and its mask
form. -/
def enable (c : WordLin) (st : RSt) : (Nat × WordLin) × RSt :=
  let r1 := asMask c st
  let m := r1.1
  let s1 := r1.2
  if m = WordLin.const (BitVec.allOnes 64) then
    let r2 := materialize s1.ok s1
    ((r2.1, s1.ok), r2.2)
  else
    let r2 := gate .and s1.ok m s1
    ((r2.1, WordLin.shift r2.1 (.sar 63)), r2.2)

/-- What an enable gives: its mask form, the word equal to it, and that it is set only when `ok` is. -/
def EnFact (st : RSt) (en : Nat) (enL : WordLin) (s' : RSt) : Prop :=
  enL.isMask = true ∧ ∀ w, RowsSat s'.rows w →
    w en = enL.eval w ∧ (enL.eval w = BitVec.allOnes 64 → st.ok.eval w = BitVec.allOnes 64)

theorem enable_spec (c : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (enable c st).2 ∧ Grow st (enable c st).2 ∧
      EnFact st (enable c st).1.1 (enable c st).1.2 (enable c st).2 := by
  obtain ⟨hi1, hg1, hm1⟩ := asMask_spec c st hinv
  unfold enable
  generalize asMask c st = r1 at hi1 hg1 hm1 ⊢
  obtain ⟨m, s1⟩ := r1
  simp only at hi1 hg1 hm1 ⊢
  have hok : s1.ok = st.ok := hg1.ok
  split
  · obtain ⟨h1, h2, h3⟩ := materialize_spec s1.ok s1 hi1
    refine ⟨h1, hg1.trans h2, hi1.1, fun w hw => ⟨h3 w hw, fun h => by rw [← hok]; exact h⟩⟩
  · obtain ⟨h1, h2, h3⟩ := gate_spec .and s1.ok m trivial s1 hi1
    refine ⟨h1, hg1.trans h2, isMask_sar _, fun w hw => ?_⟩
    have he3 : w (gate .and s1.ok m s1).1 = s1.ok.eval w &&& m.eval w := h3 w hw
    have hmo : IsMaskV (s1.ok.eval w) := isMask_eval hi1.1 w
    have hmask : IsMaskV (w (gate .and s1.ok m s1).1) := he3 ▸ isMaskV_and hmo (isMask_eval hm1 w)
    simp only [WordLin.eval_shift, eval_sar63, sar63_of_mask hmask, true_and]
    intro h
    rw [← hok]
    rw [he3] at h
    rcases hmo with h0 | h0
    · rw [h0, BitVec.zero_and] at h; exact absurd h (by decide)
    · exact h0

/-- An enable is a mask word set only in an enabled lane. -/
theorem enOk_of {st s' : RSt} {en : Nat} {enL : WordLin} (hinv : Inv cost st) (hf : EnFact st en enL s')
    (hg : Grow st s') {w : Nat → BitVec 64} (hw : RowsSat s'.rows w) : EnOk w en := by
  obtain ⟨hm, hfw⟩ := hf
  obtain ⟨hen, hsub⟩ := hfw w hw
  refine ⟨hen ▸ isMask_eval hm w, fun h => ?_⟩
  rw [hen] at h
  exact ((hinv.2.2 w (RowsSat.mono hg hw)).2.2.2.1.mp (hsub h)).1

theorem en_zero {st s' s'' : RSt} {en : Nat} {enL : WordLin} (hf : EnFact st en enL s') (hg : Grow s' s'')
    {w : Nat → BitVec 64} (hw : RowsSat s''.rows w) (h0 : w en = 0#64) : enL.eval w = 0#64 := by
  rw [← (hf.2 w (RowsSat.mono hg hw)).1]; exact h0

theorem inv_pushVal {s : RSt} (l : WordLin) (h : Inv cost s) : Inv cost (pushVal l s) :=
  inv_of_rows h (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl

theorem inv_plain {s : RSt} (h : Inv cost s) (rs : List WordAndRow) (n : Nat) (muls : List IntMul64Row) :
    Inv cost { s with next := n, rows := rs ++ s.rows, muls := muls } :=
  inv_of_rows h (fun _ h => List.mem_append_right _ h) rfl rfl rfl rfl rfl rfl rfl

theorem inv_effect {s : RSt} (hinv : Inv cost s) (rs : List WordAndRow) (es : List Effect) (n : Nat)
    (muls : List IntMul64Row) (hok : ∀ w, RowsSat (rs ++ s.rows) w → ∀ e ∈ es, EffOk w e)
    (hnf : ∀ e ∈ es, ∀ w f, FuelAfter w f e) :
    Inv cost { s with next := n, rows := rs ++ s.rows, muls := muls, effects := es ++ s.effects } := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨h1, h2, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 w (fun r hr => hw r (List.mem_append_right _ hr))
  refine ⟨a1, a2, a3, a4, ⟨a5.1, fun hr => a5.2 hr.tail⟩, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact ⟨hok w hw e he, fun _ => hnf e he w _⟩
  · exact ⟨(a6 e he).1, fun hr => (a6 e he).2 hr.tail⟩

/-- `a & b`: one word, or none when one side is a constant that leaves a linear form
(`WordLin.andFuse?`: the all-ones guard of a region's top level, a comparison read as a bit, a half of
a word). -/
def opAnd (a b : WordLin) (st : RSt) : RSt :=
  match a.andFuse? b with
  | some l => pushVal l st
  | none => let r := gate .and a b st; pushVal (WordLin.word r.1) r.2

def opOr (a b : WordLin) (st : RSt) : RSt :=
  match a.notC.andFuse? b.notC with
  | some l => pushVal l.notC st
  | none => let r := gate .or a b st; pushVal (WordLin.word r.1) r.2

/-- A shift: a form when it composes with the form's own shifts (`WordLin.shiftC?`), else a shift of
the committed value. -/
def opShift (a : WordLin) (op : ShiftOp) (st : RSt) : RSt :=
  match a.shiftC? op with
  | some l => pushVal l st
  | none =>
    let r := materialize a st
    pushVal (WordLin.shift r.1 op) r.2

/-- `a + b` (`sub = false`) or `a - b` (`sub = true`): one word, or none for constants and a zero. -/
def opAdd (sub : Bool) (a b : WordLin) (st : RSt) : RSt :=
  if b = WordLin.zero then pushVal a st
  else if a.terms = [] ∧ b.terms = [] then
    pushVal (WordLin.const (if sub then a.constWord - b.constWord else a.constWord + b.constWord)) st
  else if sub = false ∧ a = WordLin.zero then pushVal b st
  else
    let r1 := asId a st
    let r2 := asId b r1.2
    let r := gate (if sub then .sub else .add) r1.1 r2.1 r2.2
    pushVal (WordLin.word r.1) r.2

/-- `a < b` (unsigned) as a mask: the borrow scan of `a - b`. -/
def opLtu (a b : WordLin) (st : RSt) : RSt :=
  let r := gate .bor a b st
  pushVal (WordLin.shift r.1 (.sar 63)) r.2

/-- `a ≠ 0` (`neg = false`) or `a = 0` (`neg = true`) as a mask: `a` itself when it is a mask, else the
OR-scan of `a`. -/
def opZero (neg : Bool) (a : WordLin) (st : RSt) : RSt :=
  if a.isMask then pushVal (if neg then a.notC else a) st
  else
    let r := gate .bor WordLin.zero a st
    let m := WordLin.shift r.1 (.sar 63)
    pushVal (if neg then m.notC else m) r.2

/-- The mask of bit 0 of `a`. -/
def opBit0 (a : WordLin) (st : RSt) : RSt :=
  let r := asMask a st
  pushVal r.1 r.2

/-- `m ? t : f`: one word, or none when `m & (t ^ f)` is a form. -/
def opMux (m t f : WordLin) (st : RSt) : RSt :=
  let r := asMask m st
  match r.1.andFuse? (t.xorC f) with
  | some l => pushVal (l.xorC f) r.2
  | none =>
    let s := r.2
    let d := s.next
    pushVal (WordLin.word d) { s with next := d + 1, rows := [muxRow r.1 t f d] ++ s.rows }

def opMul (a b : WordLin) (st : RSt) : RSt :=
  let r1 := materialize a st
  let r2 := materialize b r1.2
  let s := r2.2
  let lo := s.next
  pushVal (WordLin.word (lo + 1)) <| pushVal (WordLin.word lo)
    { s with next := lo + 2, rows := [] ++ s.rows,
             muls := ⟨WordLin.word r1.1, WordLin.word r2.1, WordLin.word lo, WordLin.word (lo + 1)⟩ :: s.muls,
             effects := [Effect.mul r1.1 r2.1 lo (lo + 1)] ++ s.effects }

def opRead (c p : WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize p r1.2
  let s := r2.2
  let n := s.next
  pushVal (WordLin.word (n + 1)) <| pushVal (WordLin.word n)
    { s with next := n + 2,
             rows := [pinRow r1.1.2 n WordLin.zero, pinRow r1.1.2 (n + 1) WordLin.zero] ++ s.rows,
             muls := s.muls,
             effects := [Effect.read r1.1.1 r2.1 n (n + 1)] ++ s.effects }

def opAlloc (c f g : WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize f r1.2
  let r3 := materialize g r2.2
  let s := r3.2
  let p := s.next
  pushVal (WordLin.word p)
    { s with next := p + 1, rows := [pinRow r1.1.2 p WordLin.zero] ++ s.rows, muls := s.muls,
             effects := [Effect.alloc r1.1.1 p [(p, r2.1, r3.1)]] ++ s.effects }

/-- A hash record: cells `p` and `p ^ 1`. -/
def opHashRead (c p : WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize p r1.2
  let r3 := materialize ((WordLin.word r2.1).xorC (WordLin.const 1#64)) r2.2
  let s := r3.2
  let n := s.next
  let enL := r1.1.2
  pushVal (WordLin.word (n + 3)) <| pushVal (WordLin.word (n + 2)) <|
  pushVal (WordLin.word (n + 1)) <| pushVal (WordLin.word n)
    { s with next := n + 4,
             rows := [pinRow enL n WordLin.zero, pinRow enL (n + 1) WordLin.zero,
                      pinRow enL (n + 2) WordLin.zero, pinRow enL (n + 3) WordLin.zero] ++ s.rows,
             muls := s.muls,
             effects := [Effect.read r1.1.1 r3.1 (n + 2) (n + 3), Effect.read r1.1.1 r2.1 n (n + 1)] ++ s.effects }

def opHashAlloc (c : WordLin) (vs : List WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := matList vs r1.2
  let s := r2.2
  let p := s.next
  let v := fun k => r2.1.getD k 0
  pushVal (WordLin.word p)
    { s with next := p + 2,
             rows := [pinRow r1.1.2 p WordLin.zero,
                      WordAndRow.eqLin (WordLin.word (p + 1)) ((WordLin.word p).xorC (WordLin.const 1#64))] ++ s.rows,
             muls := s.muls,
             effects := [Effect.alloc r1.1.1 p [(p, v 0, v 1), (p + 1, v 2, v 3)]] ++ s.effects }

def opHash (c : WordLin) (ins : List WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := matList ins r1.2
  let s := r2.2
  let n := s.next
  let outs := [n, n + 1, n + 2, n + 3]
  (outs.foldl (fun acc o => pushVal (WordLin.word o) acc) ·)
    { s with next := n + 4, rows := outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++ s.rows,
             muls := s.muls, effects := [Effect.hash r1.1.1 r2.1 outs] ++ s.effects }

/-- The state after a call's rows (see `opCall`): the reply's three words and one scan. -/
def callState (s : RSt) (en kw a0w a1w fw : Nat) (cw : List Nat) (adj : Bool) (enL : WordLin)
    (row0 : Option Nat := none) : RSt :=
  { s with next := s.next + 4,
           rows := [pinRow enL s.next WordLin.zero, pinRow enL (s.next + 1) (WordLin.word fw),
                    pinRow enL (s.next + 2) WordLin.zero,
                    stopRow s.ok (WordLin.word (s.next + 2)) (s.next + 3)] ++ s.rows,
           effects := [Effect.call ⟨en, kw, a0w, a1w, fw, s.next, s.next + 1, s.next + 2, cw, adj, row0⟩] ++ s.effects,
           ok := (WordLin.shift (s.next + 3) (.sar 63)).notC,
           status := s.status.xorC (WordLin.word (s.next + 2)),
           fuel := WordLin.word (s.next + 1) }

/-- The state after a trap's row (see `opTrap`), `m` the trap's condition: the new `ok` mask `ok & ~m`
is the word `s.next`. -/
def trapState (s : RSt) (m : WordLin) : RSt :=
  { s with next := s.next + 1,
           rows := [⟨s.ok, m.notC, WordLin.word s.next⟩] ++ s.rows,
           mat := (WordLin.shift s.next (.sar 63), s.next) :: s.mat,
           ok := WordLin.shift s.next (.sar 63),
           trapped := (s.trapped.xorC s.ok).xorC (WordLin.shift s.next (.sar 63)) }

/-- A call: three oracle words (`ret0`, `fuel_out`, `status`) pinned to `(0, fuel, 0)` when the
port is disabled, and one OR-scan of `status` started at `~ok`, whose top bit is the next `~ok`. The
running fuel becomes `fuel_out`, the status `status ^ child status`. No row compares `fuel_out` with
the fuel given: the callee's lane says it (`CallsReturn`). -/
def opCall (c k a0 a1 : WordLin) (cs : List WordLin) (adj : Bool) (st : RSt) (row0 : Option Nat := none) : RSt :=
  let r1 := enable c st
  let r2 := materialize k r1.2
  let r3 := materialize a0 r2.2
  let r4 := materialize a1 r3.2
  let rc := matList cs r4.2
  let r5 := materialize rc.2.fuel rc.2
  pushVal (WordLin.word r5.2.next) (callState r5.2 r1.1.1 r2.1 r3.1 r4.1 r5.1 rc.1 adj r1.1.2 row0)

/-- An aligned hash: the inputs committed, `nout` oracle words, no rows. -/
def opHashAl (ins : List WordLin) (nout : Nat) (st : RSt) : RSt :=
  let r := matList ins st
  let s := r.2
  let n := s.next
  let outs := (List.range nout).map (n + ·)
  { s with next := n + nout, env := s.env ++ outs.map WordLin.word, effects := [Effect.hashAl r.1 outs] ++ s.effects }

/-- Values appended to the environment. -/
def pushVals (ls : List WordLin) (st : RSt) : RSt := { st with env := st.env ++ ls }

/-- A static read by position of a lane of region `src` with `ncarry` carried inputs: the region word pinned
to `src`, `6 + ncarry` oracle words (`arg0, arg1, fuel_in, ret0, fuel_out, status, carry..`)
pinned to `0` when the read is disabled, and one borrow scan of `fuel - fuel_out` whose borrow
bit is the enable's: an enabled read names a lane that ended with more fuel than the reader has
now, a lane that ran before (`FuelAfter`). Status, fuel and `ok` are unchanged. -/
def opPeek (c : WordLin) (src : Nat) (pos : StaticAt) (ncarry : Nat) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize (WordLin.const (BitVec.ofNat 64 src)) r1.2
  let r3 := materialize r2.2.fuel r2.2
  let s := r3.2
  let n := s.next
  let outs := (List.range (6 + ncarry)).map (n + ·)
  let sc := n + (6 + ncarry)
  pushVals (outs.map WordLin.word)
    { s with next := sc + 1,
             rows := (outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++
               [borrowRow (WordLin.word r3.1) (WordLin.word (n + 4)) sc,
                WordAndRow.eqLin (WordLin.shift sc (.srl 63)) (WordLin.shift r1.1.1 (.srl 63))]) ++ s.rows,
             muls := s.muls,
             effects := [Effect.look ⟨r1.1.1, src, r2.1, outs, pos, false⟩] ++ s.effects }

/-- A keyed static read of the lane of region `src` that ran on `(a0, a1)` and the carried inputs
`cs`: the region word pinned to `src`; the reader's own words of `a0`, `a1` and `cs` in the port,
where the record holds `arg0`, `arg1` and its carried inputs; four oracle words
(`fuel_in, ret0, fuel_out, status`) pinned to `0` when the read is disabled; and `opPeek`'s
borrow scan of `fuel - fuel_out`. No row compares an input: the static link holds the port to
the record at `pos`, so a lane on other inputs there fails the link. Status, fuel and `ok` are
unchanged. -/
def opLook (c : WordLin) (src : Nat) (pos : StaticAt) (a0 a1 : WordLin) (cs : List WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize (WordLin.const (BitVec.ofNat 64 src)) r1.2
  let r3 := materialize a0 r2.2
  let r4 := materialize a1 r3.2
  let rc := matList cs r4.2
  let r5 := materialize rc.2.fuel rc.2
  let s := r5.2
  let n := s.next
  pushVals [WordLin.word n, WordLin.word (n + 1), WordLin.word (n + 2), WordLin.word (n + 3)]
    { s with next := n + 5,
             rows := [pinRow r1.1.2 n WordLin.zero, pinRow r1.1.2 (n + 1) WordLin.zero,
                      pinRow r1.1.2 (n + 2) WordLin.zero, pinRow r1.1.2 (n + 3) WordLin.zero,
                      borrowRow (WordLin.word r5.1) (WordLin.word (n + 2)) (n + 4),
                      WordAndRow.eqLin (WordLin.shift (n + 4) (.srl 63)) (WordLin.shift r1.1.1 (.srl 63))] ++ s.rows,
             muls := s.muls,
             effects := [Effect.look ⟨r1.1.1, src, r2.1, [r3.1, r4.1, n, n + 1, n + 2, n + 3] ++ rc.1, pos, true⟩] ++
               s.effects }

/-- A public table read: the key committed (its word is the port's second), `n` oracle words
pinned to `0` when the read is disabled. No fuel scan: the reply is a constant of the program, not
a lane's record, so it needs no derivation. Status, fuel and `ok` are unchanged. -/
def opTread (c key : WordLin) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize key r1.2
  let s := r2.2
  let m := s.next
  let outs := (List.range n).map (m + ·)
  pushVals (outs.map WordLin.word)
    { s with next := m + n,
             rows := outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++ s.rows,
             muls := s.muls,
             effects := [Effect.tread ⟨r1.1.1, r2.1, outs, tbl, pos⟩] ++ s.effects }

/-- A trap: status `2` and ok cleared when enabled. One word. -/
def opTrap (c : WordLin) (st : RSt) : RSt :=
  let r1 := asMask c st
  trapState r1.2 r1.1

/-- A trap when `a` is not zero: the test and the next `ok` in one word (`stopRow`). -/
def opTrapNz (a : WordLin) (st : RSt) : RSt :=
  let ok := (WordLin.shift st.next (.sar 63)).notC
  { st with next := st.next + 1, rows := [stopRow st.ok a st.next] ++ st.rows, ok := ok,
            trapped := (st.trapped.xorC st.ok).xorC ok }

/-! ### Memory accesses (`SOp.twistRd`, `SOp.twistWr`)

An access of a port is a cell of four words of the lane (`twInc`, `twOh`, `twRv`, `twT`). The read
commits the gated address `T`: its low 63 bits are the address word under the enable, and bit 63
is the null flag `!en`. The write commits the increment `inc = en & (rv ^ v)`, with `en` read off
the null flag. The stored indicators `twOh` are an oracle no row names: the Twist argument on the
lanes' cells holds them to the digits of `T` (its mirror test and its link). -/

theorem eval_srl1 (v : BitVec 64) : (ShiftOp.srl 1).eval v = v >>> 1 := rfl

theorem shiftOp_sll63_xor (a b : BitVec 64) :
    (ShiftOp.sll 63).eval (a ^^^ b) = (ShiftOp.sll 63).eval a ^^^ (ShiftOp.sll 63).eval b := by
  change (a ^^^ b) <<< 63 = (a <<< 63) ^^^ (b <<< 63)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 63 <;> simp [h1]

/-- The null flag of an access whose enable word is `en`: `(~en) << 63`. -/
def twNull (en : Nat) : WordLin := shiftLinId (WordLin.word en).notC (.sll 63)

theorem twNull_eval (en : Nat) (w : Nat → BitVec 64) : (twNull en).eval w = (~~~(w en)) <<< 63 := by
  unfold twNull
  rw [shiftLinId_eval shiftOp_sll63_xor (WordLin.allId_notC (WordLin.allId_word en)), WordLin.eval_notC,
    WordLin.eval_word, eval_sll63]

/-- The read of the access at `cell` under condition `c` at address `a`: the row
`(en >> 1) & a = T ^ null`, and the read word, pinned to `0` when the access is disabled. -/
def opTwistRd (p : TwistPort) (cell : Nat) (c a : WordLin) (st : RSt) : RSt :=
  let r1 := enable c st
  let r2 := materialize a r1.2
  let s := r2.2
  pushVal (WordLin.word (twRv cell))
    { s with next := s.next,
             rows := [⟨WordLin.shift r1.1.1 (.srl 1), WordLin.word r2.1,
                        (WordLin.word (twT cell)).xorC (twNull r1.1.1)⟩,
                      pinRow r1.1.2 (twRv cell) WordLin.zero] ++ s.rows,
             muls := s.muls,
             effects := [Effect.twistRd p cell r1.1.1 r2.1] ++ s.effects }

/-- The write of the access at `cell` with the value `v`: the row `~sar63(T) & (rv ^ v) = inc`. -/
def opTwistWr (cell : Nat) (v : WordLin) (st : RSt) : RSt :=
  let r := materialize v st
  let s := r.2
  { s with next := s.next,
           rows := [⟨(WordLin.shift (twT cell) (.sar 63)).notC,
                      (WordLin.word (twRv cell)).xorC (WordLin.word r.1), WordLin.word (twInc cell)⟩] ++ s.rows,
           muls := s.muls,
           effects := [Effect.twistWr cell r.1] ++ s.effects }

/-- Where a hosted circuit's word `j` lives in the lane: input `j` is the word `ins[j]`, any other
word is the fresh word `n + (j - c.inputWords)`. -/
def blockWord (c : WordCircuit) (ins : List Nat) (n j : Nat) : Nat :=
  if j < c.inputWords then ins.getD j 0 else n + (j - c.inputWords)

/-- A hosted circuit: its `c.inputWords` operands committed (missing ones are `0`), its other
words fresh, its AND rows renamed into the lane and appended, its outputs the values it appends.
No enable: like an aligned hash or a product, it holds in every lane. -/
def opBlock (c : HostedCircuit) (ins : List WordLin) (st : RSt) : RSt :=
  let r := matList ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) st
  let s := r.2
  let n := s.next
  let outs := (List.range c.val.outputWords).map fun j => blockWord c.val r.1 n (c.val.outputOffset + j)
  { s with next := n + (c.val.numWords - c.val.inputWords),
           rows := (c.val.andRows.map (WordAndRow.rename (blockWord c.val r.1 n))).reverse ++ s.rows,
           env := s.env ++ outs.map WordLin.word,
           effects := [Effect.block c.val r.1 outs] ++ s.effects }

theorem good_and (a b : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opAnd a b st) := by
  unfold opAnd
  split
  · exact inv_pushVal _ h
  · exact inv_pushVal _ (gate_spec .and a b trivial st h).1

theorem good_or (a b : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opOr a b st) := by
  unfold opOr
  split
  · exact inv_pushVal _ h
  · exact inv_pushVal _ (gate_spec .or a b trivial st h).1

theorem good_shift (a : WordLin) (op : ShiftOp) (st : RSt) (h : Inv cost st) : Inv cost (opShift a op st) := by
  unfold opShift
  split
  · exact inv_pushVal _ h
  · exact inv_pushVal _ (materialize_spec a st h).1

theorem good_add (sub : Bool) (a b : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opAdd sub a b st) := by
  unfold opAdd
  split
  · exact inv_pushVal _ h
  · split
    · exact inv_pushVal _ h
    · split
      · exact inv_pushVal _ h
      · obtain ⟨h1, _, i1⟩ := asId_spec a st h
        obtain ⟨h2, _, i2⟩ := asId_spec b _ h1
        exact inv_pushVal _ (gate_spec _ _ _ (by cases sub <;> exact ⟨i1, i2⟩) _ h2).1

theorem good_ltu (a b : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opLtu a b st) :=
  inv_pushVal _ (gate_spec .bor a b trivial st h).1

theorem good_zero (neg : Bool) (a : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opZero neg a st) := by
  unfold opZero
  split
  · exact inv_pushVal _ h
  · exact inv_pushVal _ (gate_spec .bor WordLin.zero a trivial st h).1

theorem good_bit0 (a : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opBit0 a st) :=
  inv_pushVal _ (asMask_spec a st h).1

theorem good_mux (m t f : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opMux m t f st) := by
  unfold opMux
  dsimp only
  split
  · exact inv_pushVal _ (asMask_spec m st h).1
  · exact inv_pushVal _ (inv_plain (asMask_spec m st h).1 _ _ _)

theorem good_mul (a b : WordLin) (st : RSt) (h : Inv cost st) : Inv cost (opMul a b st) := by
  have h1 := (materialize_spec a st h).1
  have h2 := (materialize_spec b _ h1).1
  refine inv_pushVal _ (inv_pushVal _ (inv_effect h2 _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial)))
  intro w _ e he
  simp only [List.mem_singleton] at he
  subst he
  trivial

theorem good_read (c p : WordLin) (st : RSt) (hinv : Inv cost st) : Inv cost (opRead c p st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec p _ hi1
  refine inv_pushVal _ (inv_pushVal _ (inv_effect hi2 _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial)))
  intro w hw e he
  have hs : RowsSat (materialize p (enable c st).2).2.rows w := fun r hr => hw r (List.mem_append_right _ hr)
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨enOk_of hinv hf1 hg1 (RowsSat.mono hg2 hs), fun h0 => ?_⟩
  have hE := en_zero hf1 hg2 hs h0
  refine ⟨?_, ?_⟩ <;> (apply pinRow_sat0 ?_ hE; exact hw _ (by simp))

theorem good_alloc (c f g : WordLin) (st : RSt) (hinv : Inv cost st) : Inv cost (opAlloc c f g st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec f _ hi1
  obtain ⟨hi3, hg3, _⟩ := materialize_spec g _ hi2
  refine inv_pushVal _ (inv_effect hi3 _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial))
  intro w hw e he
  have hs : RowsSat (materialize g (materialize f (enable c st).2).2).2.rows w :=
    fun r hr => hw r (List.mem_append_right _ hr)
  simp only [List.mem_singleton] at he
  subst he
  have hg := hg2.trans hg3
  refine ⟨enOk_of hinv hf1 hg1 (RowsSat.mono hg hs), fun h0 => ?_, ?_⟩
  · have hE := en_zero hf1 hg hs h0
    apply pinRow_sat0 ?_ hE; exact hw _ (by simp)
  · intro i c hc
    cases i with
    | zero => simp at hc; subst hc; simp
    | succ i => simp at hc

theorem good_hashRead (c p : WordLin) (st : RSt) (hinv : Inv cost st) : Inv cost (opHashRead c p st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec p _ hi1
  obtain ⟨hi3, hg3, _⟩ := materialize_spec ((WordLin.word (materialize p (enable c st).2).1).xorC
    (WordLin.const 1#64)) _ hi2
  refine inv_pushVal _ (inv_pushVal _ (inv_pushVal _ (inv_pushVal _ (inv_effect hi3 _ _ _ _ ?_ (by
    intro e he w f; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial)))))
  intro w hw e he
  have hs : RowsSat (materialize ((WordLin.word (materialize p (enable c st).2).1).xorC
      (WordLin.const 1#64)) (materialize p (enable c st).2).2).2.rows w :=
    fun r hr => hw r (List.mem_append_right _ hr)
  have hg := hg2.trans hg3
  have hen := enOk_of hinv hf1 hg1 (RowsSat.mono hg hs)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨hen, fun h0 => ?_⟩
    have hE := en_zero hf1 hg hs h0
    refine ⟨?_, ?_⟩ <;> (apply pinRow_sat0 ?_ hE; exact hw _ (by simp))
  · refine ⟨hen, fun h0 => ?_⟩
    have hE := en_zero hf1 hg hs h0
    refine ⟨?_, ?_⟩ <;> (apply pinRow_sat0 ?_ hE; exact hw _ (by simp))

theorem good_hashAlloc (c : WordLin) (vs : List WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (opHashAlloc c vs st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2⟩ := matList_spec vs _ hi1
  refine inv_pushVal _ (inv_effect hi2 _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial))
  intro w hw e he
  have hs : RowsSat (matList vs (enable c st).2).2.rows w := fun r hr => hw r (List.mem_append_right _ hr)
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨enOk_of hinv hf1 hg1 (RowsSat.mono hg2 hs), fun h0 => ?_, ?_⟩
  · apply pinRow_sat0 ?_ (en_zero hf1 hg2 hs h0); exact hw _ (by simp)
  · intro i c hc
    match i, hc with
    | 0, hc => simp at hc; subst hc; simp
    | 1, hc =>
      simp at hc; subst hc
      have r := hw _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have := (WordAndRow.sat_eqLin_iff _ _ w).mp r
      simpa [WordLin.eval_xorC] using this
    | i + 2, hc => simp at hc

theorem good_hash (c : WordLin) (ins : List WordLin) (st : RSt) (hinv : Inv cost st) : Inv cost (opHash c ins st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2⟩ := matList_spec ins _ hi1
  have hfold : ∀ (os : List Nat) (s : RSt), Inv cost s → Inv cost (os.foldl (fun acc o => pushVal (WordLin.word o) acc) s) := by
    intro os
    induction os with
    | nil => intro s h; exact h
    | cons o os ih => intro s h; exact ih _ (inv_pushVal _ h)
  apply hfold
  refine inv_effect hi2 _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial)
  intro w hw e he
  have hs := fun r hr => hw r (List.mem_append_right _ hr)
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨enOk_of hinv hf1 hg1 (RowsSat.mono hg2 hs), fun h0 o ho => ?_⟩
  have hE := en_zero hf1 hg2 hs h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> (apply pinRow_sat0 ?_ hE; exact hw _ (by simp))

theorem good_call_core (st s1 s2 s3 s4 s5 : RSt) (en kw a0w a1w fw : Nat) (cw : List Nat) (adj : Bool)
    (enL : WordLin) (row0 : Option Nat := none)
    (hinv : Inv cost st) (hg1 : Grow st s1) (hf1 : EnFact st en enL s1) (hg2 : Grow s1 s2) (hg3 : Grow s2 s3)
    (hg4 : Grow s3 s4) (hi5 : Inv cost s5) (hg5 : Grow s4 s5)
    (hf5 : ∀ w, RowsSat s5.rows w → w fw = s4.fuel.eval w) :
    Inv cost (callState s5 en kw a0w a1w fw cw adj enL row0) := by
  have g : Grow s1 s5 := hg2.trans (hg3.trans (hg4.trans hg5))
  have g0 : Grow st s5 := hg1.trans g
  have hfu4 : s4.fuel = st.fuel := (hg1.trans (hg2.trans (hg3.trans hg4))).fuel
  refine ⟨isMask_notC (isMask_sar _), hi5.2.1, fun w hw => ?_⟩
  have hs : RowsSat s5.rows w := fun r hr => hw r (List.mem_append_right _ hr)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi5.2.2 w hs
  obtain ⟨hen, hsub⟩ := hf1.2 w (RowsSat.mono g hs)
  have hEm : IsMaskV (enL.eval w) := isMask_eval hf1.1 w
  have hok : s5.ok = st.ok := g0.ok
  have hfw : w fw = s5.fuel.eval w := by rw [hf5 w hs, hfu4, g0.fuel]
  have r_ret : (pinRow enL s5.next WordLin.zero).Sat w := hw _ (by simp [callState])
  have r_fo : (pinRow enL (s5.next + 1) (WordLin.word fw)).Sat w := hw _ (by simp [callState])
  have r_st : (pinRow enL (s5.next + 2) WordLin.zero).Sat w := hw _ (by simp [callState])
  have hoE := stopRow_sat hi5.1 (hw (stopRow s5.ok (WordLin.word (s5.next + 2)) (s5.next + 3)) (by simp [callState]))
  rw [WordLin.eval_word] at hoE
  have hstz : w (s5.next + 2) ≠ 0#64 → enL.eval w = BitVec.allOnes 64 := by
    intro h
    rcases hEm with h0 | h0
    · exact absurd (pinRow_sat0 r_st h0) h
    · exact h0
  have hsv : (callState s5 en kw a0w a1w fw cw adj enL row0).statusV w = s5.statusV w ^^^ w (s5.next + 2) := by
    simp only [RSt.statusV, callState, WordLin.eval_xorC, WordLin.eval_word]
    rw [BitVec.xor_assoc, BitVec.xor_comm (w _), ← BitVec.xor_assoc]
  have hle : CallsReturn w (callState s5 en kw a0w a1w fw cw adj enL row0).effects →
      (w wFuelScan).sshiftRight 63 = 0#64 →
      (w (s5.next + 1)).toNat ≤ (s5.fuel.eval w).toNat ∧ (s5.fuel.eval w).toNat < (w wFuelIn).toNat := by
    intro hr hsc
    have hlt := a5.2 hr.tail hsc
    refine ⟨?_, hlt⟩
    rcases hEm with h0 | h0
    · have := pinRow_sat r_fo h0
      rw [WordLin.eval_word] at this
      rw [this, hfw]; exact Nat.le_refl _
    · have := hr _ (List.mem_append_left _ List.mem_cons_self) (hen.trans h0) (by
        show (w fw).toNat < _; rw [hfw]; exact hlt)
      rw [← hfw]; exact this
  refine ⟨a1, a2, a3, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hsv]
    show (WordLin.notC _).eval w = _ ↔ _
    rw [hoE]
    by_cases hz : w (s5.next + 2) = 0#64
    · rw [ite_eq_left hz, hz, BitVec.xor_zero]; exact a4
    · have hO : s5.ok.eval w = BitVec.allOnes 64 := by rw [hok]; exact hsub (hstz hz)
      rw [ite_eq_right hz, (a4.mp hO).2, BitVec.zero_xor]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 hz⟩
  · intro h
    replace h : ((WordLin.shift (s5.next + 3) (.sar 63)).notC).eval w = _ := h
    rw [hoE] at h
    split at h
    · exact a5.1 h
    · exact absurd h (by decide)
  · intro hr hsc
    obtain ⟨h1, h2⟩ := hle hr hsc
    show ((WordLin.word (s5.next + 1)).eval w).toNat < _
    rw [WordLin.eval_word]; exact Nat.lt_of_le_of_lt h1 h2
  · intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_singleton] at he
      subst he
      refine ⟨⟨enOk_of hinv hf1 hg1 (RowsSat.mono g hs), fun h0 => ?_⟩, fun hr h1 => ?_⟩
      · have hE : enL.eval w = 0#64 := by rw [← hen]; exact h0
        have hfo := pinRow_sat r_fo hE
        simp only [WordLin.eval_word] at hfo
        exact ⟨pinRow_sat0 r_ret hE, hfo, pinRow_sat0 r_st hE⟩
      · have hO : s5.ok.eval w = BitVec.allOnes 64 := by rw [hok]; exact hsub (by rw [← hen]; exact h1)
        have hsc := a5.1 hO
        refine ⟨by simp [callState], hsc, ?_⟩
        show (w fw).toNat < _
        rw [hfw]; exact (hle hr hsc).2
    · refine ⟨(a6 e he).1, fun hr => FuelAfter.mono ((a6 e he).2 hr.tail) fun hsc => ?_⟩
      show ((WordLin.word (s5.next + 1)).eval w).toNat ≤ _
      rw [WordLin.eval_word]; exact (hle hr hsc).1

theorem good_call (c k a0 a1 : WordLin) (cs : List WordLin) (adj : Bool) (st : RSt) (hinv : Inv cost st)
    (row0 : Option Nat := none) :
    Inv cost (opCall c k a0 a1 cs adj st row0) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec k _ hi1
  obtain ⟨hi3, hg3, _⟩ := materialize_spec a0 _ hi2
  obtain ⟨hi4, hg4, _⟩ := materialize_spec a1 _ hi3
  obtain ⟨hic, hgc⟩ := matList_spec cs _ hi4
  obtain ⟨hi5, hg5, hf5⟩ := materialize_spec _ _ hic
  exact inv_pushVal _ (good_call_core st _ _ _ _ _ _ _ _ _ _ _ _ _ row0 hinv hg1 hf1 hg2 hg3 (hg4.trans hgc) hi5 hg5 hf5)

theorem good_hashAl (ins : List WordLin) (nout : Nat) (st : RSt) (hinv : Inv cost st) :
    Inv cost (opHashAl ins nout st) := by
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := matList_spec ins _ hinv
  refine ⟨h1, h2, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 w hw
  refine ⟨a1, a2, a3, a4, ⟨a5.1, fun hr => a5.2 (CallsReturn.tail (es := [_]) hr)⟩, fun e he => ?_⟩
  simp only [opHashAl, List.mem_append, List.mem_singleton] at he
  rcases he with rfl | he
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨(a6 e he).1, fun hr => (a6 e he).2 (CallsReturn.tail (es := [_]) hr)⟩

theorem good_tread (c key : WordLin) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat) (st : RSt)
    (hinv : Inv cost st) : Inv cost (opTread c key tbl pos n st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec key _ hi1
  unfold opTread pushVals
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize key s1 = r2 at *
  obtain ⟨kw, S⟩ := r2
  try dsimp only at *
  refine ⟨hi2.1, hi2.2.1, fun w hw => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hw r (List.mem_append_right _ h)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi2.2.2 w hS
  refine ⟨a1, a2, a3, a4, ⟨a5.1, fun hr => a5.2 hr.tail⟩, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨⟨enOk_of hinv hf1 hg1 (RowsSat.mono hg2 hS), fun h0 o ho => ?_⟩, fun _ => trivial⟩
    have hE := en_zero hf1 hg2 hS h0
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
    exact pinRow_sat0 (hw _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ho, rfl⟩))) hE
  · exact ⟨(a6 e he).1, fun hr => (a6 e he).2 hr.tail⟩

theorem good_peek (c : WordLin) (src : Nat) (pos : StaticAt) (ncarry : Nat) (st : RSt) (hinv : Inv cost st) :
    Inv cost (opPeek c src pos ncarry st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec (WordLin.const (BitVec.ofNat 64 src)) _ hi1
  obtain ⟨hi3, hg3, hf3⟩ := materialize_spec
    (materialize (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2).2.fuel _ hi2
  have g := hg2.trans hg3
  have gf := (hg1.trans hg2).fuel
  have g0f := (hg1.trans g).fuel
  unfold opPeek pushVals
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize (WordLin.const (BitVec.ofNat 64 src)) s1 = r2 at *
  obtain ⟨rw2, s2⟩ := r2
  try dsimp only at *
  generalize materialize s2.fuel s2 = r3 at *
  obtain ⟨fw, S⟩ := r3
  try dsimp only at *
  refine ⟨hi3.1, hi3.2.1, fun w hw => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hw r (List.mem_append_right _ h)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi3.2.2 w hS
  refine ⟨a1, a2, a3, a4, ⟨a5.1, fun hr => a5.2 hr.tail⟩, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨⟨enOk_of hinv hf1 hg1 (RowsSat.mono g hS), fun h0 o ho => ?_⟩, fun _ h1 => ?_⟩
    · have hE := en_zero hf1 g hS h0
      replace ho : o ∈ (List.range (6 + ncarry)).map (S.next + ·) := ho
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
      exact pinRow_sat0 (hw _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, ho, rfl⟩)))) hE
    · have hb := borrowRow_sat (hw _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
      have hb1 : w (S.next + (6 + ncarry)) >>> 63 = 1#64 := by
        have := (WordAndRow.sat_eqLin_iff _ _ w).mp
          (hw _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        simp only [WordLin.eval_shift, eval_srl63, WordLin.eval_word] at this
        rw [this]; show w en >>> 63 = 1#64; rw [h1]; decide
      simp only [WordLin.eval_word] at hb
      rw [borrow64_srl63 hb] at hb1
      have hlt : (w fw).toNat < (w (S.next + 4)).toNat := by
        by_cases hc : (w fw).toNat < (w (S.next + 4)).toNat
        · exact hc
        · simp [hc] at hb1
      have hO : st.ok.eval w = BitVec.allOnes 64 := ((hf1.2 w (RowsSat.mono g hS)).2) (by
        rw [← (hf1.2 w (RowsSat.mono g hS)).1]; exact h1)
      have hsc := (hinv.2.2 w (RowsSat.mono (hg1.trans g) hS)).2.2.2.2.1.1 hO
      have hfw : w fw = S.fuel.eval w := by rw [hf3 w hS, gf, ← g0f]
      have h4 : (((List.range (6 + ncarry)).map (S.next + ·)).map w).getD 4 0#64 = w (S.next + 4) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      refine ⟨?_, hsc⟩
      show (S.fuel.eval w).toNat < _
      rw [h4, ← hfw]; exact hlt
  · exact ⟨(a6 e he).1, fun hr => (a6 e he).2 hr.tail⟩

theorem good_look (c : WordLin) (src : Nat) (pos : StaticAt) (a0 a1 : WordLin) (cs : List WordLin) (st : RSt)
    (hinv : Inv cost st) : Inv cost (opLook c src pos a0 a1 cs st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec (WordLin.const (BitVec.ofNat 64 src)) _ hi1
  obtain ⟨hi3, hg3, _⟩ := materialize_spec a0 _ hi2
  obtain ⟨hi4, hg4, _⟩ := materialize_spec a1 _ hi3
  obtain ⟨hic, hgc⟩ := matList_spec cs _ hi4
  obtain ⟨hi5, hg5, hf5⟩ := materialize_spec
    (matList cs (materialize a1 (materialize a0 (materialize (WordLin.const (BitVec.ofNat 64 src))
      (enable c st).2).2).2).2).2.fuel _ hic
  have g := (((hg2.trans hg3).trans hg4).trans hgc).trans hg5
  have gf := ((((hg1.trans hg2).trans hg3).trans hg4).trans hgc).fuel
  have g0f := (hg1.trans g).fuel
  unfold opLook pushVals
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize (WordLin.const (BitVec.ofNat 64 src)) s1 = r2 at *
  obtain ⟨rw2, s2⟩ := r2
  try dsimp only at *
  generalize materialize a0 s2 = r3 at *
  obtain ⟨a0w, s3⟩ := r3
  try dsimp only at *
  generalize materialize a1 s3 = r4 at *
  obtain ⟨a1w, s4⟩ := r4
  try dsimp only at *
  generalize matList cs s4 = rc at *
  obtain ⟨cw, sc⟩ := rc
  try dsimp only at *
  generalize materialize sc.fuel sc = r5 at *
  obtain ⟨fw, S⟩ := r5
  try dsimp only at *
  refine ⟨hi5.1, hi5.2.1, fun w hw => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hw r (List.mem_append_right _ h)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hi5.2.2 w hS
  refine ⟨b1, b2, b3, b4, ⟨b5.1, fun hr => b5.2 hr.tail⟩, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_singleton] at he
    subst he
    refine ⟨⟨enOk_of hinv hf1 hg1 (RowsSat.mono g hS), fun h0 o ho => ?_⟩, fun _ h1 => ?_⟩
    · have hE := en_zero hf1 g hS h0
      replace ho : o ∈ [S.next, S.next + 1, S.next + 2, S.next + 3] := ho
      have hrow : (pinRow enL o WordLin.zero).Sat w := by
        refine hw _ (List.mem_append_left _ ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with rfl | rfl | rfl | rfl <;> simp
      exact pinRow_sat0 hrow hE
    · have hb := borrowRow_sat (hw _ (List.mem_append_left _ (by simp)) :
        (borrowRow (WordLin.word fw) (WordLin.word (S.next + 2)) (S.next + 4)).Sat w)
      have hb1 : w (S.next + 4) >>> 63 = 1#64 := by
        have := (WordAndRow.sat_eqLin_iff _ _ w).mp (hw _ (List.mem_append_left _ (by simp)) :
          (WordAndRow.eqLin (WordLin.shift (S.next + 4) (.srl 63)) (WordLin.shift en (.srl 63))).Sat w)
        simp only [WordLin.eval_shift, eval_srl63, WordLin.eval_word] at this
        rw [this]; show w en >>> 63 = 1#64; rw [h1]; decide
      simp only [WordLin.eval_word] at hb
      rw [borrow64_srl63 hb] at hb1
      have hlt : (w fw).toNat < (w (S.next + 2)).toNat := by
        by_cases hc : (w fw).toNat < (w (S.next + 2)).toNat
        · exact hc
        · simp [hc] at hb1
      have hO : st.ok.eval w = BitVec.allOnes 64 := ((hf1.2 w (RowsSat.mono g hS)).2) (by
        rw [← (hf1.2 w (RowsSat.mono g hS)).1]; exact h1)
      have hsc := (hinv.2.2 w (RowsSat.mono (hg1.trans g) hS)).2.2.2.2.1.1 hO
      have hfw : w fw = S.fuel.eval w := by rw [hf5 w hS, gf, ← g0f]
      have h4 : ((([a0w, a1w, S.next, S.next + 1, S.next + 2, S.next + 3] ++ cw).map w).getD 4 0#64) =
          w (S.next + 2) := rfl
      refine ⟨?_, hsc⟩
      show (S.fuel.eval w).toNat < _
      rw [h4, ← hfw]; exact hlt
  · exact ⟨(b6 e he).1, fun hr => (b6 e he).2 hr.tail⟩

/-- **A state that may stop.** The new `ok` is the old one or `0`, and `trapped` takes the difference:
the status is `2` more when a lane that was running stops, and the invariant holds. -/
theorem stop_statusV {s s' : RSt} (hst : s'.status = s.status)
    (htr : s'.trapped = (s.trapped.xorC s.ok).xorC s'.ok) (w : Nat → BitVec 64) :
    s'.statusV w = s.statusV w ^^^ ((s.ok.eval w ^^^ s'.ok.eval w) &&& 2#64) := by
  simp only [RSt.statusV, hst, htr, WordLin.eval_xorC]
  rw [BitVec.xor_assoc (s.trapped.eval w), BitVec.xor_assoc (s.status.eval w)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases (s.trapped.eval w).getLsbD i <;> cases (s.ok.eval w).getLsbD i <;> cases (s'.ok.eval w).getLsbD i <;>
    cases (2#64 : BitVec 64).getLsbD i <;> rfl

theorem inv_stop {s s' : RSt} (hi : Inv cost s) (hr : ∀ r ∈ s.rows, r ∈ s'.rows)
    (hmat : ∀ w, RowsSat s'.rows w → ∀ m ∈ s'.mat, m ∈ s.mat ∨ w m.2 = m.1.eval w) (hmemo : s'.memo = s.memo)
    (hm : s'.ok.isMask = true) (hst : s'.status = s.status) (htr : s'.trapped = (s.trapped.xorC s.ok).xorC s'.ok)
    (hf : s'.fuel = s.fuel) (he : s'.effects = s.effects)
    (hv : ∀ w, RowsSat s'.rows w → s'.ok.eval w = s.ok.eval w ∨ s'.ok.eval w = 0#64) : Inv cost s' := by
  refine ⟨hm, htr ▸ isMask_xorC (isMask_xorC hi.2.1 hi.1) hm, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi.2.2 w fun r h => hw r (hr r h)
  rw [hmemo, hf, he, stop_statusV hst htr]
  refine ⟨a1, fun m h => (hmat w hw m h).elim (a2 m) id, a3, ?_, ⟨fun h => ?_, a5.2⟩, a6⟩
  · rcases hv w hw with h | h
    · rw [h, BitVec.xor_self, BitVec.zero_and, BitVec.xor_zero]; exact a4
    · rw [h, BitVec.xor_zero]
      rcases isMask_eval hi.1 w with h' | h'
      · rw [h', BitVec.zero_and, BitVec.xor_zero]; rw [h'] at a4; exact a4
      · rw [(a4.mp h').2, h']
        exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 (by decide)⟩
  · rcases hv w hw with h' | h'
    · exact a5.1 (h' ▸ h)
    · rw [h'] at h; exact absurd h (by decide)

/-- A trap's row: the new word is the new `ok`, `ok & ~m`. -/
theorem trapState_vals {s : RSt} {m : WordLin} {w : Nat → BitVec 64} (hok : s.ok.isMask = true)
    (hm : m.isMask = true) (hw : RowsSat (trapState s m).rows w) :
    w s.next = (trapState s m).ok.eval w ∧ (trapState s m).ok.eval w = s.ok.eval w &&& ~~~(m.eval w) := by
  have hn : w s.next = s.ok.eval w &&& ~~~(m.eval w) := by
    have := (WordAndRow.sat_iff _ w).mp (hw _ (List.mem_append_left _ List.mem_cons_self))
    simpa [WordLin.eval_notC] using this.symm
  have hnm : IsMaskV (w s.next) := hn ▸ isMaskV_and (isMask_eval hok w) (isMaskV_not (isMask_eval hm w))
  have he : (trapState s m).ok.eval w = w s.next := by
    show (WordLin.shift s.next (.sar 63)).eval w = _
    rw [WordLin.eval_shift, eval_sar63, sar63_of_mask hnm]
  exact ⟨he.symm, he.trans hn⟩

theorem good_trap (c : WordLin) (st : RSt) (hinv : Inv cost st) : Inv cost (opTrap c st) := by
  obtain ⟨h1, _, hm⟩ := asMask_spec c st hinv
  refine inv_stop h1 (fun r h => List.mem_append_right _ h) (fun w hw m h => ?_) rfl (isMask_sar _) rfl rfl rfl rfl
    fun w hw => ?_
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr (trapState_vals h1.1 hm hw).1
    · exact Or.inl h
  · have h : (opTrap c st).ok.eval w = _ := (trapState_vals h1.1 hm hw).2
    rw [h]
    rcases isMask_eval hm w with e | e <;> rw [e]
    · left; rw [BitVec.not_zero, BitVec.and_allOnes]
    · right; simp

theorem good_trapNz (a : WordLin) (st : RSt) (hinv : Inv cost st) : Inv cost (opTrapNz a st) := by
  refine inv_stop hinv (fun r h => List.mem_append_right _ h) (fun w _ m h => Or.inl h) rfl
    (isMask_notC (isMask_sar _)) rfl rfl rfl rfl fun w hw => ?_
  have h : (opTrapNz a st).ok.eval w = _ :=
    stopRow_sat hinv.1 (hw (stopRow st.ok a st.next) (List.mem_append_left _ List.mem_cons_self))
  rw [h]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem good_twistRd (p : TwistPort) (cell : Nat) (c a : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (opTwistRd p cell c a st) := by
  obtain ⟨hi1, hg1, hf1⟩ := enable_spec c st hinv
  obtain ⟨hi2, hg2, _⟩ := materialize_spec a _ hi1
  refine inv_pushVal _ (inv_effect hi2 _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial))
  intro w hw e he
  have hs : RowsSat (materialize a (enable c st).2).2.rows w := fun r hr => hw r (List.mem_append_right _ hr)
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨enOk_of hinv hf1 hg1 (RowsSat.mono hg2 hs), fun h0 => ?_, ?_⟩
  · exact pinRow_sat0 (hw _ (by simp)) (en_zero hf1 hg2 hs h0)
  · have hrow := (WordAndRow.sat_iff ⟨WordLin.shift (enable c st).1.1 (.srl 1),
        WordLin.word (materialize a (enable c st).2).1,
        (WordLin.word (twT cell)).xorC (twNull (enable c st).1.1)⟩ w).mp (hw _ (by simp))
    simp only [WordLin.eval_shift, eval_srl1, WordLin.eval_word, WordLin.eval_xorC, twNull_eval] at hrow
    show w (twT cell) = _
    rw [hrow, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem good_twistWr (cell : Nat) (v : WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (opTwistWr cell v st) := by
  obtain ⟨hi, _, _⟩ := materialize_spec v st hinv
  refine inv_effect hi _ _ _ _ ?_ (by intro e he w f; simp only [List.mem_singleton] at he; subst he; trivial)
  intro w hw e he
  simp only [List.mem_singleton] at he
  subst he
  have hrow := (WordAndRow.sat_iff ⟨(WordLin.shift (twT cell) (.sar 63)).notC,
      (WordLin.word (twRv cell)).xorC (WordLin.word (materialize v st).1), WordLin.word (twInc cell)⟩ w).mp
    (hw _ (by simp))
  simp only [WordLin.eval_notC, WordLin.eval_shift, eval_sar63, WordLin.eval_word, WordLin.eval_xorC] at hrow
  exact hrow.symm

theorem matList_length : ∀ (ls : List WordLin) (st : RSt), (matList ls st).1.length = ls.length
  | [], _ => rfl
  | l :: ls, st => by simp only [matList, List.length_cons, matList_length ls]

theorem getD_map_lt {l : List Nat} {i : Nat} (h : i < l.length) (w : Nat → BitVec 64) :
    (l.map w).getD i 0#64 = w (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem good_block (c : HostedCircuit) (ins : List WordLin) (st : RSt) (hinv : Inv cost st) :
    Inv cost (opBlock c ins st) := by
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := matList_spec ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) _ hinv
  generalize hr : matList ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) st = r at h1 h2 h3
  have hlen : r.1.length = c.val.inputWords := by
    rw [← hr, matList_length, List.length_map, List.length_range]
  simp only [opBlock, hr]
  refine ⟨h1, h2, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 w (fun x hx => hw x (List.mem_append_right _ hx))
  refine ⟨a1, a2, a3, a4, ⟨a5.1, fun hr => a5.2 hr.tail⟩, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · rw [List.mem_singleton] at he
    subst he
    refine ⟨⟨fun j => w (blockWord c.val r.1 r.2.next j), ⟨fun row hrow => ?_, ?_⟩, fun i hi => ?_, ?_⟩, fun _ => trivial⟩
    · exact (WordAndRow.sat_rename _ row w).mp
        (hw _ (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨row, hrow, rfl⟩))))
    · intro m hm; rw [c.property] at hm; exact absurd hm List.not_mem_nil
    · rw [getD_map_lt (by rw [hlen]; exact hi)]
      simp only [blockWord, hi, ↓reduceIte]
    · simp only [List.map_map, Function.comp_def]
  · exact ⟨(a6 e he).1, fun hr => (a6 e he).2 hr.tail⟩

def stepOp (st : RSt) : SOp → RSt
  | .const c => pushVal (WordLin.const c) st
  | .xor a b => pushVal ((val st a).xorC (val st b)) st
  | .not a => pushVal (val st a).notC st
  | .and a b => opAnd (val st a) (val st b) st
  | .or a b => opOr (val st a) (val st b) st
  | .shift a op => opShift (val st a) op st
  | .add a b => opAdd false (val st a) (val st b) st
  | .sub a b => opAdd true (val st a) (val st b) st
  | .mul a b => opMul (val st a) (val st b) st
  | .ltu a b => opLtu (val st a) (val st b) st
  | .isZero a => opZero true (val st a) st
  | .neZero a => opZero false (val st a) st
  | .bit0 a => opBit0 (val st a) st
  | .mux m t f => opMux (val st m) (val st t) (val st f) st
  | .trap c => opTrap (val st c) st
  | .consRead c p => opRead (val st c) (val st p) st
  | .consAlloc c f g => opAlloc (val st c) (val st f) (val st g) st
  | .hashRead c p => opHashRead (val st c) (val st p) st
  | .hashAlloc c v0 v1 v2 v3 => opHashAlloc (val st c) [val st v0, val st v1, val st v2, val st v3] st
  | .hash c ins => opHash (val st c) (ins.map (val st)) st
  | .call c k a0 a1 cs adj => opCall (val st c) (val st k) (val st a0) (val st a1) (cs.map (val st)) adj st
  | .callRow0 c src a0 a1 cs =>
    opCall (val st c) (WordLin.const (BitVec.ofNat 64 src)) (val st a0) (val st a1) (cs.map (val st)) false st (some src)
  | .hashAl ins nout => opHashAl (ins.map (val st)) nout st
  | .look c src pos a0 a1 cs => opLook (val st c) src pos (val st a0) (val st a1) (cs.map (val st)) st
  | .peek c src pos n => opPeek (val st c) src pos n st
  | .tread c key tbl pos n => opTread (val st c) (val st key) (normTbl n tbl) pos n st
  | .extLin .. => st
  | .extMul .. => st
  | .extFromWords .. => st
  | .extToWords .. => st
  | .block c ins => opBlock c (ins.map (val st)) st
  | .twistRd p cell c a => opTwistRd p cell (val st c) (val st a) st
  | .twistWr cell v => opTwistWr cell (val st v) st
  | .reserve n => { st with next := st.next + n }

theorem good_step (st : RSt) (op : SOp) (h : Inv cost st) : Inv cost (stepOp st op) := by
  cases op with
  | const c => exact inv_pushVal _ h
  | xor a b => exact inv_pushVal _ h
  | not a => exact inv_pushVal _ h
  | and a b => exact good_and _ _ _ h
  | or a b => exact good_or _ _ _ h
  | shift a op => exact good_shift _ _ _ h
  | add a b => exact good_add _ _ _ _ h
  | sub a b => exact good_add _ _ _ _ h
  | mul a b => exact good_mul _ _ _ h
  | ltu a b => exact good_ltu _ _ _ h
  | isZero a => exact good_zero _ _ _ h
  | neZero a => exact good_zero _ _ _ h
  | bit0 a => exact good_bit0 _ _ h
  | mux m t f => exact good_mux _ _ _ _ h
  | trap c => exact good_trap _ _ h
  | consRead c p => exact good_read _ _ _ h
  | consAlloc c f g => exact good_alloc _ _ _ _ h
  | hashRead c p => exact good_hashRead _ _ _ h
  | hashAlloc c v0 v1 v2 v3 => exact good_hashAlloc _ _ _ h
  | hash c ins => exact good_hash _ _ _ h
  | call c k a0 a1 cs adj => exact good_call _ _ _ _ _ _ _ h
  | callRow0 c src a0 a1 cs => exact good_call _ _ _ _ _ _ _ h (some src)
  | hashAl ins nout => exact good_hashAl _ _ _ h
  | look c src pos a0 a1 cs => exact good_look _ _ _ _ _ _ _ h
  | peek c src pos n => exact good_peek _ _ _ _ _ h
  | tread c key tbl pos n => exact good_tread _ _ _ _ _ _ h
  | extLin _ _ => exact h
  | extMul _ _ => exact h
  | extFromWords _ => exact h
  | extToWords _ => exact h
  | block c ins => exact good_block _ _ _ h
  | twistRd p cell c a => exact good_twistRd _ _ _ _ _ h
  | twistWr cell v => exact good_twistWr _ _ _ h
  | reserve n => exact inv_of_rows h (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl

/-! ### Field operations -/

/-- The compiler's field state: slots allocated, the field values, and the field rows in order. -/
structure XSt where
  nslot : Nat
  eenv : List BinExtLin
  bx : List BinExtRow

def x0 : XSt := ⟨0, [], []⟩

def xval (x : XSt) (i : Nat) : BinExtLin := x.eenv.getD i (ELin.const 0)

/-- A fresh slot holding `A * B + C`: the row is `A * B + (C + slot) = 0`, and the executor
computes the slot (`Effect.field`). -/
def fieldRow (a b c : BinExtLin) (st : RSt) (x : XSt) : Nat × RSt × XSt :=
  (x.nslot, { st with effects := [Effect.field x.bx.length x.nslot] ++ st.effects },
    { x with nslot := x.nslot + 1, bx := x.bx ++ [⟨a, b, ELin.add c (ELin.slot x.nslot)⟩] })

/-- The five limb words of slot `s`. -/
def slotVals (sb s : Nat) : List WordLin := (List.range 5).map fun k => WordLin.word (slotWord sb s k)

/-- The pins of a slot read from words: limb `k` is the word value `ws[k]`. -/
def slotPins (sb s : Nat) (vs : List WordLin) : List WordAndRow :=
  (List.range 5).map fun k => WordAndRow.eqLin (WordLin.word (slotWord sb s k)) (vs.getD k WordLin.zero)

/-- One operation, with the field state; word operations leave it alone. -/
def stepX (sb : Nat) (p : RSt × XSt) : SOp → RSt × XSt
  | .extLin c ts => (p.1, { p.2 with eenv := p.2.eenv ++ [ELin.ofTerms c p.2.eenv ts] })
  | .extMul a b =>
    let r := fieldRow (xval p.2 a) (xval p.2 b) (ELin.const 0) p.1 p.2
    (r.2.1, { r.2.2 with eenv := r.2.2.eenv ++ [ELin.slot r.1] })
  | .extFromWords ws =>
    ({ p.1 with rows := slotPins sb p.2.nslot (ws.map (val p.1)) ++ p.1.rows },
     { p.2 with nslot := p.2.nslot + 1, eenv := p.2.eenv ++ [ELin.slot p.2.nslot] })
  | .extToWords a =>
    let r : Nat × RSt × XSt := match ELin.bareSlot? (xval p.2 a) with
      | some s => (s, p.1, p.2)
      | none => fieldRow (ELin.const 0) (ELin.const 0) (xval p.2 a) p.1 p.2
    ({ r.2.1 with env := r.2.1.env ++ slotVals sb r.1 }, r.2.2)
  | op => (stepOp p.1 op, p.2)

theorem inv_field (a b c : BinExtLin) (st : RSt) (x : XSt) (h : Inv cost st) :
    Inv cost (fieldRow a b c st x).2.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 w hw
  refine ⟨a1, a2, a3, a4, ⟨a5.1, fun hr => a5.2 (CallsReturn.tail (es := [_]) hr)⟩, fun e he => ?_⟩
  simp only [fieldRow, List.mem_append, List.mem_singleton] at he
  rcases he with rfl | he
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨(a6 e he).1, fun hr => (a6 e he).2 (CallsReturn.tail (es := [_]) hr)⟩

theorem good_stepX (sb : Nat) (p : RSt × XSt) (op : SOp) (h : Inv cost p.1) : Inv cost (stepX sb p op).1 := by
  cases op
  case extLin c ts => exact h
  case extMul a b => exact inv_field (xval p.2 a) (xval p.2 b) (ELin.const 0) p.1 p.2 h
  case extFromWords ws => exact inv_of_rows h (fun _ hr => List.mem_append_right _ hr) rfl rfl rfl rfl rfl rfl rfl
  case extToWords a =>
    simp only [stepX]
    split
    · exact inv_of_rows h (fun _ hr => hr) rfl rfl rfl rfl rfl rfl rfl
    · exact inv_of_rows (inv_field (ELin.const 0) (ELin.const 0) (xval p.2 a) p.1 p.2 h) (fun _ hr => hr) rfl rfl rfl rfl rfl rfl rfl
  all_goals exact good_step _ _ h

/-! ### Tests that only stop a lane

A check in a source program is a zero test, a mask made of it and a trap on the mask: a word for the
test and a word for the trap. `opTrapNz` is both in one word when the trap reads the test's operand.
`tight` rewrites a region's operations before they are compiled: a trap whose condition says `a ≠ 0`
becomes `COp.trapNz a`, and a pure operation nobody reads any more becomes the constant `0`, which
commits nothing and leaves every value id where it was. The rewriting is proposed by `propose` and
used only when `okActs` accepts it; `SemVmRefine.tight_eval` proves that what it accepts computes what
the source computes, so nothing about `propose` is trusted. -/

/-- An operation as the compiler takes it. -/
inductive COp where
  | op (o : SOp)
  | trapNz (a : Nat)

/-- What to do with one operation of the source. -/
inductive Act where
  | keep
  | drop
  | nz (a : Nat)
  deriving DecidableEq

def Act.on (o : SOp) : Act → COp
  | .keep => .op o
  | .drop => .op (.const 0#64)
  | .nz a => .trapNz a

/-- The word values an operation reads. -/
def reads : SOp → List Nat
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .ltu a b => [a, b]
  | .not a | .shift a _ | .isZero a | .neZero a | .bit0 a | .trap a => [a]
  | .mux m t f => [m, t, f]
  | .consRead c p | .hashRead c p => [c, p]
  | .consAlloc c f s => [c, f, s]
  | .hashAlloc c v0 v1 v2 v3 => [c, v0, v1, v2, v3]
  | .hash c ins => c :: ins
  | .call c k a0 a1 cs _ => c :: k :: a0 :: a1 :: cs
  | .callRow0 c _ a0 a1 cs => c :: a0 :: a1 :: cs
  | .hashAl ins _ => ins
  | .look c _ _ a0 a1 cs => c :: a0 :: a1 :: cs
  | .peek c _ _ _ => [c]
  | .tread c key _ _ _ => [c, key]
  | .extFromWords ws => ws
  | .block _ ins => ins
  | .twistRd _ _ c a => [c, a]
  | .twistWr _ v => [v]
  | .const _ | .extLin _ _ | .extMul _ _ | .extToWords _ | .reserve _ => []

/-- An operation that only pushes one value. -/
def isPure : SOp → Bool
  | .const _ | .xor _ _ | .not _ | .and _ _ | .or _ _ | .shift _ _ | .add _ _ | .sub _ _ | .ltu _ _
  | .isZero _ | .neZero _ | .bit0 _ | .mux _ _ _ => true
  | _ => false

/-- The operations a condition's meaning is read through, kept by value id. -/
def known? (n : Nat) (o : SOp) : Option SOp :=
  match o with
  | .const c => some (.const c)
  | .not a => if a < n then some o else none
  | .and a b => if a < n ∧ b < n then some o else none
  | .isZero a => if a < n then some o else none
  | .neZero a => if a < n then some o else none
  | _ => none

/-- The known operation of value `i`, of the `n` so far; `defs` holds them newest first. -/
def defAt (n : Nat) (defs : List (Option SOp)) (i : Nat) : Option SOp :=
  if i < n then defs.getD (n - 1 - i) none else none

/-- `nz? n defs k i neg = some a`: bit 0 of value `i` (of its complement when `neg`) says `a ≠ 0`. -/
def nz? (n : Nat) (defs : List (Option SOp)) : Nat → Nat → Bool → Option Nat
  | 0, _, _ => none
  | k + 1, i, neg =>
    match defAt n defs i with
    | some (.neZero a) => if neg then none else some a
    | some (.isZero a) => if neg then some a else none
    | some (.not j) => nz? n defs k j (!neg)
    | some (.and a b) =>
      if neg then none
      else match defAt n defs a, defAt n defs b with
        | some (.const c), _ => if c.getLsbD 0 then nz? n defs k b false else none
        | _, some (.const c) => if c.getLsbD 0 then nz? n defs k a false else none
        | _, _ => none
    | _ => none

/-- The definitions after an operation: its own when it is known, `none` for its other values. -/
def pushDefs (n : Nat) (defs : List (Option SOp)) (o : SOp) : List (Option SOp) :=
  if o.outs = 1 then known? n o :: defs else List.replicate o.outs none ++ defs

/-- The check of a rewriting, one operation at a time: `n` values so far, `defs` the known ones, and
the bits of `dead` the dropped ones (a number, so that the kernel reads a bit in one step). A kept
operation reads no dropped value, only a pure one is dropped, and a trap becomes `trapNz a` only when
its condition says `a ≠ 0`. -/
def okActs (ret : Nat) : Nat → List (Option SOp) → Nat → List SOp → List Act → Bool
  | _, _, dead, [], [] => !dead.testBit ret
  | n, defs, dead, o :: os, .keep :: as =>
    (reads o).all (fun i => !dead.testBit i) && okActs ret (n + o.outs) (pushDefs n defs o) dead os as
  | n, defs, dead, o :: os, .drop :: as =>
    isPure o && okActs ret (n + 1) (pushDefs n defs o) (dead ||| 1 <<< n) os as
  | n, defs, dead, o :: os, .nz a :: as =>
    (match o with
      | .trap c => nz? n defs 8 c false == some a && !dead.testBit a
      | _ => false) && okActs ret n defs dead os as
  | _, _, _, _, _ => false

/-- Traps matched to their tests, front to back: the operations and what to do with each, last first,
and the number of values. -/
def fuseActs : Nat → List (Option SOp) → List SOp → List (SOp × Act) → List (SOp × Act) × Nat
  | n, _, [], out => (out, n)
  | n, defs, o :: os, out =>
    fuseActs (n + o.outs) (pushDefs n defs o) os
      ((o, match o with
        | .trap c => match nz? n defs 8 c false with
          | some a => .nz a
          | none => .keep
        | _ => .keep) :: out)

def mark (live : Nat) (is : List Nat) : Nat := is.foldl (fun l i => l ||| 1 <<< i) live

/-- Pure operations nobody reads dropped, last operation first: the bits of `live` are the ids read by
what is kept after, `n` the number of values up to and with the operation at the head. -/
def dropActs : Nat → Nat → List (SOp × Act) → List Act → List Act
  | _, _, [], out => out
  | n, live, (o, a) :: os, out =>
    match a with
    | .nz b => dropActs n (mark live [b]) os (.nz b :: out)
    | _ =>
      if isPure o && !live.testBit (n - o.outs) then dropActs (n - o.outs) live os (.drop :: out)
      else dropActs (n - o.outs) (mark live (reads o)) os (.keep :: out)

def propose (src : SemSrc) : List Act :=
  let r := fuseActs (2 + src.ncarry) [] src.ops []
  dropActs r.2 (1 <<< src.ret) r.1 []

def okTight (src : SemSrc) (as : List Act) : Bool := okActs src.ret (2 + src.ncarry) [] 0 src.ops as

/-! The executable trap passes keep the definitions in value order. Initial arguments and
carried inputs have no definitions, so the table starts empty. The distance from the newest
value also gives the right answer for a missing or out-of-range operand. -/

def defAtF (n : Nat) (defs : Array (Option SOp)) (i : Nat) : Option SOp :=
  if i < n then
    let j := n - 1 - i
    if j < defs.size then defs.getD (defs.size - 1 - j) none else none
  else none

theorem defAt_toList (n : Nat) (defs : Array (Option SOp)) (i : Nat) :
    defAt n defs.toList.reverse i = defAtF n defs i := by
  unfold defAt defAtF
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD]
    by_cases hj : n - 1 - i < defs.size
    · rw [List.getElem?_reverse (by simpa using hj)]
      simp [hj, Array.getD_eq_getD_getElem?]
    · have h : defs.toList.reverse.length ≤ n - 1 - i := by simpa using Nat.le_of_not_lt hj
      simp [List.getElem?_eq_none h, hj]
  · simp [hi]

def nzF? (n : Nat) (defs : Array (Option SOp)) : Nat → Nat → Bool → Option Nat
  | 0, _, _ => none
  | k + 1, i, neg =>
    match defAtF n defs i with
    | some (.neZero a) => if neg then none else some a
    | some (.isZero a) => if neg then some a else none
    | some (.not j) => nzF? n defs k j (!neg)
    | some (.and a b) =>
      if neg then none
      else match defAtF n defs a, defAtF n defs b with
        | some (.const c), _ => if c.getLsbD 0 then nzF? n defs k b false else none
        | _, some (.const c) => if c.getLsbD 0 then nzF? n defs k a false else none
        | _, _ => none
    | _ => none

theorem nz_toList (n : Nat) (defs : Array (Option SOp)) (k i : Nat) (neg : Bool) :
    nz? n defs.toList.reverse k i neg = nzF? n defs k i neg := by
  induction k generalizing i neg with
  | zero => rfl
  | succ k ih => simp only [nz?, nzF?, defAt_toList, ih]

def pushDefsF (n : Nat) (defs : Array (Option SOp)) (o : SOp) : Array (Option SOp) :=
  if o.outs = 1 then defs.push (known? n o) else defs ++ Array.replicate o.outs none

theorem pushDefs_toList (n : Nat) (defs : Array (Option SOp)) (o : SOp) :
    pushDefs n defs.toList.reverse o = (pushDefsF n defs o).toList.reverse := by
  unfold pushDefs pushDefsF
  split <;> simp

def fuseActsF : Nat → Array (Option SOp) → List SOp → List (SOp × Act) → List (SOp × Act) × Nat
  | n, _, [], out => (out, n)
  | n, defs, o :: os, out =>
    -- Finish the read before pushing so that the array can be updated in place.
    let act := match o with
      | .trap c => match nzF? n defs 8 c false with
        | some a => Act.nz a
        | none => .keep
      | _ => .keep
    fuseActsF (n + o.outs) (pushDefsF n defs o) os ((o, act) :: out)

theorem fuseActs_toList (n : Nat) (defs : Array (Option SOp)) (os : List SOp) (out : List (SOp × Act)) :
    fuseActs n defs.toList.reverse os out = fuseActsF n defs os out := by
  induction os generalizing n defs out with
  | nil => rfl
  | cons o os ih => simp only [fuseActs, fuseActsF, pushDefs_toList, nz_toList, ih]

def okActsF (ret : Nat) : Nat → Array (Option SOp) → Nat → List SOp → List Act → Bool
  | _, _, dead, [], [] => !dead.testBit ret
  | n, defs, dead, o :: os, .keep :: as =>
    (reads o).all (fun i => !dead.testBit i) && okActsF ret (n + o.outs) (pushDefsF n defs o) dead os as
  | n, defs, dead, o :: os, .drop :: as =>
    isPure o && okActsF ret (n + 1) (pushDefsF n defs o) (dead ||| 1 <<< n) os as
  | n, defs, dead, o :: os, .nz a :: as =>
    (match o with
      | .trap c => nzF? n defs 8 c false == some a && !dead.testBit a
      | _ => false) && okActsF ret n defs dead os as
  | _, _, _, _, _ => false

theorem okActs_toList (ret n : Nat) (defs : Array (Option SOp)) (dead : Nat) (os : List SOp) (as : List Act) :
    okActs ret n defs.toList.reverse dead os as = okActsF ret n defs dead os as := by
  induction os generalizing n defs dead as with
  | nil => cases as <;> rfl
  | cons o os ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      cases a <;> simp only [okActs, okActsF, pushDefs_toList, nz_toList, ih]

def proposeF (src : SemSrc) : List Act :=
  let r := fuseActsF (2 + src.ncarry) #[] src.ops []
  dropActs r.2 (1 <<< src.ret) r.1 []

def okTightF (src : SemSrc) (as : List Act) : Bool :=
  okActsF src.ret (2 + src.ncarry) #[] 0 src.ops as

@[csimp] theorem propose_eq_proposeF : @propose = @proposeF := by
  funext src
  unfold propose proposeF
  rw [← fuseActs_toList]
  rfl

@[csimp] theorem okTight_eq_okTightF : @okTight = @okTightF := by
  funext src as
  exact okActs_toList src.ret (2 + src.ncarry) #[] 0 src.ops as

/-- The operations the compiler runs for a region. -/
def tight (src : SemSrc) : List COp :=
  let as := propose src
  if okTight src as then src.ops.zipWith Act.on as else src.ops.map .op

/-- One operation of the compiler. -/
def stepCOp (sb : Nat) (p : RSt × XSt) : COp → RSt × XSt
  | .op o => stepX sb p o
  | .trapNz a => (opTrapNz (val p.1 a) p.1, p.2)

theorem good_stepC (sb : Nat) (p : RSt × XSt) (op : COp) (h : Inv cost p.1) : Inv cost (stepCOp sb p op).1 := by
  cases op with
  | op o => exact good_stepX sb p o h
  | trapNz a => exact good_trapNz _ _ h

/-- The preamble: `en` a mask, the region id, the borrow scan of `fuel_in - cost` (its `sar 63`
is the out-of-fuel mask, its `srl 63` the initial status, and `fuel_in ^ cost ^ (scan << 1)` the
fuel after the region's own cost), and `ok0 = en & ~oof`. -/
def preambleRows (regionId cost : Nat) : List WordAndRow :=
  [ ⟨WordLin.shift wEn (.sar 63), (WordLin.shift wFuelScan (.sar 63)).notC, WordLin.word wOk0⟩,
    borrowRow (WordLin.word wFuelIn) (WordLin.const (BitVec.ofNat 64 cost)) wFuelScan,
    WordAndRow.eqLin (WordLin.word wRegion) (WordLin.const (BitVec.ofNat 64 regionId)),
    WordAndRow.eqLin (WordLin.word wEn) (WordLin.shift wEn (.sar 63)) ]

def fuel0 (cost : Nat) : WordLin :=
  ((WordLin.word wFuelIn).xorC (WordLin.const (BitVec.ofNat 64 cost))).xorC (WordLin.shift wFuelScan (.sll 1))

/-- The carried inputs' words, as values. -/
def carryVals (ncarry : Nat) : List WordLin := (List.range ncarry).map fun i => WordLin.word (wCarry i)

def initSt (regionId cost ncarry : Nat) : RSt :=
  { next := 7 + ncarry
    rows := preambleRows regionId cost
    muls := []
    env := [WordLin.word wArg0, WordLin.word wArg1] ++ carryVals ncarry
    mat := [(WordLin.const (BitVec.ofNat 64 regionId), wRegion), (WordLin.shift wOk0 (.sar 63), wOk0)]
    memo := []
    ok := WordLin.shift wOk0 (.sar 63)
    status := WordLin.shift wFuelScan (.srl 63)
    trapped := WordLin.zero
    fuel := fuel0 cost
    effects := [] }

/-- **Preamble soundness.** `en` is a mask; the region word is the region id; with
`oof = fuel_in < cost`: the scan's `sar 63` is the `oof` mask and its `srl 63` the initial status
`oof ? 1 : 0`; `ok0 = (en ∧ ¬oof) ? !0 : 0`; and when not `oof`, the running fuel is
`fuel_in - cost`. -/
theorem preamble_rows_sound (regionId cost : Nat) (hcost : cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hpre : RowsSat (preambleRows regionId cost) w) :
    IsMaskV (w wEn) ∧
    w wRegion = BitVec.ofNat 64 regionId ∧
    (w wFuelScan).sshiftRight 63 = (if (w wFuelIn).toNat < cost then BitVec.allOnes 64 else 0#64) ∧
    w wFuelScan >>> 63 = (if (w wFuelIn).toNat < cost then 1#64 else 0#64) ∧
    w wOk0 = (if w wEn = BitVec.allOnes 64 ∧ ¬ (w wFuelIn).toNat < cost then BitVec.allOnes 64 else 0#64) ∧
    (¬ (w wFuelIn).toNat < cost → (fuel0 cost).eval w = w wFuelIn - BitVec.ofNat 64 cost) := by
  have hc : (BitVec.ofNat 64 cost).toNat = cost := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcost
  have r0 := hpre _ (List.mem_cons_self)
  have r1 := hpre _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have r2 := hpre _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have r3 := hpre _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hen : w wEn = (w wEn).sshiftRight 63 := by
    have := (WordAndRow.sat_eqLin_iff _ _ w).mp r3
    simpa [eval_sar63] using this
  have hEm : IsMaskV (w wEn) := hen ▸ isMaskV_sar63 _
  have hreg : w wRegion = BitVec.ofNat 64 regionId := by
    have := (WordAndRow.sat_eqLin_iff _ _ w).mp r2
    simpa using this
  have hB := borrowRow_sat r1
  simp only [WordLin.eval_word, WordLin.eval_const] at hB
  have hmask := borrow_mask hB
  have hbit := borrow64_srl63 hB
  rw [hc] at hmask hbit
  have hok : w wOk0 = (w wEn).sshiftRight 63 &&& ~~~((w wFuelScan).sshiftRight 63) := by
    have := (WordAndRow.sat_iff _ w).mp r0
    simpa [eval_sar63, WordLin.eval_notC] using this.symm
  refine ⟨hEm, hreg, hmask, hbit, ?_, fun hge => ?_⟩
  · rw [hok, sar63_of_mask hEm, hmask]
    by_cases hlt : (w wFuelIn).toNat < cost <;> rcases hEm with h | h <;> rw [h] <;> simp [hlt]
  · have hd := borrow64_diff hB
    simp only [fuel0, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_const, WordLin.eval_shift, eval_sll1]
    exact hd

theorem inv_init (regionId cost ncarry : Nat) (h1 : 1 ≤ cost) (h64 : cost < 2 ^ 64) :
    Inv cost (initSt regionId cost ncarry) := by
  refine ⟨isMask_sar _, show WordLin.zero.isMask = true by decide, fun w hw => ?_⟩
  obtain ⟨hEm, hreg, hmask, hbit, hok, hfuel⟩ := preamble_rows_sound regionId cost h64 w hw
  have hokm : IsMaskV (w wOk0) := by rw [hok]; unfold IsMaskV; split <;> simp
  have hokE : (WordLin.shift wOk0 (.sar 63)).eval w = w wOk0 := by
    simp only [WordLin.eval_shift, eval_sar63, sar63_of_mask hokm]
  refine ⟨⟨hEm, hmask⟩, ?_, by intro e he; simp [initSt] at he, ?_, ⟨?_, fun _ => ?_⟩, by intro e he; simp [initSt] at he⟩
  · intro m hm
    simp only [initSt, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simpa using hreg
    · exact hokE.symm
  · show (WordLin.shift wOk0 (.sar 63)).eval w = _ ↔ _
    rw [hokE, hok]
    simp only [RSt.statusV, initSt, WordLin.eval_shift, eval_srl63, hbit, WordLin.eval_zero, BitVec.zero_and, BitVec.xor_zero]
    by_cases hlt : (w wFuelIn).toNat < cost <;> simp [hlt]
  · show (WordLin.shift wOk0 (.sar 63)).eval w = _ → _
    rw [hokE, hok]
    intro h
    have hge : ¬ (w wFuelIn).toNat < cost := by
      intro hlt; simp [hlt] at h
    rw [hmask]; simp [hge]
  · intro hsc
    have hge : ¬ (w wFuelIn).toNat < cost := by
      intro hlt; rw [hmask, ite_eq_left hlt] at hsc; exact absurd hsc (by decide)
    show ((fuel0 cost).eval w).toNat < _
    rw [hfuel hge, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
    have := (w wFuelIn).isLt
    omega

/-! ### The compiler as compiled code runs it

`run2` keeps the value environment as a list appended at its end and read by index, and finds a
committed word by scanning `mat` or `memo`: on a region of ten thousand operations that is
quadratic. `run2F` runs the same operations on `FSt`, whose environment is an `Array` and whose
`mat` and `memo` are mirrored by hash maps (`FSt.HOk`), and the field state on `FX`, whose values
and rows are `Array`s. `run2_eq_run2F` (`@[csimp]`) proves them equal, so compiled callers of
`run2` run `run2F` while every proof keeps reading `run2`. -/

deriving instance Hashable for ShiftOp
deriving instance Hashable for WordLin

instance : LawfulHashable WordLin := ⟨fun a b h => by rw [eq_of_beq h]⟩

deriving instance Hashable for Gate

instance : LawfulHashable (Gate × WordLin × WordLin) := ⟨fun a b h => by rw [eq_of_beq h]⟩

structure FSt where
  next : Nat
  rows : List WordAndRow
  muls : List IntMul64Row
  env : Array WordLin
  mat : List (WordLin × Nat)
  matH : Std.HashMap WordLin Nat
  memo : List (Gate × WordLin × WordLin × Nat)
  memoH : Std.HashMap (Gate × WordLin × WordLin) Nat
  ok : WordLin
  status : WordLin
  trapped : WordLin
  fuel : WordLin
  effects : List Effect

/-- The compiler state an `FSt` stands for. -/
def FSt.toR (f : FSt) : RSt :=
  { next := f.next, rows := f.rows, muls := f.muls, env := f.env.toList, mat := f.mat, memo := f.memo,
    ok := f.ok, status := f.status, trapped := f.trapped, fuel := f.fuel, effects := f.effects }

/-- The hash maps answer what a scan of `mat` and `memo` answers. -/
def FSt.HOk (f : FSt) : Prop :=
  (∀ l, f.matH[l]? = (f.mat.find? (fun m => m.1 == l)).map (·.2)) ∧
  ∀ g a b, f.memoH[(g, a, b)]? = findGate f.memo g a b

def matIndex (mat : List (WordLin × Nat)) : Std.HashMap WordLin Nat :=
  mat.foldr (fun m h => h.insert m.1 m.2) ∅

def memoIndex (memo : List (Gate × WordLin × WordLin × Nat)) : Std.HashMap (Gate × WordLin × WordLin) Nat :=
  memo.foldr (fun e h => h.insert (e.1, e.2.1, e.2.2.1) e.2.2.2) ∅

def FSt.ofR (s : RSt) : FSt :=
  { next := s.next, rows := s.rows, muls := s.muls, env := s.env.toArray, mat := s.mat,
    matH := matIndex s.mat, memo := s.memo, memoH := memoIndex s.memo, ok := s.ok, status := s.status, trapped := s.trapped,
    fuel := s.fuel, effects := s.effects }

theorem matIndex_get (mat : List (WordLin × Nat)) (l : WordLin) :
    (matIndex mat)[l]? = (mat.find? (fun m => m.1 == l)).map (·.2) := by
  induction mat with
  | nil => simp [matIndex]
  | cons m ms ih =>
    simp only [matIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih, List.find?_cons]
    by_cases h : m.1 == l <;> simp [h]

theorem findGate_cons (e : Gate × WordLin × WordLin × Nat) (memo : List (Gate × WordLin × WordLin × Nat))
    (g : Gate) (a b : WordLin) : findGate (e :: memo) g a b =
      if (e.1, e.2.1, e.2.2.1) == (g, a, b) then some e.2.2.2 else findGate memo g a b := by
  unfold findGate
  rw [List.find?_cons]
  have hk : (e.1 == g && e.2.1 == a && e.2.2.1 == b) = ((e.1, e.2.1, e.2.2.1) == (g, a, b)) := by
    rw [Bool.eq_iff_iff]; simp [and_assoc]
  rw [hk]
  cases (e.1, e.2.1, e.2.2.1) == (g, a, b) <;> simp

theorem memoIndex_get (memo : List (Gate × WordLin × WordLin × Nat)) (g : Gate) (a b : WordLin) :
    (memoIndex memo)[(g, a, b)]? = findGate memo g a b := by
  induction memo with
  | nil => simp [memoIndex, findGate]
  | cons e es ih =>
    simp only [memoIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih, findGate_cons]

theorem FSt.toR_ofR (s : RSt) : (FSt.ofR s).toR = s := by
  simp [FSt.ofR, FSt.toR]

theorem FSt.hok_ofR (s : RSt) : (FSt.ofR s).HOk :=
  ⟨fun l => matIndex_get _ l, fun g a b => memoIndex_get _ g a b⟩

def pushValF (l : WordLin) (f : FSt) : FSt := { f with env := f.env.push l }

def pushValsF (ls : List WordLin) (f : FSt) : FSt := { f with env := f.env ++ ls.toArray }

def valF (f : FSt) (i : Nat) : WordLin := f.env.getD i WordLin.zero

def addMatF (l : WordLin) (f : FSt) : Nat × FSt :=
  (f.next, { f with next := f.next + 1, rows := WordAndRow.eqLin (WordLin.word f.next) l :: f.rows,
                    mat := (l, f.next) :: f.mat, matH := f.matH.insert l f.next })

def materializeF (l : WordLin) (f : FSt) : Nat × FSt :=
  match bareWord? l with
  | some i => (i, f)
  | none =>
    match f.matH[l]? with
    | some n => (n, f)
    | none => addMatF l f

def asMaskF (c : WordLin) (f : FSt) : WordLin × FSt :=
  if c.isMask then (c, f)
  else
    let k := WordLin.const (if c.constWord.getLsbD 0 then BitVec.allOnes 64 else 0#64)
    match c.topForm? with
    | some t =>
      if t.allIdB then ((spread t).xorC k, f)
      else
        let r := materializeF t f
        ((WordLin.shift r.1 (.sar 63)).xorC k, r.2)
    | none =>
      let r := materializeF c f
      let t := materializeF (WordLin.shift r.1 (.sll 63)) r.2
      (WordLin.shift t.1 (.sar 63), t.2)

def asIdF (l : WordLin) (f : FSt) : WordLin × FSt :=
  if l.allIdB then (l, f) else
    let r := materializeF l f
    (WordLin.word r.1, r.2)

def matListF : List WordLin → FSt → List Nat × FSt
  | [], f => ([], f)
  | l :: ls, f =>
    let r := materializeF l f
    let rs := matListF ls r.2
    (r.1 :: rs.1, rs.2)

def seenF (h : Std.HashMap (Gate × WordLin × WordLin) Nat) (g : Gate) (a b : WordLin) : Option Nat :=
  match h[(g, a, b)]? with
  | some n => some n
  | none => if g.comm then h[(g, b, a)]? else none

def gateF (g : Gate) (a b : WordLin) (f : FSt) : Nat × FSt :=
  match seenF f.memoH g a b with
  | some n => (n, f)
  | none => (f.next, { f with next := f.next + 1, rows := g.row a b f.next :: f.rows,
                              memo := (g, a, b, f.next) :: f.memo, memoH := f.memoH.insert (g, a, b) f.next })

def enableF (c : WordLin) (f : FSt) : (Nat × WordLin) × FSt :=
  let r1 := asMaskF c f
  let m := r1.1
  let s1 := r1.2
  if m = WordLin.const (BitVec.allOnes 64) then
    let r2 := materializeF s1.ok s1
    ((r2.1, s1.ok), r2.2)
  else
    let r2 := gateF .and s1.ok m s1
    ((r2.1, WordLin.shift r2.1 (.sar 63)), r2.2)

/-! #### Simulation of the primitives -/

@[simp] theorem toR_next (f : FSt) : f.toR.next = f.next := rfl
@[simp] theorem toR_rows (f : FSt) : f.toR.rows = f.rows := rfl
@[simp] theorem toR_muls (f : FSt) : f.toR.muls = f.muls := rfl
@[simp] theorem toR_env (f : FSt) : f.toR.env = f.env.toList := rfl
@[simp] theorem toR_mat (f : FSt) : f.toR.mat = f.mat := rfl
@[simp] theorem toR_memo (f : FSt) : f.toR.memo = f.memo := rfl
@[simp] theorem toR_trapped (f : FSt) : f.toR.trapped = f.trapped := rfl
@[simp] theorem toR_ok (f : FSt) : f.toR.ok = f.ok := rfl
@[simp] theorem toR_status (f : FSt) : f.toR.status = f.status := rfl
@[simp] theorem toR_fuel (f : FSt) : f.toR.fuel = f.fuel := rfl
@[simp] theorem toR_effects (f : FSt) : f.toR.effects = f.effects := rfl

theorem val_toR (f : FSt) : val f.toR = valF f := by
  funext i
  simp [val, valF, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem pushVal_toR (l : WordLin) (f : FSt) : pushVal l f.toR = (pushValF l f).toR := by
  simp [pushVal, pushValF, FSt.toR]

theorem pushVals_toR (ls : List WordLin) (f : FSt) : pushVals ls f.toR = (pushValsF ls f).toR := by
  simp [pushVals, pushValsF, FSt.toR]

theorem hok_pushValF {l : WordLin} {f : FSt} (h : f.HOk) : (pushValF l f).HOk := h
theorem hok_pushValsF {ls : List WordLin} {f : FSt} (h : f.HOk) : (pushValsF ls f).HOk := h

theorem materialize_toR {f : FSt} (h : f.HOk) (l : WordLin) :
    materialize l f.toR = ((materializeF l f).1, (materializeF l f).2.toR) := by
  unfold materialize materializeF
  cases hb : bareWord? l with
  | some i => rfl
  | none =>
    simp only
    rw [h.1 l]
    cases hf : f.mat.find? (fun m => m.1 == l) with
    | some m => simp [hf]
    | none => simp [hf, addMat, addMatF, FSt.toR]

theorem hok_materializeF {f : FSt} (h : f.HOk) (l : WordLin) : (materializeF l f).2.HOk := by
  unfold materializeF
  cases hb : bareWord? l with
  | some i => exact h
  | none =>
    simp only
    cases hn : f.matH[l]? with
    | some n => exact h
    | none =>
      refine ⟨fun k => ?_, h.2⟩
      simp only [addMatF]
      rw [Std.HashMap.getElem?_insert, List.find?_cons]
      by_cases hk : l == k
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact h.1 k

theorem asMask_toR {f : FSt} (h : f.HOk) (c : WordLin) :
    asMask c f.toR = ((asMaskF c f).1, (asMaskF c f).2.toR) := by
  unfold asMask asMaskF
  split
  · rfl
  · cases ht : c.topForm? with
    | some t =>
      dsimp only
      split
      · rfl
      · simp only [materialize_toR h]
    | none =>
      dsimp only
      simp only [materialize_toR h, materialize_toR (hok_materializeF h _)]

theorem hok_asMaskF {f : FSt} (h : f.HOk) (c : WordLin) : (asMaskF c f).2.HOk := by
  unfold asMaskF
  split
  · exact h
  · dsimp only
    split
    · split
      · exact h
      · exact hok_materializeF h _
    · exact hok_materializeF (hok_materializeF h _) _

theorem seenF_eq {f : FSt} (h : f.HOk) (g : Gate) (a b : WordLin) : seenF f.memoH g a b = seen f.memo g a b := by
  simp only [seenF, seen, h.2 g a b, h.2 g b a]

theorem gate_toR {f : FSt} (h : f.HOk) (g : Gate) (a b : WordLin) :
    gate g a b f.toR = ((gateF g a b f).1, (gateF g a b f).2.toR) := by
  unfold gate gateF
  rw [seenF_eq h, toR_memo]
  cases seen f.memo g a b <;> rfl

theorem hok_gateF {f : FSt} (h : f.HOk) (g : Gate) (a b : WordLin) : (gateF g a b f).2.HOk := by
  unfold gateF
  split
  · exact h
  · refine ⟨h.1, fun g' a' b' => ?_⟩
    dsimp only
    rw [Std.HashMap.getElem?_insert, findGate_cons, h.2]

theorem asId_toR {f : FSt} (h : f.HOk) (l : WordLin) :
    asId l f.toR = ((asIdF l f).1, (asIdF l f).2.toR) := by
  unfold asId asIdF
  split
  · rfl
  · simp only [materialize_toR h]

theorem hok_asIdF {f : FSt} (h : f.HOk) (l : WordLin) : (asIdF l f).2.HOk := by
  unfold asIdF
  split
  · exact h
  · exact hok_materializeF h l

theorem matList_toR : ∀ (ls : List WordLin) {f : FSt}, f.HOk →
    matList ls f.toR = ((matListF ls f).1, (matListF ls f).2.toR) ∧ (matListF ls f).2.HOk
  | [], _, h => ⟨rfl, h⟩
  | l :: ls, f, h => by
    obtain ⟨e, h'⟩ := matList_toR ls (hok_materializeF h l)
    refine ⟨?_, h'⟩
    simp only [matList, matListF, materialize_toR h, e]

theorem enable_toR {f : FSt} (h : f.HOk) (c : WordLin) :
    enable c f.toR = ((enableF c f).1, (enableF c f).2.toR) := by
  have h1 := hok_asMaskF h c
  unfold enable enableF
  simp only [asMask_toR h]
  split
  · simp only [toR_ok, materialize_toR h1]
  · simp only [toR_ok, gate_toR h1]

theorem hok_enableF {f : FSt} (h : f.HOk) (c : WordLin) : (enableF c f).2.HOk := by
  have h1 := hok_asMaskF h c
  unfold enableF
  dsimp only
  split
  · exact hok_materializeF h1 _
  · exact hok_gateF h1 _ _ _

/-! #### The operations on `FSt` (the text of `opAnd` .. `opBlock` with `F` primitives) -/

def opAndF (a b : WordLin) (st : FSt) : FSt :=
  match a.andFuse? b with
  | some l => pushValF l st
  | none => let r := gateF .and a b st; pushValF (WordLin.word r.1) r.2

def opOrF (a b : WordLin) (st : FSt) : FSt :=
  match a.notC.andFuse? b.notC with
  | some l => pushValF l.notC st
  | none => let r := gateF .or a b st; pushValF (WordLin.word r.1) r.2

def opShiftF (a : WordLin) (op : ShiftOp) (st : FSt) : FSt :=
  match a.shiftC? op with
  | some l => pushValF l st
  | none =>
    let r := materializeF a st
    pushValF (WordLin.shift r.1 op) r.2

def opAddF (sub : Bool) (a b : WordLin) (st : FSt) : FSt :=
  if b = WordLin.zero then pushValF a st
  else if a.terms = [] ∧ b.terms = [] then
    pushValF (WordLin.const (if sub then a.constWord - b.constWord else a.constWord + b.constWord)) st
  else if sub = false ∧ a = WordLin.zero then pushValF b st
  else
    let r1 := asIdF a st
    let r2 := asIdF b r1.2
    let r := gateF (if sub then .sub else .add) r1.1 r2.1 r2.2
    pushValF (WordLin.word r.1) r.2

def opLtuF (a b : WordLin) (st : FSt) : FSt :=
  let r := gateF .bor a b st
  pushValF (WordLin.shift r.1 (.sar 63)) r.2

def opZeroF (neg : Bool) (a : WordLin) (st : FSt) : FSt :=
  if a.isMask then pushValF (if neg then a.notC else a) st
  else
    let r := gateF .bor WordLin.zero a st
    let m := WordLin.shift r.1 (.sar 63)
    pushValF (if neg then m.notC else m) r.2

def opBit0F (a : WordLin) (st : FSt) : FSt :=
  let r := asMaskF a st
  pushValF r.1 r.2

def opMuxF (m t f : WordLin) (st : FSt) : FSt :=
  let r := asMaskF m st
  match r.1.andFuse? (t.xorC f) with
  | some l => pushValF (l.xorC f) r.2
  | none =>
    let s := r.2
    let d := s.next
    pushValF (WordLin.word d) { s with next := d + 1, rows := [muxRow r.1 t f d] ++ s.rows }

def opMulF (a b : WordLin) (st : FSt) : FSt :=
  let r1 := materializeF a st
  let r2 := materializeF b r1.2
  let s := r2.2
  let lo := s.next
  pushValF (WordLin.word (lo + 1)) <| pushValF (WordLin.word lo)
    { s with next := lo + 2, rows := [] ++ s.rows,
             muls := ⟨WordLin.word r1.1, WordLin.word r2.1, WordLin.word lo, WordLin.word (lo + 1)⟩ :: s.muls,
             effects := [Effect.mul r1.1 r2.1 lo (lo + 1)] ++ s.effects }

def opReadF (c p : WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF p r1.2
  let s := r2.2
  let n := s.next
  pushValF (WordLin.word (n + 1)) <| pushValF (WordLin.word n)
    { s with next := n + 2,
             rows := [pinRow r1.1.2 n WordLin.zero, pinRow r1.1.2 (n + 1) WordLin.zero] ++ s.rows,
             muls := s.muls,
             effects := [Effect.read r1.1.1 r2.1 n (n + 1)] ++ s.effects }

def opAllocF (c f g : WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF f r1.2
  let r3 := materializeF g r2.2
  let s := r3.2
  let p := s.next
  pushValF (WordLin.word p)
    { s with next := p + 1, rows := [pinRow r1.1.2 p WordLin.zero] ++ s.rows, muls := s.muls,
             effects := [Effect.alloc r1.1.1 p [(p, r2.1, r3.1)]] ++ s.effects }

def opHashReadF (c p : WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF p r1.2
  let r3 := materializeF ((WordLin.word r2.1).xorC (WordLin.const 1#64)) r2.2
  let s := r3.2
  let n := s.next
  let enL := r1.1.2
  pushValF (WordLin.word (n + 3)) <| pushValF (WordLin.word (n + 2)) <|
  pushValF (WordLin.word (n + 1)) <| pushValF (WordLin.word n)
    { s with next := n + 4,
             rows := [pinRow enL n WordLin.zero, pinRow enL (n + 1) WordLin.zero,
                      pinRow enL (n + 2) WordLin.zero, pinRow enL (n + 3) WordLin.zero] ++ s.rows,
             muls := s.muls,
             effects := [Effect.read r1.1.1 r3.1 (n + 2) (n + 3), Effect.read r1.1.1 r2.1 n (n + 1)] ++ s.effects }

def opHashAllocF (c : WordLin) (vs : List WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := matListF vs r1.2
  let s := r2.2
  let p := s.next
  let v := fun k => r2.1.getD k 0
  pushValF (WordLin.word p)
    { s with next := p + 2,
             rows := [pinRow r1.1.2 p WordLin.zero,
                      WordAndRow.eqLin (WordLin.word (p + 1)) ((WordLin.word p).xorC (WordLin.const 1#64))] ++ s.rows,
             muls := s.muls,
             effects := [Effect.alloc r1.1.1 p [(p, v 0, v 1), (p + 1, v 2, v 3)]] ++ s.effects }

def opHashF (c : WordLin) (ins : List WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := matListF ins r1.2
  let s := r2.2
  let n := s.next
  let outs := [n, n + 1, n + 2, n + 3]
  (outs.foldl (fun acc o => pushValF (WordLin.word o) acc) ·)
    { s with next := n + 4, rows := outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++ s.rows,
             muls := s.muls, effects := [Effect.hash r1.1.1 r2.1 outs] ++ s.effects }

def callStateF (s : FSt) (en kw a0w a1w fw : Nat) (cw : List Nat) (adj : Bool) (enL : WordLin)
    (row0 : Option Nat := none) : FSt :=
  { s with next := s.next + 4,
           rows := [pinRow enL s.next WordLin.zero, pinRow enL (s.next + 1) (WordLin.word fw),
                    pinRow enL (s.next + 2) WordLin.zero,
                    stopRow s.ok (WordLin.word (s.next + 2)) (s.next + 3)] ++ s.rows,
           effects := [Effect.call ⟨en, kw, a0w, a1w, fw, s.next, s.next + 1, s.next + 2, cw, adj, row0⟩] ++ s.effects,
           ok := (WordLin.shift (s.next + 3) (.sar 63)).notC,
           status := s.status.xorC (WordLin.word (s.next + 2)),
           fuel := WordLin.word (s.next + 1) }

def trapStateF (s : FSt) (m : WordLin) : FSt :=
  { s with next := s.next + 1,
           rows := [⟨s.ok, m.notC, WordLin.word s.next⟩] ++ s.rows,
           mat := (WordLin.shift s.next (.sar 63), s.next) :: s.mat,
           matH := s.matH.insert (WordLin.shift s.next (.sar 63)) s.next,
           ok := WordLin.shift s.next (.sar 63),
           trapped := (s.trapped.xorC s.ok).xorC (WordLin.shift s.next (.sar 63)) }

/-- Remembering one more committed word keeps the hash map in step with `mat`. -/
theorem hok_consMat {f : FSt} (h : f.HOk) (l : WordLin) (o : Nat) :
    (∀ k, (f.matH.insert l o)[k]? = (((l, o) :: f.mat).find? (fun m => m.1 == k)).map (·.2)) := by
  intro k
  rw [Std.HashMap.getElem?_insert, List.find?_cons]
  by_cases hk : l == k
  · simp [hk]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact h.1 k

theorem trapState_toR (f : FSt) (m : WordLin) : trapState f.toR m = (trapStateF f m).toR := rfl

theorem hok_trapStateF {f : FSt} (h : f.HOk) (m : WordLin) : (trapStateF f m).HOk :=
  ⟨hok_consMat h _ _, h.2⟩

theorem callState_toR (f : FSt) (en kw a0w a1w fw : Nat) (cw : List Nat) (adj : Bool) (enL : WordLin)
    (row0 : Option Nat) :
    callState f.toR en kw a0w a1w fw cw adj enL row0 = (callStateF f en kw a0w a1w fw cw adj enL row0).toR := rfl

theorem hok_callStateF {f : FSt} (h : f.HOk) (en kw a0w a1w fw : Nat) (cw : List Nat) (adj : Bool)
    (enL : WordLin) (row0 : Option Nat) : (callStateF f en kw a0w a1w fw cw adj enL row0).HOk := h

def opCallF (c k a0 a1 : WordLin) (cs : List WordLin) (adj : Bool) (st : FSt) (row0 : Option Nat := none) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF k r1.2
  let r3 := materializeF a0 r2.2
  let r4 := materializeF a1 r3.2
  let rc := matListF cs r4.2
  let r5 := materializeF rc.2.fuel rc.2
  pushValF (WordLin.word r5.2.next) (callStateF r5.2 r1.1.1 r2.1 r3.1 r4.1 r5.1 rc.1 adj r1.1.2 row0)

def opHashAlF (ins : List WordLin) (nout : Nat) (st : FSt) : FSt :=
  let r := matListF ins st
  let s := r.2
  let n := s.next
  let outs := (List.range nout).map (n + ·)
  { s with next := n + nout, env := s.env ++ (outs.map WordLin.word).toArray,
           effects := [Effect.hashAl r.1 outs] ++ s.effects }

def opPeekF (c : WordLin) (src : Nat) (pos : StaticAt) (ncarry : Nat) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF (WordLin.const (BitVec.ofNat 64 src)) r1.2
  let r3 := materializeF r2.2.fuel r2.2
  let s := r3.2
  let n := s.next
  let outs := (List.range (6 + ncarry)).map (n + ·)
  let sc := n + (6 + ncarry)
  pushValsF (outs.map WordLin.word)
    { s with next := sc + 1,
             rows := (outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++
               [borrowRow (WordLin.word r3.1) (WordLin.word (n + 4)) sc,
                WordAndRow.eqLin (WordLin.shift sc (.srl 63)) (WordLin.shift r1.1.1 (.srl 63))]) ++ s.rows,
             muls := s.muls,
             effects := [Effect.look ⟨r1.1.1, src, r2.1, outs, pos, false⟩] ++ s.effects }

def opLookF (c : WordLin) (src : Nat) (pos : StaticAt) (a0 a1 : WordLin) (cs : List WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF (WordLin.const (BitVec.ofNat 64 src)) r1.2
  let r3 := materializeF a0 r2.2
  let r4 := materializeF a1 r3.2
  let rc := matListF cs r4.2
  let r5 := materializeF rc.2.fuel rc.2
  let s := r5.2
  let n := s.next
  pushValsF [WordLin.word n, WordLin.word (n + 1), WordLin.word (n + 2), WordLin.word (n + 3)]
    { s with next := n + 5,
             rows := [pinRow r1.1.2 n WordLin.zero, pinRow r1.1.2 (n + 1) WordLin.zero,
                      pinRow r1.1.2 (n + 2) WordLin.zero, pinRow r1.1.2 (n + 3) WordLin.zero,
                      borrowRow (WordLin.word r5.1) (WordLin.word (n + 2)) (n + 4),
                      WordAndRow.eqLin (WordLin.shift (n + 4) (.srl 63)) (WordLin.shift r1.1.1 (.srl 63))] ++ s.rows,
             muls := s.muls,
             effects := [Effect.look ⟨r1.1.1, src, r2.1, [r3.1, r4.1, n, n + 1, n + 2, n + 3] ++ rc.1, pos, true⟩] ++
               s.effects }

def opTreadF (c key : WordLin) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF key r1.2
  let s := r2.2
  let m := s.next
  let outs := (List.range n).map (m + ·)
  pushValsF (outs.map WordLin.word)
    { s with next := m + n,
             rows := outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++ s.rows,
             muls := s.muls,
             effects := [Effect.tread ⟨r1.1.1, r2.1, outs, tbl, pos⟩] ++ s.effects }

def opTrapF (c : WordLin) (st : FSt) : FSt :=
  let r1 := asMaskF c st
  trapStateF r1.2 r1.1

def opTrapNzF (a : WordLin) (st : FSt) : FSt :=
  let ok := (WordLin.shift st.next (.sar 63)).notC
  { st with next := st.next + 1, rows := [stopRow st.ok a st.next] ++ st.rows, ok := ok,
            trapped := (st.trapped.xorC st.ok).xorC ok }

def opBlockF (c : HostedCircuit) (ins : List WordLin) (st : FSt) : FSt :=
  let r := matListF ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) st
  let s := r.2
  let n := s.next
  let outs := (List.range c.val.outputWords).map fun j => blockWord c.val r.1 n (c.val.outputOffset + j)
  { s with next := n + (c.val.numWords - c.val.inputWords),
           rows := (c.val.andRows.map (WordAndRow.rename (blockWord c.val r.1 n))).reverse ++ s.rows,
           env := s.env ++ (outs.map WordLin.word).toArray,
           effects := [Effect.block c.val r.1 outs] ++ s.effects }

def opTwistRdF (p : TwistPort) (cell : Nat) (c a : WordLin) (st : FSt) : FSt :=
  let r1 := enableF c st
  let r2 := materializeF a r1.2
  let s := r2.2
  pushValF (WordLin.word (twRv cell))
    { s with next := s.next,
             rows := [⟨WordLin.shift r1.1.1 (.srl 1), WordLin.word r2.1,
                        (WordLin.word (twT cell)).xorC (twNull r1.1.1)⟩,
                      pinRow r1.1.2 (twRv cell) WordLin.zero] ++ s.rows,
             muls := s.muls,
             effects := [Effect.twistRd p cell r1.1.1 r2.1] ++ s.effects }

def opTwistWrF (cell : Nat) (v : WordLin) (st : FSt) : FSt :=
  let r := materializeF v st
  let s := r.2
  { s with next := s.next,
           rows := [⟨(WordLin.shift (twT cell) (.sar 63)).notC,
                      (WordLin.word (twRv cell)).xorC (WordLin.word r.1), WordLin.word (twInc cell)⟩] ++ s.rows,
           muls := s.muls,
           effects := [Effect.twistWr cell r.1] ++ s.effects }

def stepOpF (st : FSt) : SOp → FSt
  | .const c => pushValF (WordLin.const c) st
  | .xor a b => pushValF ((valF st a).xorC (valF st b)) st
  | .not a => pushValF (valF st a).notC st
  | .and a b => opAndF (valF st a) (valF st b) st
  | .or a b => opOrF (valF st a) (valF st b) st
  | .shift a op => opShiftF (valF st a) op st
  | .add a b => opAddF false (valF st a) (valF st b) st
  | .sub a b => opAddF true (valF st a) (valF st b) st
  | .mul a b => opMulF (valF st a) (valF st b) st
  | .ltu a b => opLtuF (valF st a) (valF st b) st
  | .isZero a => opZeroF true (valF st a) st
  | .neZero a => opZeroF false (valF st a) st
  | .bit0 a => opBit0F (valF st a) st
  | .mux m t f => opMuxF (valF st m) (valF st t) (valF st f) st
  | .trap c => opTrapF (valF st c) st
  | .consRead c p => opReadF (valF st c) (valF st p) st
  | .consAlloc c f g => opAllocF (valF st c) (valF st f) (valF st g) st
  | .hashRead c p => opHashReadF (valF st c) (valF st p) st
  | .hashAlloc c v0 v1 v2 v3 => opHashAllocF (valF st c) [valF st v0, valF st v1, valF st v2, valF st v3] st
  | .hash c ins => opHashF (valF st c) (ins.map (valF st)) st
  | .call c k a0 a1 cs adj => opCallF (valF st c) (valF st k) (valF st a0) (valF st a1) (cs.map (valF st)) adj st
  | .callRow0 c src a0 a1 cs =>
    opCallF (valF st c) (WordLin.const (BitVec.ofNat 64 src)) (valF st a0) (valF st a1) (cs.map (valF st)) false st
      (some src)
  | .hashAl ins nout => opHashAlF (ins.map (valF st)) nout st
  | .look c src pos a0 a1 cs => opLookF (valF st c) src pos (valF st a0) (valF st a1) (cs.map (valF st)) st
  | .peek c src pos n => opPeekF (valF st c) src pos n st
  | .tread c key tbl pos n => opTreadF (valF st c) (valF st key) (normTbl n tbl) pos n st
  | .extLin .. => st
  | .extMul .. => st
  | .extFromWords .. => st
  | .extToWords .. => st
  | .block c ins => opBlockF c (ins.map (valF st)) st
  | .twistRd p cell c a => opTwistRdF p cell (valF st c) (valF st a) st
  | .twistWr cell v => opTwistWrF cell (valF st v) st
  | .reserve n => { st with next := st.next + n }

/-! #### Each operation on `FSt` is the operation on the state it stands for -/

theorem matList_eq {f : FSt} (h : f.HOk) (ls : List WordLin) :
    matList ls f.toR = ((matListF ls f).1, (matListF ls f).2.toR) := (matList_toR ls h).1

theorem hok_matListF {f : FSt} (h : f.HOk) (ls : List WordLin) : (matListF ls f).2.HOk := (matList_toR ls h).2

theorem hok_mk (S : FSt) (n : Nat) (rows : List WordAndRow) (muls : List IntMul64Row) (env : Array WordLin)
    (ok status trapped fuel : WordLin) (effects : List Effect) :
    (FSt.mk n rows muls env S.mat S.matH S.memo S.memoH ok status trapped fuel effects).HOk ↔ S.HOk := Iff.rfl

theorem hok_foldl_push {f : FSt} (h : f.HOk) (os : List Nat) :
    (os.foldl (fun acc o => pushValF (WordLin.word o) acc) f).HOk := by
  induction os generalizing f with
  | nil => exact h
  | cons o os ih => exact ih (hok_pushValF h)

theorem stepOp_toR {f : FSt} (h : f.HOk) (op : SOp) :
    stepOp f.toR op = (stepOpF f op).toR ∧ (stepOpF f op).HOk := by
  cases op
  case and a b =>
    simp only [stepOp, stepOpF, val_toR, opAnd, opAndF]
    cases (valF f a).andFuse? (valF f b) with
    | some l => exact ⟨pushVal_toR _ _, hok_pushValF h⟩
    | none => simp only [gate_toR h, pushVal_toR, true_and]; exact hok_pushValF (hok_gateF h _ _ _)
  case or a b =>
    simp only [stepOp, stepOpF, val_toR, opOr, opOrF]
    cases (valF f a).notC.andFuse? (valF f b).notC with
    | some l => exact ⟨pushVal_toR _ _, hok_pushValF h⟩
    | none => simp only [gate_toR h, pushVal_toR, true_and]; exact hok_pushValF (hok_gateF h _ _ _)
  case trap c =>
    simp only [stepOp, stepOpF, val_toR, opTrap, opTrapF, asMask_toR h, trapState_toR, true_and]
    exact hok_trapStateF (hok_asMaskF h _) _
  case shift a op =>
    simp only [stepOp, stepOpF, val_toR, opShift, opShiftF]
    cases (valF f a).shiftC? op with
    | some l => exact ⟨pushVal_toR _ _, hok_pushValF h⟩
    | none => simp only [materialize_toR h, pushVal_toR, true_and]; exact hok_pushValF (hok_materializeF h _)
  case add a b | sub a b =>
    have h1 := hok_asIdF h (valF f a)
    have h2 := hok_asIdF h1 (valF f b)
    simp only [stepOp, stepOpF, val_toR, opAdd, opAddF]
    split
    · exact ⟨pushVal_toR _ _, hok_pushValF h⟩
    · split
      · exact ⟨pushVal_toR _ _, hok_pushValF h⟩
      · split
        · exact ⟨pushVal_toR _ _, hok_pushValF h⟩
        · simp only [asId_toR h, asId_toR h1, gate_toR h2, pushVal_toR, true_and]
          exact hok_pushValF (hok_gateF h2 _ _ _)
  case ltu a b =>
    simp only [stepOp, stepOpF, val_toR, opLtu, opLtuF, gate_toR h, pushVal_toR, true_and]
    exact hok_pushValF (hok_gateF h _ _ _)
  case isZero a | neZero a =>
    simp only [stepOp, stepOpF, val_toR, opZero, opZeroF]
    split
    · exact ⟨pushVal_toR _ _, hok_pushValF h⟩
    · simp only [gate_toR h, pushVal_toR, true_and]; exact hok_pushValF (hok_gateF h _ _ _)
  case mux m t e =>
    have h1 := hok_asMaskF h (valF f m)
    simp only [stepOp, stepOpF, val_toR, opMux, opMuxF, asMask_toR h]
    cases (asMaskF (valF f m) f).1.andFuse? ((valF f t).xorC (valF f e)) with
    | some l => exact ⟨pushVal_toR _ _, hok_pushValF h1⟩
    | none => exact ⟨by simp [FSt.toR, pushVal, pushValF, Array.toList_push], hok_pushValF h1⟩
  all_goals
    try simp only [stepOp, stepOpF, val_toR, opBit0, opBit0F, opMul, opMulF, opRead, opReadF,
      opAlloc, opAllocF, opHashRead, opHashReadF, opHashAlloc, opHashAllocF, opHash, opHashF,
      opCall, opCallF, opHashAl, opHashAlF, opPeek, opPeekF, opLook, opLookF,
      opTread, opTreadF, opBlock, opBlockF, opTwistRd, opTwistRdF, opTwistWr, opTwistWrF]
    try simp (maxDischargeDepth := 32) only [materialize_toR, hok_materializeF, enable_toR, hok_enableF, asMask_toR, hok_asMaskF,
      asId_toR, hok_asIdF, matList_eq, hok_matListF, hok_pushValF, hok_pushValsF, hok_foldl_push, hok_mk,
      callState_toR, hok_callStateF, pushVal_toR, h, and_true]
    try simp [FSt.toR, pushVal, pushValF, pushVals, pushValsF, Array.toList_push, Array.toList_append, List.append_assoc]

/-! #### Field operations and the fold -/

structure FX where
  nslot : Nat
  eenv : Array BinExtLin
  bx : Array BinExtRow

/-- The field state an `FX` stands for. -/
def FX.toX (x : FX) : XSt := ⟨x.nslot, x.eenv.toList, x.bx.toList⟩

def x0F : FX := ⟨0, #[], #[]⟩

def xvalF (x : FX) (i : Nat) : BinExtLin := x.eenv.getD i (ELin.const 0)

theorem xval_toX (x : FX) : xval x.toX = xvalF x := by
  funext i
  simp [xval, xvalF, FX.toX, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

def fieldRowF (a b c : BinExtLin) (st : FSt) (x : FX) : Nat × FSt × FX :=
  (x.nslot, { st with effects := [Effect.field x.bx.size x.nslot] ++ st.effects },
    { x with nslot := x.nslot + 1, bx := x.bx.push ⟨a, b, ELin.add c (ELin.slot x.nslot)⟩ })

theorem fieldRow_toR (a b c : BinExtLin) (st : FSt) (x : FX) :
    fieldRow a b c st.toR x.toX =
      ((fieldRowF a b c st x).1, (fieldRowF a b c st x).2.1.toR, (fieldRowF a b c st x).2.2.toX) := by
  simp [fieldRow, fieldRowF, FSt.toR, FX.toX]

def stepXF (sb : Nat) (p : FSt × FX) : SOp → FSt × FX
  | .extLin c ts => (p.1, { p.2 with eenv := p.2.eenv.push (ELin.ofTermsA c p.2.eenv ts) })
  | .extMul a b =>
    let r := fieldRowF (xvalF p.2 a) (xvalF p.2 b) (ELin.const 0) p.1 p.2
    (r.2.1, { r.2.2 with eenv := r.2.2.eenv.push (ELin.slot r.1) })
  | .extFromWords ws =>
    ({ p.1 with rows := slotPins sb p.2.nslot (ws.map (valF p.1)) ++ p.1.rows },
     { p.2 with nslot := p.2.nslot + 1, eenv := p.2.eenv.push (ELin.slot p.2.nslot) })
  | .extToWords a =>
    let r : Nat × FSt × FX := match ELin.bareSlot? (xvalF p.2 a) with
      | some s => (s, p.1, p.2)
      | none => fieldRowF (ELin.const 0) (ELin.const 0) (xvalF p.2 a) p.1 p.2
    ({ r.2.1 with env := r.2.1.env ++ (slotVals sb r.1).toArray }, r.2.2)
  | op => (stepOpF p.1 op, p.2)

theorem stepX_toR (sb : Nat) {p : FSt × FX} (h : p.1.HOk) (op : SOp) :
    stepX sb (p.1.toR, p.2.toX) op = ((stepXF sb p op).1.toR, (stepXF sb p op).2.toX) ∧
      (stepXF sb p op).1.HOk := by
  obtain ⟨f, x⟩ := p
  cases op
  case extLin c ts =>
    refine ⟨?_, h⟩
    simp [stepX, stepXF, FX.toX, ELin.ofTermsA_eq]
  case extMul a b =>
    refine ⟨?_, h⟩
    simp only [stepX, stepXF, xval_toX, fieldRow_toR]
    simp [FX.toX]
  case extFromWords ws =>
    refine ⟨?_, h⟩
    simp only [stepX, stepXF, val_toR]
    simp [FSt.toR, FX.toX]
  case extToWords a =>
    simp only [stepX, stepXF, xval_toX]
    cases ELin.bareSlot? (xvalF x a)
    · simp only [fieldRow_toR]
      exact ⟨by simp [FSt.toR, fieldRowF], h⟩
    · exact ⟨by simp [FSt.toR], h⟩
  all_goals
    obtain ⟨e, h'⟩ := stepOp_toR h _
    exact ⟨by simp only [stepX, stepXF, e], h'⟩

def stepCOpF (sb : Nat) (p : FSt × FX) : COp → FSt × FX
  | .op o => stepXF sb p o
  | .trapNz a => (opTrapNzF (valF p.1 a) p.1, p.2)

theorem stepCOp_toR (sb : Nat) {p : FSt × FX} (h : p.1.HOk) (op : COp) :
    stepCOp sb (p.1.toR, p.2.toX) op = ((stepCOpF sb p op).1.toR, (stepCOpF sb p op).2.toX) ∧
      (stepCOpF sb p op).1.HOk := by
  cases op with
  | op o => exact stepX_toR sb h o
  | trapNz a => exact ⟨by simp only [stepCOp, stepCOpF, val_toR]; rfl, h⟩

theorem foldl_stepCOpF (sb : Nat) : ∀ (ops : List COp) (p : FSt × FX), p.1.HOk →
    ops.foldl (stepCOp sb) (p.1.toR, p.2.toX) =
      ((ops.foldl (stepCOpF sb) p).1.toR, (ops.foldl (stepCOpF sb) p).2.toX)
  | [], _, _ => rfl
  | op :: ops, p, h => by
    obtain ⟨e, h'⟩ := stepCOp_toR sb h op
    simp only [List.foldl_cons, e]
    exact foldl_stepCOpF sb ops _ h'

/-- `run2` as compiled code runs it (see `FSt`). -/
def run2F (src : SemSrc) : RSt × XSt :=
  let p := (tight src).foldl (stepCOpF src.slotBase) (FSt.ofR (initSt src.regionId src.cost src.ncarry), x0F)
  (p.1.toR, p.2.toX)

/-- The fold of a region's operations, as `tight` rewrites them, from the preamble. -/
def run2 (src : SemSrc) : RSt × XSt :=
  (tight src).foldl (stepCOp src.slotBase) (initSt src.regionId src.cost src.ncarry, x0)

/-- Compiled code runs `run2` as `run2F`: every later definition, `runOps`, `runX` and `compile`
included, calls the `Array` implementation. -/
@[csimp] theorem run2_eq_run2F : @run2 = @run2F := by
  funext src
  have e := foldl_stepCOpF src.slotBase (tight src) (FSt.ofR (initSt src.regionId src.cost src.ncarry), x0F)
    (FSt.hok_ofR _)
  rw [FSt.toR_ofR] at e
  exact e

def runOps (src : SemSrc) : RSt := (run2 src).1

/-- The field state of a region's run. It is the source's own (`run2_snd`): `tight` rewrites no field
operation, so the slot count a region is laid out with is read without running it. -/
def runX (src : SemSrc) : XSt :=
  (src.ops.foldl (stepX src.slotBase) (initSt src.regionId src.cost src.ncarry, x0)).2

theorem inv_foldlC (sb : Nat) : ∀ (ops : List COp) (p : RSt × XSt), Inv cost p.1 → Inv cost (ops.foldl (stepCOp sb) p).1
  | [], _, h => h
  | op :: ops, p, h => inv_foldlC sb ops _ (good_stepC sb p op h)

theorem inv_runOps (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) : Inv src.cost (runOps src) :=
  inv_foldlC _ _ _ (inv_init _ _ _ h1 h64)

/-- Epilogue rows: `fuel_out = oof ? fuel_in : fuel`, `ret0 = raw & ok`. -/
def epilogueRows (st : RSt) (raw : WordLin) (fo : Nat) : List WordAndRow :=
  [⟨raw, st.ok, WordLin.word (fo + 1)⟩,
   muxRow (WordLin.shift wFuelScan (.sar 63)) (WordLin.word wFuelIn) st.fuel fo]

/-- The least `k` with `n ≤ 2 ^ k`. -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The status word: the calls' and the preamble's statuses, and `2` when a trap has run, in the one
row `trapped & 2 = word ^ status`. Without a trap it is the committed status form. -/
def sealStatus (st : RSt) : Nat × RSt :=
  if st.trapped = WordLin.zero then materialize st.status st
  else (st.next, { st with next := st.next + 1,
                           rows := ⟨st.trapped, WordLin.const 2#64, (WordLin.word st.next).xorC st.status⟩ :: st.rows })

theorem sealStatus_spec (st : RSt) (hinv : Inv cost st) :
    Inv cost (sealStatus st).2 ∧ Grow st (sealStatus st).2 ∧
      ∀ w, RowsSat (sealStatus st).2.rows w → w (sealStatus st).1 = st.statusV w := by
  unfold sealStatus
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := materialize_spec st.status st hinv
    refine ⟨h1, h2, fun w hw => ?_⟩
    rw [h3 w hw, RSt.statusV, h, WordLin.eval_zero, BitVec.zero_and, BitVec.xor_zero]
  · refine ⟨inv_of_rows hinv (fun r h => List.mem_cons_of_mem _ h) rfl rfl rfl rfl rfl rfl rfl,
      ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩, fun w hw => ?_⟩
    have := (WordAndRow.sat_iff _ w).mp (hw _ List.mem_cons_self)
    simp only [WordLin.eval_const, WordLin.eval_xorC, WordLin.eval_word] at this
    show w st.next = _
    rw [RSt.statusV, this, BitVec.xor_comm (w _), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def compile (src : SemSrc) : CompiledSemRegion :=
  let p := run2 src
  let st := p.1
  let r1 := sealStatus st
  let s := r1.2
  let fo := s.next
  { src
    circuit := { numWords := if p.2.nslot = 0 then fo + 2 else max (fo + 2) (src.slotBase + 8 * 2 ^ clog2 p.2.nslot),
                 inputWords := 4, outputOffset := fo + 1, outputWords := 1,
                 andRows := (epilogueRows s (val st src.ret) fo ++ s.rows).reverse,
                 mulRows := s.muls.reverse }
    statusWord := r1.1
    fuelOutWord := fo
    ret0Word := fo + 1
    effects := s.effects.reverse
    slotVars := clog2 p.2.nslot
    nslot := p.2.nslot
    bx := p.2.bx }

theorem compile_rows (src : SemSrc) (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    RowsSat (epilogueRows (sealStatus (runOps src)).2 (val (runOps src) src.ret)
      (sealStatus (runOps src)).2.next ++
      (sealStatus (runOps src)).2.rows) w :=
  fun r hr => hsat.1 r (List.mem_reverse.mpr hr)

/-- The invariant holds at the end of a region's body. -/
theorem compile_inv (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (compile src).circuit.Sat w) :
    let s := (sealStatus (runOps src)).2
    Inv src.cost s ∧ RowsSat s.rows w ∧ Grow (runOps src) s ∧ w (compile src).statusWord = (runOps src).statusV w := by
  obtain ⟨hi, hg, hf⟩ := sealStatus_spec _ (inv_runOps src h1 h64)
  have hrows := compile_rows src w hsat
  have hs := fun r hr => hrows r (List.mem_append_right _ hr)
  exact ⟨hi, hs, hg, hf w hs⟩

/-- **Epilogue soundness.** `fuel_out` is `fuel_in` when the region could not pay its own cost and
the running fuel otherwise; `ret0` is the body's value when the lane is enabled and its status is
`0`, else `0`. -/
theorem compile_epilogue_sound (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    w (compile src).statusWord = (runOps src).statusV w ∧
    w (compile src).fuelOutWord =
      (if (w wFuelIn).toNat < src.cost then w wFuelIn else (runOps src).fuel.eval w) ∧
    w (compile src).ret0Word =
      (if w wEn = BitVec.allOnes 64 ∧ w (compile src).statusWord = 0#64
        then (val (runOps src) src.ret).eval w else 0#64) := by
  obtain ⟨hi, hs, hg, hst⟩ := compile_inv src h1 h64 w hsat
  have hrows := compile_rows src w hsat
  have r_ret := hrows _ (List.mem_cons_self)
  have r_fo := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨⟨_, hoof⟩, _, _, a4, _, _⟩ := hi.2.2 w hs
  have hok : (sealStatus (runOps src)).2.ok = (runOps src).ok := hg.ok
  have hfu : (sealStatus (runOps src)).2.fuel = (runOps src).fuel := hg.fuel
  have hst' : (sealStatus (runOps src)).2.statusV w = (runOps src).statusV w := by
    rw [RSt.statusV, RSt.statusV, hg.status, hg.trapped]
  refine ⟨hst, ?_, ?_⟩
  · have hm := (muxRow_sat_iff _ _ _ _ w).mp r_fo
    simp only [WordLin.eval_shift, eval_sar63, WordLin.eval_word, hoof, hfu] at hm
    show w (sealStatus (runOps src)).2.next = _
    rw [hm]
    by_cases hlt : (w wFuelIn).toNat < src.cost
    · simp only [hlt, ↓reduceIte, BitVec.allOnes_and]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (w wFuelIn).getLsbD i <;> cases ((runOps src).fuel.eval w).getLsbD i <;> rfl
    · simp [hlt]
  · have hr := (WordAndRow.sat_iff _ w).mp r_ret
    simp only [WordLin.eval_word] at hr
    show w ((sealStatus (runOps src)).2.next + 1) = _
    rw [← hr, hok]
    rw [hok, hst'] at a4
    have hOm := isMask_eval (hg.ok ▸ hi.1) w
    rw [hst]
    by_cases hc2 : w wEn = BitVec.allOnes 64 ∧ (runOps src).statusV w = 0#64
    · rw [a4.mpr hc2, BitVec.and_allOnes, ite_eq_left hc2]
    · rcases hOm with h0 | h0
      · rw [h0, BitVec.and_zero, ite_eq_right hc2]
      · exact absurd (a4.mp h0) hc2

theorem compile_effOk (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (compile src).circuit.Sat w) : ∀ e ∈ (compile src).effects, EffOk w e := by
  obtain ⟨hi, hs, _, _⟩ := compile_inv src h1 h64 w hsat
  intro e he
  exact ((hi.2.2 w hs).2.2.2.2.2 e (List.mem_reverse.mp he)).1

/-- The fuel facts of a lane whose calls return no more fuel than they were given. -/
theorem compile_fuelAfter (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (compile src).circuit.Sat w) (hret : CallsReturn w (compile src).effects) :
    ((w wFuelScan).sshiftRight 63 = 0#64 → ((runOps src).fuel.eval w).toNat < (w wFuelIn).toNat) ∧
    ∀ e ∈ (compile src).effects, FuelAfter w ((runOps src).fuel.eval w) e := by
  obtain ⟨hi, hs, hg, _⟩ := compile_inv src h1 h64 w hsat
  obtain ⟨_, _, _, _, a5, a6⟩ := hi.2.2 w hs
  have hr : CallsReturn w (sealStatus (runOps src)).2.effects := fun p hp => hret p (List.mem_reverse.mpr hp)
  have hfu : (sealStatus (runOps src)).2.fuel = (runOps src).fuel := hg.fuel
  rw [hfu] at a5 a6
  exact ⟨a5.2 hr, fun e he => (a6 e (List.mem_reverse.mp he)).2 hr⟩

theorem oof_iff (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (compile src).circuit.Sat w) :
    (w wFuelScan).sshiftRight 63 = 0#64 ↔ ¬ (w wFuelIn).toNat < src.cost := by
  obtain ⟨hi, hs, _, _⟩ := compile_inv src h1 h64 w hsat
  rw [(hi.2.2 w hs).1.2]
  by_cases h : (w wFuelIn).toNat < src.cost <;> simp [h]

/-- **A lane ends with no more fuel than it started with**, when its calls do. -/
theorem compile_fuel_le (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) (hret : CallsReturn w (compile src).effects) :
    (w (compile src).fuelOutWord).toNat ≤ (w wFuelIn).toNat := by
  rw [(compile_epilogue_sound src h1 h64 w hsat).2.1]
  split
  · exact Nat.le_refl _
  · rename_i h
    exact Nat.le_of_lt ((compile_fuelAfter src h1 h64 w hsat hret).1 ((oof_iff src h1 h64 w hsat).mpr h))

/-- **Strict fuel descent of every call port.** In a lane whose calls return no more fuel than they
were given, every call port whose `en` word has bit 0 set (the pointer link's "enabled") names a
callee `fuel_in` strictly below its lane's `fuel_in`. -/
theorem compile_calls_fuel_strict (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) (hret : CallsReturn w (compile src).effects) :
    ∀ p, Effect.call p ∈ (compile src).effects → (w p.en).getLsbD 0 = true →
      (w p.fuelIn).toNat < (w wFuelIn).toNat := by
  intro p hp hb
  obtain ⟨⟨hm, _⟩, _⟩ := compile_effOk src h1 h64 w hsat _ hp
  exact ((compile_fuelAfter src h1 h64 w hsat hret).2 _ hp ((mask_bit0 hm).mp hb)).2.2

/-- **A lane ends with no more fuel than any enabled call of it returned, and with less than any
lane it read had at its end.** With `compile_calls_fuel_strict` this orders a lane's calls and
static reads below it (`SemVmRefine.book_sound`'s measure). -/
theorem compile_fuel_out (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) (hret : CallsReturn w (compile src).effects) :
    (∀ p, Effect.call p ∈ (compile src).effects → (w p.en).getLsbD 0 = true →
      (w (compile src).fuelOutWord).toNat ≤ (w p.fuelOut).toNat) ∧
    (∀ p, Effect.look p ∈ (compile src).effects → (w p.en).getLsbD 0 = true →
      (w (compile src).fuelOutWord).toNat < ((p.vals.map w).getD 4 0#64).toNat) := by
  have hfo := (compile_epilogue_sound src h1 h64 w hsat).2.1
  have key := (compile_fuelAfter src h1 h64 w hsat hret).2
  have hnoof := (oof_iff src h1 h64 w hsat).mp
  refine ⟨fun p hp hb => ?_, fun p hp hb => ?_⟩
  · obtain ⟨⟨hm, _⟩, _⟩ := compile_effOk src h1 h64 w hsat _ hp
    obtain ⟨hle, hsc, _⟩ := key _ hp ((mask_bit0 hm).mp hb)
    rw [hfo, ite_eq_right_iff.mpr (fun h => absurd h (hnoof hsc))]; exact hle
  · obtain ⟨⟨hm, _⟩, _⟩ := compile_effOk src h1 h64 w hsat _ hp
    obtain ⟨hlt, hsc⟩ := key _ hp ((mask_bit0 hm).mp hb)
    rw [hfo, ite_eq_right_iff.mpr (fun h => absurd h (hnoof hsc))]; exact hlt

/-- **An enabled static read sits in an enabled lane, with `en = !0`.** -/
theorem compile_look_en (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    ∀ p, Effect.look p ∈ (compile src).effects → (w p.en).getLsbD 0 = true →
      w p.en = BitVec.allOnes 64 ∧ w wEn = BitVec.allOnes 64 := by
  intro p hp hb
  obtain ⟨⟨hm, hl⟩, _⟩ := compile_effOk src h1 h64 w hsat _ hp
  have := (mask_bit0 hm).mp hb
  exact ⟨this, hl this⟩

/-- **An enabled table read sits in an enabled lane, with `en = !0`.** -/
theorem compile_tread_en (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    ∀ p, Effect.tread p ∈ (compile src).effects → (w p.en).getLsbD 0 = true →
      w p.en = BitVec.allOnes 64 ∧ w wEn = BitVec.allOnes 64 := by
  intro p hp hb
  obtain ⟨⟨hm, hl⟩, _⟩ := compile_effOk src h1 h64 w hsat _ hp
  have := (mask_bit0 hm).mp hb
  exact ⟨this, hl this⟩

/-- **An enabled call port reads an enabled lane's `en`.** A call port with `en` bit 0 set has
`en = !0`, the value of an enabled lane's `en` word (`!0`, and `0` for a disabled lane), and sits in
an enabled lane. -/
theorem compile_call_en (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    IsMaskV (w wEn) ∧
    ∀ p, Effect.call p ∈ (compile src).effects → (w p.en).getLsbD 0 = true →
      w p.en = BitVec.allOnes 64 ∧ w wEn = BitVec.allOnes 64 := by
  obtain ⟨hi, hs, _, _⟩ := compile_inv src h1 h64 w hsat
  refine ⟨(hi.2.2 w hs).1.1, fun p hp hb => ?_⟩
  obtain ⟨⟨hm, hl⟩, _⟩ := compile_effOk src h1 h64 w hsat _ hp
  have := (mask_bit0 hm).mp hb
  exact ⟨this, hl this⟩

/-- **A disabled effect's oracles are its disabled values**: `ret0 = 0`, `fuel_out = fuel_in`,
`status = 0` for a call, zero cells for a read, a zero pointer for an allocation, zero digests for
a hash. -/
theorem compile_disabled (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    ∀ e ∈ (compile src).effects, ∀ en, e.enWord? = some en → (w en).getLsbD 0 = false →
      e.Disabled w := by
  intro e he en hen hb
  have h := compile_effOk src h1 h64 w hsat e he
  cases e with
  | call p =>
    cases hen
    exact h.2 ((mask_bit0_false h.1.1).mp hb)
  | read en' a f s =>
    cases hen
    exact h.2 ((mask_bit0_false h.1.1).mp hb)
  | alloc en' ptr cells =>
    cases hen
    exact h.2.1 ((mask_bit0_false h.1.1).mp hb)
  | hash en' ins outs =>
    cases hen
    exact h.2 ((mask_bit0_false h.1.1).mp hb)
  | mul a b lo hi => cases hen
  | field _ _ => cases hen
  | hashAl _ _ => cases hen
  | look p =>
    cases hen
    exact h.2 ((mask_bit0_false h.1.1).mp hb)
  | tread p =>
    cases hen
    exact h.2 ((mask_bit0_false h.1.1).mp hb)
  | block _ _ _ => cases hen
  | twistRd p cell en' a =>
    cases hen
    exact h.2.1 ((mask_bit0_false h.1.1).mp hb)
  | twistWr _ _ => cases hen

/-- **Every port of a compiled region reads what its link needs.** At a satisfying assignment every
port's `en` is a mask set only in an enabled lane (so bit 0 set means `en = !0` in an enabled
lane), and an allocation's arena ports read the cells `ptr ^ i`. -/
theorem compile_ports_sound (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) :
    (∀ p ∈ (compile src).execPorts ++ (compile src).arenaPorts ++ (compile src).hashPorts, EnOk w p.en) ∧
    (∀ en ptr cells, Effect.alloc en ptr cells ∈ (compile src).effects → CellsAt w ptr cells) := by
  have hE := compile_effOk src h1 h64 w hsat
  refine ⟨fun p hp => ?_, fun en ptr cells he => (hE _ he).2.2⟩
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · rcases mem_execPorts.mp hp with ⟨cp, he, rfl⟩ | ⟨lp, he, rfl⟩
    · exact (hE _ he).1
    · exact (hE _ he).1
  · rcases mem_arenaPorts.mp hp with ⟨en, a, f, s, he, rfl⟩ | ⟨en, ptr, cells, c, he, _, rfl⟩
    · exact (hE _ he).1
    · exact (hE _ he).1
  · rcases mem_hashPorts.mp hp with ⟨en, ins, outs, he, rfl⟩ | ⟨ins, outs, _, rfl⟩
    · exact (hE _ he).1
    · obtain ⟨hi, hs, _, _⟩ := compile_inv src h1 h64 w hsat
      exact ⟨(hi.2.2 w hs).1.1, fun h => h⟩

/-- A step's field state depends on the field state alone: not on the word state, not on where the
slot block is. -/
theorem stepX_snd (sb sb' : Nat) {p q : RSt × XSt} (h : p.2 = q.2) (op : SOp) :
    (stepX sb p op).2 = (stepX sb' q op).2 := by
  obtain ⟨_, x⟩ := p
  obtain ⟨_, y⟩ := q
  simp only at h
  subst h
  cases op
  case extLin c ts => rfl
  case extMul a b => rfl
  case extFromWords ws => rfl
  case extToWords a =>
    simp only [stepX]
    cases ELin.bareSlot? (xval x a) <;> rfl
  all_goals rfl

theorem foldl_stepX_snd (sb sb' : Nat) : ∀ (ops : List SOp) (p q : RSt × XSt), p.2 = q.2 →
    (ops.foldl (stepX sb) p).2 = (ops.foldl (stepX sb') q).2
  | [], _, _, h => h
  | _ :: ops, _, _, h => foldl_stepX_snd sb sb' ops _ _ (stepX_snd sb sb' h _)

/-- The field state of a region's run does not depend on where its slot block is. -/
theorem runX_slotBase (i : Nat) (name : String) (c : Nat) (ops : List SOp) (ret s s' k : Nat) :
    runX ⟨i, name, c, ops, ret, s, k⟩ = runX ⟨i, name, c, ops, ret, s', k⟩ :=
  foldl_stepX_snd _ _ _ _ _ rfl

theorem stepX_snd_pure (sb : Nat) (p : RSt × XSt) {o : SOp} (h : isPure o = true) : (stepX sb p o).2 = p.2 := by
  cases o <;> first | rfl | (simp [isPure] at h)

theorem okActs_snd (sb ret : Nat) : ∀ (os : List SOp) (as : List Act) (n : Nat) (defs : List (Option SOp)) (dead : Nat)
    (p q : RSt × XSt), okActs ret n defs dead os as = true → p.2 = q.2 →
      ((os.zipWith Act.on as).foldl (stepCOp sb) p).2 = (os.foldl (stepX sb) q).2
  | [], [], _, _, _, _, _, _, h => h
  | [], _ :: _, _, _, _, _, _, hk, _ => by simp [okActs] at hk
  | _ :: _, [], _, _, _, _, _, hk, _ => by simp [okActs] at hk
  | o :: os, .keep :: as, n, defs, dead, p, q, hk, h => by
    simp only [okActs, Bool.and_eq_true] at hk
    exact okActs_snd sb ret os as _ _ _ _ _ hk.2 (stepX_snd sb sb h o)
  | o :: os, .drop :: as, n, defs, dead, p, q, hk, h => by
    simp only [okActs, Bool.and_eq_true] at hk
    exact okActs_snd sb ret os as _ _ _ _ _ hk.2 (h.trans (stepX_snd_pure sb q hk.1).symm)
  | o :: os, .nz a :: as, n, defs, dead, p, q, hk, h => by
    simp only [okActs, Bool.and_eq_true] at hk
    refine okActs_snd sb ret os as _ _ _ _ _ hk.2 (h.trans ?_)
    cases o <;> first | rfl | (simp at hk)

theorem run2_snd (src : SemSrc) : (run2 src).2 = runX src := by
  unfold run2 runX tight
  dsimp only
  split
  · rename_i h; exact okActs_snd _ _ _ _ _ _ _ _ _ h rfl
  · rw [List.foldl_map]; rfl

/-! #### Which operations commit words only

The helpers that commit a value leave the effects alone, and so does every operation that asks
nothing (`silent`). `tight` keeps what holds of every operation (`tight_holds`) and the list of
those that ask something (`tight_keys`). -/

theorem materialize_effects_eq (l : WordLin) (st : RSt) : (materialize l st).2.effects = st.effects := by
  unfold materialize
  split
  · rfl
  · split <;> rfl

theorem asMask_effects_eq (c : WordLin) (st : RSt) : (asMask c st).2.effects = st.effects := by
  unfold asMask
  split
  · rfl
  · dsimp only
    split
    · split
      · rfl
      · exact materialize_effects_eq _ st
    · exact (materialize_effects_eq _ _).trans (materialize_effects_eq c st)

theorem asId_effects_eq (l : WordLin) (st : RSt) : (asId l st).2.effects = st.effects := by
  unfold asId
  split
  · rfl
  · exact materialize_effects_eq l st

theorem gate_effects_eq (g : Gate) (a b : WordLin) (st : RSt) : (gate g a b st).2.effects = st.effects := by
  unfold gate
  split <;> rfl

theorem enable_effects_eq (c : WordLin) (st : RSt) : (enable c st).2.effects = st.effects := by
  have h1 := asMask_effects_eq c st
  unfold enable
  dsimp only
  split
  · exact (materialize_effects_eq _ _).trans h1
  · exact (gate_effects_eq _ _ _ _).trans h1

theorem matList_effects_eq : ∀ (ls : List WordLin) (st : RSt), (matList ls st).2.effects = st.effects
  | [], _ => rfl
  | l :: ls, st => (matList_effects_eq ls _).trans (materialize_effects_eq l st)

theorem sealStatus_effects_eq (st : RSt) : (sealStatus st).2.effects = st.effects := by
  unfold sealStatus
  split
  · exact materialize_effects_eq _ _
  · rfl

/-- The operations that ask nothing of the lane's surroundings. -/
def silent : SOp → Bool
  | .trap _ | .reserve _ => true
  | o => isPure o

theorem stepOp_silent (st : RSt) {op : SOp} (h : silent op = true) : (stepOp st op).effects = st.effects := by
  cases op <;> first | (exact absurd h Bool.false_ne_true) | skip
  case const | xor | not | reserve => rfl
  case and a b =>
    simp only [stepOp, opAnd]
    split
    · rfl
    · exact gate_effects_eq _ _ _ _
  case or a b =>
    simp only [stepOp, opOr]
    split
    · rfl
    · exact gate_effects_eq _ _ _ _
  case shift a o =>
    simp only [stepOp, opShift]
    split
    · rfl
    · exact materialize_effects_eq _ _
  case add a b | sub a b =>
    simp only [stepOp, opAdd]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact (gate_effects_eq _ _ _ _).trans ((asId_effects_eq _ _).trans (asId_effects_eq _ _))
  case ltu a b => exact gate_effects_eq _ _ _ _
  case isZero a | neZero a =>
    simp only [stepOp, opZero]
    split
    · rfl
    · exact gate_effects_eq _ _ _ _
  case bit0 a => exact asMask_effects_eq _ _
  case mux m t f =>
    simp only [stepOp, opMux]
    split <;> exact asMask_effects_eq _ _
  case trap c => exact asMask_effects_eq _ _

/-- A test of source operations, on the compiler's: a fused trap passes. -/
def COp.holds (g : SOp → Bool) : COp → Bool
  | .op o => g o
  | .trapNz _ => true

theorem tight_holds (g : SOp → Bool) (h0 : g (.const 0#64) = true) (src : SemSrc) (h : src.ops.all g = true) :
    (tight src).all (COp.holds g) = true := by
  have go : ∀ (os : List SOp) (as : List Act), os.all g = true → (os.zipWith Act.on as).all (COp.holds g) = true := by
    intro os
    induction os with
    | nil => intro as _; rfl
    | cons o os ih =>
      intro as h
      cases as with
      | nil => rfl
      | cons a as =>
        rw [List.all_cons, Bool.and_eq_true] at h
        rw [List.zipWith_cons_cons, List.all_cons, ih as h.2, Bool.and_true]
        cases a
        · exact h.1
        · exact h0
        · rfl
  unfold tight
  dsimp only
  split
  · exact go _ _ h
  · rw [List.all_map]; exact h

/-- What a source operation is known by, on the compiler's: a fused trap is known by nothing. -/
def COp.key {α : Type} (k : SOp → Option α) : COp → Option α
  | .op o => k o
  | .trapNz _ => none

theorem tight_keys {α : Type} (k : SOp → Option α) (hk : ∀ o, silent o = true → k o = none) (src : SemSrc) :
    (tight src).filterMap (COp.key k) = src.ops.filterMap k := by
  have pure_silent : ∀ {o : SOp}, isPure o = true → silent o = true := by
    intro o h; cases o <;> first | rfl | exact h
  have go : ∀ (os : List SOp) (as : List Act) (n : Nat) (defs : List (Option SOp)) (dead : Nat),
      okActs src.ret n defs dead os as = true → (os.zipWith Act.on as).filterMap (COp.key k) = os.filterMap k := by
    intro os
    induction os with
    | nil => intro as _ _ _ _; rfl
    | cons o os ih =>
      intro as n defs dead h
      cases as with
      | nil => simp [okActs] at h
      | cons a as =>
        rw [List.zipWith_cons_cons]
        cases a with
        | keep =>
          simp only [okActs, Bool.and_eq_true] at h
          rw [List.filterMap_cons, List.filterMap_cons, ih as _ _ _ h.2]; rfl
        | drop =>
          simp only [okActs, Bool.and_eq_true] at h
          rw [List.filterMap_cons_none (show COp.key k (Act.on o .drop) = none from hk _ rfl),
            List.filterMap_cons_none (hk o (pure_silent h.1)), ih as _ _ _ h.2]
        | nz b =>
          simp only [okActs, Bool.and_eq_true] at h
          have ho : silent o = true := by cases o <;> first | rfl | (simp at h)
          rw [List.filterMap_cons_none (show COp.key k (Act.on o (.nz b)) = none from rfl),
            List.filterMap_cons_none (hk o ho), ih as _ _ _ h.2]
  unfold tight
  dsimp only
  split
  · rename_i h; exact go _ _ _ _ _ h
  · rw [List.filterMap_map]; rfl

theorem compile_nslot (src : SemSrc) : (compile src).nslot = (runX src).nslot := by
  rw [← run2_snd]; rfl

theorem compile_bx (src : SemSrc) : (compile src).bx = (runX src).bx := by
  rw [← run2_snd]; rfl
end SemReg

structure PB where
  nvals : Nat
  nexts : Nat
  ops : List SOp

/-- A source program under construction: a list of operations over value ids. -/
abbrev SP := StateM PB

namespace SP

def emit (op : SOp) : SP Nat := do
  let s ← get
  set { s with nvals := s.nvals + op.outs, ops := op :: s.ops : PB }
  return s.nvals

/-- Emit an operation producing a field value; returns its id. -/
def emitE (op : SOp) : SP Nat := do
  let s ← get
  set { s with nexts := s.nexts + 1, ops := op :: s.ops : PB }
  return s.nexts

def arg0 : SP Nat := pure 0
def arg1 : SP Nat := pure 1
def const (c : BitVec 64) : SP Nat := emit (.const c)
def xor (a b : Nat) : SP Nat := emit (.xor a b)
def not (a : Nat) : SP Nat := emit (.not a)
def and (a b : Nat) : SP Nat := emit (.and a b)
def or (a b : Nat) : SP Nat := emit (.or a b)
def shift (a : Nat) (op : ShiftOp) : SP Nat := emit (.shift a op)
def shl (a : Nat) (s : UInt8) : SP Nat := shift a (.sll s)
def shr (a : Nat) (s : UInt8) : SP Nat := shift a (.srl s)
def rotr64 (a : Nat) (s : UInt8) : SP Nat := shift a (.rotr64 s)
def add (a b : Nat) : SP Nat := emit (.add a b)
def sub (a b : Nat) : SP Nat := emit (.sub a b)
def addK (a : Nat) (k : BitVec 64) : SP Nat := do let c ← const k; add a c
def subK (a : Nat) (k : BitVec 64) : SP Nat := do let c ← const k; sub a c
def mul (a b : Nat) : SP (Nat × Nat) := do let lo ← emit (.mul a b); return (lo, lo + 1)
def ltu (a b : Nat) : SP Nat := emit (.ltu a b)
def isZero (a : Nat) : SP Nat := emit (.isZero a)
def neZero (a : Nat) : SP Nat := emit (.neZero a)
def eq (a b : Nat) : SP Nat := do let x ← xor a b; isZero x
def bit0 (a : Nat) : SP Nat := emit (.bit0 a)
def mux (m t f : Nat) : SP Nat := emit (.mux m t f)
def trapIf (c : Nat) : SP Unit := do let _ ← emit (.trap c); return ()
def consRead (c p : Nat) : SP (Nat × Nat) := do let a ← emit (.consRead c p); return (a, a + 1)
def consAlloc (c f s : Nat) : SP Nat := emit (.consAlloc c f s)
def hashRead (c p : Nat) : SP (Nat × Nat × Nat × Nat) := do
  let a ← emit (.hashRead c p); return (a, a + 1, a + 2, a + 3)
def hashAlloc (c v0 v1 v2 v3 : Nat) : SP Nat := emit (.hashAlloc c v0 v1 v2 v3)
def hash64 (c : Nat) (ins : List Nat) : SP (Nat × Nat × Nat × Nat) := do
  let a ← emit (.hash c ins); return (a, a + 1, a + 2, a + 3)
def call (c callee a0 a1 : Nat) : SP Nat := emit (.call c callee a0 a1 [] false)
/-- A call that also passes the carried words `carry` (the callee's `ncarry` of them). -/
def callC (c callee a0 a1 : Nat) (carry : List Nat) : SP Nat := emit (.call c callee a0 a1 carry false)
/-- An adjacent call: answered by the next lane of this region (`callee` must be its id). -/
def callNext (c callee a0 a1 : Nat) (carry : List Nat := []) : SP Nat := emit (.call c callee a0 a1 carry true)
/-- A positional call directly targeting physical row `0` of region `src` (same call and fuel
semantics, certified by `AdjacentLinkCo`'s `.row 0` link so the callee's entry origin is pinned). -/
def callRow0 (c src a0 a1 : Nat) (carry : List Nat := []) : SP Nat := emit (.callRow0 c src a0 a1 carry)
/-- An aligned hash of `ins` with `nout` output words (their first id). -/
def hashAl (ins : List Nat) (nout : Nat) : SP Nat := emit (.hashAl ins nout)
/-- A keyed static read under `c`: the lane of region `src` that ran on `(a0, a1)` and the carried
words `carry`, at `pos`. The values `fuel_in, ret0, fuel_out, status` of its record. -/
def look (c src : Nat) (pos : StaticAt) (a0 a1 : Nat) (carry : List Nat := []) : SP (List Nat) := do
  let a ← emit (.look c src pos a0 a1 carry)
  return (List.range 4).map (a + ·)
/-- A static read by position under `c`: whatever lane of region `src` (with `ncarry` carried
inputs) is at `pos`. The values `arg0, arg1, fuel_in, ret0, fuel_out, status, carry..` of its
record. It names the lane the reader means only where the row is pinned (a keyed read of it, or
the adjacent links from a row a keyed read pins). -/
def peek (c src : Nat) (pos : StaticAt) (ncarry : Nat := 0) : SP (List Nat) := do
  let a ← emit (.peek c src pos ncarry)
  return (List.range (6 + ncarry)).map (a + ·)
/-- A read under condition `c` of the row of the public table `tbl` that the word `key` names:
its `n` words (`n` the rows' width), checked by the link at the row `pos` names. -/
def tread (c key : Nat) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat) : SP (List Nat) := do
  let a ← emit (.tread c key tbl pos n)
  return (List.range n).map (a + ·)
/-- The circuit `c` hosted as a block of the region's rows on the values `ins`: its output values. -/
def block (c : HostedCircuit) (ins : List Nat) : SP (List Nat) := do
  let a ← emit (.block c ins)
  return (List.range c.val.outputWords).map (a + ·)
/-- The aligned Keccak-p permutation of a 25-word state. -/
def perm (st : List Nat) : SP (List Nat) := do
  let a ← hashAl st 25; return (List.range 25).map (a + ·)
/-- `c + Σ_i κ_i · x_{a_i}^(2^{f_i})`: products by constants are not field rows. -/
def extLinC (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) : SP Nat := emitE (.extLin c ts)
/-- `c + Σ_i x_{a_i}^(2^{f_i})`. -/
def extLin (c : BinExt320) (ts : List (Nat × Nat)) : SP Nat := extLinC c (ts.map fun t => (t.1, t.2, 1))
def extConst (c : BinExt320) : SP Nat := extLinC c []
def extAdd (a b : Nat) : SP Nat := extLin 0 [(a, 0), (b, 0)]
/-- `κ · a` for a constant `κ`. -/
def extScale (k : BinExt320) (a : Nat) : SP Nat := extLinC 0 [(a, 0, k)]
def extMul (a b : Nat) : SP Nat := emitE (.extMul a b)
def extFromWords (ws : List Nat) : SP Nat := emitE (.extFromWords ws)
def extToWords (a : Nat) : SP (List Nat) := do
  let i ← emit (.extToWords a); return [i, i + 1, i + 2, i + 3, i + 4]

/-- The source of a region whose body is `prog` (returning the value of `ret0`). With field
values, the slot block goes at the first multiple of its size past the body's words (the body's
word count does not depend on where the block is). -/
def regionC (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat) : SemSrc :=
  let r := prog.run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  let src : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }
  let n := (SemReg.runX src).nslot
  if n = 0 then src else
    let blk := 8 * 2 ^ SemReg.clog2 n
    let body := (SemReg.compile { src with slotBase := 2 ^ 40 }).ret0Word + 1
    { src with slotBase := (body + blk - 1) / blk * blk }

/-- `regionC` as compiled code runs it: the slot count read off the probe compile (equal to
`runX`'s by `SemReg.run2_snd_slotBase`), so a region with field values runs its operations twice
(the probe here and the compile of the book), not three times. -/
def regionCF (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat) : SemSrc :=
  let r := prog.run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  let src : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }
  let probe := SemReg.compile { src with slotBase := 2 ^ 40 }
  let n := probe.nslot
  if n = 0 then src else
    let blk := 8 * 2 ^ SemReg.clog2 n
    let body := probe.ret0Word + 1
    { src with slotBase := (body + blk - 1) / blk * blk }

@[csimp] theorem regionC_eq_regionCF : @regionC = @regionCF := by
  funext regionId name cost ncarry prog
  simp only [regionC, regionCF, SemReg.compile_nslot]
  have e := fun i name c ops ret k => SemReg.runX_slotBase i name c ops ret (2 ^ 40) 0 k
  simp only [e]

/-- A region without carried inputs. -/
def region (regionId : Nat) (name : String) (cost : Nat) (prog : SP Nat) : SemSrc := regionC regionId name cost 0 prog

/-- Carried input `i`'s value id (after `arg0`, `arg1`). -/
def carryIn (i : Nat) : SP Nat := pure (2 + i)

end SP

/-! ## 5. The books -/

inductive SemHashKind where
  | keccak256
  | turboShake12
  deriving DecidableEq, Repr

/-- A book: its regions' sources, compiled by `SemBook.regions`. -/
structure SemBook where
  name : String
  hashKind : SemHashKind
  rootMode : SemRootMode
  srcs : List SemSrc
  deriving DecidableEq, Repr

def SemBook.regions (b : SemBook) : List CompiledSemRegion := b.srcs.map SemReg.compile

/-- `eval_tree`: read the node `(tag, payload)`; a leaf (`tag = 0`) calls `leaf_transform`, a
branch (`tag = 1`) reads its children, evaluates both, allocates their pair and mixes them, a bonus
(`tag = 2`) calls `bonus_untaken`. -/
def evalTreeSrc : SemSrc := SP.region 0 "eval_tree" 2 do
  let one ← SP.const 1#64
  let two ← SP.const 2#64
  let seven ← SP.const 7#64
  let r0Id ← SP.const 0#64
  let r1Id ← SP.const 1#64
  let r2Id ← SP.const 2#64
  let zeroW ← SP.const 0#64
  let a0 ← SP.arg0
  let (tag, payload) ← SP.consRead one a0
  let isLeaf ← SP.isZero tag
  let isBranch ← SP.eq tag one
  let isBonus ← SP.eq tag two
  let leafRet ← SP.call isLeaf r1Id payload zeroW
  let (leftPtr, rightPtr) ← SP.consRead isBranch payload
  let leftVal ← SP.call isBranch r0Id leftPtr zeroW
  let rightVal ← SP.call isBranch r0Id rightPtr zeroW
  let _ ← SP.consAlloc isBranch leftVal rightVal
  let sumLr ← SP.add leftVal rightVal
  let andLr ← SP.and leftVal rightVal
  let shlAnd ← SP.shl andLr 1
  let mixed ← SP.xor sumLr shlAnd
  let branchRet ← SP.add mixed seven
  let bonusRet ← SP.call isBonus r2Id payload zeroW
  let resLb ← SP.mux isBranch branchRet bonusRet
  SP.mux isLeaf leafRet resLb

/-- **Book 1: `nanobend_adt_tree` (`3` regions: `eval_tree`, `leaf_transform`, `bonus_untaken`).** -/
def recursiveTreeBook : SemBook :=
  let reg1 := SP.region 1 "leaf_transform" 1 do
    let x ← SP.arg0
    let x2 ← SP.add x x
    let x3 ← SP.add x2 x
    let xShr2 ← SP.shr x 2
    SP.xor x3 xShr2
  let reg2 := SP.region 2 "bonus_untaken" 1 do
    let x ← SP.arg0
    let rx ← SP.rotr64 x 13
    let k ← SP.const 0xBEEF#64
    SP.xor rx k
  { name := "nanobend_adt_tree"
    hashKind := .keccak256
    rootMode := .retWord
    srcs := [evalTreeSrc, reg1, reg2] }

/-- `merkle_while_step`: while the path is not empty, read its step `(is_right, sibling)`, read the
current and sibling hash records, hash them in order, allocate the parent and recurse on it. With
`kinds` the hash is an aligned port and the self-call an adjacent one (the same program; only the
connections differ). -/
def merkleStepSrcK (kinds : Bool) : SemSrc := SP.region 0 "merkle_while_step" 3 do
  let curPtr ← SP.arg0
  let pathPtr ← SP.arg1
  let selfId ← SP.const 0#64
  let cont ← SP.neZero pathPtr
  let (metaPtr, nextPathPtr) ← SP.consRead cont pathPtr
  let (isRightBit, sibPtr) ← SP.consRead cont metaPtr
  let isRight ← SP.bit0 isRightBit
  let (c0, c1, c2, c3) ← SP.hashRead cont curPtr
  let (s0, s1, s2, s3) ← SP.hashRead cont sibPtr
  let l0 ← SP.mux isRight s0 c0
  let r0 ← SP.mux isRight c0 s0
  let l1 ← SP.mux isRight s1 c1
  let r1 ← SP.mux isRight c1 s1
  let l2 ← SP.mux isRight s2 c2
  let r2 ← SP.mux isRight c2 s2
  let l3 ← SP.mux isRight s3 c3
  let r3 ← SP.mux isRight c3 s3
  let (p0, p1, p2, p3) ← if kinds then do
      let a ← SP.hashAl [l0, l1, l2, l3, r0, r1, r2, r3] 4
      pure (a, a + 1, a + 2, a + 3)
    else SP.hash64 cont [l0, l1, l2, l3, r0, r1, r2, r3]
  let parentPtr ← SP.hashAlloc cont p0 p1 p2 p3
  let loopRetPtr ← if kinds then SP.callNext cont selfId parentPtr nextPathPtr else SP.call cont selfId parentPtr nextPathPtr
  SP.mux cont loopRetPtr curPtr

def merkleStepSrc : SemSrc := merkleStepSrcK false

/-- **Book 2: `lazy_merkle_dag_while` (`1` region: `merkle_while_step`).** -/
def lazyMerkleLoopBook : SemBook :=
  { name := "lazy_merkle_dag_while"
    hashKind := .keccak256
    rootMode := .arenaHashPtr
    srcs := [merkleStepSrc] }

/-- **Book 3: `dynamic_contract_book` (`4` regions, incl. `IntMul64Row` in `contract_mul64`).** -/
def dynamicDispatchBook : SemBook :=
  let reg0 := SP.region 0 "router" 1 do
    let acc ← SP.arg0
    let listPtr ← SP.arg1
    let selfId ← SP.const 0#64
    let cont ← SP.neZero listPtr
    let (cmdPtr, nextList) ← SP.consRead cont listPtr
    let (targetContractId, cmdArg) ← SP.consRead cont cmdPtr
    let newAcc ← SP.call cont targetContractId acc cmdArg
    let finalAcc ← SP.call cont selfId newAcc nextList
    SP.mux cont finalAcc acc
  let reg1 := SP.region 1 "contract_add_rot" 2 do
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let sum ← SP.add a0 a1
    let rot ← SP.rotr64 sum 7
    let k ← SP.const 0x1337#64
    SP.xor rot k
  let reg2 := SP.region 2 "contract_mul64" 3 do
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let (lo, hi) ← SP.mul a0 a1
    SP.xor lo hi
  let reg3 := SP.region 3 "contract_unused" 2 do
    let a0 ← SP.arg0
    let c ← SP.const 0xDEADBEEF#64
    SP.xor a0 c
  { name := "dynamic_contract_book"
    hashKind := .keccak256
    rootMode := .retWord
    srcs := [reg0, reg1, reg2, reg3] }

/-- **Book 4: `guarded_trap` (`1` region: `guarded_op`, trapping when `arg0 == 0xBAD`).** -/
def guardedTrapBook : SemBook :=
  let reg0 := SP.region 0 "guarded_op" 2 do
    let a0 ← SP.arg0
    let badK ← SP.const 0xBAD#64
    let isBad ← SP.eq a0 badK
    SP.trapIf isBad
    SP.addK a0 1#64
  { name := "guarded_trap"
    hashKind := .keccak256
    rootMode := .retWord
    srcs := [reg0] }

private def skewedTierSrc (id : Nat) (name : String) (childId : Nat) : SemSrc :=
  SP.region id name 1 do
    let one ← SP.const 1#64
    let cid ← SP.const (BitVec.ofNat 64 childId)
    let x ← SP.arg0
    let y ← SP.arg1
    let mut acc ← SP.const (0x9E3779B97F4A7C15#64 * BitVec.ofNat 64 (id + 1))
    for arm in List.range 4 do
      let subX ← SP.addK x (BitVec.ofNat 64 arm * 0x10000003#64 + 1#64)
      let subY ← SP.rotr64 y (UInt8.ofNat ((arm * 7 + 3) % 64))
      let childRet ← SP.call one cid subX subY
      let mixed ← SP.add acc childRet
      acc ← SP.rotr64 mixed (UInt8.ofNat ((arm * 11 + 5) % 64))
    return acc

/-- **Book 5: `skewed_multi_region_book` (`6` regions: 4 fan-out tiers + hot kernel + untaken).** -/
def skewedMultiRegionBook : SemBook :=
  let reg4 := SP.region 4 "hot_inner_kernel" 1 do
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let mut s ← SP.add a0 a1
    for step in List.range 6 do
      let rot ← SP.rotr64 s (UInt8.ofNat (step * 9 + 7))
      let masked ← SP.and s rot
      let shifted ← SP.shl masked (UInt8.ofNat ((step % 4) + 1))
      let added ← SP.addK shifted (0x517CC1B727220A95#64 * BitVec.ofNat 64 (step + 1))
      s ← SP.xor s added
    return s
  let reg5 := SP.region 5 "untaken_fallback" 1 do
    let a0 ← SP.arg0
    let deadC ← SP.const 0xDEADC0DE#64
    SP.xor a0 deadC
  { name := "skewed_multi_region_book"
    hashKind := .keccak256
    rootMode := .retWord
    srcs := [skewedTierSrc 0 "tier0_entry" 1, skewedTierSrc 1 "tier1_fanout" 2,
      skewedTierSrc 2 "tier2_fanout" 3, skewedTierSrc 3 "tier3_fanout" 4, reg4, reg5] }

/-- **Book 6: `oblivious_branch_and_loop` (`4` regions: `dispatch`, `branch_even`, `branch_odd`, `countdown_loop`).** -/
def obliviousBranchLoopBook : SemBook :=
  let reg0 := SP.region 0 "dispatch" 1 do
    let one ← SP.const 1#64
    let r1Id ← SP.const 1#64
    let r2Id ← SP.const 2#64
    let r3Id ← SP.const 3#64
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let isOdd ← SP.bit0 a0
    let isEven ← SP.not isOdd
    let evenRet ← SP.call isEven r1Id a0 a1
    let oddRet ← SP.call isOdd r2Id a0 a1
    let brRet ← SP.mux isOdd oddRet evenRet
    SP.call one r3Id brRet a1
  let reg1 := SP.region 1 "branch_even" 1 do
    let a0 ← SP.arg0
    SP.addK a0 0x1111#64
  let reg2 := SP.region 2 "branch_odd" 1 do
    let a0 ← SP.arg0
    let k2 ← SP.const 0x2222#64
    let x2 ← SP.xor a0 k2
    SP.addK x2 7#64
  let reg3 := SP.region 3 "countdown_loop" 1 do
    let selfId ← SP.const 3#64
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let cont ← SP.neZero a1
    let nextN ← SP.subK a1 1#64
    let rotAcc ← SP.rotr64 a0 5
    let nextAcc ← SP.addK rotAcc 0x9E37#64
    let recRet ← SP.call cont selfId nextAcc nextN
    SP.mux cont recRet a0
  { name := "oblivious_branch_and_loop"
    hashKind := .turboShake12
    rootMode := .retWord
    srcs := [reg0, reg1, reg2, reg3] }

/-- **Book 7: `secret_trip_count_oblivious` (`2` regions: `secret_loop_entry`, `secret_countdown`).**
The trip count is the first word of the arena cell `arg0`. -/
def secretTripCountBook : SemBook :=
  let reg0 := SP.region 0 "secret_loop_entry" 2 do
    let one ← SP.const 1#64
    let r1Id ← SP.const 1#64
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let (secretIters, _) ← SP.consRead one a0
    let _ ← SP.call one r1Id a1 secretIters
    let tag ← SP.const 0xCAFEBABE#64
    SP.xor a1 tag
  let reg1 := SP.region 1 "secret_countdown" 3 do
    let selfId ← SP.const 1#64
    let a0 ← SP.arg0
    let a1 ← SP.arg1
    let cont ← SP.neZero a1
    let nextN ← SP.subK a1 1#64
    let rotAcc ← SP.rotr64 a0 13
    let nextAcc ← SP.addK rotAcc 0x9E3779B9#64
    let recRet ← SP.call cont selfId nextAcc nextN
    SP.mux cont recRet a0
  { name := "secret_trip_count_oblivious"
    hashKind := .turboShake12
    rootMode := .retWord
    srcs := [reg0, reg1] }

/-- `X = domain_node(2)`, and the weights `1 / (X + 1)`, `1 / (X (X + 1))` of a degree-2 round
message `[p(0), p(X)]` (`dsig_field::sumcheck::verifier_round`). -/
def scX : BinExt320 := BinExt320.ofWords 2 0 0 0 0
def scK1 : BinExt320 := BinExt320.ofWords 0xfffffffffffffff6 0 0 0 0
def scK2 : BinExt320 := BinExt320.ofWords 0x7ffffffffffffffb 0 0 0 0

theorem scK1_spec : scK1 * (scX + 1) = 1 := by decide +kernel
theorem scK2_spec : scK2 * (scX * (scX + 1)) = 1 := by decide +kernel

/-- One round of a degree-2 sum-check, the inner loop of every verifier: the round at cell
`arg0` holds `claim, p(0), p(X), r` (twenty words, cells `arg0 .. arg0 + 10`), the next round's claim
is at cell `arg0 + 16`. With `p(1) = claim + p(0)`, `p(r) = p(0) + r (claim + c2 (1 + r))` where
`c2 = K1 claim + K2 (p(X) + p(0))`: four field rows. A round whose `p(r)` is not the next claim
traps; with `arg1 > 1` rounds left the region runs the next round by calling itself. -/
def sumcheckRoundSrcK (adj : Bool) : SemSrc := SP.region 0 "sumcheck_round" 1 do
  let p ← SP.arg0
  let n ← SP.arg1
  let one ← SP.const 1#64
  let (c0, c1, c2, c3) ← SP.hashRead one p
  let q2 ← SP.const 2#64
  let p2 ← SP.xor p q2
  let (c4, a0, a1, a2) ← SP.hashRead one p2
  let q4 ← SP.const 4#64
  let p4 ← SP.xor p q4
  let (a3, a4, b0, b1) ← SP.hashRead one p4
  let q6 ← SP.const 6#64
  let p6 ← SP.xor p q6
  let (b2, b3, b4, r0) ← SP.hashRead one p6
  let q8 ← SP.const 8#64
  let p8 ← SP.xor p q8
  let (r1, r2, r3, r4) ← SP.hashRead one p8
  let nx ← SP.addK p 16#64
  let (v0, v1, v2, v3) ← SP.hashRead one nx
  let nx2 ← SP.xor nx q2
  let (v4, _) ← SP.consRead one nx2
  let d0 ← SP.xor b0 a0
  let d1 ← SP.xor b1 a1
  let d2 ← SP.xor b2 a2
  let d3 ← SP.xor b3 a3
  let d4 ← SP.xor b4 a4
  let claim ← SP.extFromWords [c0, c1, c2, c3, c4]
  let dX ← SP.extFromWords [d0, d1, d2, d3, d4]
  let r ← SP.extFromWords [r0, r1, r2, r3, r4]
  let cc ← SP.extLinC 0 [(claim, 0, scK1), (dX, 0, scK2)]
  let rp1 ← SP.extLin 1 [(r, 0)]
  let m ← SP.extMul cc rp1
  let cm ← SP.extAdd claim m
  let y ← SP.extMul r cm
  let ys ← SP.extToWords y
  let z0 ← SP.xor (ys.getD 0 0) a0
  let z1 ← SP.xor (ys.getD 1 0) a1
  let z2 ← SP.xor (ys.getD 2 0) a2
  let z3 ← SP.xor (ys.getD 3 0) a3
  let z4 ← SP.xor (ys.getD 4 0) a4
  let u0 ← SP.xor z0 v0
  let u1 ← SP.xor z1 v1
  let u2 ← SP.xor z2 v2
  let u3 ← SP.xor z3 v3
  let u4 ← SP.xor z4 v4
  let o1 ← SP.or u0 u1
  let o2 ← SP.or o1 u2
  let o3 ← SP.or o2 u3
  let o4 ← SP.or o3 u4
  let bad ← SP.neZero o4
  SP.trapIf bad
  let more ← SP.ltu one n
  let nm1 ← SP.subK n 1#64
  let selfId ← SP.const 0#64
  let _ ← if adj then SP.callNext more selfId nx nm1 else SP.call more selfId nx nm1
  SP.const 0#64

def sumcheckRoundSrc : SemSrc := sumcheckRoundSrcK false

/-- `arg1` rounds of a degree-2 sum-check from the round at cell `arg0` (stage 1 of the recursion:
field rows in a region). -/
def sumcheckRoundsBook : SemBook :=
  { name := "sumcheck_rounds"
    hashKind := .keccak256
    rootMode := .retWord
    srcs := [sumcheckRoundSrc] }

/-! ### Books written with adjacent and aligned ports

The same programs with other connections, and the ones only the new kinds make cheap: a loop's
state carried by adjacency in the row's words, a Keccak permutation per row by an aligned port. -/

/-- `lazyMerkleLoopBook` with its hash aligned and its loop adjacent. -/
def lazyMerkleAdjBook : SemBook :=
  { name := "lazy_merkle_adjacent", hashKind := .keccak256, rootMode := .arenaHashPtr, srcs := [merkleStepSrcK true] }

/-- `sumcheckRoundsBook` with its loop adjacent. -/
def sumcheckRoundsAdjBook : SemBook :=
  { name := "sumcheck_rounds_adjacent", hashKind := .keccak256, rootMode := .retWord, srcs := [sumcheckRoundSrcK true] }

/-- The twiddles of the final codeword's butterfly (`BinPcsVerify.fcLayer`, `pcs.rs`
`final_codeword`) at the `2^27` plan row (`Subspaces::new(24, 22)`, final steps `12 + s`): for
`s = 3, 2, 1, 0` (block half `2^(3 - s)`), `twiddle(12 + s, j)` for `j < 2^(3 - s)`. -/
def fcTwiddles : List (List Nat) :=
  [ [0x0000000000000000],
    [0x0000000000000000, 0x0001111a114049f1],
    [0x0000000000000000, 0x0001001b015158ea, 0x45ccb83249f1be7c, 0x45cdb82948a0e696],
    [0x0000000000000000, 0x0001001a01001dba, 0x06a010eaa662ce72, 0x06a110f0a762d3c8,
     0x8990493fb441ddcc, 0x89914925b541c076, 0x8f3059d5122313be, 0x8f3159cf13230e04] ]

/-- One `fcLayer` of 16 values with block half `half` and twiddles `tws`: `lo = a + tw · o`,
`hi = lo + o` at positions `base + 2j, base + 2j + 1`. With `coef` the product by the twiddle is a
coefficient of the linear form; without it, a field row (`extMul` by the constant). A zero twiddle
costs nothing either way. -/
def fcLayerSP (coef : Bool) (half : Nat) (tws : List Nat) (cur : List Nat) : SP (List Nat) := do
  let pairs ← (List.range 8).mapM fun q => do
    let base := q / half * (2 * half)
    let j := q % half
    let a := cur.getD (base + j) 0
    let o := cur.getD (base + half + j) 0
    let tw := tws.getD j 0
    let lo ← if tw = 0 then pure a
      else if coef then SP.extLinC 0 [(a, 0, 1), (o, 0, BinExt320.ofWords tw 0 0 0 0)]
      else do
        let t ← SP.extConst (BinExt320.ofWords tw 0 0 0 0)
        let m ← SP.extMul o t
        SP.extAdd a m
    let hi ← SP.extAdd lo o
    return [lo, hi]
  return pairs.flatten

/-- **A field-row workload: the final codeword's butterfly.** Region 0 starts a chain of
`arg0 ≥ 1` rows of region 1 from seed `arg1`; each row reads 16 coefficients from words
(`(seed ⊕ (i + 1) · K, seed, 0, 0, 0)`, in the codeword's order, the bit reversal done), runs the
four `fcLayer`s (half `1, 2, 4, 8`) of a 16-point final codeword
with the `2^27` row's twiddles (`fcTwiddles`), XORs the 80 limbs of the codeword into one word and
passes it to the next row as the seed; the last row returns it. `coef` puts the products by
twiddles in the linear forms. -/
def fcButterflyBook (coef : Bool) : SemBook :=
  let start := SP.region 0 "fc_butterfly_start" 1 do
    let one ← SP.const 1#64
    let chainId ← SP.const 1#64
    let n ← SP.arg0
    let sd ← SP.arg1
    SP.call one chainId n sd
  let row := SP.region 1 "fc_butterfly_row" 1 do
    let one ← SP.const 1#64
    let selfId ← SP.const 1#64
    let z ← SP.const 0#64
    let n ← SP.arg0
    let sd ← SP.arg1
    let cs ← (List.range 16).mapM fun i => do
      let k ← SP.const (BitVec.ofNat 64 ((i + 1) * 0x9E3779B97F4A7C15))
      let w ← SP.xor sd k
      SP.extFromWords [w, sd, z, z, z]
    let l3 ← fcLayerSP coef 1 (fcTwiddles.getD 0 []) cs
    let l2 ← fcLayerSP coef 2 (fcTwiddles.getD 1 []) l3
    let l1 ← fcLayerSP coef 4 (fcTwiddles.getD 2 []) l2
    let l0 ← fcLayerSP coef 8 (fcTwiddles.getD 3 []) l1
    let ws ← l0.mapM SP.extToWords
    let acc ← ws.flatten.foldlM (fun acc w => SP.xor acc w) z
    let more ← SP.ltu one n
    let n1 ← SP.subK n 1#64
    let r ← SP.callNext more selfId n1 acc
    SP.mux more r acc
  { name := if coef then "fc_butterfly" else "fc_butterfly_rows", hashKind := .keccak256,
    rootMode := .retWord, srcs := [start, row] }

/-- **The phase-1 instance: a permutation chain.** Region 0 (called by the entry) starts a chain
of `arg0 ≥ 1` rows of region 1 on the zero state; each row of region 1 permutes its carried
25-word state with an aligned Keccak-p port and passes the result to the next row by an adjacent
call; the last row returns word 0 of `Keccak-p^arg0(0)`. -/
def permChainBook : SemBook :=
  let start := SP.region 0 "perm_chain_start" 1 do
    let one ← SP.const 1#64
    let chainId ← SP.const 1#64
    let z ← SP.const 0#64
    let n ← SP.arg0
    SP.callC one chainId n z (List.replicate 25 z)
  let chain := SP.regionC 1 "perm_chain_row" 1 25 do
    let one ← SP.const 1#64
    let selfId ← SP.const 1#64
    let n ← SP.arg0
    let st ← (List.range 25).mapM SP.carryIn
    let out ← SP.perm st
    let more ← SP.ltu one n
    let n1 ← SP.subK n 1#64
    let z ← SP.const 0#64
    let r ← SP.callNext more selfId n1 z out
    SP.mux more r (out.getD 0 0)
  { name := "perm_chain", hashKind := .turboShake12, rootMode := .retWord, srcs := [start, chain] }

/-- The Merkle-path walk with the running digest carried by adjacency (no arena write or read of
it per level): region 0 reads the leaf and starts the chain; each row of region 1 hashes its
carried digest with the sibling (aligned) and passes the parent to the next row; the last row
writes the root to the arena and returns its pointer. -/
def lazyMerkleCarryBook : SemBook :=
  let start := SP.region 0 "merkle_carry_start" 1 do
    let one ← SP.const 1#64
    let chainId ← SP.const 1#64
    let z ← SP.const 0#64
    let (c0, c1, c2, c3) ← SP.hashRead one (← SP.arg0)
    SP.callC one chainId (← SP.arg1) z [c0, c1, c2, c3]
  let chain := SP.regionC 1 "merkle_carry_row" 3 4 do
    let selfId ← SP.const 1#64
    let z ← SP.const 0#64
    let pathPtr ← SP.arg0
    let c0 ← SP.carryIn 0
    let c1 ← SP.carryIn 1
    let c2 ← SP.carryIn 2
    let c3 ← SP.carryIn 3
    let cont ← SP.neZero pathPtr
    let fin ← SP.isZero pathPtr
    let (metaPtr, nextPathPtr) ← SP.consRead cont pathPtr
    let (isRightBit, sibPtr) ← SP.consRead cont metaPtr
    let isRight ← SP.bit0 isRightBit
    let (s0, s1, s2, s3) ← SP.hashRead cont sibPtr
    let l0 ← SP.mux isRight s0 c0
    let r0 ← SP.mux isRight c0 s0
    let l1 ← SP.mux isRight s1 c1
    let r1 ← SP.mux isRight c1 s1
    let l2 ← SP.mux isRight s2 c2
    let r2 ← SP.mux isRight c2 s2
    let l3 ← SP.mux isRight s3 c3
    let r3 ← SP.mux isRight c3 s3
    let p ← SP.hashAl [l0, l1, l2, l3, r0, r1, r2, r3] 4
    let loopRet ← SP.callNext cont selfId nextPathPtr z [p, p + 1, p + 2, p + 3]
    let rootPtr ← SP.hashAlloc fin c0 c1 c2 c3
    SP.mux cont loopRet rootPtr
  { name := "lazy_merkle_carried", hashKind := .keccak256, rootMode := .arenaHashPtr, srcs := [start, chain] }

/-- Bytes `8 k .. 8 k + 7` of `left50 ‖ right50`, the TurboSHAKE256 block of a `Digest50` node
before padding, from the digests' seven words each (the seventh holds two bytes). -/
def digest50BlockWord (l r : List Nat) (k : Nat) : SP Nat := do
  if k < 6 then pure (l.getD k 0)
  else if k = 6 then
    let lo ← SP.const 0xFFFF#64
    let a ← SP.and (l.getD 6 0) lo
    let b ← SP.shl (r.getD 0 0) 16
    SP.xor a b
  else if k < 13 then
    -- bytes `8 k ..`: right bytes `8 k - 50 ..`, i.e. `r[k-7] >> 48 | r[k-6] << 16`
    let a ← SP.shr (r.getD (k - 7) 0) 48
    let b ← SP.shl (r.getD (k - 6) 0) 16
    SP.xor a b
  else SP.const 0#64

/-- **A `Digest50` Merkle climb.** TurboSHAKE256 (domain `0x1B`) with 50-byte digests, one
permutation per level by an aligned port, the running digest (seven words) carried by adjacency.
Region 0 reads the leaf (`arg0`, four cells) and starts the chain on the path (`arg1`, cons cells
`(meta, next)`, `meta = (isRight, sibling)`); each row of region 1 hashes its digest with the
sibling; the last row compares the digest with the expected root (cells at the chain's `arg1`)
and traps if they differ, else returns `1`. -/
def digest50ClimbBook : SemBook :=
  let start := SP.region 0 "digest50_start" 1 do
    let one ← SP.const 1#64
    let chainId ← SP.const 1#64
    let leaf ← SP.arg0
    let path ← SP.arg1
    let (d0, d1) ← SP.consRead one leaf
    let (d2, d3) ← SP.consRead one (← SP.addK leaf 1#64)
    let (d4, d5) ← SP.consRead one (← SP.addK leaf 2#64)
    let (d6, _) ← SP.consRead one (← SP.addK leaf 3#64)
    let d6m ← SP.and d6 (← SP.const 0xFFFF#64)
    let (rootPtr, pathHead) ← SP.consRead one path
    SP.callC one chainId pathHead rootPtr [d0, d1, d2, d3, d4, d5, d6m]
  let chain := SP.regionC 1 "digest50_row" 2 7 do
    let selfId ← SP.const 1#64
    let pathPtr ← SP.arg0
    let rootPtr ← SP.arg1
    let cur ← (List.range 7).mapM SP.carryIn
    let cont ← SP.neZero pathPtr
    let fin ← SP.isZero pathPtr
    let (metaPtr, nextPathPtr) ← SP.consRead cont pathPtr
    let (isRightBit, sibPtr) ← SP.consRead cont metaPtr
    let isRight ← SP.bit0 isRightBit
    let (s0, s1) ← SP.consRead cont sibPtr
    let (s2, s3) ← SP.consRead cont (← SP.addK sibPtr 1#64)
    let (s4, s5) ← SP.consRead cont (← SP.addK sibPtr 2#64)
    let (s6, _) ← SP.consRead cont (← SP.addK sibPtr 3#64)
    let s6m ← SP.and s6 (← SP.const 0xFFFF#64)
    let sib := [s0, s1, s2, s3, s4, s5, s6m]
    let l ← (List.range 7).mapM fun i => SP.mux isRight (sib.getD i 0) (cur.getD i 0)
    let r ← (List.range 7).mapM fun i => SP.mux isRight (cur.getD i 0) (sib.getD i 0)
    let body ← (List.range 13).mapM (digest50BlockWord l r)
    -- byte 100 = word 12 byte 4: the domain; byte 135 = word 16 byte 7: `0x80`
    let dom ← SP.const 0x1B00000000#64
    let w12 ← SP.xor (body.getD 12 0) dom
    let last ← SP.const 0x8000000000000000#64
    let z ← SP.const 0#64
    let block := body.take 12 ++ [w12, z, z, z, last] ++ List.replicate 8 z
    let out ← SP.perm block
    let mask ← SP.const 0xFFFF#64
    let o6 ← SP.and (out.getD 6 0) mask
    let next := out.take 6 ++ [o6]
    let loopRet ← SP.callNext cont selfId nextPathPtr rootPtr next
    -- the last row: compare with the root's seven words (cells `rootPtr .. rootPtr + 3`)
    let (e0, e1) ← SP.consRead fin rootPtr
    let (e2, e3) ← SP.consRead fin (← SP.addK rootPtr 1#64)
    let (e4, e5) ← SP.consRead fin (← SP.addK rootPtr 2#64)
    let (e6, _) ← SP.consRead fin (← SP.addK rootPtr 3#64)
    let e6m ← SP.and e6 (← SP.const 0xFFFF#64)
    let exp := [e0, e1, e2, e3, e4, e5, e6m]
    let diffs ← (List.range 7).mapM fun i => SP.xor (exp.getD i 0) (cur.getD i 0)
    let acc ← diffs.foldlM (fun a d => SP.or a d) z
    let bad ← SP.neZero acc
    let badFin ← SP.and bad fin
    SP.trapIf badFin
    let one ← SP.const 1#64
    SP.mux cont loopRet one
  { name := "digest50_climb", hashKind := .turboShake12, rootMode := .retWord, srcs := [start, chain] }

/-- **Static reads** (`SP.callRow0`, `SP.peek`). Region 1 is a chain of `n ≥ 1` rows carrying a state:
`s₀ = arg1` of the start and `s_{i+1} = rotr(s_i, 7) ^ (i + 0x9e3779b97f4a7c15)`. Region 2 is a
chain of `n` rows; row `u` reads by position, without a call, row `u + 1` of region 1's table (a
shift across regions; disabled on the last row) and row `0` (a broadcast), traps unless the first
read's `arg0` is `u + 1`, and folds `s_{u+1} ^ (s₀ << 3)` into its carried accumulator. Region 0
traps when `n = 0`, calls row `0` of region 1 on `(0, n, s₀)` via `SP.callRow0`, then calls row `0`
of region 2 on `(0, n, 0)` via `SP.callRow0`, and returns the accumulator.

Anchoring **both** the producer head (`region 1` row `0`) and the reader head (`region 2` row `0`)
with `SP.callRow0` keeps full call and strict fuel-descent semantics while binding both chain
origins to physical row `0`: together with `AdjacentHost::chain` on both chains, neither a second
chain, a spare-row displacement, nor an uncalled single-chain prefix `D[0] -> ... -> D[k]` can
displace the reader's `.shift 1` reads. -/
def staticReadsStart : SemSrc := SP.region 0 "static_reads_start" 1 do
    let one ← SP.const 1#64
    let z ← SP.const 0#64
    let n ← SP.arg0
    let s0 ← SP.arg1
    let nZero ← SP.isZero n
    SP.trapIf nZero
    let _ ← SP.callRow0 one 1 z n [s0]
    SP.callRow0 one 2 z n [z]

/-- Region 1 of `staticReadsBook`: the state chain. -/
def staticReadsTbl : SemSrc := SP.regionC 1 "static_reads_tbl" 1 1 do
    let selfId ← SP.const 1#64
    let i ← SP.arg0
    let n ← SP.arg1
    let s ← SP.carryIn 0
    let i1 ← SP.addK i 1#64
    let more ← SP.ltu i1 n
    let r ← SP.rotr64 s 7
    let k ← SP.addK i 0x9e3779b97f4a7c15#64
    let s1 ← SP.xor r k
    let _ ← SP.callNext more selfId i1 n [s1]
    pure s

/-- Region 2 of `staticReadsBook`: the reader. -/
def staticReadsRd : SemSrc := SP.regionC 2 "static_reads_rd" 1 1 do
    let one ← SP.const 1#64
    let selfId ← SP.const 2#64
    let u ← SP.arg0
    let n ← SP.arg1
    let acc ← SP.carryIn 0
    let u1 ← SP.addK u 1#64
    let more ← SP.ltu u1 n
    let nx ← SP.peek more 1 (.shift 1) 1
    let r0 ← SP.peek one 1 (.row 0) 1
    let bad ← SP.xor (nx.getD 0 0) u1
    let badNz ← SP.neZero bad
    let badM ← SP.and badNz more
    SP.trapIf badM
    let sh ← SP.shl (r0.getD 6 0) 3
    let a1 ← SP.xor acc (nx.getD 6 0)
    let a2 ← SP.xor a1 sh
    let r ← SP.callNext more selfId u1 n [a2]
    SP.mux more r a2

/-- The static-reads book: `staticReadsStart` runs `staticReadsTbl`'s chain and then
`staticReadsRd`'s. -/
def staticReadsBook : SemBook :=
  { name := "static_reads", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [staticReadsStart, staticReadsTbl, staticReadsRd] }

/-- The books whose artifacts `sem_vm` loads. -/
def allSemBooks : List SemBook :=
  [recursiveTreeBook, lazyMerkleLoopBook, dynamicDispatchBook, guardedTrapBook, skewedMultiRegionBook,
    obliviousBranchLoopBook, secretTripCountBook, sumcheckRoundsBook, lazyMerkleAdjBook, sumcheckRoundsAdjBook,
    permChainBook, lazyMerkleCarryBook, digest50ClimbBook, staticReadsBook]

/-- Every region of every book pays a fuel cost of at least `1` (the hypothesis of the fuel and
enable theorems). -/
theorem allSemBooks_costs : ∀ b ∈ allSemBooks, ∀ s ∈ b.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  decide +kernel

/-! ## 6. Canonical Little-Endian `SVB7`/`SVE1` Binary Codec & Artifact Manifest -/

private def pushU32 (ba : ByteArray) (v : Nat) : ByteArray :=
  (((ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
    (UInt8.ofNat ((v / 65536) % 256))).push (UInt8.ofNat ((v / 16777216) % 256))

private def pushU64Nat (ba : ByteArray) (v : Nat) : ByteArray :=
  pushU32 (pushU32 ba (v % 4294967296)) (v / 4294967296)

private def pushBytes (ba : ByteArray) (bs : ByteArray) : ByteArray :=
  (pushU32 ba bs.size) ++ bs

private def pushString (ba : ByteArray) (s : String) : ByteArray :=
  pushBytes ba s.toUTF8

private def pushU32List (ba : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 (pushU32 ba xs.length)

private def pushU32s (ba : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 ba

/-- A hosted circuit: its rows are in the region's circuit and nothing is performed for it, so it
is not written among the effects the executor reads. -/
def Effect.isBlock : Effect → Bool
  | .block .. => true
  | _ => false

/-- One effect: a tag byte and its words. -/
private def encodeEffect (ba : ByteArray) : Effect → ByteArray
  | .call p =>
    let ba := pushU32List (pushU32s (ba.push 0) [p.en, p.callee, p.arg0, p.arg1, p.fuelIn, p.ret, p.fuelOut, p.status])
      p.carry
    match p.adj, p.row0 with
    | true, _ => ba.push 1
    | false, none => ba.push 0
    | false, some target => pushU32 (ba.push 2) target
  | .read en addr f s => pushU32s (ba.push 1) [en, addr, f, s]
  | .alloc en ptr cells =>
    cells.foldl (fun acc c => pushU32s acc [c.1, c.2.1, c.2.2]) (pushU32s (ba.push 2) [en, ptr, cells.length])
  | .hash en ins outs => pushU32List (pushU32List (pushU32 (ba.push 3) en) ins) outs
  | .mul a b lo hi => pushU32s (ba.push 4) [a, b, lo, hi]
  | .field row slot => pushU32s (ba.push 5) [row, slot]
  | .hashAl ins outs => pushU32List (pushU32List (ba.push 6) ins) outs
  | .look p =>
    let ba := pushU32List (pushU32s (ba.push 7) [p.en, p.src, p.region]) p.vals
    let ba := match p.pos with
      | .shift s => pushU32 (ba.push 0) s
      | .row r => pushU32 (ba.push 1) r
    ba.push (if p.keyed then 1 else 0)
  | .tread p =>
    let ba := pushU32List (pushU32s (ba.push 8) [p.en, p.key]) p.vals
    let ba := match p.pos with
      | .shift s => pushU32 (ba.push 0) s
      | .row r => pushU32 (ba.push 1) r
    let tbl := normTbl p.vals.length p.tbl
    tbl.foldl (fun acc row => row.foldl (fun a x => pushU64Nat a x.toNat) acc) (pushU32 ba tbl.length)
  | .block .. => ba
  | .twistRd p cell en a => pushU32List (pushU32s (ba.push 9) [p.id, cell, en, a]) p.digits
  | .twistWr cell v => pushU32s (ba.push 10) [cell, v]

private def pushU16 (ba : ByteArray) (v : Nat) : ByteArray :=
  (ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))

/-- A field element: its five limbs, little-endian (`BinExt::to_bytes`). -/
private def pushExt (ba : ByteArray) (x : BinExt320) : ByteArray :=
  x.1.foldl (fun acc c => pushU64Nat acc c.val) ba

/-- Which of `bs` are set, eight to a byte, least significant bit first. -/
def pushBitmap (ba : ByteArray) (bs : List Bool) : ByteArray :=
  let arr := bs.toArray
  (List.range ((arr.size + 7) / 8)).foldl (fun acc k =>
    acc.push ((List.range 8).foldl (fun (b : UInt8) j =>
      if arr.getD (8 * k + j) false then b ||| ((1 : UInt8) <<< j.toUInt8) else b) 0)) ba

/-- The 40 little-endian bytes of a field element. -/
def extBytes (x : BinExt320) : List UInt8 := (pushExt ByteArray.empty x).toList

/-- A region's word circuit in a book: the `WPRG` v1 header fields, the CSR offsets and 6-byte
terms of `encodeWordCircuitWprg`, and of the constants (most are zero) a bitmap of the nonzero
ones followed by those alone. -/
def encodeRegionCircuit (c : WordCircuit) : ByteArray :=
  let lins := c.allLins
  let ba := pushU32s ByteArray.empty [c.numWords, c.inputWords, c.outputOffset, c.outputWords,
    c.andRows.length, c.mulRows.length, (lins.map fun l => l.terms.length).sum]
  let ba := pushBitmap ba (lins.map fun l => l.constWord != 0#64)
  let ba := lins.foldl (fun acc l => if l.constWord = 0#64 then acc else pushU64Nat acc l.constWord.toNat) ba
  let ba := (lins.foldl (fun (acc : ByteArray × Nat) l => (pushU32 acc.1 acc.2, acc.2 + l.terms.length)) (ba, 0)) |>
    fun p => pushU32 p.1 p.2
  lins.foldl (fun acc l => l.terms.foldl (fun a t =>
    let (tag, arg) := t.2.encodeTag
    (pushU32 a t.1).push tag |>.push arg) acc) ba

/-- A region's field system in a book: slot vars, row and term counts, the CSR offsets of the
`A, B, C` sides of each row, a bitmap of the nonzero row constants followed by those alone, and
the terms `(slot, frob | g << 15)` with the coefficient written only when `g` is set (it is not
`1`). `binext_mul.rs` `BinExtSystem` holds the same system. -/
def encodeFieldSystem (sv : Nat) (rows : List BinExtRow) : ByteArray :=
  let lins := rows.flatMap fun r => [r.a, r.b, r.c]
  let zero := extBytes 0
  let one := extBytes 1
  let terms := lins.flatMap BinExtLin.terms
  let ba := pushU32s ByteArray.empty [sv, rows.length, terms.length]
  let ba := (lins.foldl (fun (acc : ByteArray × Nat) l => (pushU32 acc.1 acc.2, acc.2 + l.terms.length)) (ba, 0)) |>
    fun p => pushU32 p.1 p.2
  let ba := pushBitmap ba (lins.map fun l => extBytes l.constVal != zero)
  let ba := lins.foldl (fun acc l => if extBytes l.constVal = zero then acc else pushExt acc l.constVal) ba
  terms.foldl (fun acc t =>
    let g := extBytes t.coef != one
    let ba := pushU16 (pushU32 acc t.slot) (t.frob % 320 + if g then 32768 else 0)
    if g then pushExt ba t.coef else ba) ba

/-- A port: `en`, the indexed coordinate (flag byte, then the word), the looked-up words. -/
private def pushPort (ba : ByteArray) (p : Port) : ByteArray :=
  let ba := pushU32 ba p.en
  let ba := match p.addr with
    | none => ba.push 0
    | some a => pushU32 (ba.push 1) a
  pushU32List ba p.vals

private def pushPorts (ba : ByteArray) (ps : List Port) : ByteArray :=
  ps.foldl pushPort (pushU32 ba ps.length)

/-- A region: id, name, cost, its circuit (`encodeRegionCircuit`), its carried-input count and record words
`(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status, carry..)`, its effects in program
order, its ports by kind (lookup exec, adjacent exec, static exec, arena, lookup hash, aligned hash), and its
field block: the slot base word and the field system (`encodeFieldSystem`, empty without field
values). Zero constants and unit coefficients, most of them, are written as bits. -/
private def encodeSemRegion (ba : ByteArray) (r : CompiledSemRegion) : ByteArray :=
  let ba := pushU64Nat ba r.src.regionId
  let ba := pushString ba r.src.name
  let ba := pushU64Nat ba r.src.cost
  let ba := pushBytes ba (encodeRegionCircuit r.circuit)
  let ba := pushU32List ba r.record
  let effs := r.effects.filter fun e => !e.isBlock
  let ba := effs.foldl encodeEffect (pushU32 ba effs.length)
  let ba := pushPorts (pushPorts (pushPorts ba r.lookupExecPorts) r.adjPorts) r.staticPorts
  let ba := pushPorts (pushPorts (pushPorts ba r.arenaPorts) r.lookupHashPorts) r.alignedPorts
  pushBytes (pushU32 ba r.src.slotBase) (if r.nslot = 0 then ByteArray.empty else encodeFieldSystem r.slotVars r.bx)

/-- Encode a `SemBook` into canonical `SVB7` bytes (each region's circuit by `encodeRegionCircuit`). -/
def encodeSemBook (book : SemBook) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x42, 0x37] -- "SVB7"
  let ba := pushU32 magic 7
  let ba := pushString ba book.name
  let ba := ba.push (match book.hashKind with | .keccak256 => 0 | .turboShake12 => 1)
  let ba := ba.push (match book.rootMode with | .retWord => 0 | .arenaHashPtr => 1)
  let ba := pushU32 ba book.regions.length
  book.regions.foldl encodeSemRegion ba

/-- `encodeSemBook` from regions the caller has already compiled (`regs = book.regions`), so an
emitter that also checks the compiled regions compiles each one once. -/
def encodeSemBookWith (book : SemBook) (regs : List CompiledSemRegion) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x42, 0x37]
  let ba := pushU32 magic 7
  let ba := pushString ba book.name
  let ba := ba.push (match book.hashKind with | .keccak256 => 0 | .turboShake12 => 1)
  let ba := ba.push (match book.rootMode with | .retWord => 0 | .arenaHashPtr => 1)
  let ba := pushU32 ba regs.length
  regs.foldl encodeSemRegion ba

theorem encodeSemBookWith_regions (book : SemBook) : encodeSemBookWith book book.regions = encodeSemBook book := rfl

/-- An entry circuit with its layout (`SVE1`): root mode and oblivious bytes, its `WPRG` v1 bytes,
the record words, `pre_root`, `post_root`, `settled_root`, the optional `fuel_env` word (flag byte,
then the word), and its exec and arena ports. -/
def encodeSemEntry (rm : SemRootMode) (obl : Bool) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x45, 0x31] -- "SVE1"
  let ba := pushU32 magic 1
  let ba := ba.push (match rm with | .retWord => 0 | .arenaHashPtr => 1)
  let ba := ba.push (if obl then 1 else 0)
  let ba := pushBytes ba (encodeWordCircuitWprg (entryCircuit rm obl))
  let ba := pushU32s ba (entryRecord ++ entryPreRoots ++ entryPostRoots ++ entrySettledRoots)
  let ba := match entryFuelEnv obl with
    | none => ba.push 0
    | some e => pushU32 (ba.push 1) e
  pushPorts (pushPorts ba entryExecPorts) (entryArenaPorts rm obl)

/-- The 2 fixed sponge `WPRG` v1 artifacts emitted into `artifacts/sem_vm/`. -/
def allInfraWprgArtifacts : List (String × WordCircuit) :=
  [ ("keccak256_64b.wprog", keccak256Sponge64Circuit),
    ("turboshake12_64b.wprog", turboShake12Sponge64Circuit) ]

/-- The 4 entry artifacts (`SVE1`) emitted into `artifacts/sem_vm/`. -/
def allSemEntryArtifacts : List (String × SemRootMode × Bool) :=
  [ ("entry_retword_plain.sementry", .retWord, false),
    ("entry_retword_oblivious.sementry", .retWord, true),
    ("entry_arenahash_plain.sementry", .arenaHashPtr, false),
    ("entry_arenahash_oblivious.sementry", .arenaHashPtr, true) ]

/-- The `SemVm` program book `SVB7` artifacts emitted into `artifacts/sem_vm/`. -/
def allSemBookArtifacts : List (String × SemBook) :=
  [ ("recursive_tree.sembook", recursiveTreeBook),
    ("lazy_merkle_loop.sembook", lazyMerkleLoopBook),
    ("dynamic_dispatch.sembook", dynamicDispatchBook),
    ("guarded_trap.sembook", guardedTrapBook),
    ("skewed_multi_region.sembook", skewedMultiRegionBook),
    ("oblivious_branch_loop.sembook", obliviousBranchLoopBook),
    ("secret_trip_count.sembook", secretTripCountBook),
    ("sumcheck_rounds.sembook", sumcheckRoundsBook),
    ("lazy_merkle_adjacent.sembook", lazyMerkleAdjBook),
    ("sumcheck_rounds_adjacent.sembook", sumcheckRoundsAdjBook),
    ("perm_chain.sembook", permChainBook),
    ("lazy_merkle_carried.sembook", lazyMerkleCarryBook),
    ("digest50_climb.sembook", digest50ClimbBook),
    ("fc_butterfly.sembook", fcButterflyBook true),
    ("fc_butterfly_rows.sembook", fcButterflyBook false),
    ("static_reads.sembook", staticReadsBook) ]

/-! ## 7. `WordCompile` Pure-Region Bridge, `WPRG` Roundtrips & Negative Teeth -/

/-- Pure 64-bit `WordCompile` region for `leaf_transform`: `(x + x + x) ^ (x >> 2)`. -/
def leafTransformWordRegion : Region 1 1 :=
  .seq (.wire (a := 1) (b := 3) (fun _ => ⟨0, by decide⟩))
    (.seq (.par (a := 2) (b := 1) (c := 1) (d := 2)
                (.prim .add) (.wire (a := 1) (b := 2) (fun _ => ⟨0, by decide⟩)))
      (.seq (.par (a := 2) (b := 1) (c := 1) (d := 1)
                  (.prim .add) (.seq (.wire (a := 1) (b := 2) (fun _ => ⟨0, by decide⟩)) (.prim (.lsr 2))))
            (.prim .xor)))

/-- Direct bridge to `PanZk.Zkvm.WordCompile.word_region_eval`: any witness satisfying
`compileWordRegion leafTransformWordRegion` evaluates to `(x + x + x) ^^^ (x >>> 2)`. -/
theorem leafTransformWordRegion_sound (w : Nat → BitVec 64)
    (hsat : (compileWordRegion leafTransformWordRegion).Sat w) :
    (w (compileWordRegion leafTransformWordRegion).outputOffset).toNat =
      evalBOp .xor (evalBOp .add (evalBOp .add (w 0).toNat (w 0).toNat) (w 0).toNat)
        (evalBOp (.lsr 2) (w 0).toNat (w 0).toNat) := by
  have hWord : leafTransformWordRegion.IsWord := by
    simp [leafTransformWordRegion, Region.IsWord, BOp.IsWord]
  have ⟨_, hOut⟩ := word_region_eval leafTransformWordRegion hWord w hsat
  simpa [leafTransformWordRegion, Region.eval, Dsig.Category.appendVec,
    Dsig.Category.fstVec, Dsig.Category.sndVec] using hOut ⟨0, by decide⟩

/-- Exact `WPRG` v1 roundtrip check on the entry settlement circuits. -/
theorem tooth_wprg_roundtrip_entryRetWordPlain :
    decodeWordCircuitWprg (encodeWordCircuitWprg entryRetWordPlain) = .ok entryRetWordPlain := by
  apply decodeWordCircuitWprg_encode
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

theorem tooth_wprg_roundtrip_entryArenaHashOblivious :
    decodeWordCircuitWprg (encodeWordCircuitWprg entryArenaHashOblivious) = .ok entryArenaHashOblivious := by
  apply decodeWordCircuitWprg_encode
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

/-- Negative tooth: the preamble's `en` row rejects `en = 1` (bit 0 set, not a mask), so a lane
is enabled only with `en = !0`. -/
theorem tooth_en_row_rejects_en1 (w : Nat → BitVec 64) (h0 : w wEn = 1#64) :
    ¬ (WordAndRow.eqLin (WordLin.word wEn) (WordLin.shift wEn (.sar 63))).Sat w := by
  intro hsat
  have h := (WordAndRow.sat_eqLin_iff _ _ w).mp hsat
  simp only [WordLin.eval_word, WordLin.eval_shift, eval_sar63, h0] at h
  exact absurd h (by decide)

/-- Negative tooth: a disabled call port's pin rejects a nonzero child status (`en = 0`,
`status = 1`): a call that did not run cannot fail the caller. -/
theorem tooth_disabled_pin_rejects_status (enL : WordLin) (o : Nat) (w : Nat → BitVec 64)
    (hen : enL.eval w = 0#64) (ho : w o = 1#64) : ¬ (pinRow enL o WordLin.zero).Sat w := by
  intro h
  have := pinRow_sat0 h hen
  rw [ho] at this
  exact absurd this (by decide)

/-- Negative tooth: `entryRetWordPlain` rejects forged `settled_root ≠ pre_root` when `status = 1` (`OutOfFuel`). -/
theorem tooth_entry_rejects_forged_revert (w : Nat → BitVec 64)
    (hst : w entryWStatus = 1#64)
    (hpre : w (entryWPreRoot 0) = 0x1111#64)
    (hbad : w (entryWSettledRoot 0) = 0x2222#64) :
    ¬ entryRetWordPlain.Sat w := by
  intro hsat
  have ⟨_, _, hSettle, _, _⟩ := entryCircuit_sound .retWord false w hsat
  have h0 := hSettle 0 (by decide)
  rw [hst, hpre, hbad] at h0
  simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at h0
  exact absurd h0 (by decide)

/-- Negative tooth: `entryRetWordOblivious` rejects forged fuel spend exceeding `fuel_envelope`
(`fuel_in = 100`, `fuel_out = 80`, `fuel_envelope = 15`). -/
theorem tooth_entry_oblivious_rejects_over_budget (w : Nat → BitVec 64)
    (hin : w entryWFuelIn = 100#64)
    (hout : w entryWFuelOut = 80#64)
    (henv : w entryWFuelEnv = 15#64) :
    ¬ entryRetWordOblivious.Sat w := by
  intro hsat
  have ⟨_, _, _, _, hObl⟩ := entryCircuit_sound .retWord true w hsat
  have ⟨_, hle⟩ := hObl rfl
  rw [hin, hout, henv] at hle
  exact absurd hle (by decide)

/-- Negative tooth: `entryArenaHashPlain` rejects a root record whose second cell is not `ret0 ^ 1`
(`ret0 = 6`, second cell `8`). -/
theorem tooth_entry_arena_rejects_wrong_second_cell (w : Nat → BitVec 64)
    (hr : w entryWRet0 = 6#64) (h1 : w (entryWRet1 false) = 8#64) :
    ¬ entryArenaHashPlain.Sat w := by
  intro hsat
  have ⟨_, _, _, hRoot, _⟩ := entryCircuit_sound .arenaHashPtr false w hsat
  simp only at hRoot
  rw [hr, h1] at hRoot
  exact absurd hRoot (by decide)

/-- Negative tooth: `entryRetWordPlain` rejects invalid `status = 3`. -/
theorem tooth_entry_rejects_invalid_status3 (w : Nat → BitVec 64) (hst : w entryWStatus = 3#64) :
    ¬ entryRetWordPlain.Sat w := by
  intro hsat
  have ⟨hlt3, _, _, _, _⟩ := entryCircuit_sound .retWord false w hsat
  rw [hst] at hlt3
  exact absurd hlt3 (by decide)

/-- `dynamicDispatchBook` emits `1` `IntMul64Row` in `contract_mul64` (`R_2`). -/
theorem tooth_dynamicDispatch_mul_row_count :
    (dynamicDispatchBook.regions[2]?).map (fun r => r.circuit.mulRows.length) = some 1 := by
  decide +kernel

/-- The two hot regions fit a 64-word lane. -/
theorem hot_regions_fit_64 :
    (SemReg.compile evalTreeSrc).circuit.numWords ≤ 64 ∧ (SemReg.compile merkleStepSrc).circuit.numWords ≤ 64 := by
  decide +kernel

/-! ### 7b. Public-table `SVB7` rectangular normalization & `encodeSemBook` injectivity -/

section TableCodecInjectivity

open Dsig.Compiler.SlabCircuit.Slbc
  (toL u32Bytes u64Bytes rowBytes Parser rdU32 rdU64 rdMany toL_push toL_foldl rdU32_enc rdU64_enc rdMany_enc)

private theorem toL_empty : toL ByteArray.empty = [] := rfl

private theorem toL_append (ba bs : ByteArray) : toL (ba ++ bs) = toL ba ++ toL bs := by
  simp [toL, ByteArray.data_append, Array.toList_append]

private theorem toL_pushU32' (ba : ByteArray) (v : Nat) : toL (pushU32 ba v) = toL ba ++ u32Bytes v := by
  simp [pushU32, toL_push, u32Bytes]

private theorem toL_pushU64Nat' (ba : ByteArray) (v : Nat) :
    toL (pushU64Nat ba v) = toL ba ++ (u32Bytes (v % 4294967296) ++ u32Bytes (v / 4294967296)) := by
  simp [pushU64Nat, toL_pushU32', List.append_assoc]

private theorem toL_pushU64Nat_bv (ba : ByteArray) (w : BitVec 64) :
    toL (pushU64Nat ba w.toNat) = toL ba ++ u64Bytes w := by
  simp [pushU64Nat, toL_pushU32', u64Bytes]

private theorem toL_pushBytes' (ba bs : ByteArray) :
    toL (pushBytes ba bs) = toL ba ++ (u32Bytes bs.size ++ toL bs) := by
  simp [pushBytes, toL_append, toL_pushU32', List.append_assoc]

private theorem toL_pushString' (ba : ByteArray) (s : String) :
    toL (pushString ba s) = toL ba ++ (u32Bytes s.toUTF8.size ++ toL s.toUTF8) :=
  toL_pushBytes' ba s.toUTF8

private theorem toL_pushU32s' (ba : ByteArray) (xs : List Nat) :
    toL (pushU32s ba xs) = toL ba ++ xs.flatMap u32Bytes :=
  toL_foldl u32Bytes toL_pushU32' xs ba

private theorem toL_pushU32List' (ba : ByteArray) (xs : List Nat) :
    toL (pushU32List ba xs) = toL ba ++ (u32Bytes xs.length ++ xs.flatMap u32Bytes) := by
  unfold pushU32List
  rw [toL_foldl u32Bytes toL_pushU32', toL_pushU32', List.append_assoc]

private theorem toL_pushPort' (ba : ByteArray) (p : Port) :
    toL (pushPort ba p) = toL ba ++ toL (pushPort ByteArray.empty p) := by
  unfold pushPort
  cases p.addr <;> simp [toL_push, toL_pushU32', toL_pushU32List', toL_empty, List.append_assoc]

private theorem toL_pushPorts' (ba : ByteArray) (ps : List Port) :
    toL (pushPorts ba ps) = toL ba ++ (u32Bytes ps.length ++ ps.flatMap (fun p => toL (pushPort ByteArray.empty p))) := by
  simp [pushPorts, toL_pushU32', toL_foldl (fun p => toL (pushPort ByteArray.empty p)) toL_pushPort', List.append_assoc]

private theorem toL_encodeEffect' (ba : ByteArray) (e : Effect) :
    toL (encodeEffect ba e) = toL ba ++ toL (encodeEffect ByteArray.empty e) := by
  have hCell : ∀ (acc : ByteArray) (c : Nat × Nat × Nat),
      toL (pushU32s acc [c.1, c.2.1, c.2.2]) = toL acc ++ [c.1, c.2.1, c.2.2].flatMap u32Bytes :=
    fun acc c => toL_pushU32s' acc _
  have hRow : ∀ (acc : ByteArray) (row : List (BitVec 64)),
      toL (row.foldl (fun a x => pushU64Nat a x.toNat) acc) = toL acc ++ rowBytes row :=
    fun acc row => toL_foldl u64Bytes toL_pushU64Nat_bv row acc
  cases e with
  | call p =>
    rcases p with ⟨en, callee, a0, a1, fi, ret, fo, st, carry, adj, row0⟩
    cases adj <;> cases row0 <;>
      simp [encodeEffect, toL_push, toL_pushU32', toL_pushU32s', toL_pushU32List', toL_empty, List.append_assoc]
  | read en addr f s =>
    simp [encodeEffect, toL_push, toL_pushU32s', toL_empty, List.append_assoc]
  | alloc en ptr cells =>
    simp [encodeEffect, toL_push, toL_pushU32s', toL_foldl _ hCell, toL_empty, List.append_assoc]
  | hash en ins outs =>
    simp [encodeEffect, toL_push, toL_pushU32', toL_pushU32List', toL_empty, List.append_assoc]
  | mul a b lo hi =>
    simp [encodeEffect, toL_push, toL_pushU32s', toL_empty, List.append_assoc]
  | field row slot =>
    simp [encodeEffect, toL_push, toL_pushU32s', toL_empty, List.append_assoc]
  | hashAl ins outs =>
    simp [encodeEffect, toL_push, toL_pushU32List', toL_empty, List.append_assoc]
  | look p =>
    rcases p with ⟨en, src, reg, vals, pos, keyed⟩
    cases pos <;>
      simp [encodeEffect, toL_push, toL_pushU32', toL_pushU32s', toL_pushU32List', toL_empty, List.append_assoc]
  | tread p =>
    rcases p with ⟨en, key, vals, tbl, pos⟩
    cases pos <;>
      simp [encodeEffect, toL_push, toL_pushU32', toL_pushU32s', toL_pushU32List', toL_foldl rowBytes hRow,
        toL_empty, List.append_assoc]
  | block _ _ _ =>
    simp [encodeEffect, toL_empty]
  | twistRd p cell en a =>
    simp [encodeEffect, toL_push, toL_pushU32s', toL_pushU32List', toL_empty, List.append_assoc]
  | twistWr cell v =>
    simp [encodeEffect, toL_push, toL_pushU32s', toL_empty, List.append_assoc]

private theorem toL_encodeSemRegion' (ba : ByteArray) (r : CompiledSemRegion) :
    toL (encodeSemRegion ba r) = toL ba ++ toL (encodeSemRegion ByteArray.empty r) := by
  unfold encodeSemRegion
  dsimp only
  simp [toL_pushU64Nat', toL_pushString', toL_pushBytes', toL_pushU32List', toL_pushU32',
    toL_pushPorts', toL_foldl (fun e => toL (encodeEffect ByteArray.empty e)) toL_encodeEffect',
    toL_empty, List.append_assoc]

private def treadHdr (ba : ByteArray) (en key : Nat) (vals : List Nat) (pos : StaticAt) : ByteArray :=
  let ba := pushU32List (pushU32s (ba.push 8) [en, key]) vals
  match pos with
  | .shift s => pushU32 (ba.push 0) s
  | .row r => pushU32 (ba.push 1) r

private theorem toL_encodeEffect_tread (ba : ByteArray) (p : TablePort) :
    let tbl := normTbl p.vals.length p.tbl
    toL (encodeEffect ba (.tread p)) =
      toL (treadHdr ba p.en p.key p.vals p.pos) ++ (u32Bytes tbl.length ++ tbl.flatMap rowBytes) := by
  unfold encodeEffect treadHdr
  have hRow : ∀ (acc : ByteArray) (row : List (BitVec 64)),
      toL (row.foldl (fun a x => pushU64Nat a x.toNat) acc) = toL acc ++ rowBytes row :=
    fun acc row => toL_foldl u64Bytes toL_pushU64Nat_bv row acc
  rw [toL_foldl rowBytes hRow, toL_pushU32', List.append_assoc]

private def encodeBookHdr (bname : String) (hk : SemHashKind) (rm : SemRootMode) (nregs : Nat) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x42, 0x37]
  let ba := pushU32 magic 7
  let ba := pushString ba bname
  let ba := ba.push (match hk with | .keccak256 => 0 | .turboShake12 => 1)
  let ba := ba.push (match rm with | .retWord => 0 | .arenaHashPtr => 1)
  pushU32 ba nregs

private def afterTreadBytes (effPost : List Effect) (c0 : CompiledSemRegion) (sb : Nat) (ba0 : ByteArray) :
    ByteArray :=
  let ba := effPost.foldl encodeEffect ba0
  let ba := pushPorts (pushPorts (pushPorts ba c0.lookupExecPorts) c0.adjPorts) c0.staticPorts
  let ba := pushPorts (pushPorts (pushPorts ba c0.arenaPorts) c0.lookupHashPorts) c0.alignedPorts
  pushBytes (pushU32 ba sb) (if c0.nslot = 0 then ByteArray.empty else encodeFieldSystem c0.slotVars c0.bx)

private theorem toL_afterTreadBytes (effPost : List Effect) (c0 : CompiledSemRegion) (sb : Nat) (ba0 : ByteArray) :
    toL (afterTreadBytes effPost c0 sb ba0) =
      toL ba0 ++ toL (afterTreadBytes effPost c0 sb ByteArray.empty) := by
  unfold afterTreadBytes
  dsimp only
  simp [toL_foldl (fun e => toL (encodeEffect ByteArray.empty e)) toL_encodeEffect',
    toL_pushPorts', toL_pushU32', toL_pushBytes', toL_empty, List.append_assoc]

/-- Prefix-free parser for an encoded rectangular public table of width `n`. -/
def rdNormTbl (n : Nat) : Parser (List (List (BitVec 64))) := fun bs =>
  match rdU32 bs with
  | none => none
  | some (nrows, bs1) => rdMany (rdMany rdU64 n) nrows bs1

theorem rdNormTbl_enc (n : Nat) (tbl : List (List (BitVec 64))) (h : tbl.length < 2 ^ 32)
    (rest : List UInt8) :
    rdNormTbl n (u32Bytes (normTbl n tbl).length ++ (normTbl n tbl).flatMap rowBytes ++ rest) =
      some (normTbl n tbl, rest) := by
  have hlen : (normTbl n tbl).length < 2 ^ 32 := by simpa [normTbl_length] using h
  have hRows := rdMany_enc (rdMany rdU64 n) rowBytes
    (normTbl n tbl) (fun row hrow rest' => by
      obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hrow
      have hrow_len : (normRow n orig).length = n := normRow_length n orig
      have hInner := rdMany_enc rdU64 u64Bytes (normRow n orig)
        (fun w _ r => rdU64_enc w r) rest'
      rwa [hrow_len] at hInner) rest
  simp [rdNormTbl, List.append_assoc, rdU32_enc _ _ hlen, hRows]

namespace SemReg

private def withEffects (es : List Effect) (st : RSt) : RSt := { st with effects := es }

private theorem materialize_withEffects (l : WordLin) (st : RSt) (es : List Effect) :
    materialize l (withEffects es st) = ((materialize l st).1, withEffects es (materialize l st).2) := by
  unfold materialize
  have hmat : (withEffects es st).mat = st.mat := rfl
  rw [hmat]
  cases bareWord? l with
  | some _ => rfl
  | none =>
    cases st.mat.find? (fun m => m.1 == l) with
    | some _ => rfl
    | none => rfl

private theorem materialize_effects (l : WordLin) (st : RSt) :
    (materialize l st).2.effects = st.effects := by
  have h := materialize_withEffects l st st.effects
  have hst : withEffects st.effects st = st := by cases st; rfl
  rw [hst] at h
  exact congrArg (fun p => p.2.effects) h

private theorem asMask_withEffects (c : WordLin) (st : RSt) (es : List Effect) :
    asMask c (withEffects es st) = ((asMask c st).1, withEffects es (asMask c st).2) := by
  unfold asMask
  by_cases h1 : c.isMask = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    cases c.topForm? with
    | some t =>
      dsimp only
      by_cases h2 : t.allIdB = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte, Bool.false_eq_true, materialize_withEffects]
    | none => simp only [materialize_withEffects]

private theorem gate_withEffects (g : Gate) (a b : WordLin) (st : RSt) (es : List Effect) :
    gate g a b (withEffects es st) = ((gate g a b st).1, withEffects es (gate g a b st).2) := by
  unfold gate
  rw [show (withEffects es st).memo = st.memo from rfl]
  cases seen st.memo g a b <;> rfl

private theorem sealStatus_withEffects (st : RSt) (es : List Effect) :
    sealStatus (withEffects es st) = ((sealStatus st).1, withEffects es (sealStatus st).2) := by
  unfold sealStatus
  rw [show (withEffects es st).trapped = st.trapped from rfl]
  by_cases h : st.trapped = WordLin.zero
  · rw [ite_eq_left h, ite_eq_left h]; exact materialize_withEffects _ _ _
  · rw [ite_eq_right h, ite_eq_right h]; rfl

private theorem asId_withEffects (l : WordLin) (st : RSt) (es : List Effect) :
    asId l (withEffects es st) = ((asId l st).1, withEffects es (asId l st).2) := by
  unfold asId
  by_cases h : l.allIdB = true
  · simp [h]
  · simp [h, materialize_withEffects]

private theorem matList_withEffects : ∀ (ls : List WordLin) (st : RSt) (es : List Effect),
    matList ls (withEffects es st) = ((matList ls st).1, withEffects es (matList ls st).2)
  | [], _, _ => rfl
  | l :: ls, st, es => by
    simp only [matList, materialize_withEffects, matList_withEffects ls]

private theorem enable_withEffects (c : WordLin) (st : RSt) (es : List Effect) :
    enable c (withEffects es st) = ((enable c st).1, withEffects es (enable c st).2) := by
  unfold enable
  rw [asMask_withEffects]
  generalize asMask c st = r1
  obtain ⟨m, s1⟩ := r1
  dsimp only
  by_cases hm : m = WordLin.const (BitVec.allOnes 64)
  · simp only [hm, ↓reduceIte]
    have hok : (withEffects es s1).ok = s1.ok := rfl
    rw [hok, materialize_withEffects]
  · simp only [hm, ↓reduceIte]
    have hok : (withEffects es s1).ok = s1.ok := rfl
    rw [hok, gate_withEffects]

private theorem enable_effects (c : WordLin) (st : RSt) :
    (enable c st).2.effects = st.effects := by
  have h := enable_withEffects c st st.effects
  have hst : withEffects st.effects st = st := by cases st; rfl
  rw [hst] at h
  exact congrArg (fun p => p.2.effects) h

private theorem stepOp_withEffects (st : RSt) (es : List Effect) (op : SOp) :
    stepOp (withEffects es st) op =
      withEffects ((stepOp (withEffects [] st) op).effects ++ es) (stepOp (withEffects [] st) op) := by
  have hval : ∀ i, val (withEffects es st) i = val st i := fun _ => rfl
  have hval0 : ∀ i, val (withEffects [] st) i = val st i := fun _ => rfl
  cases op <;>
    simp only [stepOp, hval, hval0]
  case const | xor | not =>
    rfl
  case and =>
    unfold opAnd; split
    · rfl
    · simp only [gate_withEffects]; rfl
  case or =>
    unfold opOr; split
    · rfl
    · simp only [gate_withEffects]; rfl
  case ltu =>
    unfold opLtu; simp only [gate_withEffects]; rfl
  case isZero | neZero =>
    unfold opZero; split
    · rfl
    · simp only [gate_withEffects]; rfl
  case shift a sop =>
    unfold opShift; split
    · rfl
    · simp only [materialize_withEffects]; rfl
  case add | sub =>
    unfold opAdd; split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [asId_withEffects, gate_withEffects]; rfl
  case mul =>
    unfold opMul; simp only [materialize_withEffects]; rfl
  case bit0 =>
    unfold opBit0; simp only [asMask_withEffects]; rfl
  case mux =>
    unfold opMux; simp only [asMask_withEffects]; split <;> rfl
  case trap =>
    unfold opTrap trapState; simp only [asMask_withEffects]; rfl
  case consRead =>
    unfold opRead; simp only [enable_withEffects, materialize_withEffects]; rfl
  case consAlloc =>
    unfold opAlloc; simp only [enable_withEffects, materialize_withEffects]; rfl
  case hashRead =>
    unfold opHashRead; simp only [enable_withEffects, materialize_withEffects]; rfl
  case hashAlloc =>
    unfold opHashAlloc; simp only [enable_withEffects, matList_withEffects]; rfl
  case hash =>
    unfold opHash; simp only [enable_withEffects, matList_withEffects]; rfl
  case call | callRow0 =>
    unfold opCall callState; simp only [enable_withEffects, materialize_withEffects, matList_withEffects]; rfl
  case hashAl =>
    unfold opHashAl; simp only [matList_withEffects]; rfl
  case look =>
    unfold opLook pushVals; simp only [enable_withEffects, materialize_withEffects, matList_withEffects]; rfl
  case peek =>
    unfold opPeek pushVals; simp only [enable_withEffects, materialize_withEffects]; rfl
  case tread =>
    unfold opTread pushVals; simp only [enable_withEffects, materialize_withEffects]; rfl
  case extLin | extMul | extFromWords | extToWords =>
    rfl
  case block =>
    unfold opBlock; simp only [matList_withEffects]; rfl
  case twistRd =>
    unfold opTwistRd; simp only [enable_withEffects, materialize_withEffects]; rfl
  case twistWr =>
    unfold opTwistWr; simp only [materialize_withEffects]; rfl
  case reserve =>
    rfl

private theorem stepX_withEffects (sb : Nat) (p : RSt × XSt) (es : List Effect) (op : SOp) :
    stepX sb (withEffects es p.1, p.2) op =
      (withEffects ((stepX sb (withEffects [] p.1, p.2) op).1.effects ++ es)
        (stepX sb (withEffects [] p.1, p.2) op).1,
       (stepX sb (withEffects [] p.1, p.2) op).2) := by
  cases op with
  | extLin _ _ => rfl
  | extMul _ _ => rfl
  | extFromWords _ => rfl
  | extToWords a =>
    dsimp only [stepX]
    cases ELin.bareSlot? (xval p.2 a) <;> rfl
  | _ =>
    dsimp only [stepX]
    rw [stepOp_withEffects]

private theorem stepCOp_withEffects (sb : Nat) (p : RSt × XSt) (es : List Effect) (op : COp) :
    stepCOp sb (withEffects es p.1, p.2) op =
      (withEffects ((stepCOp sb (withEffects [] p.1, p.2) op).1.effects ++ es)
        (stepCOp sb (withEffects [] p.1, p.2) op).1,
       (stepCOp sb (withEffects [] p.1, p.2) op).2) := by
  cases op with
  | op o => exact stepX_withEffects sb p es o
  | trapNz a => rfl

private theorem foldl_stepCOp_withEffects (sb : Nat) :
    ∀ (ops : List COp) (p : RSt × XSt) (es : List Effect),
      ops.foldl (stepCOp sb) (withEffects es p.1, p.2) =
        (withEffects ((ops.foldl (stepCOp sb) (withEffects [] p.1, p.2)).1.effects ++ es)
          (ops.foldl (stepCOp sb) (withEffects [] p.1, p.2)).1,
         (ops.foldl (stepCOp sb) (withEffects [] p.1, p.2)).2)
  | [], p, es => by simp [withEffects]
  | op :: ops, p, es => by
    dsimp only [List.foldl_cons]
    rw [stepCOp_withEffects sb p es op]
    let q1 := stepCOp sb (withEffects [] p.1, p.2) op
    have h1 := foldl_stepCOp_withEffects sb ops q1 (q1.1.effects ++ es)
    have h0 := foldl_stepCOp_withEffects sb ops q1 q1.1.effects
    have hq1 : (withEffects q1.1.effects q1.1, q1.2) = q1 := by cases q1; rfl
    rw [hq1] at h0
    change ops.foldl (stepCOp sb) (withEffects (q1.1.effects ++ es) q1.1, q1.2) =
      (withEffects ((ops.foldl (stepCOp sb) q1).1.effects ++ es) (ops.foldl (stepCOp sb) q1).1,
       (ops.foldl (stepCOp sb) q1).2)
    rw [h1, h0]
    simp [withEffects, List.append_assoc]

/-- An operation with its public table left out. -/
def blankTable : SOp → SOp
  | .tread c key _ pos n => .tread c key [] pos n
  | o => o

theorem blankTable_outs (o : SOp) : (blankTable o).outs = o.outs := by cases o <;> rfl
theorem blankTable_reads (o : SOp) : reads (blankTable o) = reads o := by cases o <;> rfl
theorem blankTable_isPure (o : SOp) : isPure (blankTable o) = isPure o := by cases o <;> rfl
theorem blankTable_known (n : Nat) (o : SOp) : known? n (blankTable o) = known? n o := by cases o <;> rfl
theorem blankTable_defs (n : Nat) (defs : List (Option SOp)) (o : SOp) : pushDefs n defs (blankTable o) = pushDefs n defs o := by
  unfold pushDefs; rw [blankTable_outs, blankTable_known]

/-- Pairs that differ in a table only. -/
def blankPair (x : SOp × Act) : SOp × Act := (blankTable x.1, x.2)

theorem fuseActs_blank : ∀ (os : List SOp) (n : Nat) (defs : List (Option SOp)) (out : List (SOp × Act)),
    fuseActs n defs (os.map blankTable) (out.map blankPair) =
      ((fuseActs n defs os out).1.map blankPair, (fuseActs n defs os out).2)
  | [], _, _, _ => rfl
  | o :: os, n, defs, out => by
    simp only [List.map_cons, fuseActs, blankTable_defs, blankTable_outs]
    rw [← fuseActs_blank os]
    congr 1
    cases o <;> rfl

theorem dropActs_blank : ∀ (os : List (SOp × Act)) (n live : Nat) (out : List Act),
    dropActs n live (os.map blankPair) out = dropActs n live os out
  | [], _, _, _ => rfl
  | (o, a) :: os, n, live, out => by
    simp only [List.map_cons, blankPair, dropActs, blankTable_outs, blankTable_isPure, blankTable_reads]
    cases a <;> simp only [← dropActs_blank os]

theorem okActs_blank (ret : Nat) : ∀ (os : List SOp) (as : List Act) (n : Nat) (defs : List (Option SOp)) (dead : Nat),
    okActs ret n defs dead (os.map blankTable) as = okActs ret n defs dead os as
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _ => rfl
  | o :: _, [], _, _, _ => rfl
  | o :: os, .keep :: as, n, defs, dead => by
    simp only [List.map_cons, okActs, blankTable_outs, blankTable_reads, blankTable_defs, okActs_blank ret os as]
  | o :: os, .drop :: as, n, defs, dead => by
    simp only [List.map_cons, okActs, blankTable_isPure, blankTable_defs, okActs_blank ret os as]
  | o :: os, .nz a :: as, n, defs, dead => by
    simp only [List.map_cons, okActs, okActs_blank ret os as]
    cases o <;> rfl

/-- A table read is kept as it is. -/
theorem okActs_tread (ret : Nat) (c key : Nat) (tbl : List (List (BitVec 64))) (pos : StaticAt) (m : Nat)
    (post : List SOp) : ∀ (pre : List SOp) (as : List Act) (n : Nat) (defs : List (Option SOp)) (dead : Nat),
    okActs ret n defs dead (pre ++ .tread c key tbl pos m :: post) as = true → as[pre.length]? = some .keep
  | [], [], _, _, _, h => by simp [okActs] at h
  | [], .keep :: as, _, _, _, _ => rfl
  | [], .drop :: as, _, _, _, h => by simp [okActs, isPure] at h
  | [], .nz a :: as, _, _, _, h => by simp [okActs] at h
  | _ :: _, [], _, _, _, h => by simp [okActs] at h
  | o :: pre, .keep :: as, _, _, _, h => by
    simp only [List.cons_append, okActs, Bool.and_eq_true] at h
    simpa using okActs_tread ret c key tbl pos m post pre as _ _ _ h.2
  | o :: pre, .drop :: as, _, _, _, h => by
    simp only [List.cons_append, okActs, Bool.and_eq_true] at h
    simpa using okActs_tread ret c key tbl pos m post pre as _ _ _ h.2
  | o :: pre, .nz a :: as, _, _, _, h => by
    simp only [List.cons_append, okActs, Bool.and_eq_true] at h
    simpa using okActs_tread ret c key tbl pos m post pre as _ _ _ h.2

/-- **`tight` leaves a table read where it is and does not look at the table**: the operations around
it are rewritten alike for every table. -/
theorem tight_tread (i : Nat) (name : String) (cost : Nat) (pre : List SOp) (c key : Nat) (pos : StaticAt)
    (n : Nat) (post : List SOp) (ret sb nc : Nat) :
    ∃ preC postC : List COp, ∀ tbl : List (List (BitVec 64)),
      tight ⟨i, name, cost, pre ++ .tread c key tbl pos n :: post, ret, sb, nc⟩ =
        preC ++ .op (.tread c key tbl pos n) :: postC := by
  let src := fun tbl => (⟨i, name, cost, pre ++ .tread c key tbl pos n :: post, ret, sb, nc⟩ : SemSrc)
  have hb : ∀ tbl, (src tbl).ops.map blankTable = (src []).ops.map blankTable := by intro tbl; simp [src, blankTable]
  have hp : ∀ tbl, propose (src tbl) = propose (src []) := by
    intro tbl
    have e : ∀ os : List SOp, dropActs (fuseActs (2 + nc) [] os []).2 (1 <<< ret) (fuseActs (2 + nc) [] os []).1 [] =
        dropActs (fuseActs (2 + nc) [] (os.map blankTable) []).2 (1 <<< ret) (fuseActs (2 + nc) [] (os.map blankTable) []).1 [] := by
      intro os
      have h := fuseActs_blank os (2 + nc) [] []
      rw [List.map_nil] at h
      rw [h, dropActs_blank]
    show dropActs (fuseActs (2 + nc) [] (src tbl).ops []).2 (1 <<< ret) (fuseActs (2 + nc) [] (src tbl).ops []).1 [] =
      dropActs (fuseActs (2 + nc) [] (src []).ops []).2 (1 <<< ret) (fuseActs (2 + nc) [] (src []).ops []).1 []
    rw [e, e (src []).ops, hb]
  have ho : ∀ tbl as, okTight (src tbl) as = okTight (src []) as := by
    intro tbl as
    show okActs ret _ _ _ (src tbl).ops as = okActs ret _ _ _ (src []).ops as
    rw [← okActs_blank, ← okActs_blank ret (src []).ops, hb]
  cases hk : okTight (src []) (propose (src [])) with
  | false =>
    refine ⟨pre.map .op, post.map .op, fun tbl => ?_⟩
    show tight (src tbl) = _
    unfold tight
    simp only [hp, ho, hk, Bool.false_eq_true, ↓reduceIte]
    simp [src]
  | true =>
    have hg := okActs_tread ret c key [] pos n post pre _ _ _ _ hk
    refine ⟨pre.zipWith Act.on ((propose (src [])).take pre.length),
      post.zipWith Act.on ((propose (src [])).drop (pre.length + 1)), fun tbl => ?_⟩
    show tight (src tbl) = _
    unfold tight
    simp only [hp, ho, hk, ↓reduceIte]
    have hlt : pre.length < (propose (src [])).length := (List.getElem?_eq_some_iff.mp hg).1
    have hsplit : propose (src []) = (propose (src [])).take pre.length ++ .keep :: (propose (src [])).drop (pre.length + 1) := by
      rw [← (List.getElem?_eq_some_iff.mp hg).2, List.getElem_cons_drop hlt, List.take_append_drop]
    show (pre ++ .tread c key tbl pos n :: post).zipWith Act.on (propose (src [])) = _
    rw [hsplit, List.zipWith_append (by rw [List.length_take]; omega), List.zipWith_cons_cons]
    simp only [← hsplit]
    rfl

end SemReg

/-- A region source parameterized by a public table `tbl` at a `.tread` site. -/
def srcWithTread (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp) (c key : Nat)
    (pos : StaticAt) (n : Nat) (postOps : List SOp) (ret sb nc : Nat)
    (tbl : List (List (BitVec 64))) : SemSrc :=
  { regionId := rid, name := rname, cost := cost,
    ops := preOps ++ (.tread c key tbl pos n :: postOps),
    ret := ret, slotBase := sb, ncarry := nc }

/-- A book parameterized by a public table `tbl` at a `.tread` site inside one of its regions. -/
def bookWithTread (bname : String) (hk : SemHashKind) (rm : SemRootMode)
    (preSrcs : List SemSrc) (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp)
    (c key : Nat) (pos : StaticAt) (n : Nat) (postOps : List SOp) (ret sb nc : Nat)
    (postSrcs : List SemSrc) (tbl : List (List (BitVec 64))) : SemBook :=
  { name := bname, hashKind := hk, rootMode := rm,
    srcs := preSrcs ++ (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl :: postSrcs) }

/-- **`encodeSemBook` uniquely determines the normalized rectangular public table `normTbl n tbl`**
at any `.tread` site (`tbl.length < 2 ^ 32`). -/
theorem encodeSemBook_tread_normTbl_eq
    (bname : String) (hk : SemHashKind) (rm : SemRootMode) (preSrcs : List SemSrc)
    (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp) (c key : Nat) (pos : StaticAt)
    (n : Nat) (postOps : List SOp) (ret sb nc : Nat) (postSrcs : List SemSrc)
    (tbl₁ tbl₂ : List (List (BitVec 64))) (h₁ : tbl₁.length < 2 ^ 32) (h₂ : tbl₂.length < 2 ^ 32)
    (henc : encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁) =
            encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂)) :
    normTbl n tbl₁ = normTbl n tbl₂ := by
  obtain ⟨preC, postC, hC⟩ := SemReg.tight_tread rid rname cost preOps c key pos n postOps ret sb nc
  let p0 := preC.foldl (SemReg.stepCOp sb) (SemReg.initSt rid cost nc, SemReg.x0)
  let r1 := SemReg.enable (SemReg.val p0.1 c) p0.1
  let r2 := SemReg.materialize (SemReg.val p0.1 key) r1.2
  let outs := (List.range n).map (r2.2.next + ·)
  let stBase : SemReg.RSt := SemReg.pushVals (outs.map WordLin.word)
    { r2.2 with next := r2.2.next + n,
                rows := outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++ r2.2.rows,
                muls := r2.2.muls, effects := [] }
  let q := postC.foldl (SemReg.stepCOp sb) (SemReg.withEffects [] stBase, p0.2)
  let tpOf (tbl : List (List (BitVec 64))) : TablePort := ⟨r1.1.1, r2.1, outs, normTbl n tbl, pos⟩
  have houts_len : outs.length = n := by simp [outs]
  have hr2eff : r2.2.effects = p0.1.effects :=
    (SemReg.materialize_effects (SemReg.val p0.1 key) r1.2).trans
      (SemReg.enable_effects (SemReg.val p0.1 c) p0.1)
  have hrun (tbl : List (List (BitVec 64))) :
      SemReg.run2 (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl) =
        (SemReg.withEffects (q.1.effects ++ ([Effect.tread (tpOf tbl)] ++ p0.1.effects)) q.1, q.2) := by
    unfold SemReg.run2 srcWithTread
    dsimp only
    rw [hC tbl, List.foldl_append, List.foldl_cons]
    change postC.foldl (SemReg.stepCOp sb) (SemReg.stepCOp sb p0 (.op (.tread c key tbl pos n))) = _
    have hstep : SemReg.stepCOp sb p0 (.op (.tread c key tbl pos n)) =
        (SemReg.withEffects ([Effect.tread (tpOf tbl)] ++ p0.1.effects) stBase, p0.2) := by
      change (SemReg.pushVals (outs.map WordLin.word)
        { r2.2 with next := r2.2.next + n,
                    rows := outs.map (fun o => pinRow r1.1.2 o WordLin.zero) ++ r2.2.rows,
                    muls := r2.2.muls,
                    effects := [Effect.tread (tpOf tbl)] ++ r2.2.effects }, p0.2) = _
      rw [hr2eff]
      rfl
    rw [hstep]
    exact SemReg.foldl_stepCOp_withEffects sb postC (stBase, p0.2) ([Effect.tread (tpOf tbl)] ++ p0.1.effects)
  let c0 := SemReg.compile (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc [])
  have hcomp (tbl : List (List (BitVec 64))) :
      let r := SemReg.compile (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl)
      r.src.regionId = rid ∧ r.src.name = rname ∧ r.src.cost = cost ∧ r.src.slotBase = sb ∧
      r.circuit = c0.circuit ∧ r.record = c0.record ∧
      r.effects = p0.1.effects.reverse ++ [Effect.tread (tpOf tbl)] ++ q.1.effects.reverse ∧
      r.lookupExecPorts = c0.lookupExecPorts ∧ r.adjPorts = c0.adjPorts ∧
      r.staticPorts = c0.staticPorts ∧ r.arenaPorts = c0.arenaPorts ∧
      r.lookupHashPorts = c0.lookupHashPorts ∧ r.alignedPorts = c0.alignedPorts ∧
      r.nslot = c0.nslot ∧ r.slotVars = c0.slotVars ∧ r.bx = c0.bx := by
    have hr := hrun tbl
    have hr0 := hrun []
    have hst : (SemReg.run2 (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl)).1 =
        SemReg.withEffects (q.1.effects ++ ([Effect.tread (tpOf tbl)] ++ p0.1.effects)) q.1 := by rw [hr]
    have hst0 : (SemReg.run2 (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc [])).1 =
        SemReg.withEffects (q.1.effects ++ ([Effect.tread (tpOf [])] ++ p0.1.effects)) q.1 := by rw [hr0]
    have hx : (SemReg.run2 (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl)).2 = q.2 := by rw [hr]
    have hx0 : (SemReg.run2 (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc [])).2 = q.2 := by rw [hr0]
    have hm := SemReg.sealStatus_withEffects q.1 (q.1.effects ++ ([Effect.tread (tpOf tbl)] ++ p0.1.effects))
    have hm0 := SemReg.sealStatus_withEffects q.1 (q.1.effects ++ ([Effect.tread (tpOf [])] ++ p0.1.effects))
    have heff : (SemReg.compile (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl)).effects =
        p0.1.effects.reverse ++ [Effect.tread (tpOf tbl)] ++ q.1.effects.reverse := by
      unfold SemReg.compile
      dsimp only
      rw [hst]
      change (SemReg.sealStatus (SemReg.withEffects _ q.1)).2.effects.reverse = _
      rw [hm]
      simp [SemReg.withEffects, List.reverse_append, List.append_assoc]
    have heff0 : c0.effects = p0.1.effects.reverse ++ [Effect.tread (tpOf [])] ++ q.1.effects.reverse := by
      dsimp only [c0]
      unfold SemReg.compile
      dsimp only
      rw [hst0]
      change (SemReg.sealStatus (SemReg.withEffects _ q.1)).2.effects.reverse = _
      rw [hm0]
      simp [SemReg.withEffects, List.reverse_append, List.append_assoc]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, heff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [c0]; unfold SemReg.compile; dsimp only; rw [hst, hst0, hx, hx0]
      change WordCircuit.mk _ _ _ _ _ _ = WordCircuit.mk _ _ _ _ _ _
      rw [hm, hm0]
      rfl
    · dsimp only [c0, CompiledSemRegion.record]; unfold SemReg.compile; dsimp only
      rw [hst, hst0]
      change [wEn, wRegion, wArg0, wArg1, wFuelIn, _, _, _] ++ _ = [wEn, wRegion, wArg0, wArg1, wFuelIn, _, _, _] ++ _
      rw [hm, hm0]
      rfl
    · simp [CompiledSemRegion.lookupExecPorts, heff, heff0, Effect.lookupExecPorts]
    · simp [CompiledSemRegion.adjPorts, heff, heff0, Effect.adjPorts]
    · simp [CompiledSemRegion.staticPorts, heff, heff0, Effect.staticPorts]
    · simp [CompiledSemRegion.arenaPorts, heff, heff0, Effect.arenaPorts]
    · simp [CompiledSemRegion.lookupHashPorts, heff, heff0, Effect.lookupHashPorts]
    · simp [CompiledSemRegion.alignedPorts, heff, heff0, Effect.alignedPorts]
    · dsimp only [c0]; unfold SemReg.compile; dsimp only; rw [hx, hx0]
    · dsimp only [c0]; unfold SemReg.compile; dsimp only; rw [hx, hx0]
    · dsimp only [c0]; unfold SemReg.compile; dsimp only; rw [hx, hx0]
  let bookHdr : ByteArray := encodeBookHdr bname hk rm (preSrcs.length + (postSrcs.length + 1))
  let baBeforeReg : ByteArray := (preSrcs.map SemReg.compile).foldl encodeSemRegion bookHdr
  let effPre := p0.1.effects.reverse.filter fun e => !e.isBlock
  let effPost := q.1.effects.reverse.filter fun e => !e.isBlock
  let regHdr : ByteArray :=
    let ba := pushU64Nat baBeforeReg rid
    let ba := pushString ba rname
    let ba := pushU64Nat ba cost
    let ba := pushBytes ba (encodeRegionCircuit c0.circuit)
    let ba := pushU32List ba c0.record
    effPre.foldl encodeEffect (pushU32 ba (effPre.length + 1 + effPost.length))
  let fullPref : List UInt8 := toL (treadHdr regHdr r1.1.1 r2.1 outs pos)
  have hdecomp (tbl : List (List (BitVec 64))) :
      ∃ suff : List UInt8,
        toL (encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl)) =
          fullPref ++ (u32Bytes (normTbl n tbl).length ++ (normTbl n tbl).flatMap rowBytes ++ suff) := by
    obtain ⟨hid, hnm, hcs, hsb, hcir, hrec, heff, hle, hadj, hst, har, hlh, hal, hns, hsv, hbx⟩ := hcomp tbl
    let r := SemReg.compile (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl)
    have hbk : encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl) =
        (postSrcs.map SemReg.compile).foldl encodeSemRegion (encodeSemRegion baBeforeReg r) := by
      dsimp only [encodeSemBook, SemBook.regions, bookWithTread, bookHdr, encodeBookHdr, baBeforeReg, r]
      simp [List.map_append, List.foldl_append]
    have hPost := toL_foldl (fun reg => toL (encodeSemRegion ByteArray.empty reg)) toL_encodeSemRegion'
      (postSrcs.map SemReg.compile) (encodeSemRegion baBeforeReg r)
    have hflt : r.effects.filter (fun e => !e.isBlock) = effPre ++ [Effect.tread (tpOf tbl)] ++ effPost := by
      change r.effects.filter _ = _
      rw [heff]
      simp [effPre, effPost, Effect.isBlock, List.filter_append, List.append_assoc]
    have hflen : (r.effects.filter fun e => !e.isBlock).length = effPre.length + 1 + effPost.length := by
      rw [hflt]; simp; omega
    have hreg : encodeSemRegion baBeforeReg r =
        afterTreadBytes effPost c0 sb (encodeEffect regHdr (.tread (tpOf tbl))) := by
      dsimp only [encodeSemRegion, afterTreadBytes, regHdr]
      dsimp only [r] at hid hnm hcs hsb hcir hrec hflt hflen hle hadj hst har hlh hal hns hsv hbx ⊢
      rw [hid, hnm, hcs, hcir, hrec, hflen, hflt, hle, hadj, hst, har, hlh, hal, hsb, hns, hsv, hbx]
      simp [List.foldl_append]
    refine ⟨toL (afterTreadBytes effPost c0 sb ByteArray.empty) ++
        (postSrcs.map SemReg.compile).flatMap (fun reg => toL (encodeSemRegion ByteArray.empty reg)), ?_⟩
    rw [hbk, hPost, hreg, toL_afterTreadBytes]
    have htr := toL_encodeEffect_tread regHdr (tpOf tbl)
    dsimp only [tpOf] at htr
    rw [houts_len, normTbl_idem] at htr
    rw [htr]
    simp [fullPref, List.append_assoc]
  obtain ⟨suff₁, hd₁⟩ := hdecomp tbl₁
  obtain ⟨suff₂, hd₂⟩ := hdecomp tbl₂
  have hBytes : toL (encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁)) =
      toL (encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂)) :=
    congrArg toL henc
  rw [hd₁, hd₂] at hBytes
  have hTail : u32Bytes (normTbl n tbl₁).length ++ (normTbl n tbl₁).flatMap rowBytes ++ suff₁ =
      u32Bytes (normTbl n tbl₂).length ++ (normTbl n tbl₂).flatMap rowBytes ++ suff₂ :=
    List.append_cancel_left hBytes
  have hp := congrArg (fun bs => (rdNormTbl n bs).map Prod.fst) hTail
  rw [rdNormTbl_enc n tbl₁ h₁ suff₁, rdNormTbl_enc n tbl₂ h₂ suff₂] at hp
  simpa using hp

/-- Ragged vs rectangular 1-word public tables from `report-t2b`: previously flattened to identical
`SVB7` bytes while returning `0` vs `10`; under `normTbl`, `codecRowsA` normalizes to
`[[0#64], [10#64]]` and encodes distinctly from `codecRowsB = [[10#64], [20#64]]`. -/
def codecRowsA : List (List (BitVec 64)) := [[], [10#64, 20#64]]
def codecRowsB : List (List (BitVec 64)) := [[10#64], [20#64]]

def codecSrc (tbl : List (List (BitVec 64))) : SemSrc := SP.region 0 "codec_table" 1 do
  let one ← SP.const 1#64
  let z0 ← SP.const 0#64
  let v ← SP.tread one z0 tbl (.row 0) 1
  return v.getD 0 0

def codecBook (tbl : List (List (BitVec 64))) : SemBook :=
  { name := "codec_table", hashKind := .keccak256, rootMode := .retWord,
    srcs := [codecSrc tbl] }

/-- The codec book is a book with one table read, for every table. -/
private theorem codecBook_eq (tbl : List (List (BitVec 64))) :
    codecBook tbl = bookWithTread "codec_table" .keccak256 .retWord [] 0 "codec_table" 1
      [.const 1#64, .const 0#64] 2 3 (.row 0) 1 [] 4 0 0 [] tbl := rfl

/-- The two tables' encodings differ: equal encodings would give equal normalized tables
(`encodeSemBook_tread_normTbl_eq`), and `[[0], [10]]` is not `[[10], [20]]`. -/
theorem tooth_encodeSemBook_ragged_vs_rectangular :
    encodeSemBook (codecBook codecRowsA) ≠ encodeSemBook (codecBook codecRowsB) := by
  intro h
  rw [codecBook_eq, codecBook_eq] at h
  have hn := encodeSemBook_tread_normTbl_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) h
  revert hn
  decide

end TableCodecInjectivity

/-- Write the 2 sponge `.wprog` files, the 4 `.sementry` files and the `.sembook` files of
`allSemBookArtifacts` into `outDir`. -/
def emitAllSemVmArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, wc) in allInfraWprgArtifacts do
    let bytes := encodeWordCircuitWprg wc
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    IO.println s!"WPROG {path} (words={wc.numWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, bytes={bytes.size})"
  for (fname, rm, obl) in allSemEntryArtifacts do
    let bytes := encodeSemEntry rm obl
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    IO.println s!"SEMENTRY {path} (words={(entryCircuit rm obl).numWords}, bytes={bytes.size})"
  for (fname, book) in allSemBookArtifacts do
    let regs := book.regions
    let bytes := encodeSemBookWith book regs
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    IO.println s!"SEMBOOK {path} (name={book.name}, regions={regs.length}, bytes={bytes.size})"
    for r in regs do
      IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}, slotBase={r.src.slotBase}, slots={r.nslot}/{r.blockSlots}, fieldRows={r.bx.length}"

end PanZk.Zkvm.SemVmRegionsEmit

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.keccak256Sponge64_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.turboShake12Sponge64_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.entryCircuit_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.borrow64_diff

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.preamble_rows_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.propose_eq_proposeF

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.okTight_eq_okTightF

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.run2_eq_run2F

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SP.regionC_eq_regionCF

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.good_step

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_epilogue_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_calls_fuel_strict

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_call_en

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_disabled

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.allSemBooks_costs

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.hot_regions_fit_64

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.tooth_en_row_rejects_en1

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.tooth_entry_arena_rejects_wrong_second_cell

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.entry_ports_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_ports_sound

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_fuel_out

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_look_en

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.execPorts_kinds

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook_tread_normTbl_eq

#assert_std_axioms PanZk.Zkvm.SemVmRegionsEmit.tooth_encodeSemBook_ragged_vs_rectangular
