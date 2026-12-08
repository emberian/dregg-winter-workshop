import PanZk.Zkvm.WordCompile
import Dsig.Compiler.SlabKeccak

/-! # `PanZk.Zkvm.SemVmRegionsEmit` — Verified Lean 4 Regions, Settlement, Keccak Sponges & `SVB1`/`WPRG` Emitter for `SemVm`

Authors and machine-checks every 64-bit word constraint system used by `panzk-zkvm`'s dynamic
multi-region semantic VM (`sem_vm.rs`), emitting canonical `WPRG` v1 (`PanZk.Zkvm.WordCompile`)
and `SVB1` region-book binaries so Rust performs zero handwritten `WordSystem` construction:

1. **Fixed Runtime Infrastructure (`8` canonical `WPRG` v1 circuits):**
   * `port_bridge_3.wprog` / `port_bridge_13.wprog` (`portBridgeCircuit`, `portBridge_sat_iff`):
     enforces `en ∈ {0, 1}` on word 0 for arena/hash channel bridge segments.
   * `keccak256_64b.wprog` (`keccak256Sponge64Circuit`, `keccak256Sponge64_sound`) and
     `turboshake12_64b.wprog` (`turboShake12Sponge64Circuit`, `turboShake12Sponge64_sound`):
     1-block 64-byte sponges over `Keccak-p[1600, 24]` (domain `0x01`) and `Keccak-p[1600, 12]`
     (domain `0x1F`), proved via `Dsig.Compiler.SlabKeccak.chiRow_sat_iff` and bridged to FIPS 202
     `Dsig.Emit.MlDsa.keccakRound`.
   * `entry_{retword,arenahash}_{plain,oblivious}.wprog` (`entryCircuit`, `entryCircuit_sound`):
     top-level settlement boundary proving `status < 3`, non-aliasing `ret0 < 2^30` and contiguous
     arena addresses in `ArenaHashPtr` mode, atomic state-root revert
     `settled_root = if status = 0 then post_root else pre_root`, and exact zero-wraparound unsigned
     `0 ≤ fuel_out ≤ fuel_in ∧ fuel_in - fuel_out ≤ fuel_envelope` in oblivious mode.

2. **Verified `SemRegion` Compiler (`compileSemRegion`) & Program Books (`7` `SVB1` books, `21` regions):**
   * Compiles straight-line 64-bit word ops, 64×64→128 `IntMul64Row` multiplications, write-once
     arena cons/hash ops, 64-byte sponge hash calls, traps, and conditional dynamic subcalls into
     a `WordCompile.WordCircuit` (serialized with `encodeWordCircuitWprg`) plus untrusted native
     witness tape metadata (`SVB1`).
   * Proves `compileSemRegion_preamble_sound`, `compileSemRegion_epilogue_sound`,
     `compileSemRegion_subcall_fuel_descent`, and gadget soundness for every emitted row, plus
     exact `WPRG` v1 binary roundtrip (`decodeWordCircuitWprg_encode`) and `WordCompile.word_region_eval`
     consistency on pure word regions. -/

namespace PanZk.Zkvm.SemVmRegionsEmit

open PanZk.Zkvm.WordCompile
open Dsig.Compiler.SlabCircuit (SlabShiftOp SlabLin SlabAndRow)
open Dsig.Compiler.SlabKeccak (keccakRoundBV rc12 keccakP12 chiRow roundRows chiRow_sat_iff
  keccakRound_bridge)
open Dsig.Emit.MlDsa (keccakRC)
open Dsig.Compiler.PanCatenaWeld (Region BOp evalBOp W64)

set_option autoImplicit false

/-! ## 1. Canonical `WordLin` Operations & Basic BitVec Lemmas -/

/-- Toggle membership of a `(wordIdx, ShiftOp)` pair in a `GF(2)` term list. -/
def toggleTerm (t : Nat × ShiftOp) : List (Nat × ShiftOp) → List (Nat × ShiftOp)
  | [] => [t]
  | u :: rest => if u = t then rest else u :: toggleTerm t rest

/-- `GF(2)` XOR of two `WordLin`s canceling identical `(wordIdx, ShiftOp)` pairs. -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.xorC (x y : WordLin) : WordLin :=
  ⟨x.constWord ^^^ y.constWord, y.terms.foldl (fun acc t => toggleTerm t acc) x.terms⟩

/-- Bitwise NOT of a `WordLin` (flips all 64 bits of `constWord`). -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.notC (x : WordLin) : WordLin :=
  x.xorC (WordLin.const (BitVec.allOnes 64))

/-- Shift every term and the constant of an unshifted (`ShiftOp.id`-only) `WordLin`. -/
def shiftLinId (lin : WordLin) (op : ShiftOp) : WordLin :=
  ⟨op.eval lin.constWord, lin.terms.map fun t => (t.1, op)⟩

/-- Predicate asserting every term in `lin` uses `ShiftOp.id`. -/
def _root_.PanZk.Zkvm.WordCompile.WordLin.AllId (lin : WordLin) : Prop :=
  ∀ t ∈ lin.terms, t.2 = .id

private def termsXorW (w : Nat → BitVec 64) (ts : List (Nat × ShiftOp)) : BitVec 64 :=
  ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64

private theorem foldl_xorW_acc (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × ShiftOp)) (acc : BitVec 64),
      ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc = acc ^^^ termsXorW w ts
  | [], acc => by simp [termsXorW]
  | t :: ts, acc => by
    simp only [List.foldl_cons, termsXorW]
    rw [foldl_xorW_acc w ts (acc ^^^ t.2.eval (w t.1)),
      foldl_xorW_acc w ts (0#64 ^^^ t.2.eval (w t.1)),
      BitVec.zero_xor, BitVec.xor_assoc]

private theorem wordLin_eval_eq (lin : WordLin) (w : Nat → BitVec 64) :
    lin.eval w = lin.constWord ^^^ termsXorW w lin.terms :=
  foldl_xorW_acc w lin.terms lin.constWord

private theorem termsXorW_cons (w : Nat → BitVec 64) (t : Nat × ShiftOp) (ts : List (Nat × ShiftOp)) :
    termsXorW w (t :: ts) = t.2.eval (w t.1) ^^^ termsXorW w ts := by
  unfold termsXorW
  rw [List.foldl_cons, BitVec.zero_xor, foldl_xorW_acc]
  rfl

private theorem xor_cancel_left (a b : BitVec 64) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_swap_left (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

private theorem xor_four (a b c d : BitVec 64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem termsXorW_toggleTerm (w : Nat → BitVec 64) (t : Nat × ShiftOp) :
    ∀ ts : List (Nat × ShiftOp),
      termsXorW w (toggleTerm t ts) = t.2.eval (w t.1) ^^^ termsXorW w ts
  | [] => by simp [toggleTerm, termsXorW]
  | u :: rest => by
    unfold toggleTerm
    by_cases h : u = t
    · subst h
      simp only [↓reduceIte, termsXorW_cons]
      exact (xor_cancel_left _ _).symm
    · simp only [h, ↓reduceIte, termsXorW_cons, termsXorW_toggleTerm w t rest]
      exact xor_swap_left _ _ _

private theorem termsXorW_foldl_toggle (w : Nat → BitVec 64) :
    ∀ (ys xs : List (Nat × ShiftOp)),
      termsXorW w (ys.foldl (fun acc t => toggleTerm t acc) xs) =
        termsXorW w xs ^^^ termsXorW w ys
  | [], xs => by simp [termsXorW]
  | y :: ys, xs => by
    simp only [List.foldl_cons, termsXorW_foldl_toggle w ys (toggleTerm y xs),
      termsXorW_toggleTerm w y xs, termsXorW_cons]
    rw [BitVec.xor_comm (y.2.eval (w y.1)) (termsXorW w xs), BitVec.xor_assoc]

theorem _root_.PanZk.Zkvm.WordCompile.WordLin.eval_xorC (x y : WordLin) (w : Nat → BitVec 64) :
    (x.xorC y).eval w = x.eval w ^^^ y.eval w := by
  rw [wordLin_eval_eq (x.xorC y), wordLin_eval_eq x, wordLin_eval_eq y]
  simp only [WordLin.xorC, termsXorW_foldl_toggle]
  exact xor_four _ _ _ _

theorem _root_.PanZk.Zkvm.WordCompile.WordLin.eval_notC (x : WordLin) (w : Nat → BitVec 64) :
    x.notC.eval w = ~~~(x.eval w) := by
  rw [WordLin.notC, WordLin.eval_xorC, WordLin.eval_const, BitVec.xor_allOnes]

private theorem mem_toggleTerm {t u : Nat × ShiftOp} :
    ∀ {ts : List (Nat × ShiftOp)}, u ∈ toggleTerm t ts → u = t ∨ u ∈ ts
  | [], hu => by simp [toggleTerm] at hu; exact Or.inl hu
  | a :: rest, hu => by
    unfold toggleTerm at hu
    split at hu
    · exact Or.inr (List.mem_cons_of_mem a hu)
    · rcases List.mem_cons.mp hu with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases mem_toggleTerm hrest with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hr)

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

/-! ## 2. Verified 64-Bit Word Gadgets (`add64Row`, `sub64BorrowRow`, `enBoolRow`, `muxRow`) -/

/-- Single-row 64-bit wrapping addition `w sumWord = x + y + carryIn` (0 carry words). -/
def add64Row (x y : WordLin) (sumWord : Nat) (carryIn : Bool) : WordAndRow :=
  let s := WordLin.word sumWord
  let xy := x.xorC y
  let xys := xy.xorC s
  let cin := WordLin.const (if carryIn then 1#64 else 0#64)
  ⟨shiftLinId (y.xorC s) (.sll 1),
   shiftLinId (x.xorC s) (.sll 1),
   (xys.xorC cin).xorC (shiftLinId xys (.sll 1))⟩

/-- Single-row unsigned borrow extraction from `diff = x - y = x + !y + 1`:
* `mask = true`: sets `w dstWord = if x <u y then allOnes 64 else 0` via `Sar(63)`
* `mask = false`: sets `w dstWord = if x <u y then 1 else 0` via `Srl(63)`. -/
def sub64BorrowRow (x y : WordLin) (diffWord dstWord : Nat) (mask : Bool) : WordAndRow :=
  let ny := y.notC
  let d := WordLin.word diffWord
  let sh := if mask then ShiftOp.sar 63 else ShiftOp.srl 63
  let flip := if mask then BitVec.allOnes 64 else 1#64
  ⟨shiftLinId (ny.xorC d) sh,
   shiftLinId (x.xorC d) sh,
   ((WordLin.word dstWord).xorC (shiftLinId ((x.xorC ny).xorC d) sh)).xorC (WordLin.const flip)⟩

/-- Single-row booleanity constraint `w idx ∈ {0, 1}` via `(w idx &&& ~~~1#64) = 0`. -/
def enBoolRow (idx : Nat) : WordAndRow :=
  ⟨WordLin.word idx, WordLin.const (~~~1#64), WordLin.zero⟩

/-- Single-row bitwise multiplexer `w dst = (mask &&& (t ^^^ f)) ^^^ f`. -/
def muxRow (mask t f : WordLin) (dst : Nat) : WordAndRow :=
  ⟨mask, t.xorC f, (WordLin.word dst).xorC f⟩

theorem enBoolRow_sat_iff (idx : Nat) (w : Nat → BitVec 64) :
    (enBoolRow idx).Sat w ↔ w idx = 0#64 ∨ w idx = 1#64 := by
  rw [WordAndRow.sat_iff]
  simp only [enBoolRow, WordLin.eval_word, WordLin.eval_const, WordLin.eval_zero]
  constructor
  · intro h
    cases hb0 : (w idx).getLsbD 0
    · left
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simpa using hb0
      | succ j =>
        have h' := congrArg (fun v => v.getLsbD (j + 1)) h
        have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (j + 1) = 0 :=
            Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hdiv]
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
          h1, Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at h'
        rw [h', BitVec.getLsbD_zero]
    · right
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simpa using hb0
      | succ j =>
        have h' := congrArg (fun v => v.getLsbD (j + 1)) h
        have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (j + 1) = 0 :=
            Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hdiv]
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
          h1, Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at h'
        rw [h', h1]
  · rintro (h | h) <;> rw [h] <;> decide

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

private theorem eval_sll1 (v : BitVec 64) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl
private theorem eval_srl30 (v : BitVec 64) : (ShiftOp.srl 30).eval v = v >>> 30 := rfl
private theorem eval_srl63 (v : BitVec 64) : (ShiftOp.srl 63).eval v = v >>> 63 := rfl
private theorem eval_sar63 (v : BitVec 64) : (ShiftOp.sar 63).eval v = v.sshiftRight 63 := rfl

/-- Exact unsigned borrow extraction soundness for `sub64BorrowRow` (both `mask = true` and `false`). -/
theorem sub64BorrowRow_sound {x y : WordLin} (hx : x.AllId) (hy : y.AllId)
    (diffWord dstWord : Nat) (mask : Bool) (w : Nat → BitVec 64)
    (hdiff : (add64Row x y.notC diffWord true).Sat w)
    (hbor : (sub64BorrowRow x y diffWord dstWord mask).Sat w) :
    w dstWord = if (x.eval w).toNat < (y.eval w).toNat then
      (if mask then BitVec.allOnes 64 else 1#64) else 0#64 := by
  have hny : y.notC.AllId := WordLin.allId_notC hy
  have hnyd : (y.notC.xorC (WordLin.word diffWord)).AllId := WordLin.allId_xorC hny (WordLin.allId_word _)
  have hxd : (x.xorC (WordLin.word diffWord)).AllId := WordLin.allId_xorC hx (WordLin.allId_word _)
  have hxnyd : ((x.xorC y.notC).xorC (WordLin.word diffWord)).AllId :=
    WordLin.allId_xorC (WordLin.allId_xorC hx hny) (WordLin.allId_word _)
  have hdiff_eq :
      ((((~~~(y.eval w) ^^^ w diffWord) <<< 1) &&& ((x.eval w ^^^ w diffWord) <<< 1)) ^^^
        (((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord) ^^^ 1#64) ^^^
          ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord) <<< 1))) = 0#64 := by
    simp only [WordAndRow.Sat, add64Row, ↓reduceIte,
      shiftLinId_eval shiftOp_sll1_xor hnyd, shiftLinId_eval shiftOp_sll1_xor hxd,
      WordLin.eval_xorC, WordLin.eval_notC, WordLin.eval_const, WordLin.eval_word,
      shiftLinId_eval shiftOp_sll1_xor hxnyd] at hdiff
    exact hdiff
  have hc63 : ((x.eval w).getLsbD 63 ^^ (~~~(y.eval w)).getLsbD 63 ^^ (w diffWord).getLsbD 63) =
      BitVec.carry 63 (x.eval w) (~~~(y.eval w)) true :=
    add64Carry1_carry hdiff_eq 63 (by decide)
  have hcout63 :
      (((~~~(y.eval w) ^^^ w diffWord) &&& (x.eval w ^^^ w diffWord)) ^^^
        (x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord)).getLsbD 63 =
        !decide ((x.eval w).toNat < (y.eval w).toNat) := by
    have hmaj :
        (((~~~(y.eval w) ^^^ w diffWord) &&& (x.eval w ^^^ w diffWord)) ^^^
          (x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord)).getLsbD 63 =
        Bool.atLeastTwo ((x.eval w).getLsbD 63) ((~~~(y.eval w)).getLsbD 63)
          ((x.eval w).getLsbD 63 ^^ (~~~(y.eval w)).getLsbD 63 ^^ (w diffWord).getLsbD 63) := by
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases (x.eval w).getLsbD 63 <;> cases (~~~(y.eval w)).getLsbD 63 <;>
        cases (w diffWord).getLsbD 63 <;> decide
    rw [hmaj, hc63, ← BitVec.carry_succ 63]
    rw [BitVec.carry, BitVec.toNat_not, Nat.mod_eq_of_lt (x.eval w).isLt,
      Nat.mod_eq_of_lt (by have := (y.eval w).isLt; omega : 2 ^ 64 - 1 - (y.eval w).toNat < 2 ^ 64)]
    have hxlt := (x.eval w).isLt
    have hylt := (y.eval w).isLt
    by_cases hlt : (x.eval w).toNat < (y.eval w).toNat
    · have hge : ¬ ((x.eval w).toNat + (2 ^ 64 - 1 - (y.eval w).toNat) + 1 ≥ 2 ^ 64) := by omega
      simp [hlt, hge]
    · have hge : (x.eval w).toNat + (2 ^ 64 - 1 - (y.eval w).toNat) + 1 ≥ 2 ^ 64 := by omega
      simp [hlt, hge]
  cases mask with
  | false =>
    simp only [WordAndRow.Sat, sub64BorrowRow, Bool.false_eq_true, ↓reduceIte,
      shiftLinId_eval shiftOp_srl63_xor hnyd, shiftLinId_eval shiftOp_srl63_xor hxd,
      WordLin.eval_xorC, WordLin.eval_notC, WordLin.eval_const, WordLin.eval_word,
      shiftLinId_eval shiftOp_srl63_xor hxnyd] at hbor
    have hbor' : w dstWord =
        ((((~~~(y.eval w) ^^^ w diffWord) >>> 63) &&& ((x.eval w ^^^ w diffWord) >>> 63)) ^^^
          ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord) >>> 63)) ^^^ 1#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hi := congrArg (fun v => v.getLsbD i) hbor
      simp only [eval_srl63, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      revert hi
      cases ((~~~(y.eval w) ^^^ w diffWord) >>> 63).getLsbD i <;>
        cases ((x.eval w ^^^ w diffWord) >>> 63).getLsbD i <;>
        cases ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord) >>> 63).getLsbD i <;>
        cases (w dstWord).getLsbD i <;>
        cases (1#64 : BitVec 64).getLsbD i <;> decide
    have hcomb :
        ((((~~~(y.eval w) ^^^ w diffWord) >>> 63) &&& ((x.eval w ^^^ w diffWord) >>> 63)) ^^^
          ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord) >>> 63)) =
        ((((~~~(y.eval w) ^^^ w diffWord) &&& (x.eval w ^^^ w diffWord)) ^^^
          (x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord)) >>> 63) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    rw [hbor', hcomb, srl63_eq_bit63, hcout63]
    by_cases hlt : (x.eval w).toNat < (y.eval w).toNat <;> simp [hlt]
  | true =>
    simp only [WordAndRow.Sat, sub64BorrowRow, ↓reduceIte,
      shiftLinId_eval shiftOp_sar63_xor hnyd, shiftLinId_eval shiftOp_sar63_xor hxd,
      WordLin.eval_xorC, WordLin.eval_notC, WordLin.eval_const, WordLin.eval_word,
      shiftLinId_eval shiftOp_sar63_xor hxnyd] at hbor
    have hbor' : w dstWord =
        ((((~~~(y.eval w) ^^^ w diffWord).sshiftRight 63) &&& ((x.eval w ^^^ w diffWord).sshiftRight 63)) ^^^
          ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord).sshiftRight 63)) ^^^ BitVec.allOnes 64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hi := congrArg (fun v => v.getLsbD i) hbor
      simp only [eval_sar63, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      revert hi
      cases ((~~~(y.eval w) ^^^ w diffWord).sshiftRight 63).getLsbD i <;>
        cases ((x.eval w ^^^ w diffWord).sshiftRight 63).getLsbD i <;>
        cases ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord).sshiftRight 63).getLsbD i <;>
        cases (w dstWord).getLsbD i <;>
        cases (BitVec.allOnes 64).getLsbD i <;> decide
    have hcomb :
        ((((~~~(y.eval w) ^^^ w diffWord).sshiftRight 63) &&& ((x.eval w ^^^ w diffWord).sshiftRight 63)) ^^^
          ((x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord).sshiftRight 63)) =
        ((((~~~(y.eval w) ^^^ w diffWord) &&& (x.eval w ^^^ w diffWord)) ^^^
          (x.eval w ^^^ ~~~(y.eval w) ^^^ w diffWord)).sshiftRight 63) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hnot : ¬ (64 ≤ i) := by omega
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight,
        hnot, decide_false, Bool.not_false, Bool.true_and]
      split
      · simp
      · simp [BitVec.msb_eq_getLsbD_last]
    rw [hbor', hcomb, sar63_eq_mask, hcout63]
    by_cases hlt : (x.eval w).toNat < (y.eval w).toNat <;> simp [hlt]

/-! ## 3. Fixed Runtime Infrastructure Circuits (`port_bridge`, `Keccak`, `entry`) -/

/-! ### 3a. Port Bridge Circuits (`port_bridge_3`, `port_bridge_13`) -/

/-- 1-row `WordCircuit` enforcing `w 0 ∈ {0, 1}` over `wordCount` words (`arena_p` / `hash_p`). -/
def portBridgeCircuit (wordCount : Nat) : WordCircuit :=
  { numWords := wordCount
    inputWords := 0
    outputOffset := 0
    outputWords := 0
    andRows := [enBoolRow 0]
    mulRows := [] }

theorem portBridge_sat_iff (wordCount : Nat) (w : Nat → BitVec 64) :
    (portBridgeCircuit wordCount).Sat w ↔ w 0 = 0#64 ∨ w 0 = 1#64 := by
  simp only [WordCircuit.Sat, portBridgeCircuit, List.mem_singleton, forall_eq, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact enBoolRow_sat_iff 0 w

def portBridge3Circuit : WordCircuit := portBridgeCircuit 3
def portBridge13Circuit : WordCircuit := portBridgeCircuit 13

/-! ### 3b. Single-Instance 64-Byte Keccak-256 & TurboSHAKE12 Sponge Circuits -/

/-- Exact isomorphism between `Dsig.Compiler.SlabCircuit.SlabShiftOp` and `WordCompile.ShiftOp`. -/
def slabShiftToWord : SlabShiftOp → ShiftOp
  | .id => .id
  | .sll s => .sll s
  | .srl s => .srl s
  | .sar s => .sar s
  | .rotr32 s => .rotr32 s
  | .rotr64 s => .rotr64 s
  | .sll32 s => .sll32 s
  | .srl32 s => .srl32 s

theorem slabShiftToWord_eval (op : SlabShiftOp) (x : BitVec 64) :
    (slabShiftToWord op).eval x = op.eval x := by
  cases op <;> rfl

def slabLinToWord (lin : SlabLin) : WordLin :=
  ⟨lin.constWord, lin.terms.map fun t => (t.1, slabShiftToWord t.2)⟩

theorem slabLinToWord_eval (lin : SlabLin) (w : Nat → BitVec 64) :
    (slabLinToWord lin).eval w = lin.eval w := by
  unfold slabLinToWord WordLin.eval SlabLin.eval
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (ts.map fun t => (t.1, slabShiftToWord t.2)).foldl (fun a u => a ^^^ u.2.eval (w u.1)) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc from
    this lin.terms lin.constWord
  intro ts
  induction ts with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, slabShiftToWord_eval]
    exact ih _

def slabRowToWord (row : SlabAndRow) : WordAndRow :=
  ⟨slabLinToWord row.a, slabLinToWord row.b, slabLinToWord row.c⟩

theorem slabRowToWord_sat_iff (row : SlabAndRow) (w : Nat → BitVec 64) :
    (slabRowToWord row).Sat w ↔ row.Sat w := by
  simp only [WordAndRow.Sat, SlabAndRow.Sat, slabRowToWord, slabLinToWord_eval]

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

inductive SemRootMode where
  | retWord
  | arenaHashPtr
  deriving DecidableEq, Repr

/-- Word indices of the entry settlement boundary circuit (identical layout to `EntrySystem`). -/
def entryWEn : Nat := 0
def entryWRegion : Nat := 1
def entryWCallId : Nat := 2
def entryWArg0 : Nat := 3
def entryWArg1 : Nat := 4
def entryWFuelIn : Nat := 5
def entryWRet0 : Nat := 6
def entryWFuelOut : Nat := 7
def entryWStatus : Nat := 8
def entryWPreRoot (j : Nat) : Nat := 9 + j
def entryWPostRoot (j : Nat) : Nat := 13 + j
def entryWSettledRoot (j : Nat) : Nat := 17 + j
def entryWFuelEnv : Nat := 21

def entryBaseNext (oblivious : Bool) : Nat := if oblivious then 22 else 21
def entryWStM1 (obl : Bool) : Nat := entryBaseNext obl
def entryWIsOkMask (obl : Bool) : Nat := entryBaseNext obl + 1
def entryWIsOkBit (obl : Bool) : Nat := entryBaseNext obl + 2
def entryWStM3 (obl : Bool) : Nat := entryBaseNext obl + 3
def entryWLt3Bit (obl : Bool) : Nat := entryBaseNext obl + 4

def entryWA0 (obl : Bool) : Nat := entryBaseNext obl + 5
def entryWA1 (obl : Bool) : Nat := entryBaseNext obl + 6
def entryWA2 (obl : Bool) : Nat := entryBaseNext obl + 7
def entryWA3 (obl : Bool) : Nat := entryBaseNext obl + 8

def entryAfterRootNext (rm : SemRootMode) (obl : Bool) : Nat :=
  match rm with
  | .retWord => entryBaseNext obl + 5
  | .arenaHashPtr => entryBaseNext obl + 9

def entryWFuelSpent (rm : SemRootMode) : Nat := entryAfterRootNext rm true
def entryWBorrowIn (rm : SemRootMode) : Nat := entryAfterRootNext rm true + 1
def entryWSlack (rm : SemRootMode) : Nat := entryAfterRootNext rm true + 2
def entryWBorrowEnv (rm : SemRootMode) : Nat := entryAfterRootNext rm true + 3

def entryNumWords (rm : SemRootMode) (obl : Bool) : Nat :=
  entryAfterRootNext rm obl + if obl then 4 else 0

/-- Construct the top-level `"entry"` settlement `WordCircuit` for `(rootMode, oblivious)`. -/
def entryCircuit (rm : SemRootMode) (obl : Bool) : WordCircuit :=
  let stM1 := entryWStM1 obl
  let isOkMask := entryWIsOkMask obl
  let isOkBit := entryWIsOkBit obl
  let stM3 := entryWStM3 obl
  let lt3Bit := entryWLt3Bit obl
  let statusRows : List WordAndRow :=
    [ add64Row (WordLin.word entryWStatus) (WordLin.const 1#64).notC stM1 true,
      sub64BorrowRow (WordLin.word entryWStatus) (WordLin.const 1#64) stM1 isOkMask true,
      ⟨WordLin.word isOkMask, WordLin.const 1#64, WordLin.word isOkBit⟩,
      add64Row (WordLin.word entryWStatus) (WordLin.const 3#64).notC stM3 true,
      sub64BorrowRow (WordLin.word entryWStatus) (WordLin.const 3#64) stM3 lt3Bit false,
      WordAndRow.eqLin (WordLin.word lt3Bit) (WordLin.const 1#64) ]
  let rootRows : List WordAndRow :=
    match rm with
    | .retWord =>
      [ WordAndRow.eqLin (WordLin.word (entryWPostRoot 0)) (WordLin.word entryWRet0),
        WordAndRow.eqLin (WordLin.word (entryWPostRoot 1)) WordLin.zero,
        WordAndRow.eqLin (WordLin.word (entryWPostRoot 2)) WordLin.zero,
        WordAndRow.eqLin (WordLin.word (entryWPostRoot 3)) WordLin.zero ]
    | .arenaHashPtr =>
      let a0 := entryWA0 obl
      let a1 := entryWA1 obl
      let a2 := entryWA2 obl
      let a3 := entryWA3 obl
      [ ⟨WordLin.shift entryWRet0 (.srl 30), WordLin.word isOkMask, WordLin.zero⟩,
        WordAndRow.eqLin (WordLin.word a0) (WordLin.shift entryWRet0 (.sll 1)),
        WordAndRow.eqLin (WordLin.word a1) ((WordLin.word a0).xorC (WordLin.const 1#64)),
        add64Row (WordLin.word a0) (WordLin.const 2#64) a2 false,
        WordAndRow.eqLin (WordLin.word a3) ((WordLin.word a2).xorC (WordLin.const 1#64)) ]
  let settleRows : List WordAndRow :=
    (List.range 4).map fun j =>
      muxRow (WordLin.word isOkMask) (WordLin.word (entryWPostRoot j))
        (WordLin.word (entryWPreRoot j)) (entryWSettledRoot j)
  let oblRows : List WordAndRow :=
    if obl then
      let fSpent := entryWFuelSpent rm
      let bIn := entryWBorrowIn rm
      let slack := entryWSlack rm
      let bEnv := entryWBorrowEnv rm
      [ add64Row (WordLin.word entryWFuelIn) (WordLin.word entryWFuelOut).notC fSpent true,
        sub64BorrowRow (WordLin.word entryWFuelIn) (WordLin.word entryWFuelOut) fSpent bIn false,
        WordAndRow.eqLin (WordLin.word bIn) WordLin.zero,
        add64Row (WordLin.word entryWFuelEnv) (WordLin.word fSpent).notC slack true,
        sub64BorrowRow (WordLin.word entryWFuelEnv) (WordLin.word fSpent) slack bEnv false,
        WordAndRow.eqLin (WordLin.word bEnv) WordLin.zero ]
    else []
  { numWords := entryNumWords rm obl
    inputWords := 0
    outputOffset := 0
    outputWords := 0
    andRows := statusRows ++ rootRows ++ settleRows ++ oblRows
    mulRows := [] }

private theorem srl_eq_zero_lt {x : BitVec 64} {k : Nat} (_hk : k < 64)
    (h : x >>> k = 0#64) : x.toNat < 2 ^ k := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
  have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [hzero] at h1
  exact Nat.lt_of_not_ge fun hge => by
    have hpos : 1 ≤ x.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
    omega

/-- **Soundness of `entryCircuit` (`entryCircuit_sound`).**
For EVERY `(rm, obl)` and EVERY satisfying trace `w`:
1. `status < 3` (valid `SemOutcome ∈ {0, 1, 2}`);
2. `is_ok_bit = if status = 0 then 1 else 0`;
3. `RetWord` binds `post_root = [ret0, 0, 0, 0]`; `ArenaHashPtr` enforces non-aliasing
   `status = 0 → ret0 < 2^30` and contiguous arena addresses `a0..a3`;
4. Atomic revert: for every `j < 4`, `settled_root[j] = if status = 0 then post_root[j] else pre_root[j]`;
5. Oblivious fuel envelope: when `obl = true`, `fuel_out ≤ fuel_in` and
   `fuel_in - fuel_out ≤ fuel_envelope` over exact natural numbers (zero wraparound). -/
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
      | .arenaHashPtr =>
        (w entryWStatus = 0#64 → (w entryWRet0).toNat < 2 ^ 30) ∧
        w (entryWA0 obl) = w entryWRet0 <<< 1 ∧
        w (entryWA1 obl) = w (entryWA0 obl) ^^^ 1#64 ∧
        w (entryWA2 obl) = w (entryWA0 obl) + 2#64 ∧
        w (entryWA3 obl) = w (entryWA2 obl) ^^^ 1#64) ∧
    (obl = true →
      (w entryWFuelOut).toNat ≤ (w entryWFuelIn).toNat ∧
      (w entryWFuelIn).toNat - (w entryWFuelOut).toNat ≤ (w entryWFuelEnv).toNat) := by
  have hall := hsat.1
  simp only [entryCircuit, List.mem_append] at hall
  have hStatus : ∀ r ∈ [
      add64Row (WordLin.word entryWStatus) (WordLin.const 1#64).notC (entryWStM1 obl) true,
      sub64BorrowRow (WordLin.word entryWStatus) (WordLin.const 1#64) (entryWStM1 obl) (entryWIsOkMask obl) true,
      ⟨WordLin.word (entryWIsOkMask obl), WordLin.const 1#64, WordLin.word (entryWIsOkBit obl)⟩,
      add64Row (WordLin.word entryWStatus) (WordLin.const 3#64).notC (entryWStM3 obl) true,
      sub64BorrowRow (WordLin.word entryWStatus) (WordLin.const 3#64) (entryWStM3 obl) (entryWLt3Bit obl) false,
      WordAndRow.eqLin (WordLin.word (entryWLt3Bit obl)) (WordLin.const 1#64) ], r.Sat w :=
    fun r hr => hall r (Or.inl (Or.inl (Or.inl hr)))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hStatus
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hStatus
  have hIsOkMask : w (entryWIsOkMask obl) =
      if w entryWStatus = 0#64 then BitVec.allOnes 64 else 0#64 := by
    have hb := sub64BorrowRow_sound (WordLin.allId_word entryWStatus) (WordLin.allId_const 1#64)
      (entryWStM1 obl) (entryWIsOkMask obl) true w hr0 hr1
    simp only [WordLin.eval_word, WordLin.eval_const, ↓reduceIte] at hb
    rw [hb]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    by_cases hz : w entryWStatus = 0#64
    · simp [hz]
    · have hne : (w entryWStatus).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
      have hnot : ¬ ((w entryWStatus).toNat < 1) := by omega
      simp [hz, hnot]
  have hIsOkBit : w (entryWIsOkBit obl) = if w entryWStatus = 0#64 then 1#64 else 0#64 := by
    rw [WordAndRow.sat_iff] at hr2
    simp only [WordLin.eval_word, WordLin.eval_const] at hr2
    rw [← hr2, hIsOkMask]
    by_cases hz : w entryWStatus = 0#64 <;> simp [hz]
  have hLt3 : (w entryWStatus).toNat < 3 := by
    have hb := sub64BorrowRow_sound (WordLin.allId_word entryWStatus) (WordLin.allId_const 3#64)
      (entryWStM3 obl) (entryWLt3Bit obl) false w hr3 hr4
    simp only [WordLin.eval_word, WordLin.eval_const, Bool.false_eq_true, ↓reduceIte] at hb
    have heq1 := (WordAndRow.sat_eqLin_iff _ _ w).mp hr5
    simp only [WordLin.eval_word, WordLin.eval_const] at heq1
    rw [heq1] at hb
    by_cases hlt : (w entryWStatus).toNat < 3
    · exact hlt
    · have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
      rw [h3] at hb
      simp only [hlt, ↓reduceIte] at hb
      exact absurd hb (by decide)
  have hSettle : ∀ j, j < 4 →
      w (entryWSettledRoot j) =
        if w entryWStatus = 0#64 then w (entryWPostRoot j) else w (entryWPreRoot j) := by
    intro j hj
    have hmem : muxRow (WordLin.word (entryWIsOkMask obl)) (WordLin.word (entryWPostRoot j))
        (WordLin.word (entryWPreRoot j)) (entryWSettledRoot j) ∈
        (List.range 4).map (fun j =>
          muxRow (WordLin.word (entryWIsOkMask obl)) (WordLin.word (entryWPostRoot j))
            (WordLin.word (entryWPreRoot j)) (entryWSettledRoot j)) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have hm := (muxRow_sat_iff _ _ _ _ w).mp (hall _ (Or.inl (Or.inr hmem)))
    simp only [WordLin.eval_word, hIsOkMask] at hm
    rw [hm]
    by_cases hz : w entryWStatus = 0#64
    · simp only [hz, ↓reduceIte, BitVec.allOnes_and]
      apply BitVec.eq_of_getLsbD_eq
      intro i _; simp only [BitVec.getLsbD_xor]
      cases (w (entryWPostRoot j)).getLsbD i <;> cases (w (entryWPreRoot j)).getLsbD i <;> rfl
    · simp [hz]
  refine ⟨hLt3, hIsOkBit, hSettle, ?_, ?_⟩
  · cases rm with
    | retWord =>
      have hR : ∀ r ∈ [
          WordAndRow.eqLin (WordLin.word (entryWPostRoot 0)) (WordLin.word entryWRet0),
          WordAndRow.eqLin (WordLin.word (entryWPostRoot 1)) WordLin.zero,
          WordAndRow.eqLin (WordLin.word (entryWPostRoot 2)) WordLin.zero,
          WordAndRow.eqLin (WordLin.word (entryWPostRoot 3)) WordLin.zero ], r.Sat w :=
        fun r hr => hall r (Or.inl (Or.inl (Or.inr hr)))
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hR
      obtain ⟨r0, r1, r2, r3⟩ := hR
      have e0 := (WordAndRow.sat_eqLin_iff _ _ w).mp r0
      have e1 := (WordAndRow.sat_eqLin_iff _ _ w).mp r1
      have e2 := (WordAndRow.sat_eqLin_iff _ _ w).mp r2
      have e3 := (WordAndRow.sat_eqLin_iff _ _ w).mp r3
      simp only [WordLin.eval_word, WordLin.eval_zero] at e0 e1 e2 e3
      exact ⟨e0, e1, e2, e3⟩
    | arenaHashPtr =>
      have hR : ∀ r ∈ [
          ⟨WordLin.shift entryWRet0 (.srl 30), WordLin.word (entryWIsOkMask obl), WordLin.zero⟩,
          WordAndRow.eqLin (WordLin.word (entryWA0 obl)) (WordLin.shift entryWRet0 (.sll 1)),
          WordAndRow.eqLin (WordLin.word (entryWA1 obl)) ((WordLin.word (entryWA0 obl)).xorC (WordLin.const 1#64)),
          add64Row (WordLin.word (entryWA0 obl)) (WordLin.const 2#64) (entryWA2 obl) false,
          WordAndRow.eqLin (WordLin.word (entryWA3 obl)) ((WordLin.word (entryWA2 obl)).xorC (WordLin.const 1#64)) ],
          r.Sat w :=
        fun r hr => hall r (Or.inl (Or.inl (Or.inr hr)))
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hR
      obtain ⟨ha_al, r0, r1, r2, r3⟩ := hR
      have ha0 := (WordAndRow.sat_eqLin_iff _ _ w).mp r0
      have ha1 := (WordAndRow.sat_eqLin_iff _ _ w).mp r1
      have ha2 := add64Row_false_sound (WordLin.allId_word _) (WordLin.allId_const 2#64)
        (entryWA2 obl) w r2
      have ha3 := (WordAndRow.sat_eqLin_iff _ _ w).mp r3
      simp only [WordLin.eval_word, WordLin.eval_shift, WordLin.eval_xorC, WordLin.eval_const,
        eval_sll1] at ha0 ha1 ha2 ha3
      refine ⟨?_, ha0, ha1, ha2, ha3⟩
      intro hok
      rw [WordAndRow.sat_iff] at ha_al
      simp only [WordLin.eval_shift, WordLin.eval_word, WordLin.eval_zero, hIsOkMask, hok,
        ↓reduceIte, BitVec.and_allOnes, eval_srl30] at ha_al
      exact srl_eq_zero_lt (by decide) ha_al
  · intro hobl
    subst hobl
    have hO : ∀ r ∈ [
        add64Row (WordLin.word entryWFuelIn) (WordLin.word entryWFuelOut).notC (entryWFuelSpent rm) true,
        sub64BorrowRow (WordLin.word entryWFuelIn) (WordLin.word entryWFuelOut) (entryWFuelSpent rm) (entryWBorrowIn rm) false,
        WordAndRow.eqLin (WordLin.word (entryWBorrowIn rm)) WordLin.zero,
        add64Row (WordLin.word entryWFuelEnv) (WordLin.word (entryWFuelSpent rm)).notC (entryWSlack rm) true,
        sub64BorrowRow (WordLin.word entryWFuelEnv) (WordLin.word (entryWFuelSpent rm)) (entryWSlack rm) (entryWBorrowEnv rm) false,
        WordAndRow.eqLin (WordLin.word (entryWBorrowEnv rm)) WordLin.zero ], r.Sat w :=
      fun r hr => hall r (Or.inr hr)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hO
    obtain ⟨ho0, ho1, ho2r, ho3, ho4, ho5r⟩ := hO
    have ho2 := (WordAndRow.sat_eqLin_iff _ _ w).mp ho2r
    have ho5 := (WordAndRow.sat_eqLin_iff _ _ w).mp ho5r
    simp only [WordLin.eval_word, WordLin.eval_zero] at ho2 ho5
    have hbin := sub64BorrowRow_sound (WordLin.allId_word entryWFuelIn) (WordLin.allId_word entryWFuelOut)
      (entryWFuelSpent rm) (entryWBorrowIn rm) false w ho0 ho1
    simp only [WordLin.eval_word, Bool.false_eq_true, ↓reduceIte, ho2] at hbin
    have hle1 : (w entryWFuelOut).toNat ≤ (w entryWFuelIn).toNat := by
      by_cases hlt : (w entryWFuelIn).toNat < (w entryWFuelOut).toNat
      · simp only [hlt, ↓reduceIte] at hbin; exact absurd hbin (by decide)
      · omega
    have hsp := sub64Row_sound (WordLin.allId_word entryWFuelIn) (WordLin.allId_word entryWFuelOut)
      (entryWFuelSpent rm) w ho0
    simp only [WordLin.eval_word] at hsp
    have hspNat : (w (entryWFuelSpent rm)).toNat = (w entryWFuelIn).toNat - (w entryWFuelOut).toNat := by
      rw [hsp, BitVec.toNat_sub]
      have h1 := (w entryWFuelIn).isLt
      have h2 := (w entryWFuelOut).isLt
      omega
    have hbenv := sub64BorrowRow_sound (WordLin.allId_word entryWFuelEnv)
      (WordLin.allId_word (entryWFuelSpent rm)) (entryWSlack rm) (entryWBorrowEnv rm) false w ho3 ho4
    simp only [WordLin.eval_word, Bool.false_eq_true, ↓reduceIte, ho5, hspNat] at hbenv
    have hle2 : (w entryWFuelIn).toNat - (w entryWFuelOut).toNat ≤ (w entryWFuelEnv).toNat := by
      by_cases hlt : (w entryWFuelEnv).toNat < (w entryWFuelIn).toNat - (w entryWFuelOut).toNat
      · simp only [hlt, ↓reduceIte] at hbenv; exact absurd hbenv (by decide)
      · omega
    exact ⟨hle1, hle2⟩

def entryRetWordPlain : WordCircuit := entryCircuit .retWord false
def entryRetWordOblivious : WordCircuit := entryCircuit .retWord true
def entryArenaHashPlain : WordCircuit := entryCircuit .arenaHashPtr false
def entryArenaHashOblivious : WordCircuit := entryCircuit .arenaHashPtr true

/-! ## 4. Verified `SemRegion` Compiler (`SemRegionBuilder` -> `CompiledSemRegion`) -/

/-- Subcall channel port metadata (word indices inside a region). -/
structure SubcallPortMeta where
  enWord : Nat
  calleeWord : Nat
  callIdWord : Nat
  arg0Word : Nat
  arg1Word : Nat
  fuelInWord : Nat
  ret0Word : Nat
  fuelOutWord : Nat
  statusWord : Nat
  deriving DecidableEq, Repr

/-- Write-once arena query channel port metadata. -/
structure ArenaQueryPortMeta where
  enWord : Nat
  addrWord : Nat
  valWord : Nat
  deriving DecidableEq, Repr

/-- 64-byte 1-block sponge hash channel port metadata. -/
structure HashOpPortMeta where
  enWord : Nat
  inWords : List Nat
  outWords : List Nat
  deriving DecidableEq, Repr

/-- Untrusted native witness-evaluator tape emitted alongside the verified `WPRG` circuit. -/
inductive SemBodyOp where
  | constU64 (dst : Nat) (val : BitVec 64)
  | xor (dst a b : Nat)
  | and (dst a b : Nat)
  | or (dst a b : Nat)
  | not (dst a : Nat)
  | shift (dst a : Nat) (op : ShiftOp)
  | add64 (dst a b : Nat)
  | add64Const (dst a : Nat) (k : BitVec 64)
  | sub64 (dst a b : Nat)
  | sub64Const (dst a : Nat) (k : BitVec 64)
  | ltMask (dst a b : Nat)
  | ltBit (dst a b : Nat)
  | eqMask (dst a b : Nat)
  | eqBit (dst a b : Nat)
  | bit0ToMask (dst bit : Nat)
  | mux (dst mask t f : Nat)
  | mul64 (lo hi a b : Nat)
  | trapIf (condBit prevOkBit prevStatus trapEn trapMask nextStatus nextOkBit nextOkMask : Nat)
  | consAlloc (condBit okBit opEn opEnMask fst snd ptr addrFst addrSnd : Nat)
  | consRead (condBit okBit opEn opEnMask ptr addrFst addrSnd fst snd : Nat)
  | hashAlloc (condBit okBit opEn opEnMask v0 v1 v2 v3 ptr a0 a1 a2 a3 : Nat)
  | hashRead (condBit okBit opEn opEnMask ptr a0 a1 a2 a3 v0 v1 v2 v3 : Nat)
  | arenaReadWord (condBit okBit opEn addr val : Nat)
  | hash64 (condBit okBit opEn : Nat) (inputs : List Nat) (outputs : List Nat)
  | subcall (condBit prevOkBit prevFuel prevStatus callEn callEnMask callee childCallId
      arg0 arg1 ret0 fuelOut status nextFuel nextStatus nextOkBit nextOkMask : Nat)
  deriving DecidableEq, Repr

/-- Compiled `SemRegion` pairing a canonical `WordCompile.WordCircuit` with channel/witness metadata. -/
structure CompiledSemRegion where
  regionId : Nat
  name : String
  cost : Nat
  circuit : WordCircuit
  enWord : Nat
  regionIdWord : Nat
  callIdWord : Nat
  arg0Word : Nat
  arg1Word : Nat
  fuelInWord : Nat
  ret0Word : Nat
  fuelOutWord : Nat
  statusWord : Nat
  epilogueRawRet0 : Nat
  epilogueCurFuel : Nat
  epilogueCurStatus : Nat
  epilogueOofMask : Nat
  oracleWords : List Nat
  subcalls : List SubcallPortMeta
  arenaReads : List ArenaQueryPortMeta
  hashOps : List HashOpPortMeta
  body : List SemBodyOp
  deriving DecidableEq, Repr

/-- Builder state for authoring verified `SemRegion`s in Lean 4. -/
structure SemRegSt where
  regionId : Nat
  name : String
  cost : Nat
  nextWord : Nat
  revAndRows : List WordAndRow
  revMulRows : List IntMul64Row
  revOracles : List Nat
  revSubcalls : List SubcallPortMeta
  revArenaReads : List ArenaQueryPortMeta
  revHashOps : List HashOpPortMeta
  revBody : List SemBodyOp
  wEn : Nat
  wRegionId : Nat
  wCallId : Nat
  wArg0 : Nat
  wArg1 : Nat
  wFuelIn : Nat
  wOofSelfMask : Nat
  curFuel : Nat
  curOkBit : Nat
  curOkMask : Nat
  curStatus : Nat
  deriving Repr

abbrev SemRegM := StateM SemRegSt

namespace SemReg

def arg0 : SemRegM Nat := do return (← get).wArg0
def arg1 : SemRegM Nat := do return (← get).wArg1
def fuelIn : SemRegM Nat := do return (← get).wFuelIn
def callId : SemRegM Nat := do return (← get).wCallId

def allocWord : SemRegM Nat := do
  let st ← get
  set { st with nextWord := st.nextWord + 1 }
  return st.nextWord

def allocOracle : SemRegM Nat := do
  let w ← allocWord
  modify fun st => { st with revOracles := w :: st.revOracles }
  return w

def pushRow (r : WordAndRow) : SemRegM Unit :=
  modify fun st => { st with revAndRows := r :: st.revAndRows }

def pushMul (r : IntMul64Row) : SemRegM Unit :=
  modify fun st => { st with revMulRows := r :: st.revMulRows }

def pushBody (op : SemBodyOp) : SemRegM Unit :=
  modify fun st => { st with revBody := op :: st.revBody }

def initState (regionId : Nat) (name : String) (cost : Nat) : SemRegSt :=
  let wEn := 0
  let wCallId := 1
  let wArg0 := 2
  let wArg1 := 3
  let wFuelIn := 4
  let wRegionId := 5
  let enMask := 6
  let fuelAfterSelf := 7
  let oofSelfMask := 8
  let execMask := 9
  let execEn := 10
  let initStatus := 11
  let costLin := WordLin.const (BitVec.ofNat 64 cost)
  let rows : List WordAndRow :=
    [ enBoolRow wEn,
      WordAndRow.eqLin (WordLin.word wRegionId) (WordLin.const (BitVec.ofNat 64 regionId)),
      add64Row WordLin.zero (WordLin.word wEn).notC enMask true,
      add64Row (WordLin.word wFuelIn) costLin.notC fuelAfterSelf true,
      sub64BorrowRow (WordLin.word wFuelIn) costLin fuelAfterSelf oofSelfMask true,
      ⟨WordLin.word enMask, (WordLin.word oofSelfMask).notC, WordLin.word execMask⟩,
      ⟨WordLin.word execMask, WordLin.const 1#64, WordLin.word execEn⟩,
      ⟨WordLin.word oofSelfMask, WordLin.const 1#64, WordLin.word initStatus⟩ ]
  { regionId, name, cost
    nextWord := 12
    revAndRows := rows.reverse
    revMulRows := []
    revOracles := []
    revSubcalls := []
    revArenaReads := []
    revHashOps := []
    revBody := []
    wEn, wRegionId, wCallId, wArg0, wArg1, wFuelIn
    wOofSelfMask := oofSelfMask
    curFuel := fuelAfterSelf
    curOkBit := execEn
    curOkMask := execMask
    curStatus := initStatus }

def constU64 (val : BitVec 64) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word dst) (WordLin.const val))
  pushBody (.constU64 dst val)
  return dst

def xor (a b : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word dst) ((WordLin.word a).xorC (WordLin.word b)))
  pushBody (.xor dst a b)
  return dst

def and (a b : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow ⟨WordLin.word a, WordLin.word b, WordLin.word dst⟩
  pushBody (.and dst a b)
  return dst

def or (a b : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow ⟨(WordLin.word a).notC, (WordLin.word b).notC, (WordLin.word dst).notC⟩
  pushBody (.or dst a b)
  return dst

def not (a : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word dst) (WordLin.word a).notC)
  pushBody (.not dst a)
  return dst

def shift (a : Nat) (op : ShiftOp) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word dst) (WordLin.shift a op))
  pushBody (.shift dst a op)
  return dst

def shl (a : Nat) (s : UInt8) : SemRegM Nat := shift a (.sll s)
def shr (a : Nat) (s : UInt8) : SemRegM Nat := shift a (.srl s)
def sar (a : Nat) (s : UInt8) : SemRegM Nat := shift a (.sar s)
def rotr64 (a : Nat) (s : UInt8) : SemRegM Nat := shift a (.rotr64 s)

def add64 (a b : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (add64Row (WordLin.word a) (WordLin.word b) dst false)
  pushBody (.add64 dst a b)
  return dst

def add64Const (a : Nat) (k : BitVec 64) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (add64Row (WordLin.word a) (WordLin.const k) dst false)
  pushBody (.add64Const dst a k)
  return dst

def sub64 (a b : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (add64Row (WordLin.word a) (WordLin.word b).notC dst true)
  pushBody (.sub64 dst a b)
  return dst

def sub64Const (a : Nat) (k : BitVec 64) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (add64Row (WordLin.word a) (WordLin.const k).notC dst true)
  pushBody (.sub64Const dst a k)
  return dst

def ltMask (a b : Nat) : SemRegM Nat := do
  let diff ← allocWord
  pushRow (add64Row (WordLin.word a) (WordLin.word b).notC diff true)
  pushBody (.sub64 diff a b)
  let dst ← allocWord
  pushRow (sub64BorrowRow (WordLin.word a) (WordLin.word b) diff dst true)
  pushBody (.ltMask dst a b)
  return dst

def ltBit (a b : Nat) : SemRegM Nat := do
  let diff ← allocWord
  pushRow (add64Row (WordLin.word a) (WordLin.word b).notC diff true)
  pushBody (.sub64 diff a b)
  let dst ← allocWord
  pushRow (sub64BorrowRow (WordLin.word a) (WordLin.word b) diff dst false)
  pushBody (.ltBit dst a b)
  return dst

def eqMask (a b : Nat) : SemRegM Nat := do
  let xw ← xor a b
  let diff ← sub64Const xw 1#64
  let dst ← allocWord
  pushRow (sub64BorrowRow (WordLin.word xw) (WordLin.const 1#64) diff dst true)
  pushBody (.eqMask dst a b)
  return dst

def eqBit (a b : Nat) : SemRegM Nat := do
  let xw ← xor a b
  let diff ← sub64Const xw 1#64
  let dst ← allocWord
  pushRow (sub64BorrowRow (WordLin.word xw) (WordLin.const 1#64) diff dst false)
  pushBody (.eqBit dst a b)
  return dst

def isZeroMask (a : Nat) : SemRegM Nat := do
  let diff ← sub64Const a 1#64
  let dst ← allocWord
  pushRow (sub64BorrowRow (WordLin.word a) (WordLin.const 1#64) diff dst true)
  let z ← constU64 0#64
  pushBody (.eqMask dst a z)
  return dst

def isZeroBit (a : Nat) : SemRegM Nat := do
  let diff ← sub64Const a 1#64
  let dst ← allocWord
  pushRow (sub64BorrowRow (WordLin.word a) (WordLin.const 1#64) diff dst false)
  let z ← constU64 0#64
  pushBody (.eqBit dst a z)
  return dst

def neZeroBit (a : Nat) : SemRegM Nat := do
  let z ← isZeroBit a
  let one ← constU64 1#64
  xor z one

def bit0ToMask (bit : Nat) : SemRegM Nat := do
  let one ← constU64 1#64
  let b0 ← and bit one
  let dst ← allocWord
  pushRow (add64Row WordLin.zero (WordLin.word b0).notC dst true)
  pushBody (.bit0ToMask dst b0)
  return dst

def mux (mask t f : Nat) : SemRegM Nat := do
  let dst ← allocWord
  pushRow (muxRow (WordLin.word mask) (WordLin.word t) (WordLin.word f) dst)
  pushBody (.mux dst mask t f)
  return dst

/-- Exact 64×64→128 unsigned integer multiplication emitted as a canonical `IntMul64Row`. -/
def mul64 (a b : Nat) : SemRegM (Nat × Nat) := do
  let lo ← allocOracle
  let hi ← allocOracle
  pushMul ⟨WordLin.word a, WordLin.word b, WordLin.word lo, WordLin.word hi⟩
  pushBody (.mul64 lo hi a b)
  return (lo, hi)

def trapIf (condBit : Nat) : SemRegM Unit := do
  let st ← get
  let prevOkBit := st.curOkBit
  let prevStatus := st.curStatus
  let trapEn ← allocWord
  pushRow ⟨WordLin.word prevOkBit, WordLin.word condBit, WordLin.word trapEn⟩
  let trapMask ← allocWord
  pushRow (add64Row WordLin.zero (WordLin.word trapEn).notC trapMask true)
  let nextStatus ← allocWord
  pushRow (muxRow (WordLin.word trapMask) (WordLin.const 2#64) (WordLin.word prevStatus) nextStatus)
  let nextOkBit ← allocWord
  pushRow ⟨WordLin.word prevOkBit, (WordLin.word trapEn).xorC (WordLin.const 1#64), WordLin.word nextOkBit⟩
  let nextOkMask ← allocWord
  pushRow (add64Row WordLin.zero (WordLin.word nextOkBit).notC nextOkMask true)
  pushBody (.trapIf condBit prevOkBit prevStatus trapEn trapMask nextStatus nextOkBit nextOkMask)
  modify fun s => { s with curStatus := nextStatus, curOkBit := nextOkBit, curOkMask := nextOkMask }

def emitOpEnable (condBit : Nat) : SemRegM (Nat × Nat) := do
  let st ← get
  let opEn ← allocWord
  pushRow ⟨WordLin.word st.curOkBit, WordLin.word condBit, WordLin.word opEn⟩
  let opEnMask ← allocWord
  pushRow (add64Row WordLin.zero (WordLin.word opEn).notC opEnMask true)
  return (opEn, opEnMask)

def consAlloc (condBit fst snd : Nat) : SemRegM Nat := do
  let okBit := (← get).curOkBit
  let (opEn, opEnMask) ← emitOpEnable condBit
  let ptr ← allocOracle
  pushRow ⟨WordLin.shift ptr (.srl 31), WordLin.word opEnMask, WordLin.zero⟩
  let addrFst ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word addrFst) (WordLin.shift ptr (.sll 1)))
  let addrSnd ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word addrSnd) ((WordLin.word addrFst).xorC (WordLin.const 1#64)))
  modify fun s =>
    { s with revArenaReads :=
        ⟨opEn, addrSnd, snd⟩ :: ⟨opEn, addrFst, fst⟩ :: s.revArenaReads }
  pushBody (.consAlloc condBit okBit opEn opEnMask fst snd ptr addrFst addrSnd)
  return ptr

def consRead (condBit ptr : Nat) : SemRegM (Nat × Nat) := do
  let okBit := (← get).curOkBit
  let (opEn, opEnMask) ← emitOpEnable condBit
  pushRow ⟨WordLin.shift ptr (.srl 31), WordLin.word opEnMask, WordLin.zero⟩
  let addrFst ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word addrFst) (WordLin.shift ptr (.sll 1)))
  let addrSnd ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word addrSnd) ((WordLin.word addrFst).xorC (WordLin.const 1#64)))
  let fst ← allocOracle
  let snd ← allocOracle
  modify fun s =>
    { s with revArenaReads :=
        ⟨opEn, addrSnd, snd⟩ :: ⟨opEn, addrFst, fst⟩ :: s.revArenaReads }
  pushBody (.consRead condBit okBit opEn opEnMask ptr addrFst addrSnd fst snd)
  return (fst, snd)

def hashAlloc (condBit v0 v1 v2 v3 : Nat) : SemRegM Nat := do
  let okBit := (← get).curOkBit
  let (opEn, opEnMask) ← emitOpEnable condBit
  let ptr ← allocOracle
  pushRow ⟨WordLin.shift ptr (.srl 30), WordLin.word opEnMask, WordLin.zero⟩
  let a0 ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word a0) (WordLin.shift ptr (.sll 1)))
  let a1 ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word a1) ((WordLin.word a0).xorC (WordLin.const 1#64)))
  let a2 ← allocWord
  pushRow (add64Row (WordLin.word a0) (WordLin.const 2#64) a2 false)
  let a3 ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word a3) ((WordLin.word a2).xorC (WordLin.const 1#64)))
  modify fun s =>
    { s with revArenaReads :=
        ⟨opEn, a3, v3⟩ :: ⟨opEn, a2, v2⟩ :: ⟨opEn, a1, v1⟩ :: ⟨opEn, a0, v0⟩ :: s.revArenaReads }
  pushBody (.hashAlloc condBit okBit opEn opEnMask v0 v1 v2 v3 ptr a0 a1 a2 a3)
  return ptr

def hashRead (condBit ptr : Nat) : SemRegM (Nat × Nat × Nat × Nat) := do
  let okBit := (← get).curOkBit
  let (opEn, opEnMask) ← emitOpEnable condBit
  pushRow ⟨WordLin.shift ptr (.srl 30), WordLin.word opEnMask, WordLin.zero⟩
  let a0 ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word a0) (WordLin.shift ptr (.sll 1)))
  let a1 ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word a1) ((WordLin.word a0).xorC (WordLin.const 1#64)))
  let a2 ← allocWord
  pushRow (add64Row (WordLin.word a0) (WordLin.const 2#64) a2 false)
  let a3 ← allocWord
  pushRow (WordAndRow.eqLin (WordLin.word a3) ((WordLin.word a2).xorC (WordLin.const 1#64)))
  let v0 ← allocOracle
  let v1 ← allocOracle
  let v2 ← allocOracle
  let v3 ← allocOracle
  modify fun s =>
    { s with revArenaReads :=
        ⟨opEn, a3, v3⟩ :: ⟨opEn, a2, v2⟩ :: ⟨opEn, a1, v1⟩ :: ⟨opEn, a0, v0⟩ :: s.revArenaReads }
  pushBody (.hashRead condBit okBit opEn opEnMask ptr a0 a1 a2 a3 v0 v1 v2 v3)
  return (v0, v1, v2, v3)

def arenaReadWord (condBit addr : Nat) : SemRegM Nat := do
  let okBit := (← get).curOkBit
  let opEn ← allocWord
  pushRow ⟨WordLin.word okBit, WordLin.word condBit, WordLin.word opEn⟩
  let val ← allocOracle
  modify fun s => { s with revArenaReads := ⟨opEn, addr, val⟩ :: s.revArenaReads }
  pushBody (.arenaReadWord condBit okBit opEn addr val)
  return val

def hash64 (condBit : Nat) (inputs : List Nat) : SemRegM (Nat × Nat × Nat × Nat) := do
  let okBit := (← get).curOkBit
  let opEn ← allocWord
  pushRow ⟨WordLin.word okBit, WordLin.word condBit, WordLin.word opEn⟩
  let o0 ← allocOracle
  let o1 ← allocOracle
  let o2 ← allocOracle
  let o3 ← allocOracle
  let outs := [o0, o1, o2, o3]
  modify fun s => { s with revHashOps := ⟨opEn, inputs, outs⟩ :: s.revHashOps }
  pushBody (.hash64 condBit okBit opEn inputs outs)
  return (o0, o1, o2, o3)

def call (condBit calleeId a0 a1 : Nat) : SemRegM (Nat × Nat) := do
  let st ← get
  let prevOkBit := st.curOkBit
  let prevFuel := st.curFuel
  let prevStatus := st.curStatus
  let (callEn, callEnMask) ← emitOpEnable condBit
  let childCallId ← allocOracle
  let ret0 ← allocOracle
  let fuelOut ← allocOracle
  let status ← allocOracle
  -- Strict well-founded fuel descent: `fuelOut ≤ prevFuel` whenever `callEn == 1`.
  let fDiff ← allocWord
  pushRow (add64Row (WordLin.word prevFuel) (WordLin.word fuelOut).notC fDiff true)
  let fBorrow ← allocWord
  pushRow (sub64BorrowRow (WordLin.word prevFuel) (WordLin.word fuelOut) fDiff fBorrow false)
  pushRow ⟨WordLin.word fBorrow, WordLin.word callEn, WordLin.zero⟩
  let nextFuel ← allocWord
  pushRow (muxRow (WordLin.word callEnMask) (WordLin.word fuelOut) (WordLin.word prevFuel) nextFuel)
  let stM1 ← allocWord
  pushRow (add64Row (WordLin.word status) (WordLin.const 1#64).notC stM1 true)
  let childOkMask ← allocWord
  pushRow (sub64BorrowRow (WordLin.word status) (WordLin.const 1#64) stM1 childOkMask true)
  let childFailMask ← allocWord
  pushRow ⟨WordLin.word callEnMask, (WordLin.word childOkMask).notC, WordLin.word childFailMask⟩
  let nextStatus ← allocWord
  pushRow (muxRow (WordLin.word childFailMask) (WordLin.word status) (WordLin.word prevStatus) nextStatus)
  let nextOkMask ← allocWord
  let curOkMask := (← get).curOkMask
  pushRow ⟨WordLin.word curOkMask, (WordLin.word childFailMask).notC, WordLin.word nextOkMask⟩
  let nextOkBit ← allocWord
  pushRow ⟨WordLin.word nextOkMask, WordLin.const 1#64, WordLin.word nextOkBit⟩
  modify fun s =>
    { s with
      revSubcalls := ⟨callEn, calleeId, childCallId, a0, a1, prevFuel, ret0, fuelOut, status⟩ :: s.revSubcalls
      curFuel := nextFuel
      curStatus := nextStatus
      curOkBit := nextOkBit
      curOkMask := nextOkMask }
  pushBody (.subcall condBit prevOkBit prevFuel prevStatus callEn callEnMask calleeId childCallId
    a0 a1 ret0 fuelOut status nextFuel nextStatus nextOkBit nextOkMask)
  return (ret0, status)

/-- Finalize a `SemRegM` program returning `rawRet0` into a canonical `CompiledSemRegion`. -/
def compile (regionId : Nat) (name : String) (cost : Nat) (prog : SemRegM Nat) : CompiledSemRegion :=
  let (rawRet0, st1) := prog.run (initState regionId name cost)
  let epCurFuel := st1.curFuel
  let epCurStatus := st1.curStatus
  let epOofMask := st1.wOofSelfMask
  let statusWord := st1.curStatus
  let fuelOutWord := st1.nextWord
  let stM1 := st1.nextWord + 1
  let finalOkMask := st1.nextWord + 2
  let ret0Word := st1.nextWord + 3
  let epRows : List WordAndRow :=
    [ muxRow (WordLin.word epOofMask) (WordLin.word st1.wFuelIn) (WordLin.word epCurFuel) fuelOutWord,
      add64Row (WordLin.word statusWord) (WordLin.const 1#64).notC stM1 true,
      sub64BorrowRow (WordLin.word statusWord) (WordLin.const 1#64) stM1 finalOkMask true,
      ⟨WordLin.word rawRet0, WordLin.word finalOkMask, WordLin.word ret0Word⟩ ]
  let circuit : WordCircuit :=
    { numWords := st1.nextWord + 4
      inputWords := 5
      outputOffset := ret0Word
      outputWords := 1
      andRows := st1.revAndRows.reverse ++ epRows
      mulRows := st1.revMulRows.reverse }
  { regionId, name, cost, circuit
    enWord := st1.wEn
    regionIdWord := st1.wRegionId
    callIdWord := st1.wCallId
    arg0Word := st1.wArg0
    arg1Word := st1.wArg1
    fuelInWord := st1.wFuelIn
    ret0Word, fuelOutWord, statusWord
    epilogueRawRet0 := rawRet0
    epilogueCurFuel := epCurFuel
    epilogueCurStatus := epCurStatus
    epilogueOofMask := epOofMask
    oracleWords := st1.revOracles.reverse
    subcalls := st1.revSubcalls.reverse
    arenaReads := st1.revArenaReads.reverse
    hashOps := st1.revHashOps.reverse
    body := st1.revBody.reverse }

/-- **Preamble & Epilogue Soundness of `SemReg.compile` (`compile_epilogue_sound`).**
For ANY region compiled by `SemReg.compile` and ANY satisfying trace `w`:
1. `fuel_out = if oof_mask = !0 then fuel_in else cur_fuel` (when `oof_mask ∈ {0, !0}`);
2. `ret0 = if status = 0 then raw_ret0 else 0` (atomic return zeroing on `OutOfFuel` / `Trap`). -/
theorem compile_epilogue_sound (regionId : Nat) (name : String) (cost : Nat)
    (prog : SemRegM Nat) (w : Nat → BitVec 64)
    (hsat : (compile regionId name cost prog).circuit.Sat w) :
    let r := compile regionId name cost prog
    w r.fuelOutWord =
      ((w r.epilogueOofMask &&& (w r.fuelInWord ^^^ w r.epilogueCurFuel)) ^^^ w r.epilogueCurFuel) ∧
    w r.ret0Word = (if w r.statusWord = 0#64 then w r.epilogueRawRet0 else 0#64) := by
  dsimp only
  let st1 := (prog.run (initState regionId name cost)).2
  let rawRet0 := (prog.run (initState regionId name cost)).1
  have hEp : ∀ row ∈ [
      muxRow (WordLin.word st1.wOofSelfMask) (WordLin.word st1.wFuelIn) (WordLin.word st1.curFuel) st1.nextWord,
      add64Row (WordLin.word st1.curStatus) (WordLin.const 1#64).notC (st1.nextWord + 1) true,
      sub64BorrowRow (WordLin.word st1.curStatus) (WordLin.const 1#64) (st1.nextWord + 1) (st1.nextWord + 2) true,
      ⟨WordLin.word rawRet0, WordLin.word (st1.nextWord + 2), WordLin.word (st1.nextWord + 3)⟩ ], row.Sat w := by
    intro row hr
    exact hsat.1 row (List.mem_append_right _ hr)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hEp
  obtain ⟨he0, he1, he2, he3⟩ := hEp
  have hFuel := (muxRow_sat_iff _ _ _ _ w).mp he0
  simp only [WordLin.eval_word] at hFuel
  have hOkMask := sub64BorrowRow_sound (WordLin.allId_word st1.curStatus) (WordLin.allId_const 1#64)
    (st1.nextWord + 1) (st1.nextWord + 2) true w he1 he2
  simp only [WordLin.eval_word, WordLin.eval_const, ↓reduceIte] at hOkMask
  have hRet := (WordAndRow.sat_iff _ w).mp he3
  simp only [WordLin.eval_word] at hRet
  refine ⟨hFuel, ?_⟩
  rw [show (compile regionId name cost prog).ret0Word = st1.nextWord + 3 from rfl,
    show (compile regionId name cost prog).statusWord = st1.curStatus from rfl,
    show (compile regionId name cost prog).epilogueRawRet0 = rawRet0 from rfl,
    ← hRet, hOkMask]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  by_cases hz : w st1.curStatus = 0#64
  · rw [hz]
    simp only [BitVec.toNat_zero, show (0 : Nat) < 1 by decide, ↓reduceIte, BitVec.and_allOnes]
  · have hne : (w st1.curStatus).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
    have hnot : ¬ ((w st1.curStatus).toNat < 1) := by omega
    simp [hz, hnot]

/-- **Preamble Soundness (`preamble_rows_sound`).**
The 8 preamble rows emitted by `initState` enforce `en ∈ {0, 1}`, pinned `region_id`,
`oof_self_mask = (fuel_in < cost ? !0 : 0)`, `exec_en = (en == 1 ∧ ¬ (fuel_in < cost) ? 1 : 0)`,
and `init_status = (fuel_in < cost ? 1 : 0)` (well-founded fuel guard!). -/
theorem preamble_rows_sound (regionId cost : Nat) (hcost : cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hpre : ∀ r ∈ (initState regionId "" cost).revAndRows, r.Sat w) :
    (w 0 = 0#64 ∨ w 0 = 1#64) ∧
    w 5 = BitVec.ofNat 64 regionId ∧
    w 8 = (if (w 4).toNat < cost then BitVec.allOnes 64 else 0#64) ∧
    w 10 = (if w 0 = 1#64 ∧ ¬ ((w 4).toNat < cost) then 1#64 else 0#64) ∧
    w 11 = (if (w 4).toNat < cost then 1#64 else 0#64) := by
  have hMem : ∀ r ∈ [
      enBoolRow 0,
      WordAndRow.eqLin (WordLin.word 5) (WordLin.const (BitVec.ofNat 64 regionId)),
      add64Row WordLin.zero (WordLin.word 0).notC 6 true,
      add64Row (WordLin.word 4) (WordLin.const (BitVec.ofNat 64 cost)).notC 7 true,
      sub64BorrowRow (WordLin.word 4) (WordLin.const (BitVec.ofNat 64 cost)) 7 8 true,
      ⟨WordLin.word 6, (WordLin.word 8).notC, WordLin.word 9⟩,
      ⟨WordLin.word 9, WordLin.const 1#64, WordLin.word 10⟩,
      ⟨WordLin.word 8, WordLin.const 1#64, WordLin.word 11⟩ ], r.Sat w := by
    intro r hr
    exact hpre r (List.mem_reverse.mpr hr)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hMem
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := hMem
  have hEn := (enBoolRow_sat_iff 0 w).mp hm0
  have hReg := (WordAndRow.sat_eqLin_iff _ _ w).mp hm1
  simp only [WordLin.eval_word, WordLin.eval_const] at hReg
  have hEnMask := sub64Row_sound WordLin.allId_zero (WordLin.allId_word 0) 6 w hm2
  simp only [WordLin.eval_zero, WordLin.eval_word] at hEnMask
  have hOof := sub64BorrowRow_sound (WordLin.allId_word 4) (WordLin.allId_const (BitVec.ofNat 64 cost))
    7 8 true w hm3 hm4
  simp only [WordLin.eval_word, WordLin.eval_const, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hcost] at hOof
  have hExecMask := (WordAndRow.sat_iff _ w).mp hm5
  simp only [WordLin.eval_word, WordLin.eval_notC] at hExecMask
  have hExecEn := (WordAndRow.sat_iff _ w).mp hm6
  simp only [WordLin.eval_word, WordLin.eval_const] at hExecEn
  have hInitSt := (WordAndRow.sat_iff _ w).mp hm7
  simp only [WordLin.eval_word, WordLin.eval_const] at hInitSt
  refine ⟨hEn, hReg, hOof, ?_, ?_⟩
  · rw [← hExecEn, ← hExecMask, hEnMask, hOof]
    rcases hEn with h0 | h1
    · rw [h0]; by_cases hlt : (w 4).toNat < cost <;> simp [hlt]
    · rw [h1]; by_cases hlt : (w 4).toNat < cost <;> simp [hlt]
  · rw [← hInitSt, hOof]
    by_cases hlt : (w 4).toNat < cost <;> simp [hlt]

/-- **Subcall Well-Founded Fuel Descent Soundness (`subcall_fuel_descent_sound`).**
Whenever the 3 fuel-guard rows emitted by `SemReg.call` hold and `w callEn = 1#64`,
`(w fuelOut).toNat ≤ (w prevFuel).toNat` over the naturals (zero wraparound). -/
theorem subcall_fuel_descent_sound (prevFuel fuelOut fDiff fBorrow callEn : Nat)
    (w : Nat → BitVec 64)
    (hdiff : (add64Row (WordLin.word prevFuel) (WordLin.word fuelOut).notC fDiff true).Sat w)
    (hbor : (sub64BorrowRow (WordLin.word prevFuel) (WordLin.word fuelOut) fDiff fBorrow false).Sat w)
    (hguard : (⟨WordLin.word fBorrow, WordLin.word callEn, WordLin.zero⟩ : WordAndRow).Sat w)
    (hen : w callEn = 1#64) :
    (w fuelOut).toNat ≤ (w prevFuel).toNat := by
  have hb := sub64BorrowRow_sound (WordLin.allId_word prevFuel) (WordLin.allId_word fuelOut)
    fDiff fBorrow false w hdiff hbor
  simp only [WordLin.eval_word, Bool.false_eq_true, ↓reduceIte] at hb
  rw [WordAndRow.sat_iff] at hguard
  simp only [WordLin.eval_word, WordLin.eval_zero, hen, hb] at hguard
  by_cases hlt : (w prevFuel).toNat < (w fuelOut).toNat
  · simp only [hlt, ↓reduceIte] at hguard
    exact absurd hguard (by decide)
  · omega

end SemReg

/-! ## 5. All 7 `SemVmProgram` Books Authored in Lean 4 (`21` Regions) -/

inductive SemHashKind where
  | keccak256
  | turboShake12
  deriving DecidableEq, Repr

structure SemBook where
  name : String
  hashKind : SemHashKind
  rootMode : SemRootMode
  regions : List CompiledSemRegion
  deriving DecidableEq, Repr

/-- **Book 1: `nanobend_adt_tree` (`3` regions: `eval_tree`, `leaf_transform`, `bonus_untaken`).** -/
def recursiveTreeBook : SemBook :=
  let reg0 := SemReg.compile 0 "eval_tree" 2 do
    let one ← SemReg.constU64 1#64
    let two ← SemReg.constU64 2#64
    let seven ← SemReg.constU64 7#64
    let r0Id ← SemReg.constU64 0#64
    let r1Id ← SemReg.constU64 1#64
    let r2Id ← SemReg.constU64 2#64
    let zeroW ← SemReg.constU64 0#64
    let a0 ← SemReg.arg0
    let (tag, payload) ← SemReg.consRead one a0
    let isLeafBit ← SemReg.isZeroBit tag
    let isBranchBit ← SemReg.eqBit tag one
    let isBonusBit ← SemReg.eqBit tag two
    let (leafRet, _) ← SemReg.call isLeafBit r1Id payload zeroW
    let (leftPtr, rightPtr) ← SemReg.consRead isBranchBit payload
    let (leftVal, _) ← SemReg.call isBranchBit r0Id leftPtr zeroW
    let (rightVal, _) ← SemReg.call isBranchBit r0Id rightPtr zeroW
    let _ ← SemReg.consAlloc isBranchBit leftVal rightVal
    let sumLr ← SemReg.add64 leftVal rightVal
    let andLr ← SemReg.and leftVal rightVal
    let shlAnd ← SemReg.shl andLr 1
    let mixed ← SemReg.xor sumLr shlAnd
    let branchRet ← SemReg.add64 mixed seven
    let (bonusRet, _) ← SemReg.call isBonusBit r2Id payload zeroW
    let isLeafMask ← SemReg.bit0ToMask isLeafBit
    let isBranchMask ← SemReg.bit0ToMask isBranchBit
    let resLb ← SemReg.mux isBranchMask branchRet bonusRet
    SemReg.mux isLeafMask leafRet resLb
  let reg1 := SemReg.compile 1 "leaf_transform" 1 do
    let x ← SemReg.arg0
    let x2 ← SemReg.add64 x x
    let x3 ← SemReg.add64 x2 x
    let xShr2 ← SemReg.shr x 2
    SemReg.xor x3 xShr2
  let reg2 := SemReg.compile 2 "bonus_untaken" 1 do
    let x ← SemReg.arg0
    let rx ← SemReg.rotr64 x 13
    let k ← SemReg.constU64 0xBEEF#64
    SemReg.xor rx k
  { name := "nanobend_adt_tree"
    hashKind := .keccak256
    rootMode := .retWord
    regions := [reg0, reg1, reg2] }

/-- **Book 2: `lazy_merkle_dag_while` (`1` region: `merkle_while_step`).** -/
def lazyMerkleLoopBook : SemBook :=
  let reg0 := SemReg.compile 0 "merkle_while_step" 3 do
    let curPtr ← SemReg.arg0
    let pathPtr ← SemReg.arg1
    let selfId ← SemReg.constU64 0#64
    let contBit ← SemReg.neZeroBit pathPtr
    let contMask ← SemReg.bit0ToMask contBit
    let (metaPtr, nextPathPtr) ← SemReg.consRead contBit pathPtr
    let (isRightBit, sibPtr) ← SemReg.consRead contBit metaPtr
    let isRightMask ← SemReg.bit0ToMask isRightBit
    let (c0, c1, c2, c3) ← SemReg.hashRead contBit curPtr
    let (s0, s1, s2, s3) ← SemReg.hashRead contBit sibPtr
    let l0 ← SemReg.mux isRightMask s0 c0
    let r0 ← SemReg.mux isRightMask c0 s0
    let l1 ← SemReg.mux isRightMask s1 c1
    let r1 ← SemReg.mux isRightMask c1 s1
    let l2 ← SemReg.mux isRightMask s2 c2
    let r2 ← SemReg.mux isRightMask c2 s2
    let l3 ← SemReg.mux isRightMask s3 c3
    let r3 ← SemReg.mux isRightMask c3 s3
    let (p0, p1, p2, p3) ← SemReg.hash64 contBit [l0, l1, l2, l3, r0, r1, r2, r3]
    let parentPtr ← SemReg.hashAlloc contBit p0 p1 p2 p3
    let (loopRetPtr, _) ← SemReg.call contBit selfId parentPtr nextPathPtr
    SemReg.mux contMask loopRetPtr curPtr
  { name := "lazy_merkle_dag_while"
    hashKind := .keccak256
    rootMode := .arenaHashPtr
    regions := [reg0] }

/-- **Book 3: `dynamic_contract_book` (`4` regions, incl. `IntMul64Row` in `contract_mul64`).** -/
def dynamicDispatchBook : SemBook :=
  let reg0 := SemReg.compile 0 "router" 1 do
    let acc ← SemReg.arg0
    let listPtr ← SemReg.arg1
    let selfId ← SemReg.constU64 0#64
    let cont ← SemReg.neZeroBit listPtr
    let contMask ← SemReg.bit0ToMask cont
    let (cmdPtr, nextList) ← SemReg.consRead cont listPtr
    let (targetContractId, cmdArg) ← SemReg.consRead cont cmdPtr
    let (newAcc, _) ← SemReg.call cont targetContractId acc cmdArg
    let (finalAcc, _) ← SemReg.call cont selfId newAcc nextList
    SemReg.mux contMask finalAcc acc
  let reg1 := SemReg.compile 1 "contract_add_rot" 2 do
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let sum ← SemReg.add64 a0 a1
    let rot ← SemReg.rotr64 sum 7
    let k ← SemReg.constU64 0x1337#64
    SemReg.xor rot k
  let reg2 := SemReg.compile 2 "contract_mul64" 3 do
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let (lo, hi) ← SemReg.mul64 a0 a1
    SemReg.xor lo hi
  let reg3 := SemReg.compile 3 "contract_unused" 2 do
    let a0 ← SemReg.arg0
    let c ← SemReg.constU64 0xDEADBEEF#64
    SemReg.xor a0 c
  { name := "dynamic_contract_book"
    hashKind := .keccak256
    rootMode := .retWord
    regions := [reg0, reg1, reg2, reg3] }

/-- **Book 4: `guarded_trap` (`1` region: `guarded_op`, trapping when `arg0 == 0xBAD`).** -/
def guardedTrapBook : SemBook :=
  let reg0 := SemReg.compile 0 "guarded_op" 2 do
    let a0 ← SemReg.arg0
    let badK ← SemReg.constU64 0xBAD#64
    let isBad ← SemReg.eqBit a0 badK
    SemReg.trapIf isBad
    SemReg.add64Const a0 1#64
  { name := "guarded_trap"
    hashKind := .keccak256
    rootMode := .retWord
    regions := [reg0] }

private def makeSkewedTier (id : Nat) (name : String) (childId : Nat) : CompiledSemRegion :=
  SemReg.compile id name 1 do
    let one ← SemReg.constU64 1#64
    let cid ← SemReg.constU64 (BitVec.ofNat 64 childId)
    let x ← SemReg.arg0
    let y ← SemReg.arg1
    let mut acc ← SemReg.constU64 (0x9E3779B97F4A7C15#64 * BitVec.ofNat 64 (id + 1))
    for arm in List.range 4 do
      let subX ← SemReg.add64Const x (BitVec.ofNat 64 arm * 0x10000003#64 + 1#64)
      let subY ← SemReg.rotr64 y (UInt8.ofNat ((arm * 7 + 3) % 64))
      let (childRet, _) ← SemReg.call one cid subX subY
      let mixed ← SemReg.add64 acc childRet
      acc ← SemReg.rotr64 mixed (UInt8.ofNat ((arm * 11 + 5) % 64))
    return acc

/-- **Book 5: `skewed_multi_region_book` (`6` regions: 4 fan-out tiers + hot kernel + untaken).** -/
def skewedMultiRegionBook : SemBook :=
  let reg0 := makeSkewedTier 0 "tier0_entry" 1
  let reg1 := makeSkewedTier 1 "tier1_fanout" 2
  let reg2 := makeSkewedTier 2 "tier2_fanout" 3
  let reg3 := makeSkewedTier 3 "tier3_fanout" 4
  let reg4 := SemReg.compile 4 "hot_inner_kernel" 1 do
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let mut s ← SemReg.add64 a0 a1
    for step in List.range 6 do
      let rot ← SemReg.rotr64 s (UInt8.ofNat (step * 9 + 7))
      let masked ← SemReg.and s rot
      let shifted ← SemReg.shl masked (UInt8.ofNat ((step % 4) + 1))
      let added ← SemReg.add64Const shifted (0x517CC1B727220A95#64 * BitVec.ofNat 64 (step + 1))
      s ← SemReg.xor s added
    return s
  let reg5 := SemReg.compile 5 "untaken_fallback" 1 do
    let a0 ← SemReg.arg0
    let deadC ← SemReg.constU64 0xDEADC0DE#64
    SemReg.xor a0 deadC
  { name := "skewed_multi_region_book"
    hashKind := .keccak256
    rootMode := .retWord
    regions := [reg0, reg1, reg2, reg3, reg4, reg5] }

/-- **Book 6: `oblivious_branch_and_loop` (`4` regions: `dispatch`, `branch_even`, `branch_odd`, `countdown_loop`).** -/
def obliviousBranchLoopBook : SemBook :=
  let reg0 := SemReg.compile 0 "dispatch" 1 do
    let one ← SemReg.constU64 1#64
    let r1Id ← SemReg.constU64 1#64
    let r2Id ← SemReg.constU64 2#64
    let r3Id ← SemReg.constU64 3#64
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let isOdd ← SemReg.and a0 one
    let isEven ← SemReg.xor isOdd one
    let isOddMask ← SemReg.bit0ToMask isOdd
    let (evenRet, _) ← SemReg.call isEven r1Id a0 a1
    let (oddRet, _) ← SemReg.call isOdd r2Id a0 a1
    let brRet ← SemReg.mux isOddMask oddRet evenRet
    let (loopRet, _) ← SemReg.call one r3Id brRet a1
    return loopRet
  let reg1 := SemReg.compile 1 "branch_even" 1 do
    let a0 ← SemReg.arg0
    SemReg.add64Const a0 0x1111#64
  let reg2 := SemReg.compile 2 "branch_odd" 1 do
    let a0 ← SemReg.arg0
    let k2 ← SemReg.constU64 0x2222#64
    let x2 ← SemReg.xor a0 k2
    SemReg.add64Const x2 7#64
  let reg3 := SemReg.compile 3 "countdown_loop" 1 do
    let selfId ← SemReg.constU64 3#64
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let cont ← SemReg.neZeroBit a1
    let contMask ← SemReg.bit0ToMask cont
    let nextN ← SemReg.sub64Const a1 1#64
    let rotAcc ← SemReg.rotr64 a0 5
    let nextAcc ← SemReg.add64Const rotAcc 0x9E37#64
    let (recRet, _) ← SemReg.call cont selfId nextAcc nextN
    SemReg.mux contMask recRet a0
  { name := "oblivious_branch_and_loop"
    hashKind := .turboShake12
    rootMode := .retWord
    regions := [reg0, reg1, reg2, reg3] }

/-- **Book 7: `secret_trip_count_oblivious` (`2` regions: `secret_loop_entry`, `secret_countdown`).** -/
def secretTripCountBook : SemBook :=
  let reg0 := SemReg.compile 0 "secret_loop_entry" 2 do
    let one ← SemReg.constU64 1#64
    let r1Id ← SemReg.constU64 1#64
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let secretIters ← SemReg.arenaReadWord one a0
    let _ ← SemReg.call one r1Id a1 secretIters
    let tag ← SemReg.constU64 0xCAFEBABE#64
    SemReg.xor a1 tag
  let reg1 := SemReg.compile 1 "secret_countdown" 3 do
    let selfId ← SemReg.constU64 1#64
    let a0 ← SemReg.arg0
    let a1 ← SemReg.arg1
    let cont ← SemReg.neZeroBit a1
    let contMask ← SemReg.bit0ToMask cont
    let nextN ← SemReg.sub64Const a1 1#64
    let rotAcc ← SemReg.rotr64 a0 13
    let nextAcc ← SemReg.add64Const rotAcc 0x9E3779B9#64
    let (recRet, _) ← SemReg.call cont selfId nextAcc nextN
    SemReg.mux contMask recRet a0
  { name := "secret_trip_count_oblivious"
    hashKind := .turboShake12
    rootMode := .retWord
    regions := [reg0, reg1] }

/-! ## 6. Canonical Little-Endian `SVB1` Binary Codec & Artifact Manifest -/

private def pushU32 (ba : ByteArray) (v : Nat) : ByteArray :=
  (((ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
    (UInt8.ofNat ((v / 65536) % 256))).push (UInt8.ofNat ((v / 16777216) % 256))

private def pushU64Nat (ba : ByteArray) (v : Nat) : ByteArray :=
  pushU32 (pushU32 ba (v % 4294967296)) (v / 4294967296)

private def pushU64BV (ba : ByteArray) (v : BitVec 64) : ByteArray :=
  pushU64Nat ba v.toNat

private def pushBytes (ba : ByteArray) (bs : ByteArray) : ByteArray :=
  (pushU32 ba bs.size) ++ bs

private def pushString (ba : ByteArray) (s : String) : ByteArray :=
  pushBytes ba s.toUTF8

private def pushU32List (ba : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 (pushU32 ba xs.length)

private def pushU32s (ba : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 ba

private def encodeBodyOp (ba : ByteArray) : SemBodyOp → ByteArray
  | .constU64 dst val => pushU64BV (pushU32 (ba.push 0) dst) val
  | .xor dst a b => pushU32s (ba.push 1) [dst, a, b]
  | .and dst a b => pushU32s (ba.push 2) [dst, a, b]
  | .or dst a b => pushU32s (ba.push 3) [dst, a, b]
  | .not dst a => pushU32s (ba.push 4) [dst, a]
  | .shift dst a op =>
    let (tag, arg) := op.encodeTag
    ((pushU32s (ba.push 5) [dst, a]).push tag).push arg
  | .add64 dst a b => pushU32s (ba.push 6) [dst, a, b]
  | .add64Const dst a k => pushU64BV (pushU32s (ba.push 7) [dst, a]) k
  | .sub64 dst a b => pushU32s (ba.push 8) [dst, a, b]
  | .sub64Const dst a k => pushU64BV (pushU32s (ba.push 9) [dst, a]) k
  | .ltMask dst a b => pushU32s (ba.push 10) [dst, a, b]
  | .ltBit dst a b => pushU32s (ba.push 11) [dst, a, b]
  | .eqMask dst a b => pushU32s (ba.push 12) [dst, a, b]
  | .eqBit dst a b => pushU32s (ba.push 13) [dst, a, b]
  | .bit0ToMask dst bit => pushU32s (ba.push 14) [dst, bit]
  | .mux dst mask t f => pushU32s (ba.push 15) [dst, mask, t, f]
  | .mul64 lo hi a b => pushU32s (ba.push 16) [lo, hi, a, b]
  | .trapIf c po ps te tm ns nob nom => pushU32s (ba.push 17) [c, po, ps, te, tm, ns, nob, nom]
  | .consAlloc c ok oe oem f s p af as_ => pushU32s (ba.push 18) [c, ok, oe, oem, f, s, p, af, as_]
  | .consRead c ok oe oem p af as_ f s => pushU32s (ba.push 19) [c, ok, oe, oem, p, af, as_, f, s]
  | .hashAlloc c ok oe oem v0 v1 v2 v3 p a0 a1 a2 a3 =>
    pushU32s (ba.push 20) [c, ok, oe, oem, v0, v1, v2, v3, p, a0, a1, a2, a3]
  | .hashRead c ok oe oem p a0 a1 a2 a3 v0 v1 v2 v3 =>
    pushU32s (ba.push 21) [c, ok, oe, oem, p, a0, a1, a2, a3, v0, v1, v2, v3]
  | .arenaReadWord c ok oe a v => pushU32s (ba.push 22) [c, ok, oe, a, v]
  | .hash64 c ok oe ins outs => pushU32s (pushU32s (pushU32s (ba.push 23) [c, ok, oe]) ins) outs
  | .subcall c po pf ps ce cem cal cid a0 a1 r0 fo st nf ns nob nom =>
    pushU32s (ba.push 24) [c, po, pf, ps, ce, cem, cal, cid, a0, a1, r0, fo, st, nf, ns, nob, nom]

private def encodeSemRegion (ba : ByteArray) (r : CompiledSemRegion) : ByteArray :=
  let ba := pushU64Nat ba r.regionId
  let ba := pushString ba r.name
  let ba := pushU64Nat ba r.cost
  let ba := pushBytes ba (encodeWordCircuitWprg r.circuit)
  let ba := pushU32s ba
    [ r.enWord, r.regionIdWord, r.callIdWord, r.arg0Word, r.arg1Word, r.fuelInWord,
      r.ret0Word, r.fuelOutWord, r.statusWord,
      r.epilogueRawRet0, r.epilogueCurFuel, r.epilogueCurStatus, r.epilogueOofMask ]
  let ba := pushU32List ba r.oracleWords
  let ba := r.subcalls.foldl (fun acc sc =>
    pushU32s acc [sc.enWord, sc.calleeWord, sc.callIdWord, sc.arg0Word, sc.arg1Word,
      sc.fuelInWord, sc.ret0Word, sc.fuelOutWord, sc.statusWord])
    (pushU32 ba r.subcalls.length)
  let ba := r.arenaReads.foldl (fun acc ar =>
    pushU32s acc [ar.enWord, ar.addrWord, ar.valWord])
    (pushU32 ba r.arenaReads.length)
  let ba := r.hashOps.foldl (fun acc ho =>
    pushU32s (pushU32s (pushU32 acc ho.enWord) ho.inWords) ho.outWords)
    (pushU32 ba r.hashOps.length)
  r.body.foldl encodeBodyOp (pushU32 ba r.body.length)

/-- Encode a `SemBook` into canonical `SVB1` binary bytes (each region embeds canonical Lean `WPRG` v1 bytes). -/
def encodeSemBook (book : SemBook) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x42, 0x31] -- "SVB1"
  let ba := pushU32 magic 1
  let ba := pushString ba book.name
  let ba := ba.push (match book.hashKind with | .keccak256 => 0 | .turboShake12 => 1)
  let ba := ba.push (match book.rootMode with | .retWord => 0 | .arenaHashPtr => 1)
  let ba := pushU32 ba book.regions.length
  book.regions.foldl encodeSemRegion ba

/-- All 8 fixed infrastructure `WPRG` v1 artifacts emitted into `artifacts/sem_vm/`. -/
def allInfraWprgArtifacts : List (String × WordCircuit) :=
  [ ("port_bridge_3.wprog", portBridge3Circuit),
    ("port_bridge_13.wprog", portBridge13Circuit),
    ("keccak256_64b.wprog", keccak256Sponge64Circuit),
    ("turboshake12_64b.wprog", turboShake12Sponge64Circuit),
    ("entry_retword_plain.wprog", entryRetWordPlain),
    ("entry_retword_oblivious.wprog", entryRetWordOblivious),
    ("entry_arenahash_plain.wprog", entryArenaHashPlain),
    ("entry_arenahash_oblivious.wprog", entryArenaHashOblivious) ]

/-- All 7 `SemVm` program book `SVB1` artifacts emitted into `artifacts/sem_vm/`. -/
def allSemBookArtifacts : List (String × SemBook) :=
  [ ("recursive_tree.sembook", recursiveTreeBook),
    ("lazy_merkle_loop.sembook", lazyMerkleLoopBook),
    ("dynamic_dispatch.sembook", dynamicDispatchBook),
    ("guarded_trap.sembook", guardedTrapBook),
    ("skewed_multi_region.sembook", skewedMultiRegionBook),
    ("oblivious_branch_loop.sembook", obliviousBranchLoopBook),
    ("secret_trip_count.sembook", secretTripCountBook) ]

/-! ## 7. `WordCompile` Pure-Region Bridge, Concrete Specs, `WPRG` Roundtrips & Negative Teeth -/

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

/-- Exact `WPRG` v1 roundtrip check on fixed port-bridge and entry settlement circuits. -/
theorem tooth_wprg_roundtrip_portBridge3 :
    decodeWordCircuitWprg (encodeWordCircuitWprg portBridge3Circuit) = .ok portBridge3Circuit := by
  apply decodeWordCircuitWprg_encode
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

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

/-- Negative tooth: `portBridge3Circuit` rejects non-boolean `en = 2`. -/
theorem tooth_portBridge_rejects_en2 (w : Nat → BitVec 64) (h0 : w 0 = 2#64) :
    ¬ portBridge3Circuit.Sat w := by
  intro hsat
  have hb := (portBridge_sat_iff 3 w).mp hsat
  rw [h0] at hb
  rcases hb with h | h <;> exact absurd h (by decide)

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

/-- Negative tooth: `entryArenaHashPlain` rejects aliased `ret0 = 2^30` when `status = 0` (`Ok`). -/
theorem tooth_entry_arena_rejects_alias_ptr (w : Nat → BitVec 64)
    (hst : w entryWStatus = 0#64)
    (hbad : w entryWRet0 = (1#64 <<< 30)) :
    ¬ entryArenaHashPlain.Sat w := by
  intro hsat
  have ⟨_, _, _, hRoot, _⟩ := entryCircuit_sound .arenaHashPtr false w hsat
  have hlt := hRoot.1 hst
  rw [hbad] at hlt
  exact absurd hlt (by decide)

/-- Negative tooth: `entryRetWordPlain` rejects invalid `status = 3`. -/
theorem tooth_entry_rejects_invalid_status3 (w : Nat → BitVec 64) (hst : w entryWStatus = 3#64) :
    ¬ entryRetWordPlain.Sat w := by
  intro hsat
  have ⟨hlt3, _, _, _, _⟩ := entryCircuit_sound .retWord false w hsat
  rw [hst] at hlt3
  exact absurd hlt3 (by decide)

/-- `dynamicDispatchBook` emits `1` `IntMul64Row` in `contract_mul64` (`R_2`). -/
theorem tooth_dynamicDispatch_mul_row_count :
    (dynamicDispatchBook.regions[2]?).map (fun r => r.circuit.mulRows.length) = some 1 := rfl

/-- Write all 8 fixed infrastructure `.wprog` files and all 7 `.sembook` files into `outDir`. -/
def emitAllSemVmArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, wc) in allInfraWprgArtifacts do
    let bytes := encodeWordCircuitWprg wc
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    IO.println s!"WPROG {path} (words={wc.numWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, bytes={bytes.size})"
  for (fname, book) in allSemBookArtifacts do
    let bytes := encodeSemBook book
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    IO.println s!"SEMBOOK {path} (name={book.name}, regions={book.regions.length}, bytes={bytes.size})"

end PanZk.Zkvm.SemVmRegionsEmit

/--
info: 'PanZk.Zkvm.SemVmRegionsEmit.keccak256Sponge64_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Zkvm.SemVmRegionsEmit.keccak256Sponge64_sound

/--
info: 'PanZk.Zkvm.SemVmRegionsEmit.turboShake12Sponge64_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Zkvm.SemVmRegionsEmit.turboShake12Sponge64_sound

/--
info: 'PanZk.Zkvm.SemVmRegionsEmit.entryCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Zkvm.SemVmRegionsEmit.entryCircuit_sound

/--
info: 'PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_epilogue_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.compile_epilogue_sound

/--
info: 'PanZk.Zkvm.SemVmRegionsEmit.SemReg.subcall_fuel_descent_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Zkvm.SemVmRegionsEmit.SemReg.subcall_fuel_descent_sound
