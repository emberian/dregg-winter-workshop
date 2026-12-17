import Dsig.Curves.FpOps

/-!
# `Dsig.Curves.FieldProg` — straight-line programs over `GF(2^255 - 19)`, compiled to `SLBC`

A `FieldProg` is a list of instructions over *registers*: the inputs are registers `0 .. k - 1`
and instruction `n` writes register `k + n`. An instruction adds, subtracts or multiplies two
earlier registers, loads a constant, or selects one of two registers by a bit of a 64-bit word.
`compile` lays the instructions out as the fragments of `FpOps` and `Fp25519`, one after
another from a base word, and returns the four words of every register.

`compile_sound`: on every trace satisfying the compiled piece, every register's residue
(`FpOps.fe`) is the value the program computes (`evalProg`) from the inputs' residues. The
curve formulas are programs; their theorems are `compile_sound` plus `evalProg` unfolded.
-/

namespace Dsig.Curves.FieldProg

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Curves.Fp25519 Dsig.Curves.FpOps

set_option autoImplicit false

/-- One instruction. Operands are register numbers. -/
inductive FOp where
  | add (i j : Nat)
  | sub (i j : Nat)
  | mul (i j : Nat)
  /-- A constant below `2^256`. -/
  | const (c : Nat)
  /-- `bit k of word s ? r_i : r_j`, for an input word `s` of the trace. -/
  | sel (s k i j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## Constants and selection fragments -/

/-- The four limbs of a constant below `2^256`. -/
def constLimbs (c : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 c, BitVec.ofNat 64 (c / 2 ^ 64), BitVec.ofNat 64 (c / 2 ^ 128), BitVec.ofNat 64 (c / 2 ^ 192)]

def constPiece (c : Nat) (base : Nat) : Piece :=
  matPiece ((constLimbs c).map SlabLin.const) base

theorem constPiece_sound {w : Nat → BitVec 64} {c base : Nat} (h : (constPiece c base).Sat w) :
    limbVal w (wordsLin [base, base + 1, base + 2, base + 3]) = c % 2 ^ 256 := by
  have e := matPiece_sound w _ _ h
  simp only [List.length_map, constLimbs, List.length_cons, List.length_nil] at e
  rw [← matOut4, e]
  simp only [constLimbs, List.map_cons, List.map_nil, limbVal_cons, limbVal_nil, eval_const,
    BitVec.toNat_ofNat]
  omega

/-- Mask word `base` is all ones when bit `k` of `w s` is set, else zero: `t = w s << (63 - k)`
in word `base`, mask `= t >>ₛ 63` as a linear form. -/
def maskLin (base : Nat) : SlabLin := SlabLin.shift base (.sar 63)

def bitPiece (s k base : Nat) : Piece :=
  matPiece [SlabLin.shift s (.sll (UInt8.ofNat (63 - k)))] base

/-- `out = (mask ∧ (x ⊕ y)) ⊕ y` per word: `out = x` under the all-ones mask, `y` under zero. -/
def muxRow (mask : SlabLin) (x y out : Nat) : SlabAndRow :=
  ⟨mask, (SlabLin.word x).xor (SlabLin.word y), (SlabLin.word out).xor (SlabLin.word y)⟩

def selPiece (s k : Nat) (x y : List Nat) (base : Nat) : Piece :=
  bitPiece s k base ++
    ⟨(List.range 4).map (fun t => muxRow (maskLin base) (x.getD t 0) (y.getD t 0) (base + 1 + t)), [],
      (List.range 4).map (fun t => (base + 1 + t,
        .andXor (maskLin base) ((SlabLin.word (x.getD t 0)).xor (SlabLin.word (y.getD t 0)))
          (SlabLin.word (y.getD t 0))))⟩

/-- The bit `k` of a word. -/
def bitOf (x : BitVec 64) (k : Nat) : Bool := x.getLsbD k

theorem sar_mask (t : BitVec 64) : t.sshiftRight 63 = if t.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases h : t.getLsbD 63
  · rw [if_pos h, BitVec.getLsbD_allOnes]
    by_cases hi0 : i = 0
    · subst hi0; simp [h]
    · have : ¬ (63 + i < 64) := by omega
      simp [this, show ¬ (64 ≤ i) by omega, BitVec.msb_eq_getLsbD_last, h, hi]
  · rw [if_neg h]
    have hf : t[63] = false := by simpa [BitVec.getLsbD_eq_getElem] using h
    by_cases hi0 : i = 0
    · subst hi0; simp [hf]
    · have : ¬ (63 + i < 64) := by omega
      simp [this, show ¬ (64 ≤ i) by omega, BitVec.msb_eq_getLsbD_last, hf]

theorem mux_word (m x y o : BitVec 64) (h : (m &&& (x ^^^ y)) ^^^ (o ^^^ y) = 0#64) :
    o = (m &&& (x ^^^ y)) ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this ⊢
  revert this
  cases m.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> cases o.getLsbD i <;> decide

theorem mux_one (x y : BitVec 64) : (BitVec.allOnes 64 &&& (x ^^^ y)) ^^^ y = x := by
  rw [BitVec.allOnes_and, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem mux_zero (x y : BitVec 64) : (0#64 &&& (x ^^^ y)) ^^^ y = y := by
  rw [BitVec.zero_and, BitVec.zero_xor]

theorem selPiece_sound {w : Nat → BitVec 64} {s k : Nat} {x y : List Nat} {base : Nat} (hk : k < 64)
    (hx : x.length = 4) (hy : y.length = 4) (h : (selPiece s k x y base).Sat w) :
    limbVal w (wordsLin [base + 1, base + 2, base + 3, base + 4]) =
      if bitOf (w s) k then limbVal w (wordsLin x) else limbVal w (wordsLin y) := by
  obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
  have em := matPiece_sound w _ _ h1
  simp only [List.length_singleton, matWords, List.range_one, List.map_cons, List.map_nil,
    Nat.add_zero, limbVal_cons, limbVal_nil, eval_word, Dsig.Compiler.SlabGadgets.eval_shift] at em
  have hs : (UInt8.ofNat (63 - k)).toNat = 63 - k := by simp; omega
  rw [eval_sll _ _ (by rw [hs]; omega), hs] at em
  have hwb : w base = w s <<< (63 - k) := by
    apply BitVec.eq_of_toNat_eq; omega
  have hbit : (w base).getLsbD 63 = bitOf (w s) k := by
    rw [hwb, BitVec.getLsbD_shiftLeft, show 63 - (63 - k) = k by omega]
    simp only [bitOf]
    have h1 : decide (63 < 64) = true := by decide
    have h2 : decide (63 < 63 - k) = false := by simp
    rw [h1, h2]; simp
  have hmask : (maskLin base).eval w = if bitOf (w s) k then BitVec.allOnes 64 else 0#64 := by
    rw [maskLin, Dsig.Compiler.SlabGadgets.eval_shift]
    show (w base).sshiftRight (min (UInt8.toNat 63) 63) = _
    rw [show min (UInt8.toNat 63) 63 = 63 by decide, sar_mask, hbit]
  have hrow : ∀ t, t < 4 → w (base + 1 + t) = if bitOf (w s) k then w (x.getD t 0) else w (y.getD t 0) := by
    intro t ht
    have hr := h2.1 _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    simp only [SlabAndRow.Sat, muxRow, eval_xor, eval_word] at hr
    rw [mux_word _ _ _ _ hr, hmask]
    by_cases hb : bitOf (w s) k
    · rw [if_pos hb, if_pos hb, mux_one]
    · rw [if_neg hb, if_neg hb, mux_zero]
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ a b c d, x = [a, b, c, d] := by
    match x, hx with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ a b c d, y = [a, b, c, d] := by
    match y, hy with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
  rw [show base + 1 + 1 = base + 2 by omega] at r1
  rw [show base + 1 + 2 = base + 3 by omega] at r2
  rw [show base + 1 + 3 = base + 4 by omega] at r3
  simp only [wordsLin, List.map_cons, List.map_nil, limbVal_cons, limbVal_nil, eval_word]
  by_cases hb : bitOf (w s) k
  · rw [if_pos hb] at r0 r1 r2 r3 ⊢; rw [r0, r1, r2, r3]
  · rw [if_neg hb] at r0 r1 r2 r3 ⊢; rw [r0, r1, r2, r3]

/-! ## Programs -/

def opWords : FOp → Nat
  | .add .. => fieldAddWords
  | .sub .. => fieldSubWords
  | .mul .. => fieldMulWords
  | .const _ => 4
  | .sel .. => 5

def opOut (base : Nat) : FOp → List Nat
  | .add .. => fieldAddOut base
  | .sub .. => fieldSubOut base
  | .mul .. => fieldMulOut base
  | .const _ => [base, base + 1, base + 2, base + 3]
  | .sel .. => [base + 1, base + 2, base + 3, base + 4]

def opPiece (regs : List (List Nat)) (base : Nat) : FOp → Piece
  | .add i j => fieldAdd (regs.getD i []) (regs.getD j []) base
  | .sub i j => fieldSub (regs.getD i []) (regs.getD j []) base
  | .mul i j => fieldMul (regs.getD i []) (regs.getD j []) base
  | .const c => constPiece c base
  | .sel s k i j => selPiece s k (regs.getD i []) (regs.getD j []) base

/-- Lay out a program after registers `regs`, from word `base`. Returns the piece, all
registers' words, and the next free word. -/
def compile : List (List Nat) → Nat → List FOp → Piece × List (List Nat) × Nat
  | regs, base, [] => (Piece.empty, regs, base)
  | regs, base, op :: ops =>
    let r := compile (regs ++ [opOut base op]) (base + opWords op) ops
    (opPiece regs base op ++ r.1, r.2.1, r.2.2)

/-- What an instruction computes from the register values `vs` and the trace's words, over the
integers modulo any `q` (the binary circuit uses `q = p`; the prime-field sidecar circuits of
`Dsig.Sidecar` use other moduli too). -/
def evalOp {q : Nat} [NeZero q] (w : Nat → BitVec 64) (vs : List (Fin q)) : FOp → Fin q
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .sub i j => vs.getD i 0 - vs.getD j 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .const c => Fin.ofNat q c
  | .sel s k i j => if bitOf (w s) k then vs.getD i 0 else vs.getD j 0

def evalProg {q : Nat} [NeZero q] (w : Nat → BitVec 64) : List (Fin q) → List FOp → List (Fin q)
  | vs, [] => vs
  | vs, op :: ops => evalProg w (vs ++ [evalOp w vs op]) ops

/-- Operands name earlier registers; select bits are below 64. -/
def FOp.WF (n : Nat) : FOp → Prop
  | .add i j | .sub i j | .mul i j => i < n ∧ j < n
  | .const c => c < 2 ^ 256
  | .sel _ k i j => k < 64 ∧ i < n ∧ j < n

def ProgWF : Nat → List FOp → Prop
  | _, [] => True
  | n, op :: ops => op.WF n ∧ ProgWF (n + 1) ops

instance (n : Nat) (op : FOp) : Decidable (op.WF n) := by
  cases op <;> simp only [FOp.WF] <;> infer_instance

instance : ∀ (n : Nat) (ops : List FOp), Decidable (ProgWF n ops)
  | _, [] => isTrue trivial
  | n, op :: ops =>
    have : Decidable (ProgWF (n + 1) ops) := instDecidableProgWF (n + 1) ops
    inferInstanceAs (Decidable (op.WF n ∧ ProgWF (n + 1) ops))

/-- Registers `regs` hold the values `vs`. -/
def Holds (w : Nat → BitVec 64) (regs : List (List Nat)) (vs : List (Fin p)) : Prop :=
  regs.length = vs.length ∧ ∀ i, i < regs.length → (regs.getD i []).length = 4 ∧ fe w (regs.getD i []) = vs.getD i 0

theorem fe_val (w : Nat → BitVec 64) (xs : List Nat) (v : Nat) (h : limbVal w (wordsLin xs) = v) :
    fe w xs = Fin.ofNat p v := by rw [fe, h]

theorem opPiece_sound {w : Nat → BitVec 64} {regs : List (List Nat)} {vs : List (Fin p)}
    {base : Nat} {op : FOp} (hh : Holds w regs vs) (hwf : op.WF regs.length)
    (h : (opPiece regs base op).Sat w) :
    (opOut base op).length = 4 ∧ fe w (opOut base op) = evalOp w vs op := by
  obtain ⟨hlen, hr⟩ := hh
  cases op with
  | add i j =>
    obtain ⟨hi, hj⟩ := hwf
    obtain ⟨li, fi⟩ := hr i hi
    obtain ⟨lj, fj⟩ := hr j hj
    refine ⟨rfl, ?_⟩
    simp only [opOut, evalOp, ← fi, ← fj]
    exact fieldAdd_fe li lj h
  | sub i j =>
    obtain ⟨hi, hj⟩ := hwf
    obtain ⟨li, fi⟩ := hr i hi
    obtain ⟨lj, fj⟩ := hr j hj
    refine ⟨rfl, ?_⟩
    simp only [opOut, evalOp, ← fi, ← fj]
    exact fieldSub_fe li lj h
  | mul i j =>
    obtain ⟨hi, hj⟩ := hwf
    obtain ⟨li, fi⟩ := hr i hi
    obtain ⟨lj, fj⟩ := hr j hj
    refine ⟨rfl, ?_⟩
    simp only [opOut, evalOp, ← fi, ← fj]
    simp only [opPiece] at h
    generalize regs.getD i [] = a at li h ⊢
    generalize regs.getD j [] = b at lj h ⊢
    match a, li, b, lj with
    | [a0, a1, a2, a3], _, [b0, b1, b2, b3], _ => exact fieldMul_fe h
  | const c =>
    refine ⟨rfl, ?_⟩
    have e := constPiece_sound h
    rw [Nat.mod_eq_of_lt hwf] at e
    simp only [opOut, evalOp]
    exact fe_val w _ _ e
  | sel s k i j =>
    obtain ⟨hk, hi, hj⟩ := hwf
    obtain ⟨li, fi⟩ := hr i hi
    obtain ⟨lj, fj⟩ := hr j hj
    refine ⟨rfl, ?_⟩
    have e := selPiece_sound hk li lj h
    simp only [opOut, evalOp]
    by_cases hb : bitOf (w s) k
    · rw [if_pos hb] at e ⊢; rw [← fi]; exact fe_val w _ _ e
    · rw [if_neg hb] at e ⊢; rw [← fj]; exact fe_val w _ _ e

theorem holds_snoc {w : Nat → BitVec 64} {regs : List (List Nat)} {vs : List (Fin p)}
    {out : List Nat} {v : Fin p} (hh : Holds w regs vs) (hl : out.length = 4) (hv : fe w out = v) :
    Holds w (regs ++ [out]) (vs ++ [v]) := by
  obtain ⟨hlen, hr⟩ := hh
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < regs.length
  · have := hr i hlt
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_append_left hlt, List.getElem?_append_left (hlen ▸ hlt)]
    exact this
  · have hi' : i = regs.length := by omega
    subst hi'
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (by omega)]
    simp [hlen, hl, hv]

/-- **Compiler soundness.** Every register of a compiled well-formed program holds the value the
program computes, on every trace that satisfies the compiled piece. -/
theorem compile_sound (w : Nat → BitVec 64) : ∀ (ops : List FOp) (regs : List (List Nat))
    (vs : List (Fin p)) (base : Nat), Holds w regs vs → ProgWF regs.length ops →
    (compile regs base ops).1.Sat w → Holds w (compile regs base ops).2.1 (evalProg w vs ops)
  | [], _, _, _, hh, _, _ => hh
  | op :: ops, regs, vs, base, hh, hwf, h => by
    obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
    obtain ⟨hl, hv⟩ := opPiece_sound hh hwf.1 h1
    have hh' := holds_snoc hh hl hv
    have hwf' : ProgWF (regs ++ [opOut base op]).length ops := by simpa using hwf.2
    exact compile_sound w ops _ _ _ hh' hwf' h2

theorem compile_regs_length : ∀ (ops : List FOp) (regs : List (List Nat)) (base : Nat),
    (compile regs base ops).2.1.length = regs.length + ops.length
  | [], _, _ => by simp [compile]
  | op :: ops, regs, base => by
    simp only [compile, compile_regs_length ops, List.length_append, List.length_singleton,
      List.length_cons, List.length_nil]
    omega

theorem evalProg_length {q : Nat} [NeZero q] (w : Nat → BitVec 64) : ∀ (ops : List FOp) (vs : List (Fin q)),
    (evalProg w vs ops).length = vs.length + ops.length
  | [], _ => by simp [evalProg]
  | op :: ops, vs => by
    simp only [evalProg, evalProg_length w ops, List.length_append, List.length_singleton,
      List.length_cons, List.length_nil]
    omega

end Dsig.Curves.FieldProg

namespace Dsig.Curves.FieldProg

open Dsig.Curves.FpOps Dsig.Curves.Fp25519

/-! ## Composing programs: appending and relocating blocks -/

section Generic

variable {q : Nat} [NeZero q]

theorem evalProg_append (w : Nat → BitVec 64) : ∀ (a b : List FOp) (vs : List (Fin q)),
    evalProg w vs (a ++ b) = evalProg w (evalProg w vs a) b
  | [], _, _ => rfl
  | op :: a, b, vs => evalProg_append w a b _

theorem ProgWF.append : ∀ {n : Nat} {a b : List FOp}, ProgWF n a → ProgWF (n + a.length) b →
    ProgWF n (a ++ b)
  | _, [], _, _, hb => by simpa using hb
  | n, op :: a, b, ha, hb => ⟨ha.1, ProgWF.append ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩

/-- Register map of a block placed after `n` registers with inputs `ins`. -/
def relocReg (ins : List Nat) (n r : Nat) : Nat := if r < ins.length then ins.getD r 0 else n + (r - ins.length)

def FOp.reloc (f : Nat → Nat) : FOp → FOp
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)
  | .const c => .const c
  | .sel s k i j => .sel s k (f i) (f j)

/-- A block written over registers `0 .. ins.length - 1` (its inputs), placed after `n` registers. -/
def relocate (ins : List Nat) (n : Nat) (ops : List FOp) : List FOp := ops.map (FOp.reloc (relocReg ins n))

theorem relocReg_getD {ins : List Nat} {vs out : List (Fin q)} (hn : ∀ i ∈ ins, i < vs.length)
    {r : Nat} (hr : r < ins.length + out.length) :
    (vs ++ out).getD (relocReg ins vs.length r) 0 = (ins.map (fun i => vs.getD i 0) ++ out).getD r 0 := by
  simp only [relocReg, List.getD_eq_getElem?_getD]
  by_cases h : r < ins.length
  · rw [if_pos h]
    have hlt : ins[r] < vs.length := hn _ (List.getElem_mem h)
    simp only [List.getElem?_eq_getElem h, Option.getD_some]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [if_neg h, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    congr 2
    omega

theorem evalOp_reloc {w : Nat → BitVec 64} {ins : List Nat} {vs out : List (Fin q)}
    (hn : ∀ i ∈ ins, i < vs.length) {op : FOp} (hwf : op.WF (ins.length + out.length)) :
    evalOp w (vs ++ out) (op.reloc (relocReg ins vs.length)) =
      evalOp w (ins.map (fun i => vs.getD i 0) ++ out) op := by
  cases op with
  | add i j => simp only [FOp.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | sub i j => simp only [FOp.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | mul i j => simp only [FOp.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | const c => rfl
  | sel s k i j => simp only [FOp.reloc, evalOp, relocReg_getD hn hwf.2.1, relocReg_getD hn hwf.2.2]

/-- **Relocation.** A block placed after `n = vs.length` registers appends exactly the values
the block computes on its inputs' values. -/
theorem evalProg_relocate (w : Nat → BitVec 64) {ins : List Nat} {vs : List (Fin q)}
    (hn : ∀ i ∈ ins, i < vs.length) : ∀ (ops : List FOp) (out : List (Fin q)),
    ProgWF (ins.length + out.length) ops →
    evalProg w (vs ++ out) (ops.map (FOp.reloc (relocReg ins vs.length))) =
      vs ++ (evalProg w (ins.map (fun i => vs.getD i 0) ++ out) ops).drop ins.length
  | [], out, _ => by simp [evalProg]
  | op :: ops, out, hwf => by
    simp only [List.map_cons, evalProg]
    rw [evalOp_reloc hn hwf.1]
    have := evalProg_relocate w hn ops (out ++ [evalOp w (ins.map (fun i => vs.getD i 0) ++ out) op])
      (by simpa [Nat.add_assoc] using hwf.2)
    rw [List.append_assoc vs out, this]
    simp only [List.append_assoc]

theorem relocate_wf {ins : List Nat} {n : Nat} (hn : ∀ i ∈ ins, i < n) :
    ∀ (ops : List FOp) (m : Nat), ProgWF (ins.length + m) ops → ProgWF (n + m) (relocate ins n ops)
  | [], _, _ => trivial
  | op :: ops, m, hwf => by
    refine ⟨?_, by simpa [relocate, Nat.add_assoc] using relocate_wf hn ops (m + 1) (by simpa [Nat.add_assoc] using hwf.2)⟩
    have key : ∀ r, r < ins.length + m → relocReg ins n r < n + m := by
      intro r hr
      simp only [relocReg]
      split
      · rename_i h
        have hm : ins.getD r 0 ∈ ins := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
        have := hn _ hm; omega
      · omega
    have h1 := hwf.1
    cases op with
    | add i j => exact ⟨key i h1.1, key j h1.2⟩
    | sub i j => exact ⟨key i h1.1, key j h1.2⟩
    | mul i j => exact ⟨key i h1.1, key j h1.2⟩
    | const c => exact h1
    | sel s k i j => exact ⟨h1.1, key i h1.2.1, key j h1.2.2⟩

end Generic

end Dsig.Curves.FieldProg
