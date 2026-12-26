import Dsig.Tactics.StdAxioms
import PanZk.Compile.FragSem
import PanZk.Compile.FragmentSim

/-! # The fragment as a dsig region

`fragStmt` translates a fragment statement to dsig's `PureStmt` over an environment of natural
numbers: the variables, the memory cells, the clock, the flag `ok` as `1`/`0`, and scratch
variables. `fragRegion` is `lowerPanToRegion` of that statement, between a region that supplies
zero scratch and a wire that drops it.

* `fragRegion_eval`: on the encoding of a shaped state the region computes the encoding of
  `mexec`, for well-formed statements whose loop bounds are words;
* `fragStmt_stmtOk`, `fragStmt_repsOk`: the translation has word constants, word loop counts
  and shift amounts below `64`. This is `Sim.stmtOk`, the hypothesis of `Sim.pureStmt_agrees`;
* `encode_lt`, `encode_inj`: the encoding is made of words and determines a shaped state;
* `tooth_signed_less_as_unsigned`: the region of a signed comparison translated as the
  unsigned one differs from `mexec` on a concrete state.

The translation uses real control flow and word arithmetic, and no bit operation that the
source does not have: a conditional is an `ite`, a loop with bound `n` is a `rep n` whose copies
run under a `live` flag that the first failed test clears, and a load or a store is an `ite` per
cell. Flags are `0`/`1` words combined with `ltu` and `eq`. An expression is evaluated by
statements that put each loaded cell in a temporary, so an address is computed once, and a load
that misses clears `ok` on the spot, so nothing is emitted for an expression without a load.
Operations that `BOp` lacks are derived from the ones it has. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-! ## `evalBOp` on words -/

/-- The word operation that `evalBOp` computes on the naturals of two words. -/
def bvOp : BOp → Word → Word → Word
  | .div, x, y => Dsig.Compiler.RegionDescriptor.wordBOp (.div) x y
  | .rem, x, y => Dsig.Compiler.RegionDescriptor.wordBOp (.rem) x y
  | .asr k, x, y => Dsig.Compiler.RegionDescriptor.wordBOp (.asr k) x y
  | .notLower, x, y => Dsig.Compiler.RegionDescriptor.wordBOp (.notLower) x y
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl k, x, _ => x <<< k
  | .lsr k, x, _ => x >>> k
  | .ltu, x, y => boolWord (x.toNat < y.toNat)
  | .eq, x, y => boolWord (x == y)
  | .ne, x, y => boolWord (x != y)

theorem boolWord_toNat (b : Bool) : (boolWord b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem evalBOp_toNat (op : BOp) (x y : Word) :
    evalBOp op x.toNat y.toNat = (bvOp op x y).toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have newOp (o : BOp) : evalBOp o x.toNat y.toNat =
      (Dsig.Compiler.RegionDescriptor.wordBOp o x y).toNat := by
    have hbound : evalBOp o x.toNat y.toNat < 2 ^ 64 := evalBOp_lt _ _ _
    simpa [Nat.mod_eq_of_lt hbound] using
      congrArg BitVec.toNat (Dsig.Compiler.RegionDescriptor.evalBOp_word o x.toNat y.toNat hx hy)
  cases op with
  | add => simp only [evalBOp, bvOp, BitVec.toNat_add, W64]
  | sub => simp only [evalBOp, bvOp, BitVec.toNat_sub, W64]; omega
  | div => exact newOp (.div)
  | rem => exact newOp (.rem)
  | asr k => exact newOp (.asr k)
  | notLower => exact newOp (.notLower)
  | mul => simp only [evalBOp, bvOp, BitVec.toNat_mul, W64]
  | and =>
    have h := (x &&& y).isLt
    simp only [evalBOp, bvOp, W64, BitVec.toNat_and] at h ⊢
    omega
  | or =>
    have h := (x ||| y).isLt
    simp only [evalBOp, bvOp, W64, BitVec.toNat_or] at h ⊢
    omega
  | xor =>
    have h := (x ^^^ y).isLt
    simp only [evalBOp, bvOp, W64, BitVec.toNat_xor] at h ⊢
    omega
  | shl k => simp only [evalBOp, bvOp, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, W64]
  | lsr k =>
    simp only [evalBOp, bvOp, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, W64]
    rw [Nat.mod_eq_of_lt hx]
  | ltu =>
    simp only [evalBOp, bvOp, W64, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, boolWord_toNat,
      decide_eq_true_eq]
  | eq =>
    simp only [evalBOp, bvOp, W64, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, boolWord_toNat,
      beq_iff_eq, BitVec.toNat_inj]
  | ne =>
    simp only [evalBOp, bvOp, W64, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, boolWord_toNat,
      bne_iff_ne, ne_eq, BitVec.toNat_inj]
    split <;> simp [*]

theorem toNat_eq_zero (w : Word) : w.toNat = 0 ↔ w = 0 :=
  ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩


/-! ## Expressions -/

/-- A word constant. -/
def cw {k : Nat} (w : Word) : PureExp k := .const w.toNat

/-- A flag constant. -/
def cb {k : Nat} (b : Bool) : PureExp k := cw (boolWord b)

/-- The complement of a flag. -/
def notE {k : Nat} (a : PureExp k) : PureExp k := .bin .eq a (cw 0)

/-- `f && x == 0` for a flag `f` and a word `x`: `x` is below `f` exactly when `f` is `1` and
`x` is `0`. -/
def flagZ {k : Nat} (f x : PureExp k) : PureExp k := .bin .ltu x f

/-- `f && x != 0` for a flag `f` and a word `x`. -/
def flagNZ {k : Nat} (f x : PureExp k) : PureExp k := .bin .ltu (flagZ f x) f

def binE : Binop → BOp
  | .Add => .add
  | .Sub => .sub
  | .And => .and
  | .Or => .or
  | .Xor => .xor

/-- The comparisons. Signed order is unsigned order after adding `2^63` to both sides. -/
def cmpE {k : Nat} : Cmp → PureExp k → PureExp k → PureExp k
  | .Equal, a, b => .bin .eq a b
  | .NotEqual, a, b => .bin .ne a b
  | .Lower, a, b => .bin .ltu a b
  | .NotLower, a, b => notE (.bin .ltu a b)
  | .Less, a, b =>
    .bin .ltu (.bin .add a (cw 0x8000000000000000)) (.bin .add b (cw 0x8000000000000000))
  | .NotLess, a, b =>
    notE (.bin .ltu (.bin .add a (cw 0x8000000000000000)) (.bin .add b (cw 0x8000000000000000)))
  | .Test, a, b => .bin .eq (.bin .and a b) (cw 0)
  | .NotTest, a, b => .bin .ne (.bin .and a b) (cw 0)

/-- The shifts of `a`. `evalBOp` ignores the second operand of a shift, and `z` stands there.
The arithmetic shift is `((a + 2^63) >>> n) - (2^63 >>> n)`. A rotation by `0` is the word
itself, which keeps every shift amount below `64`. -/
def shiftE {k : Nat} : Shift → PureExp k → PureExp k → Nat → PureExp k
  | .Lsl, a, z, n => .bin (.shl n) a z
  | .Lsr, a, z, n => .bin (.lsr n) a z
  | .Asr, a, z, n =>
    .bin .sub (.bin (.lsr n) (.bin .add a (cw 0x8000000000000000)) z)
      (cw ((0x8000000000000000 : Word) >>> n))
  | .Ror, a, z, n => if n = 0 then a else .bin .or (.bin (.lsr n) a z) (.bin (.shl (64 - n)) a z)

theorem ofInt_sub_nat (a q : Nat) :
    BitVec.ofInt 64 ((a : Int) - (q : Int)) = BitVec.ofNat 64 a - BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The arithmetic shift by `n < 64` from the logical one: bias the word by `2^63`, shift, and
remove the shifted bias. -/
theorem sshiftRight_eq_bias (x : Word) (n : Nat) (hn : n < 64) :
    x.sshiftRight n = (x + 0x8000000000000000) >>> n - (0x8000000000000000 : Word) >>> n := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hpow : (2 : Nat) ^ 63 = 2 ^ (63 - n) * 2 ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have hc : (0x8000000000000000 : Word).toNat = 2 ^ 63 := rfl
  have hA : (x + 0x8000000000000000) >>> n =
      BitVec.ofNat 64 ((x + 0x8000000000000000).toNat / 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    have h2 : (x + 0x8000000000000000).toNat / 2 ^ n < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (x + 0x8000000000000000).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h2]
  have hQ : (0x8000000000000000 : Word) >>> n = BitVec.ofNat 64 (2 ^ (63 - n)) := by
    apply BitVec.eq_of_toNat_eq
    have h2 : 2 ^ (63 - n) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h2, hc, hpow, Nat.mul_div_cancel _ hpos]
  have hbias : x.toInt = ((x + 0x8000000000000000).toNat : Int) +
      (-(2 ^ (63 - n) : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    have hx := x.isLt
    rw [Int.neg_mul, ← Int.natCast_mul, ← hpow, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, hc]
    simp only [Nat.reducePow]
    split <;> omega
  have hne : ((2 ^ n : Nat) : Int) ≠ 0 := by omega
  rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow, hbias, Int.add_mul_ediv_right _ _ hne,
    hA, hQ, ← Int.sub_eq_add_neg, ← Int.natCast_ediv]
  exact ofInt_sub_nat _ _

section ExpEval

variable {k : Nat} (σ : State)

theorem cw_eval (w : Word) : (cw (k := k) w).toP.eval σ = w.toNat := rfl

theorem cb_eval (b : Bool) : (cb (k := k) b).toP.eval σ = (boolWord b).toNat := rfl

theorem bin_eval {op : BOp} {a b : PureExp k} {x y : Word}
    (ha : a.toP.eval σ = x.toNat) (hb : b.toP.eval σ = y.toNat) :
    (PureExp.bin op a b).toP.eval σ = (bvOp op x y).toNat := by
  simp only [PureExp.toP, PExp.eval, ha, hb, evalBOp_toNat]

theorem shl_eval (n : Nat) {a z : PureExp k} {x : Word} (ha : a.toP.eval σ = x.toNat) :
    (PureExp.bin (.shl n) a z).toP.eval σ = (x <<< n).toNat := by
  simp only [PureExp.toP, PExp.eval, ha]
  exact evalBOp_toNat (.shl n) x 0

theorem lsr_eval (n : Nat) {a z : PureExp k} {x : Word} (ha : a.toP.eval σ = x.toNat) :
    (PureExp.bin (.lsr n) a z).toP.eval σ = (x >>> n).toNat := by
  simp only [PureExp.toP, PExp.eval, ha]
  exact evalBOp_toNat (.lsr n) x 0

theorem notE_eval {a : PureExp k} {x : Bool} (ha : a.toP.eval σ = (boolWord x).toNat) :
    (notE a).toP.eval σ = (boolWord (!x)).toNat := by
  rw [notE, bin_eval σ ha (cw_eval σ 0)]
  cases x <;> rfl

theorem flagZ_eval {f a : PureExp k} {e : Bool} {x : Word}
    (hf : f.toP.eval σ = (boolWord e).toNat) (ha : a.toP.eval σ = x.toNat) :
    (flagZ f a).toP.eval σ = (boolWord (e && x == 0)).toNat := by
  rw [flagZ, bin_eval σ ha hf]
  cases e
  · simp [bvOp, boolWord]
  · show (boolWord (decide (x.toNat < 1))).toNat = (boolWord (x == 0)).toNat
    by_cases h : x = 0
    · subst h; rfl
    · have h0 : x.toNat ≠ 0 := fun h0 => h ((toNat_eq_zero x).1 h0)
      rw [decide_eq_false (by omega), show (x == 0) = false by simpa using h]

theorem flagNZ_eval {f a : PureExp k} {e : Bool} {x : Word}
    (hf : f.toP.eval σ = (boolWord e).toNat) (ha : a.toP.eval σ = x.toNat) :
    (flagNZ f a).toP.eval σ = (boolWord (e && x != 0)).toNat := by
  rw [flagNZ, bin_eval σ (flagZ_eval σ hf ha) hf]
  show (bvOp .ltu (boolWord (e && x == 0)) (boolWord e)).toNat =
    (boolWord (e && !(x == 0))).toNat
  cases e <;> cases (x == 0) <;> rfl

theorem binE_eval (o : Binop) {a b : PureExp k} {x y : Word}
    (ha : a.toP.eval σ = x.toNat) (hb : b.toP.eval σ = y.toNat) :
    (PureExp.bin (binE o) a b).toP.eval σ = (binopW o x y).toNat := by
  rw [bin_eval σ ha hb]
  cases o <;> rfl

theorem slt_eq_add (x y : Word) :
    x.slt y = decide ((x + 0x8000000000000000).toNat < (y + 0x8000000000000000).toNat) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_add]
  have hc : (0x8000000000000000 : Word).toNat = 9223372036854775808 := rfl
  simp only [hc, Nat.reducePow]
  split <;> split <;> omega

theorem cmpE_eval (c : Cmp) {a b : PureExp k} {x y : Word}
    (ha : a.toP.eval σ = x.toNat) (hb : b.toP.eval σ = y.toNat) :
    (cmpE c a b).toP.eval σ = (boolWord (wordCmp c x y)).toNat := by
  cases c with
  | Equal => exact bin_eval σ ha hb
  | NotEqual => exact bin_eval σ ha hb
  | Lower => exact bin_eval σ ha hb
  | NotLower => exact notE_eval σ (bin_eval σ ha hb)
  | Less =>
    rw [cmpE, bin_eval σ (bin_eval σ ha (cw_eval σ _)) (bin_eval σ hb (cw_eval σ _))]
    simp only [bvOp, wordCmp, slt_eq_add]
    rfl
  | NotLess =>
    rw [cmpE, notE_eval σ (bin_eval σ (bin_eval σ ha (cw_eval σ _)) (bin_eval σ hb (cw_eval σ _)))]
    simp only [bvOp, wordCmp, slt_eq_add]
    rfl
  | Test => exact bin_eval σ (bin_eval σ ha hb) (cw_eval σ 0)
  | NotTest => exact bin_eval σ (bin_eval σ ha hb) (cw_eval σ 0)

theorem shiftE_eval (sh : Shift) (n : Nat) (hn : n < 64) {a z : PureExp k} {x : Word}
    (ha : a.toP.eval σ = x.toNat) :
    (shiftE sh a z n).toP.eval σ = (shiftW sh x n).toNat := by
  cases sh with
  | Lsl => exact shl_eval σ n ha
  | Lsr => exact lsr_eval σ n ha
  | Asr =>
    rw [shiftE, bin_eval σ (lsr_eval σ n (bin_eval σ ha (cw_eval σ _))) (cw_eval σ _)]
    simp only [bvOp, shiftW, sshiftRight_eq_bias x n hn]
  | Ror =>
    by_cases h0 : n = 0
    · subst h0
      show a.toP.eval σ = (x.rotateRight 0).toNat
      rw [ha, BitVec.rotateRight_def]
      simp
    · simp only [shiftE, h0, ↓reduceIte]
      rw [bin_eval σ (lsr_eval σ n ha) (shl_eval σ (64 - n) ha)]
      simp only [bvOp, shiftW, BitVec.rotateRight_def, Nat.mod_eq_of_lt hn]

end ExpEval

/-! ## The environment -/

def nPorts (L : Layout) : Nat := L.nvars + L.ncells + 2

/-- `omega` after unfolding `nPorts`. -/
macro "lomega" : tactic => `(tactic| (try simp only [nPorts] at *) <;> omega)

/-- The environment variable `i` among the `nPorts L + m` of an environment with `m` scratch
variables. Variable `i < nvars` is index `i`, cell `j` is `nvars + j`, the clock is
`nvars + ncells` and `ok` is `nvars + ncells + 1`. The scratch variables, from `nPorts L`, are
the `live` flag of the loop at nesting depth `lv` at `+lv`, for `lv < nl`, and then the
temporaries of the statement being run. -/
def ix (L : Layout) (m i : Nat) : Fin (nPorts L + m) :=
  ⟨i % (nPorts L + m), Nat.mod_lt _ (by unfold nPorts; omega)⟩

theorem ix_val {L : Layout} {m i : Nat} (h : i < nPorts L + m) : (ix L m i).val = i :=
  Nat.mod_eq_of_lt h

def pv (L : Layout) (m i : Nat) : PureExp (nPorts L + m) := .var (ix L m i)

theorem pv_eval {L : Layout} {m i : Nat} (σ : State) (h : i < nPorts L + m) :
    (pv L m i).toP.eval σ = σ.vars i := by
  simp only [pv, PureExp.toP, PExp.eval, ix_val h]

/-! ## Expressions with loads -/

/-- The loads of an expression: each one gets a temporary. -/
def FExp.loads : FExp → Nat
  | .const _ | .var _ => 0
  | .load a => a.loads + 1
  | .op _ a b | .mul a b | .cmp _ a b => a.loads + b.loads
  | .shift _ a _ => a.loads

/-- An expression without loads is defined. -/
theorem eval_defined_of_noLoad (L : Layout) (s : MSt) :
    ∀ e : FExp, e.loads = 0 → (e.eval L s).2 = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .load _, h => by simp [FExp.loads] at h
  | .op _ a b, h => by
    simp only [FExp.loads] at h
    simp [FExp.eval, eval_defined_of_noLoad L s a (by omega),
      eval_defined_of_noLoad L s b (by omega)]
  | .mul a b, h => by
    simp only [FExp.loads] at h
    simp [FExp.eval, eval_defined_of_noLoad L s a (by omega),
      eval_defined_of_noLoad L s b (by omega)]
  | .cmp _ a b, h => by
    simp only [FExp.loads] at h
    simp [FExp.eval, eval_defined_of_noLoad L s a (by omega),
      eval_defined_of_noLoad L s b (by omega)]
  | .shift _ a _, h => by
    simp only [FExp.loads] at h
    simp [FExp.eval, eval_defined_of_noLoad L s a h]

/-- The variables and cells of `σ` are those of `s`. -/
structure EncVM (L : Layout) (σ : State) (s : MSt) : Prop where
  vars : ∀ i, i < L.nvars → σ.vars i = (s.vars.getD i 0).toNat
  mem : ∀ j, j < L.ncells → σ.vars (L.nvars + j) = (s.mem.getD j 0).toNat

theorem EncVM.frame {L : Layout} {σ σ' : State} {s : MSt} (h : EncVM L σ s)
    (hf : ∀ x, x < L.nvars + L.ncells → σ'.vars x = σ.vars x) : EncVM L σ' s :=
  ⟨fun i hi => by rw [hf i (by omega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by omega)]; exact h.mem j hj⟩

/-- A list of statements before a statement. -/
def pre {k : Nat} (l : List (PureStmt k)) (st : PureStmt k) : PureStmt k := l.foldr .seq st

/-- The list `l` runs from `σ` to `σ₁`: whatever follows it runs from `σ₁`. -/
def Pre {k : Nat} (l : List (PureStmt k)) (d : Nat) (σ σ₁ : State) : Prop :=
  ∀ rest σ', Runs (rest.toP d) σ₁ σ' → Runs ((pre l rest).toP d) σ σ'

theorem Pre.nil {k : Nat} {d : Nat} (σ : State) : Pre ([] : List (PureStmt k)) d σ σ :=
  fun _ _ h => h

theorem Pre.cons {k : Nat} {d : Nat} {st : PureStmt k} {l : List (PureStmt k)} {σ σ₁ σ₂ : State}
    (h : Runs (st.toP d) σ σ₁) (h₂ : Pre l d σ₁ σ₂) : Pre (st :: l) d σ σ₂ :=
  fun rest σ' r => runs_seq h (h₂ rest σ' r)

theorem Pre.one {k : Nat} {d : Nat} {st : PureStmt k} {σ σ₁ : State} (h : Runs (st.toP d) σ σ₁) :
    Pre [st] d σ σ₁ :=
  Pre.cons h (Pre.nil σ₁)

theorem Pre.append {k : Nat} {d : Nat} {l₁ l₂ : List (PureStmt k)} {σ σ₁ σ₂ : State}
    (h₁ : Pre l₁ d σ σ₁) (h₂ : Pre l₂ d σ₁ σ₂) : Pre (l₁ ++ l₂) d σ σ₂ := by
  intro rest σ' r
  rw [pre, List.foldr_append]
  exact h₁ _ _ (h₂ _ _ r)

section Stmt

variable (L : Layout) (m nl : Nat)

def sset (i : Nat) (e : PureExp (nPorts L + m)) : PureStmt (nPorts L + m) := .assign (ix L m i) e

/-- The value of an expression, reading each load from its temporary. The temporaries of the
expression start at `nPorts L + nl + o`. -/
def trV : FExp → Nat → PureExp (nPorts L + m)
  | .const w, _ => cw w
  | .var i, _ => pv L m i
  | .load a, o => pv L m (nPorts L + nl + o + a.loads)
  | .op f a b, o => .bin (binE f) (trV a o) (trV b (o + a.loads))
  | .mul a b, o => .bin .mul (trV a o) (trV b (o + a.loads))
  | .cmp c a b, o => cmpE c (trV a o) (trV b (o + a.loads))
  | .shift sh a n, o => shiftE sh (trV a o) (pv L m 0) n

/-- Replace the address in the temporary `t` by the cell at that address among `n` cells, from
cell `j` with address `b`: the first cell whose address it is, as `selLoad`. When there is none
the load is undefined, which clears `ok`. -/
def loadCells (t : Nat) : Nat → Nat → Word → PureStmt (nPorts L + m)
  | 0, _, _ =>
    .seq (sset L m (L.nvars + L.ncells + 1) (cb false))
      (sset L m t (pv L m (L.nvars + L.ncells + 1)))
  | n + 1, j, b =>
    .ite (.bin .eq (pv L m t) (cw b)) (sset L m t (pv L m (L.nvars + j)))
      (loadCells t n (j + 1) (b + 8))

/-- The statements that fill the temporaries of an expression. -/
def prep : FExp → Nat → List (PureStmt (nPorts L + m))
  | .const _, _ | .var _, _ => []
  | .load a, o =>
    prep a o ++
      [sset L m (nPorts L + nl + o + a.loads) (trV L m nl a o),
        loadCells L m (nPorts L + nl + o + a.loads) L.ncells 0 L.base]
  | .op _ a b, o | .mul a b, o | .cmp _ a b, o => prep a o ++ prep b (o + a.loads)
  | .shift _ a _, o => prep a o

/-- A postorder pass shared by cell and Twist lowering. The first component
is the next unused slot, the second the expression's value. Only the load
case writes to the statement buffer. -/
def lowerExpAcc {k : Nat} (varAt loadAt : Nat → PureExp k)
    (emit : Nat → PureExp k → Array (PureStmt k) → Array (PureStmt k)) :
    FExp → Nat → Array (PureStmt k) → Nat × PureExp k × Array (PureStmt k)
  | .const w, o, out => (o, cw w, out)
  | .var i, o, out => (o, varAt i, out)
  | .load a, o, out =>
    let (i, addr, out) := lowerExpAcc varAt loadAt emit a o out
    (i + 1, loadAt i, emit i addr out)
  | .op f a b, o, out =>
    let (i, x, out) := lowerExpAcc varAt loadAt emit a o out
    let (j, y, out) := lowerExpAcc varAt loadAt emit b i out
    (j, .bin (binE f) x y, out)
  | .mul a b, o, out =>
    let (i, x, out) := lowerExpAcc varAt loadAt emit a o out
    let (j, y, out) := lowerExpAcc varAt loadAt emit b i out
    (j, .bin .mul x y, out)
  | .cmp c a b, o, out =>
    let (i, x, out) := lowerExpAcc varAt loadAt emit a o out
    let (j, y, out) := lowerExpAcc varAt loadAt emit b i out
    (j, cmpE c x y, out)
  | .shift sh a n, o, out =>
    let (i, x, out) := lowerExpAcc varAt loadAt emit a o out
    (i, shiftE sh x (varAt 0) n, out)

def prepAcc (write : Bool) :=
  lowerExpAcc (pv L m) (fun i => pv L m (nPorts L + nl + i)) fun i addr out =>
    if write then
      let t := nPorts L + nl + i
      (out.push (sset L m t addr)).push (loadCells L m t L.ncells 0 L.base)
    else out

theorem prepAcc_eq (write : Bool) (e : FExp) (o : Nat) (out : Array (PureStmt (nPorts L + m))) :
    prepAcc L m nl write e o out =
      (o + e.loads, trV L m nl e o, if write then (out.toList ++ prep L m nl e o).toArray else out) := by
  unfold prepAcc
  cases write <;> induction e generalizing o out <;>
    simp_all [lowerExpAcc, trV, prep, FExp.loads, Nat.add_assoc, List.append_assoc]

def prepFast (e : FExp) (o : Nat) := (prepAcc L m nl true e o #[]).2.2.toList
def trVFast (e : FExp) (o : Nat) := (prepAcc L m nl false e o #[]).2.1

@[csimp] theorem prep_eq_fast : prep = prepFast := by
  funext L m nl e o
  simp [prepFast, prepAcc_eq]

@[csimp] theorem trV_eq_fast : trV = trVFast := by
  funext L m nl e o
  simp [trVFast, prepAcc_eq]

#assert_std_axioms prepAcc_eq prep_eq_fast trV_eq_fast

variable {L m nl}

theorem step_sset (i : Nat) (e : PureExp (nPorts L + m)) (σ : State) (d : Nat)
    (h : i < nPorts L + m) {w : Nat} (he : e.toP.eval σ = w) :
    ∃ σ', Runs ((sset L m i e).toP d) σ σ' ∧ σ'.vars i = w ∧
      ∀ x, x ≠ i → σ'.vars x = σ.vars x := by
  refine ⟨σ.setVar i w, ?_, setVar_eq _ _ _, fun x hx => setVar_ne _ _ _ _ hx⟩
  have := runs_assign i e.toP σ
  rw [he] at this
  simpa only [sset, PureStmt.toP, ix_val h] using this

theorem ne_zero_of_true {x : Nat} (h : x = (boolWord true).toNat) : x ≠ 0 := by
  rw [h]; decide

theorem loadCells_runs (d t : Nat) (ht : nPorts L ≤ t) (ht' : t < nPorts L + m) (a : Word) :
    ∀ (ms : List Word) (j : Nat) (b : Word) (okb : Bool) (σ : State),
    j + ms.length ≤ L.ncells →
    σ.vars t = a.toNat → σ.vars (L.nvars + L.ncells + 1) = (boolWord okb).toNat →
    (∀ i, i < ms.length → σ.vars (L.nvars + (j + i)) = (ms.getD i 0).toNat) →
    ∃ σ', Runs ((loadCells L m t ms.length j b).toP d) σ σ' ∧
      σ'.vars t = (selLoad ms b a).1.toNat ∧
      σ'.vars (L.nvars + L.ncells + 1) = (boolWord (okb && (selLoad ms b a).2)).toNat ∧
      ∀ x, x ≠ t → x ≠ L.nvars + L.ncells + 1 → σ'.vars x = σ.vars x
  | [], j, b, okb, σ, _, _, _, _ => by
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (L := L) (m := m) (L.nvars + L.ncells + 1) (cb false)
      σ d (by lomega) (cb_eval σ false)
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset t (pv L m (L.nvars + L.ncells + 1)) σ1 d ht'
      ((pv_eval σ1 (by lomega)).trans v1)
    refine ⟨σ2, runs_seq r1 r2, v2, ?_, fun x h1 h2 => (f2 x h1).trans (f1 x h2)⟩
    rw [f2 _ (by lomega), v1]
    simp [selLoad]
  | c :: ms, j, b, okb, σ, hj, hT, hok, hc => by
    simp only [List.length_cons] at hj
    have hcond : (PureExp.bin .eq (pv L m t) (cw b)).toP.eval σ = (boolWord (a == b)).toNat :=
      bin_eval σ ((pv_eval σ ht').trans hT) (cw_eval σ b)
    by_cases hab : a = b
    · obtain ⟨σ1, r1, v1, f1⟩ := step_sset t (pv L m (L.nvars + j)) σ d ht'
        ((pv_eval σ (by lomega)).trans (hc 0 (by simp)))
      refine ⟨σ1, runs_ite_true (by rw [hcond, hab]; simp [boolWord]) r1, ?_, ?_,
        fun x h1 _ => f1 x h1⟩
      · rw [v1]; simp [selLoad, hab]
      · rw [f1 _ (by lomega), hok]; simp [selLoad, hab]
    · have hne : (a == b) = false := by simpa using hab
      obtain ⟨σ', r, hT', hok', hfr⟩ := loadCells_runs d t ht ht' a ms (j + 1) (b + 8) okb σ
        (by omega) hT hok (fun i hi => by
          have := hc (i + 1) (by simpa using hi)
          rw [show j + 1 + i = j + (i + 1) by omega, this]
          rfl)
      refine ⟨σ', runs_ite_false (by rw [hcond, hne]; rfl) r, ?_, ?_, hfr⟩
      · rw [hT']; simp [selLoad, hne]
      · rw [hok']; simp [selLoad, hne]

/-- `prep e o` fills the temporaries of `e`: afterwards `trV e o` evaluates to the value of `e`
in every state that agrees on the variables and on those temporaries, `ok` has been multiplied
by whether `e` is defined, and nothing else has changed. -/
theorem prep_runs (s : MSt) (hs : s.Shaped L) (d : Nat) :
    ∀ (e : FExp) (o : Nat) (σ : State) (okb : Bool), e.WF L → nl + (o + e.loads) ≤ m →
    EncVM L σ s → σ.vars (L.nvars + L.ncells + 1) = (boolWord okb).toNat →
    ∃ σ₁, Pre (prep L m nl e o) d σ σ₁ ∧
      σ₁.vars (L.nvars + L.ncells + 1) = (boolWord (okb && (e.eval L s).2)).toNat ∧
      (∀ x, x ≠ L.nvars + L.ncells + 1 →
        (x < nPorts L + nl + o ∨ nPorts L + nl + o + e.loads ≤ x) → σ₁.vars x = σ.vars x) ∧
      ∀ σ', (∀ i, i < L.nvars → σ'.vars i = σ₁.vars i) →
        (∀ x, nPorts L + nl + o ≤ x → x < nPorts L + nl + o + e.loads →
          σ'.vars x = σ₁.vars x) →
        (trV L m nl e o).toP.eval σ' = (e.eval L s).1.toNat
  | .const w, _, σ, okb, _, _, _, hok =>
    ⟨σ, Pre.nil σ, by simpa [FExp.eval] using hok, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | .var i, _, σ, okb, hwf, _, henc, hok =>
    ⟨σ, Pre.nil σ, by simpa [FExp.eval] using hok, fun _ _ _ => rfl, fun σ' hv _ => by
      have hi : i < L.nvars := hwf
      rw [trV, pv_eval σ' (by lomega), hv i hi]
      exact henc.vars i hi⟩
  | .op f a b, o, σ, okb, hwf, hsz, henc, hok => by
    simp only [FExp.loads] at hsz
    obtain ⟨σa, pa, da, fa, va⟩ := prep_runs s hs d a o σ okb hwf.1 (by omega) henc hok
    obtain ⟨σb, pb, db, fb, vb⟩ := prep_runs s hs d b (o + a.loads) σa _ hwf.2 (by omega)
      (henc.frame fun x hx => fa x (by omega) (Or.inl (by lomega))) da
    refine ⟨σb, pa.append pb, ?_, fun x h1 hx => ?_, fun σ' hv ht => ?_⟩
    · rw [db, Bool.and_assoc]; rfl
    · simp only [FExp.loads] at hx
      rw [fb x h1 (by omega), fa x h1 (by omega)]
    · simp only [FExp.loads] at ht
      exact binE_eval σ' f
        (va σ' (fun i hi => (hv i hi).trans (fb i (by omega) (Or.inl (by lomega))))
          (fun x h1 h2 => (ht x h1 (by omega)).trans (fb x (by lomega) (by omega))))
        (vb σ' hv (fun x h1 h2 => ht x (by omega) (by omega)))
  | .mul a b, o, σ, okb, hwf, hsz, henc, hok => by
    simp only [FExp.loads] at hsz
    obtain ⟨σa, pa, da, fa, va⟩ := prep_runs s hs d a o σ okb hwf.1 (by omega) henc hok
    obtain ⟨σb, pb, db, fb, vb⟩ := prep_runs s hs d b (o + a.loads) σa _ hwf.2 (by omega)
      (henc.frame fun x hx => fa x (by omega) (Or.inl (by lomega))) da
    refine ⟨σb, pa.append pb, ?_, fun x h1 hx => ?_, fun σ' hv ht => ?_⟩
    · rw [db, Bool.and_assoc]; rfl
    · simp only [FExp.loads] at hx
      rw [fb x h1 (by omega), fa x h1 (by omega)]
    · simp only [FExp.loads] at ht
      exact bin_eval σ'
        (va σ' (fun i hi => (hv i hi).trans (fb i (by omega) (Or.inl (by lomega))))
          (fun x h1 h2 => (ht x h1 (by omega)).trans (fb x (by lomega) (by omega))))
        (vb σ' hv (fun x h1 h2 => ht x (by omega) (by omega)))
  | .cmp c a b, o, σ, okb, hwf, hsz, henc, hok => by
    simp only [FExp.loads] at hsz
    obtain ⟨σa, pa, da, fa, va⟩ := prep_runs s hs d a o σ okb hwf.1 (by omega) henc hok
    obtain ⟨σb, pb, db, fb, vb⟩ := prep_runs s hs d b (o + a.loads) σa _ hwf.2 (by omega)
      (henc.frame fun x hx => fa x (by omega) (Or.inl (by lomega))) da
    refine ⟨σb, pa.append pb, ?_, fun x h1 hx => ?_, fun σ' hv ht => ?_⟩
    · rw [db, Bool.and_assoc]; rfl
    · simp only [FExp.loads] at hx
      rw [fb x h1 (by omega), fa x h1 (by omega)]
    · simp only [FExp.loads] at ht
      exact cmpE_eval σ' c
        (va σ' (fun i hi => (hv i hi).trans (fb i (by omega) (Or.inl (by lomega))))
          (fun x h1 h2 => (ht x h1 (by omega)).trans (fb x (by lomega) (by omega))))
        (vb σ' hv (fun x h1 h2 => ht x (by omega) (by omega)))
  | .shift sh a n, o, σ, okb, hwf, hsz, henc, hok => by
    simp only [FExp.loads] at hsz
    obtain ⟨σa, pa, da, fa, va⟩ := prep_runs s hs d a o σ okb hwf.2 hsz henc hok
    exact ⟨σa, pa, da, fa, fun σ' hv ht => shiftE_eval σ' sh n hwf.1 (va σ' hv ht)⟩
  | .load a, o, σ, okb, hwf, hsz, henc, hok => by
    simp only [FExp.loads] at hsz
    obtain ⟨σa, pa, da, fa, va⟩ := prep_runs s hs d a o σ okb hwf (by omega) henc hok
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (nPorts L + nl + o + a.loads) (trV L m nl a o) σa d
      (by omega) (va σa (fun _ _ => rfl) (fun _ _ _ => rfl))
    have port : ∀ x, x < L.nvars + L.ncells → σ1.vars x = σ.vars x := fun x hx => by
      rw [f1 x (by lomega), fa x (by omega) (Or.inl (by lomega))]
    obtain ⟨σ2, r2, v2, d2, f2⟩ := loadCells_runs (L := L) (m := m) d
      (nPorts L + nl + o + a.loads) (by omega) (by omega) (a.eval L s).1 s.mem 0 L.base
      (okb && (a.eval L s).2) σ1 (by rw [hs.2]; omega) v1
      (by rw [f1 _ (by lomega)]; exact da)
      (fun i hi => by
        rw [Nat.zero_add, port _ (by have := hs.2; omega)]
        exact henc.mem i (hs.2 ▸ hi))
    rw [hs.2] at r2
    refine ⟨σ2, pa.append (Pre.cons r1 (Pre.one r2)), ?_, fun x h1 hx => ?_, fun σ' hv ht => ?_⟩
    · rw [d2]
      simp only [FExp.eval, Bool.and_assoc]
    · simp only [FExp.loads] at hx
      rw [f2 x (by omega) h1, f1 x (by omega), fa x h1 (by omega)]
    · simp only [FExp.loads] at ht
      rw [trV, pv_eval σ' (by omega), ht _ (by omega) (by omega), v2]
      simp [FExp.eval]

/-! ## Statements -/

/-- Loop nesting depth: the number of `live` flags. -/
def FStmt.depth : FStmt → Nat
  | .skip | .assign _ _ | .store _ _ => 0
  | .seq a b => max a.depth b.depth
  | .ite _ t e => max t.depth e.depth
  | .while _ _ b => b.depth + 1

/-- The most temporaries a statement needs: one for each load of an expression, and two more for
the address and the value of a store. -/
def FStmt.temps : FStmt → Nat
  | .skip => 0
  | .assign _ e => e.loads
  | .store a v => a.loads + v.loads + 2
  | .seq a b => max a.temps b.temps
  | .ite c t e => max c.loads (max t.temps e.temps)
  | .while _ c b => max c.loads b.temps

/-- Every loop bound is a word. A `rep` counts in a word, so a larger bound cannot be run. -/
def FStmt.BoundsWord : FStmt → Prop
  | .skip | .assign _ _ | .store _ _ => True
  | .seq a b => a.BoundsWord ∧ b.BoundsWord
  | .ite _ t e => t.BoundsWord ∧ e.BoundsWord
  | .while n _ b => n < W64 ∧ b.BoundsWord

variable (L m nl)

/-- A statement that changes nothing. -/
def nop : PureStmt (nPorts L + m) :=
  sset L m (L.nvars + L.ncells + 1) (pv L m (L.nvars + L.ncells + 1))

/-- Write the value temporary `tv` to the first of `n` cells, from cell `j` with address `b`,
whose address is the address temporary `ta`, as `selStore`. When there is none the store fails,
which clears `ok`. -/
def storeCells (ta tv : Nat) : Nat → Nat → Word → PureStmt (nPorts L + m)
  | 0, _, _ => sset L m (L.nvars + L.ncells + 1) (cb false)
  | n + 1, j, b =>
    .ite (.bin .eq (pv L m ta) (cw b)) (sset L m (L.nvars + j) (pv L m tv))
      (storeCells ta tv n (j + 1) (b + 8))

/-- The test of one copy of a loop whose `live` flag is `nPorts L + lv`: the flag stays set
when the copy is live and the condition is nonzero. A condition with a load is evaluated only
in a live copy, because a miss clears `ok`. -/
def testC (c : FExp) (lv : Nat) : PureStmt (nPorts L + m) :=
  if c.loads = 0 then
    sset L m (nPorts L + lv) (flagNZ (pv L m (nPorts L + lv)) (trV L m nl c 0))
  else
    .ite (pv L m (nPorts L + lv))
      (pre (prep L m nl c 0)
        (sset L m (nPorts L + lv) (flagNZ (pv L m (nPorts L + lv)) (trV L m nl c 0))))
      (nop L m)

/-- One copy of a loop: the test, and in a copy that is still live a clock that must be
nonzero, its decrement, and the body. -/
def loopBody (c : FExp) (body : PureStmt (nPorts L + m)) (lv : Nat) : PureStmt (nPorts L + m) :=
  .seq (testC L m nl c lv)
    (.ite (pv L m (nPorts L + lv))
      (.seq
        (sset L m (L.nvars + L.ncells + 1)
          (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))))
        (.seq
          (sset L m (L.nvars + L.ncells)
            (.bin .sub (pv L m (L.nvars + L.ncells)) (pv L m (nPorts L + lv))))
          body))
      (nop L m))

/-- After the last copy a loop that is still live needs its condition to be zero. -/
def loopExit (c : FExp) (lv : Nat) : PureStmt (nPorts L + m) :=
  .ite (pv L m (nPorts L + lv))
    (pre (prep L m nl c 0)
      (sset L m (L.nvars + L.ncells + 1)
        (flagZ (pv L m (L.nvars + L.ncells + 1)) (trV L m nl c 0))))
    (nop L m)

/-- The translation of a statement inside `lv` loops. -/
def trS : FStmt → Nat → PureStmt (nPorts L + m)
  | .skip, _ => nop L m
  | .assign i e, _ => pre (prep L m nl e 0) (sset L m i (trV L m nl e 0))
  | .store a v, _ =>
    pre
      (prep L m nl a 0 ++
        (sset L m (nPorts L + nl + a.loads) (trV L m nl a 0) ::
          (prep L m nl v (a.loads + 1) ++
            [sset L m (nPorts L + nl + (a.loads + 1) + v.loads) (trV L m nl v (a.loads + 1))])))
      (storeCells L m (nPorts L + nl + a.loads) (nPorts L + nl + (a.loads + 1) + v.loads)
        L.ncells 0 L.base)
  | .seq a b, lv => .seq (trS a lv) (trS b lv)
  | .ite c t e, lv => pre (prep L m nl c 0) (.ite (trV L m nl c 0) (trS t lv) (trS e lv))
  | .while n c b, lv =>
    .seq (sset L m (nPorts L + lv) (cb true))
      (.seq (.rep n (loopBody L m nl c (trS b (lv + 1)) lv)) (loopExit L m nl c lv))

/-! ### Runs of the building blocks -/

/-- `σ` holds the state `s`. -/
structure Enc (σ : State) (s : MSt) : Prop where
  vars : ∀ i, i < L.nvars → σ.vars i = (s.vars.getD i 0).toNat
  mem : ∀ j, j < L.ncells → σ.vars (L.nvars + j) = (s.mem.getD j 0).toNat
  clock : σ.vars (L.nvars + L.ncells) = s.clock.toNat
  ok : σ.vars (L.nvars + L.ncells + 1) = (boolWord s.ok).toNat

variable {L m nl}

theorem Enc.vm {σ : State} {s : MSt} (h : Enc L σ s) : EncVM L σ s := ⟨h.vars, h.mem⟩

theorem Enc.updScratch {σ σ' : State} {s : MSt} (h : Enc L σ s)
    (hf : ∀ x, x < nPorts L → σ'.vars x = σ.vars x) : Enc L σ' s :=
  ⟨fun i hi => by rw [hf i (by lomega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by lomega)]; exact h.mem j hj,
    by rw [hf _ (by lomega)]; exact h.clock, by rw [hf _ (by lomega)]; exact h.ok⟩

theorem Enc.updOk {σ σ' : State} {s : MSt} (h : Enc L σ s) (b : Bool)
    (hv : σ'.vars (L.nvars + L.ncells + 1) = (boolWord b).toNat)
    (hf : ∀ x, x < nPorts L → x ≠ L.nvars + L.ncells + 1 → σ'.vars x = σ.vars x) :
    Enc L σ' { s with ok := b } :=
  ⟨fun i hi => by rw [hf i (by lomega) (by omega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by lomega) (by omega)]; exact h.mem j hj,
    by rw [hf _ (by lomega) (by omega)]; exact h.clock, hv⟩

theorem Enc.updClock {σ σ' : State} {s : MSt} (h : Enc L σ s) (c : Word)
    (hv : σ'.vars (L.nvars + L.ncells) = c.toNat)
    (hf : ∀ x, x < nPorts L → x ≠ L.nvars + L.ncells → σ'.vars x = σ.vars x) :
    Enc L σ' { s with clock := c } :=
  ⟨fun i hi => by rw [hf i (by lomega) (by omega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by lomega) (by omega)]; exact h.mem j hj,
    hv, by rw [hf _ (by lomega) (by omega)]; exact h.ok⟩

theorem Enc.updVar {σ σ' : State} {s : MSt} (h : Enc L σ s) (hs : s.Shaped L) {i : Nat}
    (hi : i < L.nvars) (w : Word) (hv : σ'.vars i = w.toNat)
    (hf : ∀ x, x < nPorts L → x ≠ i → σ'.vars x = σ.vars x) :
    Enc L σ' { s with vars := s.vars.set i w } := by
  refine ⟨fun i' hi' => ?_, fun j hj => by rw [hf _ (by lomega) (by omega)]; exact h.mem j hj,
    by rw [hf _ (by lomega) (by omega)]; exact h.clock,
    by rw [hf _ (by lomega) (by omega)]; exact h.ok⟩
  have hl : i < s.vars.length := by rw [hs.1]; exact hi
  by_cases e : i' = i
  · subst e
    simp [hv, List.getD_eq_getElem?_getD, hl]
  · rw [hf i' (by lomega) e, h.vars i' hi']
    simp [List.getD_eq_getElem?_getD, Ne.symm e]

theorem Enc.congr {σ : State} {s : MSt} (h : Enc L σ s) (s' : MSt) (hv : s'.vars = s.vars)
    (hm : s'.mem = s.mem) (hc : s'.clock = s.clock) (ho : s'.ok = s.ok) : Enc L σ s' := by
  cases s; cases s'
  simp only at hv hm hc ho
  subst hv hm hc ho
  exact h

/-- The loop-private variables a statement inside `lv` loops, run at counter depth `d`, leaves
alone: the `live` flags and the counters of the enclosing loops. -/
def Keeps (L : Layout) (m lv d : Nat) (σ σ' : State) : Prop :=
  ∀ x, (nPorts L ≤ x ∧ x < nPorts L + lv) ∨ (nPorts L + m ≤ x ∧ x < nPorts L + m + d) →
    σ'.vars x = σ.vars x

theorem Keeps.refl {lv d : Nat} (σ : State) : Keeps L m lv d σ σ := fun _ _ => rfl

theorem Keeps.trans {lv d : Nat} {σ σ₁ σ₂ : State} (h₁ : Keeps L m lv d σ σ₁)
    (h₂ : Keeps L m lv d σ₁ σ₂) : Keeps L m lv d σ σ₂ :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

theorem Keeps.step {lv d : Nat} {σ σ₁ σ₂ : State} (h : Keeps L m lv d σ σ₁) {y : Nat}
    (hf : ∀ x, x ≠ y → σ₂.vars x = σ₁.vars x)
    (hy : ¬((nPorts L ≤ y ∧ y < nPorts L + lv) ∨ (nPorts L + m ≤ y ∧ y < nPorts L + m + d))) :
    Keeps L m lv d σ σ₂ :=
  fun x hx => (hf x (by omega)).trans (h x hx)

theorem Keeps.weaken {lv d : Nat} {σ σ' : State} (h : Keeps L m (lv + 1) (d + 1) σ σ') :
    Keeps L m lv d σ σ' :=
  fun x hx => h x (by omega)

theorem setVar_self (σ : State) (x : Nat) : σ.setVar x (σ.vars x) = σ := by
  cases σ
  simp only [State.setVar, State.mk.injEq, and_true]
  funext y
  split <;> simp [*]

variable (L m) in
theorem runs_nop (σ : State) (d : Nat) : Runs ((nop L m).toP d) σ σ := by
  have := runs_assign (L.nvars + L.ncells + 1) (pv L m (L.nvars + L.ncells + 1)).toP σ
  rw [pv_eval σ (by lomega), setVar_self] at this
  simpa only [nop, sset, PureStmt.toP,
    ix_val (show L.nvars + L.ncells + 1 < nPorts L + m by lomega)] using this

/-- `prep e 0` from a state holding `s`: the state then holds `s` with `ok` multiplied by
whether `e` is defined, and `trV e 0` evaluates to the value of `e`. -/
theorem prepE_runs (d : Nat) {σ : State} {s : MSt} (e : FExp) (o : Nat) (hwf : e.WF L)
    (hsz : nl + (o + e.loads) ≤ m) (hs : s.Shaped L) (henc : Enc L σ s) :
    ∃ σ₁, Pre (prep L m nl e o) d σ σ₁ ∧ Enc L σ₁ { s with ok := s.ok && (e.eval L s).2 } ∧
      (∀ x, x ≠ L.nvars + L.ncells + 1 →
        (x < nPorts L + nl + o ∨ nPorts L + nl + o + e.loads ≤ x) → σ₁.vars x = σ.vars x) ∧
      ∀ σ', (∀ i, i < L.nvars → σ'.vars i = σ₁.vars i) →
        (∀ x, nPorts L + nl + o ≤ x → x < nPorts L + nl + o + e.loads →
          σ'.vars x = σ₁.vars x) →
        (trV L m nl e o).toP.eval σ' = (e.eval L s).1.toNat := by
  obtain ⟨σ1, p1, d1, f1, v1⟩ := prep_runs (m := m) (nl := nl) s hs d e o σ s.ok hwf hsz henc.vm
    henc.ok
  exact ⟨σ1, p1, henc.updOk _ d1 fun x hx h1 => f1 x h1 (Or.inl (by omega)), f1, v1⟩

theorem storeCells_runs (d ta tv : Nat) (hta : nPorts L ≤ ta) (hta' : ta < nPorts L + m)
    (htv : nPorts L ≤ tv) (htv' : tv < nPorts L + m) (a v : Word) :
    ∀ (ms : List Word) (j : Nat) (b : Word) (okb : Bool) (σ : State),
    j + ms.length ≤ L.ncells →
    σ.vars ta = a.toNat → σ.vars tv = v.toNat →
    σ.vars (L.nvars + L.ncells + 1) = (boolWord okb).toNat →
    (∀ i, i < ms.length → σ.vars (L.nvars + (j + i)) = (ms.getD i 0).toNat) →
    ∃ σ', Runs ((storeCells L m ta tv ms.length j b).toP d) σ σ' ∧
      (∀ i, i < ms.length →
        σ'.vars (L.nvars + (j + i)) = ((selStore true ms b a v).getD i 0).toNat) ∧
      σ'.vars (L.nvars + L.ncells + 1) = (boolWord (okb && (selLoad ms b a).2)).toNat ∧
      ∀ x, x ≠ L.nvars + L.ncells + 1 → (x < L.nvars + j ∨ L.nvars + j + ms.length ≤ x) →
        σ'.vars x = σ.vars x
  | [], j, b, okb, σ, _, _, _, _, _ => by
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (L := L) (m := m) (L.nvars + L.ncells + 1) (cb false)
      σ d (by lomega) (cb_eval σ false)
    exact ⟨σ1, r1, fun i hi => absurd hi (by simp), by rw [v1]; simp [selLoad],
      fun x h1 _ => f1 x h1⟩
  | c :: ms, j, b, okb, σ, hj, hA, hV, hok, hc => by
    simp only [List.length_cons] at hj
    have hcond : (PureExp.bin .eq (pv L m ta) (cw b)).toP.eval σ = (boolWord (a == b)).toNat :=
      bin_eval σ ((pv_eval σ hta').trans hA) (cw_eval σ b)
    by_cases hab : a = b
    · obtain ⟨σ1, r1, v1, f1⟩ := step_sset (L.nvars + j) (pv L m tv) σ d (by lomega)
        ((pv_eval σ htv').trans hV)
      refine ⟨σ1, runs_ite_true (by rw [hcond, hab]; simp [boolWord]) r1, fun i hi => ?_, ?_,
        fun x _ hr => f1 x (by simp only [List.length_cons] at hr; omega)⟩
      · cases i with
        | zero => rw [Nat.add_zero, v1]; simp [selStore, hab]
        | succ i =>
          rw [f1 _ (by omega), hc (i + 1) hi]
          simp [selStore, hab, selStore_false]
      · rw [f1 _ (by lomega), hok]; simp [selLoad, hab]
    · have hne : (a == b) = false := by simpa using hab
      obtain ⟨σ', r, hcells, hok', hfr⟩ := storeCells_runs d ta tv hta hta' htv htv' a v ms
        (j + 1) (b + 8) okb σ (by omega) hA hV hok (fun i hi => by
          have := hc (i + 1) (by simpa using hi)
          rw [show j + 1 + i = j + (i + 1) by omega, this]
          rfl)
      refine ⟨σ', runs_ite_false (by rw [hcond, hne]; rfl) r, fun i hi => ?_, ?_,
        fun x h1 hr => hfr x h1 (by simp only [List.length_cons] at hr; omega)⟩
      · cases i with
        | zero =>
          rw [Nat.add_zero, hfr _ (by lomega) (Or.inl (by omega)), ← Nat.add_zero j, hc 0 hi]
          simp [selStore, hne]
        | succ i =>
          have := hcells i (by simpa using hi)
          rw [show j + (i + 1) = j + 1 + i by omega, this]
          simp [selStore, hne]
      · rw [hok']; simp [selLoad, hne]

/-- The test of a loop copy: `ok` records that the condition is defined when the copy is live,
and the flag stays set when the copy is live and the condition is nonzero. -/
theorem testC_runs (d lv : Nat) {σ : State} {s : MSt} {e : Bool} (c : FExp) (hwf : c.WF L)
    (hsz : nl + c.loads ≤ m) (hlv : lv < nl) (hs : s.Shaped L) (henc : Enc L σ s)
    (hl : σ.vars (nPorts L + lv) = (boolWord e).toNat) :
    ∃ σ₁, Runs ((testC L m nl c lv).toP d) σ σ₁ ∧
      Enc L σ₁ { s with ok := s.ok && (!e || (c.eval L s).2) } ∧
      σ₁.vars (nPorts L + lv) = (boolWord (e && (c.eval L s).1 != 0)).toNat ∧
      ∀ x, (nPorts L ≤ x ∧ x < nPorts L + nl ∨ nPorts L + m ≤ x) → x ≠ nPorts L + lv →
        σ₁.vars x = σ.vars x := by
  by_cases h0 : c.loads = 0
  · obtain ⟨σp, -, -, fp, vp⟩ := prepE_runs (m := m) (nl := nl) d c 0 hwf (by omega) hs henc
    have hV : (trV L m nl c 0).toP.eval σ = ((c.eval L s).1).toNat :=
      vp σ (fun i hi => (fp i (by omega) (Or.inl (by lomega))).symm)
        (fun x h1 h2 => by omega)
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (nPorts L + lv)
      (flagNZ (pv L m (nPorts L + lv)) (trV L m nl c 0)) σ d (by omega)
      (flagNZ_eval σ ((pv_eval σ (by omega)).trans hl) hV)
    refine ⟨σ1, by simpa only [testC, h0, ↓reduceIte] using r1, ?_, v1, fun x _ hx => f1 x hx⟩
    refine (henc.updScratch fun x hx => f1 x (by omega)).congr _ rfl rfl rfl ?_
    simp [eval_defined_of_noLoad L s c h0]
  · simp only [testC, h0, ↓reduceIte]
    cases e with
    | false =>
      refine ⟨σ, runs_ite_false ((pv_eval σ (by omega)).trans hl) (runs_nop L m σ d), ?_,
        by simpa using hl, fun _ _ _ => rfl⟩
      exact henc.congr _ rfl rfl rfl (by simp)
    | true =>
      obtain ⟨σp, pp, ep, fp, vp⟩ := prepE_runs (m := m) (nl := nl) d c 0 hwf (by omega) hs henc
      obtain ⟨σ1, r1, v1, f1⟩ := step_sset (nPorts L + lv)
        (flagNZ (pv L m (nPorts L + lv)) (trV L m nl c 0)) σp d (by omega)
        (flagNZ_eval σp
          ((pv_eval σp (by omega)).trans ((fp _ (by lomega) (Or.inl (by omega))).trans hl))
          (vp σp (fun _ _ => rfl) (fun _ _ _ => rfl)))
      refine ⟨σ1, runs_ite_true (ne_zero_of_true ((pv_eval σ (by omega)).trans hl))
        (pp _ _ r1), ?_, v1, fun x hx h1 => ?_⟩
      · exact (ep.updScratch fun x hx => f1 x (by omega)).congr _ rfl rfl rfl (by simp)
      · rw [f1 x h1, fp x (by lomega) (by omega)]

theorem mexec_assign (s : MSt) (i : Nat) (e : FExp) :
    mexec L (.assign i e) true s =
      { s with vars := s.vars.set i (e.eval L s).1, ok := s.ok && (e.eval L s).2 } := by
  simp [mexec]

theorem mexec_store (s : MSt) (a v : FExp) :
    mexec L (.store a v) true s =
      { s with
        mem := selStore true s.mem L.base (a.eval L s).1 (v.eval L s).1
        ok := s.ok && ((a.eval L s).2 && (v.eval L s).2 &&
          (selLoad s.mem L.base (a.eval L s).1).2) } := by
  simp [mexec]

/-- One copy of an unrolled loop. -/
theorem mloop_step (c : FExp) (body : Bool → MSt → MSt) (n : Nat) (e : Bool) (s : MSt) :
    mloop L c body (n + 1) e s =
      mloop L c body n (e && (c.eval L s).1 != 0)
        (body (e && (c.eval L s).1 != 0)
          { s with
            ok := s.ok && (!e || (c.eval L s).2) &&
              (!(e && (c.eval L s).1 != 0) || s.clock != 0)
            clock := if (e && (c.eval L s).1 != 0) = true then s.clock - 1 else s.clock }) :=
  rfl

end Stmt


/-! ## The run of a translated statement -/

/-- From a state holding `s`, the translation of `p` runs to a state holding `mexec L p true s`
and leaves the flags and counters of the enclosing loops alone. -/
theorem trS_runs (L : Layout) (m nl : Nat) :
    ∀ (p : FStmt) (lv d : Nat) (σ : State) (s : MSt),
    p.WF L → p.BoundsWord → lv + p.depth ≤ nl → nl + p.temps ≤ m → s.Shaped L → Enc L σ s →
    ∃ σ', Runs ((trS L m nl p lv).toP d) σ σ' ∧ Enc L σ' (mexec L p true s) ∧ Keeps L m lv d σ σ'
  | .skip, _, d, σ, _, _, _, _, _, _, henc => ⟨σ, runs_nop L m σ d, henc, Keeps.refl σ⟩
  | .assign i e, lv, d, σ, s, hwf, _, hlv, hsz, hs, henc => by
    simp only [FStmt.depth, FStmt.temps] at hlv hsz
    have hi : i < L.nvars := hwf.1
    obtain ⟨σ1, p1, e1, f1, hV⟩ := prepE_runs (m := m) (nl := nl) d e 0 hwf.2 (by omega) hs henc
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset i (trV L m nl e 0) σ1 d (by lomega)
      (hV σ1 (fun _ _ => rfl) (fun _ _ _ => rfl))
    refine ⟨σ2, p1 _ _ r2, ?_, fun x hx => ?_⟩
    · rw [mexec_assign]
      exact e1.updVar hs hi _ v2 fun x _ hx => f2 x hx
    · rw [f2 x (by lomega), f1 x (by lomega) (by omega)]
  | .store a v, lv, d, σ, s, hwf, _, hlv, hsz, hs, henc => by
    simp only [FStmt.depth, FStmt.temps] at hlv hsz
    obtain ⟨σ1, p1, e1, f1, hVa⟩ := prepE_runs (m := m) (nl := nl) d a 0 hwf.1 (by omega) hs henc
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (nPorts L + nl + a.loads) (trV L m nl a 0) σ1 d
      (by omega) (hVa σ1 (fun _ _ => rfl) (fun _ _ _ => rfl))
    have e2 := e1.updScratch fun x hx => f2 x (by omega)
    obtain ⟨σ3, p3, d3, f3, hVv⟩ := prep_runs (m := m) (nl := nl) s hs d v (a.loads + 1) σ2
      (s.ok && (a.eval L s).2) hwf.2 (by omega) ⟨e2.vars, e2.mem⟩ e2.ok
    obtain ⟨σ4, r4, v4, f4⟩ := step_sset (nPorts L + nl + (a.loads + 1) + v.loads)
      (trV L m nl v (a.loads + 1)) σ3 d (by omega) (hVv σ3 (fun _ _ => rfl) (fun _ _ _ => rfl))
    have port4 : ∀ x, x < nPorts L → x ≠ L.nvars + L.ncells + 1 → σ4.vars x = σ2.vars x :=
      fun x hx h1 => by rw [f4 x (by omega), f3 x h1 (Or.inl (by omega))]
    obtain ⟨σ5, r5, hcells, hok5, f5⟩ := storeCells_runs (L := L) (m := m) d
      (nPorts L + nl + a.loads) (nPorts L + nl + (a.loads + 1) + v.loads) (by omega) (by omega)
      (by omega) (by omega) (a.eval L s).1 (v.eval L s).1 s.mem 0 L.base
      (s.ok && (a.eval L s).2 && (v.eval L s).2) σ4 (by rw [hs.2]; omega)
      (by rw [f4 _ (by omega), f3 _ (by lomega) (Or.inl (by omega))]; exact v2) v4
      (by rw [f4 _ (by lomega)]; exact d3)
      (fun i hi => by
        rw [Nat.zero_add, port4 _ (by have := hs.2; lomega) (by have := hs.2; omega)]
        exact e2.mem i (hs.2 ▸ hi))
    rw [hs.2] at r5 f5
    refine ⟨σ5, (p1.append (Pre.cons r2 (p3.append (Pre.one r4)))) _ _ r5, ?_, fun x hx => ?_⟩
    · rw [mexec_store]
      refine Enc.congr (s := { s with
          mem := selStore true s.mem L.base (a.eval L s).1 (v.eval L s).1
          ok := s.ok && (a.eval L s).2 && (v.eval L s).2 &&
            (selLoad s.mem L.base (a.eval L s).1).2 }) ?_ _ rfl rfl rfl ?_
      · exact
          ⟨fun i hi => by
              rw [f5 i (by omega) (Or.inl (by omega)), port4 i (by lomega) (by omega)]
              exact e2.vars i hi,
            fun j hj => by
              have := hcells j (hs.2 ▸ hj)
              rw [Nat.zero_add] at this
              exact this,
            by
              rw [f5 _ (by omega) (Or.inr (by omega)), port4 _ (by lomega) (by omega)]
              exact e2.clock,
            hok5⟩
      · simp only [Bool.and_assoc]
    · rw [f5 x (by lomega) (Or.inr (by lomega)), f4 x (by omega),
        f3 x (by lomega) (by omega), f2 x (by omega), f1 x (by lomega) (by omega)]
  | .seq a b, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, henc => by
    simp only [FStmt.depth, FStmt.temps] at hlv hsz
    obtain ⟨σ1, r1, e1, k1⟩ := trS_runs L m nl a lv d σ s hwf.1 hbw.1 (by omega) (by omega) hs
      henc
    obtain ⟨σ2, r2, e2, k2⟩ := trS_runs L m nl b lv d σ1 (mexec L a true s) hwf.2 hbw.2
      (by omega) (by omega) (mexec_shaped L a true s hs) e1
    exact ⟨σ2, runs_seq r1 r2, e2, k1.trans k2⟩
  | .ite c t e, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, henc => by
    simp only [FStmt.depth, FStmt.temps] at hlv hsz
    obtain ⟨σ1, p1, e1, f1, hV⟩ := prepE_runs (m := m) (nl := nl) d c 0 hwf.1 (by omega) hs henc
    have hV1 := hV σ1 (fun _ _ => rfl) (fun _ _ _ => rfl)
    have k1 : Keeps L m lv d σ σ1 := fun x hx => f1 x (by lomega) (by omega)
    by_cases hz : (c.eval L s).1 = 0
    · obtain ⟨σ2, r2, e2, k2⟩ := trS_runs L m nl e lv d σ1
        { s with ok := s.ok && (c.eval L s).2 } hwf.2.2 hbw.2 (by omega) (by omega) hs e1
      refine ⟨σ2, p1 _ _ (runs_ite_false (by rw [hV1, hz]; rfl) r2), ?_, k1.trans k2⟩
      rw [mexec_ite_zero L c t e s hz]
      exact e2
    · obtain ⟨σ2, r2, e2, k2⟩ := trS_runs L m nl t lv d σ1
        { s with ok := s.ok && (c.eval L s).2 } hwf.2.1 hbw.1 (by omega) (by omega) hs e1
      refine ⟨σ2, p1 _ _ (runs_ite_true
        (by rw [hV1]; exact fun h => hz ((toNat_eq_zero _).1 h)) r2), ?_, k1.trans k2⟩
      rw [mexec_ite_nonzero L c t e s hz]
      exact e2
  | .while n c b, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, henc => by
    simp only [FStmt.depth, FStmt.temps] at hlv hsz
    have hlf : nPorts L + lv < nPorts L + m := by omega
    obtain ⟨σ0, r0, v0, f0⟩ := step_sset (L := L) (m := m) (nPorts L + lv) (cb true) σ d hlf
      (cb_eval σ true)
    have enc0 : Enc L σ0 s := henc.updScratch fun x hx => f0 x (by omega)
    have k0 : Keeps L m lv d σ σ0 := (Keeps.refl σ).step f0 (by omega)
    obtain ⟨σ1, rl, ⟨e, s1, hl1, enc1, hs1, k1, hml⟩, -⟩ :=
      forN_inv (nPorts L + m + d) n ((loopBody L m nl c (trS L m nl b (lv + 1)) lv).toP (d + 1))
        hbw.1
        (fun j t => ∃ (e : Bool) (sj : MSt),
          t.vars (nPorts L + lv) = (boolWord e).toNat ∧ Enc L t sj ∧ sj.Shaped L ∧
            Keeps L m lv d σ t ∧
            mloop L c (mexec L b) n true s = mloop L c (mexec L b) (n - j) e sj)
        (by
          rintro j t hj hcnt ⟨e, sj, hl, enc, hsj, kp, hml⟩
          have hn : n - j = n - (j + 1) + 1 := by omega
          have hset : ∀ (t' : State) (x : Nat), x ≠ nPorts L + m + d →
              (t'.setVar (nPorts L + m + d) (j + 1)).vars x = t'.vars x :=
            fun t' x hx => setVar_ne _ _ _ _ hx
          obtain ⟨t1, r1, e1, v1, f1⟩ := testC_runs (m := m) (nl := nl) (d + 1) lv c hwf.1
            (by omega) (by omega) hsj enc hl
          have kp1 : Keeps L m lv d σ t1 := fun x hx => (f1 x (by omega) (by omega)).trans (kp x hx)
          have hc1 : t1.vars (nPorts L + m + d) = j := (f1 _ (by omega) (by omega)).trans hcnt
          cases hlive : (e && (c.eval L sj).1 != 0) with
          | false =>
            rw [hlive] at v1
            refine ⟨t1, runs_seq r1 (runs_ite_false ((pv_eval t1 hlf).trans v1)
                (runs_nop L m t1 (d + 1))), hc1, false,
              { sj with ok := sj.ok && (!e || (c.eval L sj).2) },
              (hset t1 _ (by omega)).trans v1,
              e1.updScratch fun x hx => hset t1 x (by omega), hsj,
              kp1.step (hset t1) (by omega), ?_⟩
            rw [hml, hn, mloop_step, hlive, mexec_disabled,
              mloop_disabled L c _ (mexec_disabled L b),
              mloop_disabled L c _ (mexec_disabled L b)]
            simp
          | true =>
            rw [hlive] at v1
            have hlv1 := (pv_eval t1 hlf).trans v1
            obtain ⟨t2, r2, v2, f2⟩ := step_sset (L.nvars + L.ncells + 1)
              (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))) t1 (d + 1)
              (by lomega)
              (flagNZ_eval t1 ((pv_eval t1 (by lomega)).trans e1.ok)
                ((pv_eval t1 (by lomega)).trans e1.clock))
            have e2 := e1.updOk _ v2 fun x _ hx => f2 x hx
            have hsub : (PureExp.bin .sub (pv L m (L.nvars + L.ncells))
                (pv L m (nPorts L + lv))).toP.eval t2 = (sj.clock - 1).toNat :=
              bin_eval t2 ((pv_eval t2 (by lomega)).trans e2.clock)
                ((pv_eval t2 hlf).trans ((f2 _ (by lomega)).trans v1))
            obtain ⟨t3, r3, v3, f3⟩ := step_sset (L.nvars + L.ncells) _ t2 (d + 1) (by lomega)
              hsub
            have e3 := e2.updClock _ v3 fun x _ hx => f3 x hx
            obtain ⟨t4, r4, e4, k4⟩ := trS_runs L m nl b (lv + 1) (d + 1) t3
              { sj with
                ok := sj.ok && (!e || (c.eval L sj).2) && (sj.clock != 0)
                clock := sj.clock - 1 }
              hwf.2 hbw.2 (by omega) (by omega) hsj e3
            have keep : ∀ x, (nPorts L ≤ x ∧ x < nPorts L + (lv + 1)) ∨
                nPorts L + m ≤ x ∧ x < nPorts L + m + (d + 1) → t4.vars x = t1.vars x :=
              fun x hx => by rw [k4 x hx, f3 x (by lomega), f2 x (by lomega)]
            refine ⟨t4,
              runs_seq r1 (runs_ite_true (ne_zero_of_true hlv1)
                (runs_seq r2 (runs_seq r3 r4))),
              (keep _ (Or.inr (by omega))).trans hc1, true, _,
              by rw [hset t4 _ (by omega), keep _ (Or.inl (by omega))]; exact v1,
              e4.updScratch fun x hx => hset t4 x (by omega),
              mexec_shaped L b true _ hsj,
              fun x hx => by
                rw [hset t4 x (by omega), keep x (by omega)]
                exact kp1 x hx,
              ?_⟩
            rw [hml, hn, mloop_step, hlive]
            rfl)
        σ0
        ⟨true, s, (setVar_ne _ _ _ _ (by omega)).trans v0,
          enc0.updScratch fun x hx => setVar_ne _ _ _ _ (by omega), hs,
          k0.step (fun x hx => setVar_ne _ _ _ _ hx) (by omega), rfl⟩
    rw [Nat.sub_self] at hml
    cases e with
    | false =>
      refine ⟨σ1, runs_seq r0 (runs_seq rl (runs_ite_false ((pv_eval σ1 hlf).trans hl1)
        (runs_nop L m σ1 d))), ?_, k1⟩
      show Enc L σ1 (mloop L c (mexec L b) n true s)
      rw [hml, mloop_disabled L c _ (mexec_disabled L b)]
      exact enc1
    | true =>
      obtain ⟨σ2, p2, e2, f2, hV⟩ := prepE_runs (m := m) (nl := nl) d c 0 hwf.1 (by omega) hs1
        enc1
      obtain ⟨σ3, r3, v3, f3⟩ := step_sset (L.nvars + L.ncells + 1)
        (flagZ (pv L m (L.nvars + L.ncells + 1)) (trV L m nl c 0)) σ2 d (by lomega)
        (flagZ_eval σ2 ((pv_eval σ2 (by lomega)).trans e2.ok)
          (hV σ2 (fun _ _ => rfl) (fun _ _ _ => rfl)))
      refine ⟨σ3, runs_seq r0 (runs_seq rl (runs_ite_true
        (ne_zero_of_true ((pv_eval σ1 hlf).trans hl1)) (p2 _ _ r3))), ?_, fun x hx => ?_⟩
      · show Enc L σ3 (mloop L c (mexec L b) n true s)
        rw [hml, mloop_zero]
        refine (e2.updOk _ v3 fun x _ hx => f3 x hx).congr _ rfl rfl rfl ?_
        simp only [Bool.and_assoc]
      · rw [f3 x (by lomega), f2 x (by lomega) (by omega)]
        exact k1 x hx


/-! ## The region -/

/-- Port `i`: variable `i`, then cell `i - nvars`, then the clock, then `ok` as 1/0, each as a
natural below 2^64. -/
def encode (L : Layout) (s : MSt) : Fin (nPorts L) → Nat := fun i =>
  if i.val < L.nvars then (s.vars.getD i.val 0).toNat
  else if i.val < L.nvars + L.ncells then (s.mem.getD (i.val - L.nvars) 0).toNat
  else if i.val = L.nvars + L.ncells then s.clock.toNat
  else if s.ok then 1 else 0

theorem encode_lt (L : Layout) (s : MSt) (i : Fin (nPorts L)) : encode L s i < W64 := by
  have h : ∀ w : Word, w.toNat < W64 := fun w => w.isLt
  unfold encode
  split
  · exact h _
  · split
    · exact h _
    · split
      · exact h _
      · split <;> decide

theorem encode_inj {L : Layout} {s t : MSt} (hs : s.Shaped L) (ht : t.Shaped L)
    (h : encode L s = encode L t) :
    s.vars = t.vars ∧ s.mem = t.mem ∧ s.clock = t.clock ∧ s.ok = t.ok := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.ext_getElem (hs.1.trans ht.1.symm) fun i h1 h2 => ?_
    have hi : i < L.nvars := hs.1 ▸ h1
    have := congrFun h ⟨i, by lomega⟩
    simp only [encode, hi, ↓reduceIte, BitVec.toNat_inj] at this
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  · refine List.ext_getElem (hs.2.trans ht.2.symm) fun i h1 h2 => ?_
    have hi : i < L.ncells := hs.2 ▸ h1
    have := congrFun h ⟨L.nvars + i, by lomega⟩
    simp only [encode, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
      Nat.add_lt_add_iff_left, hi, Nat.add_sub_cancel_left, BitVec.toNat_inj] at this
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  · have := congrFun h ⟨L.nvars + L.ncells, by lomega⟩
    simpa only [encode, Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.lt_irrefl, ↓reduceIte,
      BitVec.toNat_inj] using this
  · have := congrFun h ⟨L.nvars + L.ncells + 1, by lomega⟩
    simp only [encode, show ¬(L.nvars + L.ncells + 1 < L.nvars) by omega,
      show ¬(L.nvars + L.ncells + 1 < L.nvars + L.ncells) by omega,
      show ¬(L.nvars + L.ncells + 1 = L.nvars + L.ncells) by omega, ↓reduceIte] at this
    revert this
    cases s.ok <;> cases t.ok <;> simp

theorem enc_iff (L : Layout) (σ : State) (s : MSt) :
    Enc L σ s ↔ ∀ i : Fin (nPorts L), σ.vars i.val = encode L s i := by
  constructor
  · intro h i
    have hi := i.2
    unfold encode
    split
    · exact h.vars _ ‹_›
    · split
      · have := h.mem (i.val - L.nvars) (by omega)
        rwa [show L.nvars + (i.val - L.nvars) = i.val by omega] at this
      · split
        · rename_i e
          rw [e]
          exact h.clock
        · rw [show i.val = L.nvars + L.ncells + 1 by lomega, h.ok, boolWord_toNat]
  · intro h
    refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, ?_⟩
    · have := h ⟨i, by lomega⟩
      simpa only [encode, hi, ↓reduceIte] using this
    · have := h ⟨L.nvars + j, by lomega⟩
      simpa only [encode, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
        Nat.add_lt_add_iff_left, hj, Nat.add_sub_cancel_left] using this
    · have := h ⟨L.nvars + L.ncells, by lomega⟩
      simpa only [encode, Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.lt_irrefl, ↓reduceIte]
        using this
    · have := h ⟨L.nvars + L.ncells + 1, by lomega⟩
      simp only [encode, show ¬(L.nvars + L.ncells + 1 < L.nvars) by omega,
        show ¬(L.nvars + L.ncells + 1 < L.nvars + L.ncells) by omega,
        show ¬(L.nvars + L.ncells + 1 = L.nvars + L.ncells) by omega, ↓reduceIte] at this
      rw [this, boolWord_toNat]

/-- `n` zero outputs. -/
def zeros : (n : Nat) → Region 0 n
  | 0 => .wire fun j => j
  | n + 1 => .par (zeros n) (.const 0)

/-- A region on an environment with `m` scratch variables as a region on the state ports: the
scratch enters as zero and is dropped at the end. -/
def wrap (L : Layout) (m : Nat) (r : Region (nPorts L + m) (nPorts L + m)) :
    Region (nPorts L) (nPorts L) :=
  .seq (.par (.idR (nPorts L)) (zeros m) : Region (nPorts L + 0) (nPorts L + m))
    (.seq r (.wire fun j => ⟨j.val, by omega⟩))

/-- A wrapped pure statement computes on the state ports what its runs do. -/
theorem wrap_eval (L : Layout) (m : Nat) (st : PureStmt (nPorts L + m)) (hr : st.repsOk)
    (v w : Fin (nPorts L) → Nat)
    (h : ∀ σ : State, (∀ i : Fin (nPorts L), σ.vars i.val = v i) →
      ∃ σ', Runs (st.toP 0) σ σ' ∧ ∀ i : Fin (nPorts L), σ'.vars i.val = w i) :
    (wrap L m (lowerPanToRegion st)).eval v = w := by
  let init : Fin (nPorts L + m) → Nat :=
    (Region.par (.idR (nPorts L)) (zeros m) : Region (nPorts L + 0) (nPorts L + m)).eval v
  let σ : State := ⟨fun x => if hx : x < nPorts L + m then init ⟨x, hx⟩ else 0, fun _ => 0⟩
  have hres : restrict (nPorts L + m) σ = init := by
    funext x
    simp [restrict, σ, x.2]
  have hin : ∀ i : Fin (nPorts L), σ.vars i.val = v i := by
    intro i
    have hi : i.val < nPorts L + m := by omega
    simp [σ, init, hi, Region.eval, Region.idR, Dsig.Category.appendVec, Dsig.Category.fstVec]
  obtain ⟨σ', r, hw⟩ := h σ hin
  obtain ⟨σ'', r', hreg, -⟩ := lowerPanToRegion_sound st 0 σ hr
  have e := Runs.det r r'
  subst e
  funext i
  have := congrFun hreg ⟨i.val, by omega⟩
  rw [hres] at this
  rw [← hw i]
  exact this.symm

/-- The translation of `p`, with a `live` flag for each loop nesting depth and the temporaries
of its largest statement. -/
def fragStmt (L : Layout) (p : FStmt) : PureStmt (nPorts L + (p.depth + p.temps)) :=
  trS L (p.depth + p.temps) p.depth p 0

/-- The region of `p` on the state ports. -/
def fragRegion (L : Layout) (p : FStmt) : Region (nPorts L) (nPorts L) :=
  wrap L (p.depth + p.temps) (lowerPanToRegion (fragStmt L p))


/-! ## Shape of the translation

Constants and loop counts are words and shift amounts are below `64`: `Sim.stmtOk`, which is
what `Sim.pureStmt_agrees` asks of a pure statement. -/

section Shape

open Sim

variable {k : Nat}

/-- Every statement of a list satisfies `P`. -/
def AllS (P : PureStmt k → Prop) (l : List (PureStmt k)) : Prop := ∀ x ∈ l, P x

theorem AllS.nil {P : PureStmt k → Prop} : AllS P [] := fun _ h => absurd h (by simp)

theorem AllS.cons {P : PureStmt k → Prop} {x : PureStmt k} {l : List (PureStmt k)} (hx : P x)
    (hl : AllS P l) : AllS P (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem AllS.append {P : PureStmt k → Prop} {l₁ l₂ : List (PureStmt k)} (h₁ : AllS P l₁)
    (h₂ : AllS P l₂) : AllS P (l₁ ++ l₂) := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact h₁ y h
  · exact h₂ y h

theorem stmtOk_pre : ∀ {l : List (PureStmt k)} {st : PureStmt k}, AllS stmtOk l → stmtOk st →
    stmtOk (pre l st)
  | [], _, _, h => h
  | x :: l, _, hl, h =>
    ⟨hl x (by simp), stmtOk_pre (fun y hy => hl y (by simp [hy])) h⟩

theorem repsOk_pre : ∀ {l : List (PureStmt k)} {st : PureStmt k},
    AllS PureStmt.repsOk l → st.repsOk → (pre l st).repsOk
  | [], _, _, h => h
  | x :: l, _, hl, h =>
    ⟨hl x (by simp), repsOk_pre (fun y hy => hl y (by simp [hy])) h⟩

theorem expOk_cw (w : Word) : expOk (cw (k := k) w) := w.isLt

theorem expOk_cb (b : Bool) : expOk (cb (k := k) b) := expOk_cw _

theorem expOk_notE {a : PureExp k} (ha : expOk a) : expOk (notE a) := ⟨trivial, ha, expOk_cw 0⟩

theorem expOk_flagZ {f a : PureExp k} (hf : expOk f) (ha : expOk a) : expOk (flagZ f a) :=
  ⟨trivial, ha, hf⟩

theorem expOk_flagNZ {f a : PureExp k} (hf : expOk f) (ha : expOk a) : expOk (flagNZ f a) :=
  ⟨trivial, expOk_flagZ hf ha, hf⟩

theorem expOk_cmpE (c : Cmp) {a b : PureExp k} (ha : expOk a) (hb : expOk b) :
    expOk (cmpE c a b) := by
  cases c <;> simp [cmpE, notE, expOk, opOk, expOk_cw, ha, hb]

theorem expOk_shiftE (sh : Shift) {a z : PureExp k} (n : Nat) (hn : n < 64) (ha : expOk a)
    (hz : expOk z) : expOk (shiftE sh a z n) := by
  cases sh with
  | Lsl => exact ⟨hn, ha, hz⟩
  | Lsr => exact ⟨hn, ha, hz⟩
  | Asr => exact ⟨trivial, ⟨hn, ⟨trivial, ha, expOk_cw _⟩, hz⟩, expOk_cw _⟩
  | Ror =>
    by_cases h0 : n = 0
    · simpa [shiftE, h0] using ha
    · simp only [shiftE, h0, ↓reduceIte]
      exact ⟨trivial, ⟨hn, ha, hz⟩, (by show 64 - n < 64; omega), ha, hz⟩

variable (L : Layout) (m nl : Nat)

theorem expOk_trV : ∀ (e : FExp) (o : Nat), e.WF L → expOk (trV L m nl e o)
  | .const w, _, _ => expOk_cw w
  | .var _, _, _ => trivial
  | .load _, _, _ => trivial
  | .op f a b, o, h =>
    ⟨by cases f <;> trivial, expOk_trV a o h.1, expOk_trV b _ h.2⟩
  | .mul a b, o, h => ⟨trivial, expOk_trV a o h.1, expOk_trV b _ h.2⟩
  | .cmp c a b, o, h => expOk_cmpE c (expOk_trV a o h.1) (expOk_trV b _ h.2)
  | .shift sh a n, o, h => expOk_shiftE sh n h.1 (expOk_trV a o h.2) trivial

theorem stmtOk_loadCells (t : Nat) : ∀ (n j : Nat) (b : Word), stmtOk (loadCells L m t n j b)
  | 0, _, _ => ⟨expOk_cb false, trivial⟩
  | n + 1, j, b =>
    ⟨⟨trivial, trivial, expOk_cw b⟩, trivial, stmtOk_loadCells t n (j + 1) (b + 8)⟩

theorem allOk_prep : ∀ (e : FExp) (o : Nat), e.WF L → AllS stmtOk (prep L m nl e o)
  | .const _, _, _ => AllS.nil
  | .var _, _, _ => AllS.nil
  | .load a, o, h =>
    (allOk_prep a o h).append
      (AllS.cons (expOk_trV L m nl a o h) (AllS.cons (stmtOk_loadCells L m _ _ _ _) AllS.nil))
  | .op _ a b, o, h => (allOk_prep a o h.1).append (allOk_prep b _ h.2)
  | .mul a b, o, h => (allOk_prep a o h.1).append (allOk_prep b _ h.2)
  | .cmp _ a b, o, h => (allOk_prep a o h.1).append (allOk_prep b _ h.2)
  | .shift _ a _, o, h => allOk_prep a o h.2

theorem stmtOk_storeCells (ta tv : Nat) : ∀ (n j : Nat) (b : Word),
    stmtOk (storeCells L m ta tv n j b)
  | 0, _, _ => expOk_cb false
  | n + 1, j, b =>
    ⟨⟨trivial, trivial, expOk_cw b⟩, trivial, stmtOk_storeCells ta tv n (j + 1) (b + 8)⟩

theorem stmtOk_testC (c : FExp) (lv : Nat) (h : c.WF L) : stmtOk (testC L m nl c lv) := by
  have hf : expOk (flagNZ (pv L m (nPorts L + lv)) (trV L m nl c 0)) :=
    expOk_flagNZ trivial (expOk_trV L m nl c 0 h)
  unfold testC
  split
  · exact hf
  · exact ⟨trivial, stmtOk_pre (allOk_prep L m nl c 0 h) hf, trivial⟩

/-- The translation of a well-formed statement whose loop bounds are words has word constants,
word loop counts and shift amounts below `64`. -/
theorem stmtOk_trS : ∀ (p : FStmt) (lv : Nat), p.WF L → p.BoundsWord → stmtOk (trS L m nl p lv)
  | .skip, _, _, _ => trivial
  | .assign i e, _, h, _ =>
    stmtOk_pre (allOk_prep L m nl e 0 h.2)
      (show stmtOk (sset L m i (trV L m nl e 0)) from expOk_trV L m nl e 0 h.2)
  | .store a v, _, h, _ =>
    stmtOk_pre
      ((allOk_prep L m nl a 0 h.1).append
        (AllS.cons (expOk_trV L m nl a 0 h.1)
          ((allOk_prep L m nl v _ h.2).append
            (AllS.cons (expOk_trV L m nl v _ h.2) AllS.nil))))
      (stmtOk_storeCells L m _ _ _ _ _)
  | .seq a b, lv, h, hb => ⟨stmtOk_trS a lv h.1 hb.1, stmtOk_trS b lv h.2 hb.2⟩
  | .ite c t e, lv, h, hb =>
    stmtOk_pre (allOk_prep L m nl c 0 h.1)
      (show stmtOk (.ite (trV L m nl c 0) (trS L m nl t lv) (trS L m nl e lv)) from
        ⟨expOk_trV L m nl c 0 h.1, stmtOk_trS t lv h.2.1 hb.1, stmtOk_trS e lv h.2.2 hb.2⟩)
  | .while _ c b, lv, h, hb =>
    ⟨expOk_cb true,
      ⟨hb.1, stmtOk_testC L m nl c lv h.1, trivial,
        ⟨expOk_flagNZ trivial trivial, ⟨trivial, trivial, trivial⟩,
          stmtOk_trS b (lv + 1) h.2 hb.2⟩,
        trivial⟩,
      trivial,
      stmtOk_pre (allOk_prep L m nl c 0 h.1)
        (show stmtOk (sset L m (L.nvars + L.ncells + 1)
          (flagZ (pv L m (L.nvars + L.ncells + 1)) (trV L m nl c 0))) from
          expOk_flagZ trivial (expOk_trV L m nl c 0 h.1)),
      trivial⟩

theorem repsOk_loadCells (t : Nat) : ∀ (n j : Nat) (b : Word), (loadCells L m t n j b).repsOk
  | 0, _, _ => ⟨trivial, trivial⟩
  | n + 1, j, b => ⟨trivial, repsOk_loadCells t n (j + 1) (b + 8)⟩

theorem allReps_prep : ∀ (e : FExp) (o : Nat), AllS PureStmt.repsOk (prep L m nl e o)
  | .const _, _ => AllS.nil
  | .var _, _ => AllS.nil
  | .load a, o =>
    (allReps_prep a o).append
      (AllS.cons trivial (AllS.cons (repsOk_loadCells L m _ _ _ _) AllS.nil))
  | .op _ a b, o => (allReps_prep a o).append (allReps_prep b _)
  | .mul a b, o => (allReps_prep a o).append (allReps_prep b _)
  | .cmp _ a b, o => (allReps_prep a o).append (allReps_prep b _)
  | .shift _ a _, o => allReps_prep a o

theorem repsOk_storeCells (ta tv : Nat) : ∀ (n j : Nat) (b : Word),
    (storeCells L m ta tv n j b).repsOk
  | 0, _, _ => trivial
  | n + 1, j, b => ⟨trivial, repsOk_storeCells ta tv n (j + 1) (b + 8)⟩

theorem repsOk_testC (c : FExp) (lv : Nat) : (testC L m nl c lv).repsOk := by
  unfold testC
  split
  · trivial
  · exact ⟨repsOk_pre (allReps_prep L m nl c 0) trivial, trivial⟩

/-- Every loop count of the translation is a word when every loop bound is. -/
theorem repsOk_trS : ∀ (p : FStmt) (lv : Nat), p.BoundsWord → (trS L m nl p lv).repsOk
  | .skip, _, _ => trivial
  | .assign _ e, _, _ => repsOk_pre (allReps_prep L m nl e 0) trivial
  | .store a v, _, _ =>
    repsOk_pre
      ((allReps_prep L m nl a 0).append
        (AllS.cons trivial ((allReps_prep L m nl v _).append (AllS.cons trivial AllS.nil))))
      (repsOk_storeCells L m _ _ _ _ _)
  | .seq a b, lv, hb => ⟨repsOk_trS a lv hb.1, repsOk_trS b lv hb.2⟩
  | .ite c t e, lv, hb =>
    repsOk_pre (allReps_prep L m nl c 0)
      (show (PureStmt.ite (trV L m nl c 0) (trS L m nl t lv) (trS L m nl e lv)).repsOk from
        ⟨repsOk_trS t lv hb.1, repsOk_trS e lv hb.2⟩)
  | .while _ c b, lv, hb =>
    ⟨trivial,
      ⟨hb.1, repsOk_testC L m nl c lv, ⟨trivial, trivial, repsOk_trS b (lv + 1) hb.2⟩, trivial⟩,
      repsOk_pre (allReps_prep L m nl c 0) trivial, trivial⟩

end Shape

theorem fragStmt_stmtOk (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord) :
    Sim.stmtOk (fragStmt L p) :=
  stmtOk_trS L _ _ p 0 hwf hb

theorem fragStmt_repsOk (L : Layout) (p : FStmt) (hb : p.BoundsWord) : (fragStmt L p).repsOk :=
  repsOk_trS L _ _ p 0 hb

/-- **The region computes the unrolled semantics.** The loop bounds must be words: a `rep`
counts in a word, so `lowerPanToRegion_sound` asks for `repsOk`. -/
theorem fragRegion_eval (L : Layout) (p : FStmt) (s : MSt) (hs : s.Shaped L) (hwf : p.WF L)
    (hb : p.BoundsWord) :
    (fragRegion L p).eval (encode L s) = encode L (mexec L p true s) :=
  wrap_eval L _ (fragStmt L p) (fragStmt_repsOk L p hb) _ _ fun σ hσ => by
    obtain ⟨σ', r, e, -⟩ := trS_runs L (p.depth + p.temps) p.depth p 0 0 σ s hwf hb
      (by omega) (by omega) hs ((enc_iff L σ s).2 hσ)
    exact ⟨σ', r, (enc_iff L σ' _).1 e⟩

/-- Every `while n c b` lowers directly to a structured RVSDG `Region.theta n` node with its own
tight trip count `n` (never unrolled into `n` copies in the region AST). -/
theorem lowerPanToRegion_while_is_theta (L : Layout) (m nl n lv : Nat) (c : FExp) (b : FStmt) :
    lowerPanToRegion (trS L m nl (.while n c b) lv) =
      .seq (lowerPanToRegion (sset L m (nPorts L + lv) (cb true)))
        (.seq (.theta n (lowerPanToRegion (loopBody L m nl c (trS L m nl b (lv + 1)) lv)))
          (lowerPanToRegion (loopExit L m nl c lv))) := rfl

/-! ## Tooth -/

def regionToothLayout : Layout := ⟨1, 0, 0⟩

/-- `x0 := x0 < 0`, a signed comparison. -/
def signedLess : FStmt := .assign 0 (.cmp .Less (.var 0) (.const 0))

/-- The translation of `signedLess` with the comparison `c` in place of the signed one. -/
def signedLessWith (c : Cmp) : PureStmt (nPorts regionToothLayout + 0) :=
  sset regionToothLayout 0 0 (cmpE c (pv regionToothLayout 0 0) (cw 0))

/-- Translating the signed `Less` as the unsigned `Lower` is not `mexec`: from `x0 = -1` the
statement leaves `x0 = 1`, and the region of the unsigned comparison leaves `0`. -/
#tooth tooth_signed_less_as_unsigned :
    fragStmt regionToothLayout signedLess = signedLessWith .Less ∧
    encode regionToothLayout (mexec regionToothLayout signedLess true ⟨[-1], [], 0, true⟩)
        ⟨0, by decide⟩ = 1 ∧
    (wrap regionToothLayout 0 (lowerPanToRegion (signedLessWith .Lower))).eval
        (encode regionToothLayout ⟨[-1], [], 0, true⟩) ⟨0, by decide⟩ = 0 :=
  ⟨rfl, by decide, by decide⟩

end PanZk.Compile
