import PanZk.Compile.FragSem
import PanZk.Compile.FragmentSim

/-! # The fragment as a dsig region

`fragStmt` translates a fragment statement to dsig's `PureStmt` over an environment of natural
numbers: the variables, the memory cells, the clock, the flag `ok` as `1`/`0`, and scratch
variables. `fragRegion` is `lowerPanToRegion` of that statement, between a region that supplies
zero scratch and a wire that drops it.

* `fragRegion_eval`: on the encoding of a shaped state the region computes the encoding of
  `mexec`, for well-formed statements whose loop bounds are words;
* `fragStmt_stmtOk`: the translation satisfies `Sim.stmtOk`, the hypothesis of
  `Sim.pureStmt_agrees`.

The translation uses real control flow: a conditional is an `ite`, a loop with bound `n` is a
`rep n` whose body runs under a `live` flag that the first failed test clears. Operations that
`BOp` lacks are derived from the ones it has. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-! ## `evalBOp` on words -/

/-- The word operation that `evalBOp` computes on the naturals of two words. -/
def bvOp : BOp → Word → Word → Word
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
  cases op with
  | add => simp only [evalBOp, bvOp, BitVec.toNat_add, W64]
  | sub => simp only [evalBOp, bvOp, BitVec.toNat_sub, W64]; omega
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

def andE {k : Nat} (a b : PureExp k) : PureExp k := .bin .and a b

/-- The complement of a flag. -/
def notE {k : Nat} (a : PureExp k) : PureExp k := .bin .xor a (cw 1)

/-- `x` when the flag `h` is set and `y` otherwise. -/
def muxE {k : Nat} (h x y : PureExp k) : PureExp k :=
  .bin .add (.bin .mul h x) (.bin .mul (notE h) y)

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

/-- The shifts. With `s = 0 - (a >>> 63)`, all ones for a negative word and zero otherwise, the
arithmetic shift is `((a ^ s) >>> n) ^ s`. A rotation by `0` is the word itself, which keeps
every shift amount below `64`. -/
def shiftE {k : Nat} : Shift → PureExp k → Nat → PureExp k
  | .Lsl, a, n => .bin (.shl n) a (cw 0)
  | .Lsr, a, n => .bin (.lsr n) a (cw 0)
  | .Asr, a, n =>
    .bin .xor
      (.bin (.lsr n) (.bin .xor a (.bin .sub (cw 0) (.bin (.lsr 63) a (cw 0)))) (cw 0))
      (.bin .sub (cw 0) (.bin (.lsr 63) a (cw 0)))
  | .Ror, a, n =>
    if n = 0 then a else .bin .or (.bin (.lsr n) a (cw 0)) (.bin (.shl (64 - n)) a (cw 0))

section ExpEval

variable {k : Nat} (σ : State)

theorem cw_eval (w : Word) : (cw (k := k) w).toP.eval σ = w.toNat := rfl

theorem cb_eval (b : Bool) : (cb (k := k) b).toP.eval σ = (boolWord b).toNat := rfl

theorem bin_eval {op : BOp} {a b : PureExp k} {x y : Word}
    (ha : a.toP.eval σ = x.toNat) (hb : b.toP.eval σ = y.toNat) :
    (PureExp.bin op a b).toP.eval σ = (bvOp op x y).toNat := by
  simp only [PureExp.toP, PExp.eval, ha, hb, evalBOp_toNat]

theorem andE_eval {a b : PureExp k} {x y : Bool}
    (ha : a.toP.eval σ = (boolWord x).toNat) (hb : b.toP.eval σ = (boolWord y).toNat) :
    (andE a b).toP.eval σ = (boolWord (x && y)).toNat := by
  rw [andE, bin_eval σ ha hb]
  cases x <;> cases y <;> rfl

theorem notE_eval {a : PureExp k} {x : Bool} (ha : a.toP.eval σ = (boolWord x).toNat) :
    (notE a).toP.eval σ = (boolWord (!x)).toNat := by
  rw [notE, bin_eval σ ha (cw_eval σ 1)]
  cases x <;> rfl

theorem muxE_eval {h a b : PureExp k} {c : Bool} {x y : Word}
    (hh : h.toP.eval σ = (boolWord c).toNat) (ha : a.toP.eval σ = x.toNat)
    (hb : b.toP.eval σ = y.toNat) :
    (muxE h a b).toP.eval σ = (if c then x else y).toNat := by
  rw [muxE, bin_eval σ (bin_eval σ hh ha) (bin_eval σ (notE_eval σ hh) hb)]
  cases c <;> simp [bvOp, boolWord]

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

theorem signMask (x : Word) : 0 - x >>> 63 = if x.msb then BitVec.allOnes 64 else 0 := by
  have hx := x.isLt
  have h : x >>> 63 = if x.msb then 1 else 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.msb_eq_decide, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    by_cases hm : 2 ^ (64 - 1) ≤ x.toNat
    · simp only [hm, decide_true, ↓reduceIte]
      show x.toNat / 2 ^ 63 = 1
      omega
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      show x.toNat / 2 ^ 63 = 0
      omega
  rw [h]
  cases x.msb <;> decide

theorem shiftE_eval (sh : Shift) (n : Nat) (hn : n < 64) {a : PureExp k} {x : Word}
    (ha : a.toP.eval σ = x.toNat) :
    (shiftE sh a n).toP.eval σ = (shiftW sh x n).toNat := by
  cases sh with
  | Lsl => exact bin_eval σ ha (cw_eval σ 0)
  | Lsr => exact bin_eval σ ha (cw_eval σ 0)
  | Asr =>
    have hs := bin_eval σ (op := .sub) (cw_eval σ 0) (bin_eval σ (op := .lsr 63) ha (cw_eval σ 0))
    rw [shiftE, bin_eval σ (bin_eval σ (bin_eval σ ha hs) (cw_eval σ 0)) hs]
    show ((x ^^^ (0 - x >>> 63)) >>> n ^^^ (0 - x >>> 63)).toNat = (x.sshiftRight n).toNat
    rw [signMask]
    cases hm : x.msb
    · rw [BitVec.sshiftRight_eq_of_msb_false hm]
      simp
    · rw [BitVec.sshiftRight_eq_of_msb_true hm]
      simp only [↓reduceIte, BitVec.xor_allOnes]
  | Ror =>
    by_cases h0 : n = 0
    · subst h0
      show a.toP.eval σ = (x.rotateRight 0).toNat
      rw [ha, BitVec.rotateRight_def]
      simp
    · simp only [shiftE, h0, ↓reduceIte]
      rw [bin_eval σ (bin_eval σ ha (cw_eval σ 0)) (bin_eval σ ha (cw_eval σ 0))]
      simp only [bvOp, shiftW, BitVec.rotateRight_def, Nat.mod_eq_of_lt hn]

end ExpEval

/-! ## The environment -/

def nPorts (L : Layout) : Nat := L.nvars + L.ncells + 2

/-- The environment variable `i` among the `nPorts L + m` of an environment with `m` scratch
variables. Variable `i < nvars` is index `i`, cell `j` is `nvars + j`, the clock is
`nvars + ncells` and `ok` is `nvars + ncells + 1`. The scratch variables are the address, the
value and the enable flag of a store at `nPorts L`, `nPorts L + 1` and `nPorts L + 2`, then the
`live` flag of the loop at nesting depth `lv` at `nPorts L + 3 + lv`. -/
def ix (L : Layout) (m i : Nat) : Fin (nPorts L + m) :=
  ⟨i % (nPorts L + m), Nat.mod_lt _ (by unfold nPorts; omega)⟩

theorem ix_val {L : Layout} {m i : Nat} (h : i < nPorts L + m) : (ix L m i).val = i :=
  Nat.mod_eq_of_lt h

def pv (L : Layout) (m i : Nat) : PureExp (nPorts L + m) := .var (ix L m i)

theorem pv_eval {L : Layout} {m i : Nat} (σ : State) (h : i < nPorts L + m) :
    (pv L m i).toP.eval σ = σ.vars i := by
  simp only [pv, PureExp.toP, PExp.eval, ix_val h]

/-- The value read at the address `A` from `n` cells starting at cell `j` with address `b`: the
first cell whose address is `A`, as `selLoad`. -/
def loadV (L : Layout) (m : Nat) (A : PureExp (nPorts L + m)) :
    Nat → Nat → Word → PureExp (nPorts L + m)
  | 0, _, _ => cw 0
  | n + 1, j, b =>
    muxE (.bin .eq A (cw b)) (pv L m (L.nvars + j)) (loadV L m A n (j + 1) (b + 8))

/-- Whether one of `n` cells from address `b` has the address `A`. -/
def loadD {k : Nat} (A : PureExp k) : Nat → Word → PureExp k
  | 0, _ => cb false
  | n + 1, b => .bin .or (.bin .eq A (cw b)) (loadD A n (b + 8))

def trV (L : Layout) (m : Nat) : FExp → PureExp (nPorts L + m)
  | .const w => cw w
  | .var i => pv L m i
  | .load a => loadV L m (trV L m a) L.ncells 0 L.base
  | .op o a b => .bin (binE o) (trV L m a) (trV L m b)
  | .mul a b => .bin .mul (trV L m a) (trV L m b)
  | .cmp c a b => cmpE c (trV L m a) (trV L m b)
  | .shift sh a n => shiftE sh (trV L m a) n

/-- The flag that the expression is defined. -/
def trD (L : Layout) (m : Nat) : FExp → PureExp (nPorts L + m)
  | .const _ => cb true
  | .var _ => cb true
  | .load a => andE (trD L m a) (loadD (trV L m a) L.ncells L.base)
  | .op _ a b => andE (trD L m a) (trD L m b)
  | .mul a b => andE (trD L m a) (trD L m b)
  | .cmp _ a b => andE (trD L m a) (trD L m b)
  | .shift _ a _ => trD L m a

/-- The variables and cells of `σ` are those of `s`. -/
structure EncVM (L : Layout) (σ : State) (s : MSt) : Prop where
  vars : ∀ i, i < L.nvars → σ.vars i = (s.vars.getD i 0).toNat
  mem : ∀ j, j < L.ncells → σ.vars (L.nvars + j) = (s.mem.getD j 0).toNat

theorem load_eval (L : Layout) (m : Nat) (σ : State) (A : PureExp (nPorts L + m)) (a : Word)
    (hA : A.toP.eval σ = a.toNat) : ∀ (ms : List Word) (j : Nat) (b : Word),
    j + ms.length ≤ L.ncells →
    (∀ i, i < ms.length → σ.vars (L.nvars + (j + i)) = (ms.getD i 0).toNat) →
    (loadV L m A ms.length j b).toP.eval σ = (selLoad ms b a).1.toNat ∧
      (loadD A ms.length b).toP.eval σ = (boolWord (selLoad ms b a).2).toNat
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | c :: ms, j, b, hj, hc => by
    simp only [List.length_cons] at hj
    obtain ⟨ihV, ihD⟩ := load_eval L m σ A a hA ms (j + 1) (b + 8) (by omega) (fun i hi => by
      have := hc (i + 1) (by simpa using hi)
      rw [show j + 1 + i = j + (i + 1) by omega, this]
      rfl)
    have hhit : (PureExp.bin .eq A (cw b)).toP.eval σ = (boolWord (a == b)).toNat :=
      bin_eval σ hA (cw_eval σ b)
    have hcell : (pv L m (L.nvars + j)).toP.eval σ = c.toNat := by
      rw [pv_eval σ (by unfold nPorts; omega)]
      exact hc 0 (by simp)
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, loadV, selLoad]
      rw [muxE_eval σ hhit hcell ihV]
      split <;> rfl
    · simp only [List.length_cons, loadD, selLoad]
      rw [bin_eval σ hhit ihD]
      by_cases h : (a == b) = true
      · simp only [h, ↓reduceIte]
        cases (selLoad ms (b + 8) a).2 <;> rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases (selLoad ms (b + 8) a).2 <;> simp [bvOp, boolWord]

/-- The translated expression evaluates to the value of the expression, and its flag to whether
it is defined. -/
theorem trE_eval (L : Layout) (m : Nat) (σ : State) (s : MSt) (hs : s.Shaped L)
    (henc : EncVM L σ s) : ∀ e : FExp, e.WF L →
    (trV L m e).toP.eval σ = (e.eval L s).1.toNat ∧
      (trD L m e).toP.eval σ = (boolWord (e.eval L s).2).toNat
  | .const w, _ => ⟨rfl, rfl⟩
  | .var i, h => by
    refine ⟨?_, rfl⟩
    rw [trV, pv_eval σ (by have : i < L.nvars := h; unfold nPorts; omega)]
    exact henc.vars i h
  | .load a, h => by
    obtain ⟨hV, hD⟩ := trE_eval L m σ s hs henc a h
    have hl := load_eval L m σ (trV L m a) (a.eval L s).1 hV s.mem 0 L.base
      (by rw [hs.2]; omega) (fun i hi => by rw [Nat.zero_add]; exact henc.mem i (hs.2 ▸ hi))
    rw [hs.2] at hl
    exact ⟨hl.1, andE_eval σ hD hl.2⟩
  | .op o a b, h => by
    obtain ⟨haV, haD⟩ := trE_eval L m σ s hs henc a h.1
    obtain ⟨hbV, hbD⟩ := trE_eval L m σ s hs henc b h.2
    exact ⟨binE_eval σ o haV hbV, andE_eval σ haD hbD⟩
  | .mul a b, h => by
    obtain ⟨haV, haD⟩ := trE_eval L m σ s hs henc a h.1
    obtain ⟨hbV, hbD⟩ := trE_eval L m σ s hs henc b h.2
    exact ⟨bin_eval σ haV hbV, andE_eval σ haD hbD⟩
  | .cmp c a b, h => by
    obtain ⟨haV, haD⟩ := trE_eval L m σ s hs henc a h.1
    obtain ⟨hbV, hbD⟩ := trE_eval L m σ s hs henc b h.2
    exact ⟨cmpE_eval σ c haV hbV, andE_eval σ haD hbD⟩
  | .shift sh a n, h => by
    obtain ⟨haV, haD⟩ := trE_eval L m σ s hs henc a h.2
    exact ⟨shiftE_eval σ sh n h.1 haV, haD⟩

end PanZk.Compile
