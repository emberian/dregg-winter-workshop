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

/-- `x` when the flag `h` is set and zero otherwise: `0 - h` is all ones or zero. -/
def maskE {k : Nat} (h x : PureExp k) : PureExp k := .bin .and (.bin .sub (cw 0) h) x

/-- `x` when the flag `h` is set and `y` otherwise. -/
def muxE {k : Nat} (h x y : PureExp k) : PureExp k := .bin .xor y (maskE h (.bin .xor x y))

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

theorem maskE_eval {h a : PureExp k} {c : Bool} {x : Word}
    (hh : h.toP.eval σ = (boolWord c).toNat) (ha : a.toP.eval σ = x.toNat) :
    (maskE h a).toP.eval σ = (if c then x else 0).toNat := by
  rw [maskE, bin_eval σ (bin_eval σ (cw_eval σ 0) hh) ha]
  cases c
  · simp [bvOp, boolWord]
  · show ((0 - 1) &&& x).toNat = x.toNat
    rw [show (0 : Word) - 1 = BitVec.allOnes 64 by decide, BitVec.allOnes_and]

theorem muxE_eval {h a b : PureExp k} {c : Bool} {x y : Word}
    (hh : h.toP.eval σ = (boolWord c).toNat) (ha : a.toP.eval σ = x.toNat)
    (hb : b.toP.eval σ = y.toNat) :
    (muxE h a b).toP.eval σ = (if c then x else y).toNat := by
  rw [muxE, bin_eval σ hb (maskE_eval σ hh (bin_eval σ ha hb))]
  cases c
  · simp [bvOp]
  · simp only [bvOp, ↓reduceIte]
    rw [BitVec.xor_comm x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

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

/-! ## Statements -/

/-- Loop nesting depth: the number of `live` flags the translation needs. -/
def FStmt.depth : FStmt → Nat
  | .skip | .assign _ _ | .store _ _ => 0
  | .seq a b => max a.depth b.depth
  | .ite _ t e => max t.depth e.depth
  | .while _ _ b => b.depth + 1

/-- Every loop bound is a word. A `rep` counts in a word, so a larger bound cannot be run. -/
def FStmt.BoundsWord : FStmt → Prop
  | .skip | .assign _ _ | .store _ _ => True
  | .seq a b => a.BoundsWord ∧ b.BoundsWord
  | .ite _ t e => t.BoundsWord ∧ e.BoundsWord
  | .while n _ b => n < W64 ∧ b.BoundsWord

/-- `omega` after unfolding `nPorts`. -/
macro "lomega" : tactic => `(tactic| (try simp only [nPorts] at *) <;> omega)

section Stmt

variable (L : Layout) (m : Nat)

def sset (i : Nat) (e : PureExp (nPorts L + m)) : PureStmt (nPorts L + m) := .assign (ix L m i) e

/-- A statement that changes nothing. -/
def nop : PureStmt (nPorts L + m) :=
  sset L m (L.nvars + L.ncells + 1) (pv L m (L.nvars + L.ncells + 1))

/-- `ok := ok && e`. -/
def okAnd (e : PureExp (nPorts L + m)) : PureStmt (nPorts L + m) :=
  sset L m (L.nvars + L.ncells + 1) (andE (pv L m (L.nvars + L.ncells + 1)) e)

/-- Write the value scratch to the first of `n` cells, from cell `j` with address `b`, whose
address is the address scratch, as `selStore`. The enable scratch is cleared at the first
match. -/
def storeCells : Nat → Nat → Word → PureStmt (nPorts L + m)
  | 0, _, _ => nop L m
  | n + 1, j, b =>
    .seq
      (sset L m (L.nvars + j)
        (muxE (andE (pv L m (nPorts L + 2)) (.bin .eq (pv L m (nPorts L)) (cw b)))
          (pv L m (nPorts L + 1)) (pv L m (L.nvars + j))))
      (.seq
        (sset L m (nPorts L + 2)
          (andE (pv L m (nPorts L + 2)) (notE (.bin .eq (pv L m (nPorts L)) (cw b)))))
        (storeCells n (j + 1) (b + 8)))

/-- One copy of a loop whose `live` flag is `nPorts L + 3 + lv`. A live copy tests the
condition; when it is nonzero the copy needs a nonzero clock, decrements it and runs the body,
and otherwise it clears the flag. -/
def loopBody (c : FExp) (body : PureStmt (nPorts L + m)) (lv : Nat) : PureStmt (nPorts L + m) :=
  .ite (pv L m (nPorts L + 3 + lv))
    (.seq (okAnd L m (trD L m c))
      (.ite (trV L m c)
        (.seq (okAnd L m (.bin .ne (pv L m (L.nvars + L.ncells)) (cw 0)))
          (.seq
            (sset L m (L.nvars + L.ncells) (.bin .sub (pv L m (L.nvars + L.ncells)) (cw 1)))
            body))
        (sset L m (nPorts L + 3 + lv) (cb false))))
    (nop L m)

/-- After the last copy a loop that is still live needs its condition to be zero. -/
def loopExit (c : FExp) (lv : Nat) : PureStmt (nPorts L + m) :=
  .ite (pv L m (nPorts L + 3 + lv))
    (okAnd L m (andE (trD L m c) (.bin .eq (trV L m c) (cw 0))))
    (nop L m)

/-- The translation of a statement inside `lv` loops. -/
def trS : FStmt → Nat → PureStmt (nPorts L + m)
  | .skip, _ => nop L m
  | .assign i e, _ => .seq (okAnd L m (trD L m e)) (sset L m i (trV L m e))
  | .store a v, _ =>
    .seq (sset L m (nPorts L) (trV L m a))
      (.seq (sset L m (nPorts L + 1) (trV L m v))
        (.seq (okAnd L m (andE (trD L m a) (trD L m v)))
          (.seq (sset L m (nPorts L + 2) (cb true))
            (.seq (storeCells L m L.ncells 0 L.base)
              (okAnd L m (notE (pv L m (nPorts L + 2))))))))
  | .seq a b, lv => .seq (trS a lv) (trS b lv)
  | .ite c t e, lv => .seq (okAnd L m (trD L m c)) (.ite (trV L m c) (trS t lv) (trS e lv))
  | .while n c b, lv =>
    .seq (sset L m (nPorts L + 3 + lv) (cb true))
      (.seq (.rep n (loopBody L m c (trS b (lv + 1)) lv)) (loopExit L m c lv))

/-! ### Runs of the building blocks -/

/-- `σ` holds the state `s`. -/
structure Enc (σ : State) (s : MSt) : Prop where
  vars : ∀ i, i < L.nvars → σ.vars i = (s.vars.getD i 0).toNat
  mem : ∀ j, j < L.ncells → σ.vars (L.nvars + j) = (s.mem.getD j 0).toNat
  clock : σ.vars (L.nvars + L.ncells) = s.clock.toNat
  ok : σ.vars (L.nvars + L.ncells + 1) = (boolWord s.ok).toNat

variable {L}

theorem Enc.vm {σ : State} {s : MSt} (h : Enc L σ s) : EncVM L σ s := ⟨h.vars, h.mem⟩

theorem EncVM.frame {σ σ' : State} {s : MSt} (h : EncVM L σ s)
    (hf : ∀ x, x < L.nvars + L.ncells → σ'.vars x = σ.vars x) : EncVM L σ' s :=
  ⟨fun i hi => by rw [hf i (by omega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by omega)]; exact h.mem j hj⟩

theorem Enc.updScratch {σ σ' : State} {s : MSt} (h : Enc L σ s)
    (hf : ∀ x, x < nPorts L → σ'.vars x = σ.vars x) : Enc L σ' s :=
  ⟨fun i hi => by rw [hf i (by lomega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by lomega)]; exact h.mem j hj,
    by rw [hf _ (by lomega)]; exact h.clock, by rw [hf _ (by lomega)]; exact h.ok⟩

theorem Enc.updOk {σ σ' : State} {s : MSt} (h : Enc L σ s) (b : Bool)
    (hv : σ'.vars (L.nvars + L.ncells + 1) = (boolWord b).toNat)
    (hf : ∀ x, x ≠ L.nvars + L.ncells + 1 → σ'.vars x = σ.vars x) :
    Enc L σ' { s with ok := b } :=
  ⟨fun i hi => by rw [hf i (by omega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by omega)]; exact h.mem j hj,
    by rw [hf _ (by omega)]; exact h.clock, hv⟩

theorem Enc.updClock {σ σ' : State} {s : MSt} (h : Enc L σ s) (c : Word)
    (hv : σ'.vars (L.nvars + L.ncells) = c.toNat)
    (hf : ∀ x, x ≠ L.nvars + L.ncells → σ'.vars x = σ.vars x) :
    Enc L σ' { s with clock := c } :=
  ⟨fun i hi => by rw [hf i (by omega)]; exact h.vars i hi,
    fun j hj => by rw [hf _ (by omega)]; exact h.mem j hj,
    hv, by rw [hf _ (by omega)]; exact h.ok⟩

theorem Enc.updVar {σ σ' : State} {s : MSt} (h : Enc L σ s) (hs : s.Shaped L) {i : Nat}
    (hi : i < L.nvars) (w : Word) (hv : σ'.vars i = w.toNat)
    (hf : ∀ x, x ≠ i → σ'.vars x = σ.vars x) :
    Enc L σ' { s with vars := s.vars.set i w } := by
  refine ⟨fun i' hi' => ?_, fun j hj => by rw [hf _ (by omega)]; exact h.mem j hj,
    by rw [hf _ (by omega)]; exact h.clock, by rw [hf _ (by omega)]; exact h.ok⟩
  have hl : i < s.vars.length := by rw [hs.1]; exact hi
  by_cases e : i' = i
  · subst e
    simp [hv, List.getD_eq_getElem?_getD, hl]
  · rw [hf i' e, h.vars i' hi']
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
  ∀ x, (nPorts L + 3 ≤ x ∧ x < nPorts L + 3 + lv) ∨ (nPorts L + m ≤ x ∧ x < nPorts L + m + d) →
    σ'.vars x = σ.vars x

variable {m}

theorem Keeps.refl {lv d : Nat} (σ : State) : Keeps L m lv d σ σ := fun _ _ => rfl

theorem Keeps.trans {lv d : Nat} {σ σ₁ σ₂ : State} (h₁ : Keeps L m lv d σ σ₁)
    (h₂ : Keeps L m lv d σ₁ σ₂) : Keeps L m lv d σ σ₂ :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

theorem Keeps.step {lv d : Nat} {σ σ₁ σ₂ : State} (h : Keeps L m lv d σ σ₁) {y : Nat}
    (hf : ∀ x, x ≠ y → σ₂.vars x = σ₁.vars x)
    (hy : ¬((nPorts L + 3 ≤ y ∧ y < nPorts L + 3 + lv) ∨
      (nPorts L + m ≤ y ∧ y < nPorts L + m + d))) :
    Keeps L m lv d σ σ₂ :=
  fun x hx => (hf x (by omega)).trans (h x hx)

theorem Keeps.weaken {lv d : Nat} {σ σ' : State} (h : Keeps L m (lv + 1) (d + 1) σ σ') :
    Keeps L m lv d σ σ' :=
  fun x hx => h x (by omega)

variable (L m)

theorem setVar_self (σ : State) (x : Nat) : σ.setVar x (σ.vars x) = σ := by
  cases σ
  simp only [State.setVar, State.mk.injEq, and_true]
  funext y
  split <;> simp [*]

theorem step_sset (i : Nat) (e : PureExp (nPorts L + m)) (σ : State) (d : Nat)
    (h : i < nPorts L + m) {w : Nat} (he : e.toP.eval σ = w) :
    ∃ σ', Runs ((sset L m i e).toP d) σ σ' ∧ σ'.vars i = w ∧
      ∀ x, x ≠ i → σ'.vars x = σ.vars x := by
  refine ⟨σ.setVar i w, ?_, setVar_eq _ _ _, fun x hx => setVar_ne _ _ _ _ hx⟩
  have := runs_assign i e.toP σ
  rw [he] at this
  simpa only [sset, PureStmt.toP, ix_val h] using this

theorem runs_nop (σ : State) (d : Nat) : Runs ((nop L m).toP d) σ σ := by
  have := runs_assign (L.nvars + L.ncells + 1) (pv L m (L.nvars + L.ncells + 1)).toP σ
  rw [pv_eval σ (by lomega), setVar_self] at this
  simpa only [nop, sset, PureStmt.toP, ix_val (show L.nvars + L.ncells + 1 < nPorts L + m by lomega)]
    using this

variable {L m}

theorem step_okAnd {σ : State} {s : MSt} (h : Enc L σ s) {e : PureExp (nPorts L + m)} {b : Bool}
    (he : e.toP.eval σ = (boolWord b).toNat) (d : Nat) :
    ∃ σ', Runs ((okAnd L m e).toP d) σ σ' ∧ Enc L σ' { s with ok := s.ok && b } ∧
      ∀ x, x ≠ L.nvars + L.ncells + 1 → σ'.vars x = σ.vars x := by
  obtain ⟨σ', r, hv, hf⟩ := step_sset L m (L.nvars + L.ncells + 1)
    (andE (pv L m (L.nvars + L.ncells + 1)) e) σ d (by lomega)
    (andE_eval σ ((pv_eval σ (by lomega)).trans h.ok) he)
  exact ⟨σ', r, h.updOk _ hv hf, hf⟩

theorem ne_zero_of_true {x : Nat} (h : x = (boolWord true).toNat) : x ≠ 0 := by
  rw [h]; decide

theorem storeCells_runs (d : Nat) (hm : 3 ≤ m) (a v : Word) :
    ∀ (ms : List Word) (j : Nat) (b : Word) (en : Bool) (σ : State),
    j + ms.length ≤ L.ncells →
    σ.vars (nPorts L) = a.toNat → σ.vars (nPorts L + 1) = v.toNat →
    σ.vars (nPorts L + 2) = (boolWord en).toNat →
    (∀ i, i < ms.length → σ.vars (L.nvars + (j + i)) = (ms.getD i 0).toNat) →
    ∃ σ', Runs ((storeCells L m ms.length j b).toP d) σ σ' ∧
      (∀ i, i < ms.length →
        σ'.vars (L.nvars + (j + i)) = ((selStore en ms b a v).getD i 0).toNat) ∧
      σ'.vars (nPorts L + 2) = (boolWord (en && !(selLoad ms b a).2)).toNat ∧
      ∀ x, x ≠ nPorts L + 2 → (x < L.nvars + j ∨ L.nvars + j + ms.length ≤ x) →
        σ'.vars x = σ.vars x
  | [], j, b, en, σ, _, _, _, hE, _ =>
    ⟨σ, runs_nop L m σ d, fun i hi => absurd hi (by simp), by simpa [selLoad] using hE,
      fun _ _ _ => rfl⟩
  | c :: ms, j, b, en, σ, hj, hA, hV, hE, hc => by
    simp only [List.length_cons] at hj
    have hhit : (andE (pv L m (nPorts L + 2)) (.bin .eq (pv L m (nPorts L)) (cw b))).toP.eval σ =
        (boolWord (en && a == b)).toNat :=
      andE_eval σ ((pv_eval σ (by omega)).trans hE)
        (bin_eval σ ((pv_eval σ (by omega)).trans hA) (cw_eval σ b))
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset L m (L.nvars + j) _ σ d (by lomega)
      (muxE_eval σ hhit ((pv_eval σ (by omega)).trans hV)
        ((pv_eval σ (by lomega)).trans (hc 0 (by simp))))
    have hE1 :
        (andE (pv L m (nPorts L + 2)) (notE (.bin .eq (pv L m (nPorts L)) (cw b)))).toP.eval σ1 =
          (boolWord (en && !(a == b))).toNat :=
      andE_eval σ1 ((pv_eval σ1 (by omega)).trans ((f1 _ (by lomega)).trans hE))
        (notE_eval σ1 (x := a == b) (bin_eval σ1
          ((pv_eval σ1 (by omega)).trans ((f1 _ (by lomega)).trans hA)) (cw_eval σ1 b)))
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset L m (nPorts L + 2) _ σ1 d (by omega) hE1
    obtain ⟨σ', r3, hcells, hE', hfr⟩ := storeCells_runs d hm a v ms (j + 1) (b + 8)
      (en && !(a == b)) σ2 (by omega)
      (by rw [f2 _ (by omega), f1 _ (by lomega)]; exact hA)
      (by rw [f2 _ (by omega), f1 _ (by lomega)]; exact hV) v2
      (fun i hi => by
        have := hc (i + 1) (by simpa using hi)
        rw [f2 _ (by lomega), f1 _ (by omega), show j + 1 + i = j + (i + 1) by omega, this]
        rfl)
    refine ⟨σ', runs_seq r1 (runs_seq r2 r3), fun i hi => ?_, ?_, fun x hx hr => ?_⟩
    · cases i with
      | zero =>
        rw [Nat.add_zero, hfr _ (by lomega) (Or.inl (by omega)), f2 _ (by lomega), v1]
        simp [selStore]
      | succ i =>
        have := hcells i (by simpa using hi)
        rw [show j + (i + 1) = j + 1 + i by omega, this]
        simp [selStore]
    · rw [hE']
      simp only [selLoad]
      cases en <;> cases (a == b) <;> simp
    · simp only [List.length_cons] at hr
      rw [hfr x hx (by omega), f2 x hx, f1 x (by omega)]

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

end Stmt

/-! ## The run of a translated statement -/

/-- From a state holding `s`, the translation of `p` runs to a state holding `mexec L p true s`
and leaves the flags and counters of the enclosing loops alone. -/
theorem trS_runs (L : Layout) (m : Nat) : ∀ (p : FStmt) (lv d : Nat) (σ : State) (s : MSt),
    p.WF L → p.BoundsWord → lv + p.depth + 3 ≤ m → s.Shaped L → Enc L σ s →
    ∃ σ', Runs ((trS L m p lv).toP d) σ σ' ∧ Enc L σ' (mexec L p true s) ∧ Keeps L m lv d σ σ'
  | .skip, _, d, σ, _, _, _, _, _, henc => ⟨σ, runs_nop L m σ d, henc, Keeps.refl σ⟩
  | .assign i e, lv, d, σ, s, hwf, _, hm, hs, henc => by
    obtain ⟨-, hD⟩ := trE_eval L m σ s hs henc.vm e hwf.2
    obtain ⟨σ1, r1, e1, f1⟩ := step_okAnd henc hD d
    obtain ⟨hV1, -⟩ := trE_eval L m σ1 s hs (henc.vm.frame fun x hx => f1 x (by omega)) e hwf.2
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset L m i (trV L m e) σ1 d
      (by have : i < L.nvars := hwf.1; lomega) hV1
    refine ⟨σ2, runs_seq r1 r2, ?_, ((Keeps.refl σ).step f1 (by lomega)).step f2
      (by have : i < L.nvars := hwf.1; lomega)⟩
    rw [mexec_assign]
    exact e1.updVar hs hwf.1 _ v2 f2
  | .store a v, lv, d, σ, s, hwf, _, hm, hs, henc => by
    obtain ⟨haV, -⟩ := trE_eval L m σ s hs henc.vm a hwf.1
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset L m (nPorts L) (trV L m a) σ d (by omega) haV
    have enc1 : Enc L σ1 s := henc.updScratch fun x hx => f1 x (by omega)
    obtain ⟨hvV, -⟩ := trE_eval L m σ1 s hs enc1.vm v hwf.2
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset L m (nPorts L + 1) (trV L m v) σ1 d (by omega) hvV
    have enc2 : Enc L σ2 s := enc1.updScratch fun x hx => f2 x (by omega)
    obtain ⟨-, haD⟩ := trE_eval L m σ2 s hs enc2.vm a hwf.1
    obtain ⟨-, hvD⟩ := trE_eval L m σ2 s hs enc2.vm v hwf.2
    obtain ⟨σ3, r3, enc3, f3⟩ := step_okAnd enc2 (andE_eval σ2 haD hvD) d
    obtain ⟨σ4, r4, v4, f4⟩ := step_sset L m (nPorts L + 2) (cb true) σ3 d (by omega)
      (cb_eval σ3 true)
    have enc4 := enc3.updScratch fun x hx => f4 x (by omega)
    obtain ⟨σ5, r5, hcells, hE5, f5⟩ := storeCells_runs (L := L) (m := m) d (by omega)
      (a.eval L s).1 (v.eval L s).1 s.mem 0 L.base true σ4 (by rw [hs.2]; omega)
      (by rw [f4 _ (by omega), f3 _ (by lomega), f2 _ (by omega), v1])
      (by rw [f4 _ (by omega), f3 _ (by lomega), v2]) v4
      (fun i hi => by rw [Nat.zero_add]; exact enc4.mem i (hs.2 ▸ hi))
    rw [hs.2] at r5 f5
    have enc5 : Enc L σ5
        { s with
          mem := selStore true s.mem L.base (a.eval L s).1 (v.eval L s).1
          ok := s.ok && ((a.eval L s).2 && (v.eval L s).2) } :=
      ⟨fun i hi => by rw [f5 i (by lomega) (Or.inl (by omega))]; exact enc4.vars i hi,
        fun j hj => by
          have := hcells j (hs.2 ▸ hj)
          rw [Nat.zero_add] at this
          exact this,
        by rw [f5 _ (by lomega) (Or.inr (by omega))]; exact enc4.clock,
        by rw [f5 _ (by lomega) (Or.inr (by omega))]; exact enc4.ok⟩
    obtain ⟨σ6, r6, enc6, f6⟩ := step_okAnd enc5
      (notE_eval σ5 ((pv_eval σ5 (m := m) (i := nPorts L + 2) (by omega)).trans hE5)) d
    refine ⟨σ6, runs_seq r1 (runs_seq r2 (runs_seq r3 (runs_seq r4 (runs_seq r5 r6)))), ?_,
      (((((Keeps.refl σ).step f1 (by omega)).step f2 (by omega)).step f3 (by lomega)).step f4
        (by omega)).trans fun x hx =>
        (f6 x (by lomega)).trans (f5 x (by omega) (Or.inr (by lomega)))⟩
    rw [mexec_store]
    refine enc6.congr _ rfl rfl rfl ?_
    cases s.ok <;> cases (a.eval L s).2 <;> cases (v.eval L s).2 <;>
      cases (selLoad s.mem L.base (a.eval L s).1).2 <;> rfl
  | .seq a b, lv, d, σ, s, hwf, hbw, hm, hs, henc => by
    simp only [FStmt.depth] at hm
    obtain ⟨σ1, r1, e1, k1⟩ := trS_runs L m a lv d σ s hwf.1 hbw.1 (by omega) hs henc
    obtain ⟨σ2, r2, e2, k2⟩ := trS_runs L m b lv d σ1 _ hwf.2 hbw.2 (by omega)
      (mexec_shaped L a true s hs) e1
    exact ⟨σ2, runs_seq r1 r2, e2, k1.trans k2⟩
  | .ite c t e, lv, d, σ, s, hwf, hbw, hm, hs, henc => by
    simp only [FStmt.depth] at hm
    obtain ⟨-, hD⟩ := trE_eval L m σ s hs henc.vm c hwf.1
    obtain ⟨σ1, r1, e1, f1⟩ := step_okAnd henc hD d
    obtain ⟨hV1, -⟩ := trE_eval L m σ1 s hs (henc.vm.frame fun x hx => f1 x (by omega)) c hwf.1
    have k1 : Keeps L m lv d σ σ1 := (Keeps.refl σ).step f1 (by lomega)
    by_cases hz : (c.eval L s).1 = 0
    · obtain ⟨σ2, r2, e2, k2⟩ := trS_runs L m e lv d σ1
        { s with ok := s.ok && (c.eval L s).2 } hwf.2.2 hbw.2 (by omega) hs e1
      refine ⟨σ2, runs_seq r1 (runs_ite_false (by rw [hV1, hz]; rfl) r2), ?_, k1.trans k2⟩
      rw [mexec_ite_zero L c t e s hz]
      exact e2
    · obtain ⟨σ2, r2, e2, k2⟩ := trS_runs L m t lv d σ1
        { s with ok := s.ok && (c.eval L s).2 } hwf.2.1 hbw.1 (by omega) hs e1
      refine ⟨σ2, runs_seq r1 (runs_ite_true
        (by rw [hV1]; exact fun h => hz ((toNat_eq_zero _).1 h)) r2), ?_, k1.trans k2⟩
      rw [mexec_ite_nonzero L c t e s hz]
      exact e2
  | .while n c b, lv, d, σ, s, hwf, hbw, hm, hs, henc => by
    simp only [FStmt.depth] at hm
    have hlf : nPorts L + 3 + lv < nPorts L + m := by omega
    obtain ⟨σ0, r0, v0, f0⟩ := step_sset L m (nPorts L + 3 + lv) (cb true) σ d hlf
      (cb_eval σ true)
    have enc0 : Enc L σ0 s := henc.updScratch fun x hx => f0 x (by omega)
    have k0 : Keeps L m lv d σ σ0 := (Keeps.refl σ).step f0 (by omega)
    obtain ⟨σ1, rl, ⟨en, s1, hl1, enc1, hs1, k1, hml⟩, -⟩ :=
      forN_inv (nPorts L + m + d) n ((loopBody L m c (trS L m b (lv + 1)) lv).toP (d + 1)) hbw.1
        (fun j t => ∃ (en : Bool) (sj : MSt),
          t.vars (nPorts L + 3 + lv) = (boolWord en).toNat ∧ Enc L t sj ∧ sj.Shaped L ∧
            Keeps L m lv d σ t ∧
            mloop L c (mexec L b) n true s = mloop L c (mexec L b) (n - j) en sj)
        (by
          rintro j t hj hcnt ⟨en, sj, hl, enc, hsj, kp, hml⟩
          have hn : n - j = n - (j + 1) + 1 := by omega
          have hset : ∀ (t' : State) (x : Nat), x ≠ nPorts L + m + d →
              (t'.setVar (nPorts L + m + d) (j + 1)).vars x = t'.vars x :=
            fun t' x hx => setVar_ne _ _ _ _ hx
          cases en with
          | false =>
            refine ⟨t, runs_ite_false ((pv_eval t hlf).trans hl) (runs_nop L m t (d + 1)), hcnt,
              false, sj, (hset t _ (by omega)).trans hl,
              enc.updScratch fun x hx => hset t x (by omega), hsj, kp.step (hset t) (by omega), ?_⟩
            rw [hml, mloop_disabled L c _ (mexec_disabled L b),
              mloop_disabled L c _ (mexec_disabled L b)]
          | true =>
            have hlive := ne_zero_of_true ((pv_eval t hlf).trans hl)
            obtain ⟨-, hD⟩ := trE_eval L m t sj hsj enc.vm c hwf.1
            obtain ⟨t1, r1, e1, f1⟩ := step_okAnd enc hD (d + 1)
            obtain ⟨hV1, -⟩ := trE_eval L m t1 sj hsj
              (enc.vm.frame fun x hx => f1 x (by omega)) c hwf.1
            by_cases hz : (c.eval L sj).1 = 0
            · obtain ⟨t2, r2, v2, f2⟩ := step_sset L m (nPorts L + 3 + lv) (cb false) t1 (d + 1)
                hlf (cb_eval t1 false)
              refine ⟨t2, runs_ite_true hlive
                  (runs_seq r1 (runs_ite_false (by rw [hV1, hz]; rfl) r2)),
                by rw [f2 _ (by omega), f1 _ (by lomega)]; exact hcnt,
                false, { sj with ok := sj.ok && (c.eval L sj).2 },
                (hset t2 _ (by omega)).trans v2,
                (e1.updScratch fun x hx => f2 x (by omega)).updScratch
                  fun x hx => hset t2 x (by omega),
                hsj, ((kp.step f1 (by lomega)).step f2 (by omega)).step (hset t2) (by omega), ?_⟩
              rw [hml, hn, mloop_succ_exit L c _ (mexec_disabled L b) _ sj hz,
                mloop_disabled L c _ (mexec_disabled L b)]
            · have hck : (PureExp.bin .ne (pv L m (L.nvars + L.ncells)) (cw 0)).toP.eval t1 =
                  (boolWord (sj.clock != 0)).toNat :=
                bin_eval t1 ((pv_eval t1 (by lomega)).trans e1.clock) (cw_eval t1 0)
              obtain ⟨t2, r2, e2, f2⟩ := step_okAnd e1 hck (d + 1)
              have hsub : (PureExp.bin .sub (pv L m (L.nvars + L.ncells)) (cw 1)).toP.eval t2 =
                  (sj.clock - 1).toNat :=
                bin_eval t2 ((pv_eval t2 (by lomega)).trans e2.clock) (cw_eval t2 1)
              obtain ⟨t3, r3, v3, f3⟩ := step_sset L m (L.nvars + L.ncells) _ t2 (d + 1)
                (by lomega) hsub
              have e3 := e2.updClock (sj.clock - 1) v3 f3
              obtain ⟨t4, r4, e4, k4⟩ := trS_runs L m b (lv + 1) (d + 1) t3
                { sj with
                  ok := sj.ok && (c.eval L sj).2 && (sj.clock != 0), clock := sj.clock - 1 }
                hwf.2 hbw.2 (by omega) hsj e3
              refine ⟨t4, runs_ite_true hlive (runs_seq r1 (runs_ite_true
                  (by rw [hV1]; exact fun h => hz ((toNat_eq_zero _).1 h))
                  (runs_seq r2 (runs_seq r3 r4)))),
                by rw [k4 _ (Or.inr (by omega)), f3 _ (by lomega), f2 _ (by lomega),
                  f1 _ (by lomega)]; exact hcnt,
                true, _,
                by rw [hset t4 _ (by omega), k4 _ (Or.inl (by omega)), f3 _ (by lomega),
                  f2 _ (by lomega), f1 _ (by lomega)]; exact hl,
                e4.updScratch fun x hx => hset t4 x (by omega),
                mexec_shaped L b true _ hsj,
                ((((kp.step f1 (by lomega)).step f2 (by lomega)).step f3 (by lomega)).trans
                  k4.weaken).step (hset t4) (by omega), ?_⟩
              rw [hml, hn, mloop_succ_live L c _ _ sj hz])
        σ0
        ⟨true, s, (setVar_ne _ _ _ _ (by omega)).trans v0,
          enc0.updScratch fun x hx => setVar_ne _ _ _ _ (by omega), hs,
          k0.step (fun x hx => setVar_ne _ _ _ _ hx) (by omega), rfl⟩
    rw [Nat.sub_self] at hml
    cases en with
    | false =>
      refine ⟨σ1, runs_seq r0 (runs_seq rl (runs_ite_false ((pv_eval σ1 hlf).trans hl1)
        (runs_nop L m σ1 d))), ?_, k1⟩
      show Enc L σ1 (mloop L c (mexec L b) n true s)
      rw [hml, mloop_disabled L c _ (mexec_disabled L b)]
      exact enc1
    | true =>
      obtain ⟨hV, hD⟩ := trE_eval L m σ1 s1 hs1 enc1.vm c hwf.1
      have hex : (andE (trD L m c) (.bin .eq (trV L m c) (cw 0))).toP.eval σ1 =
          (boolWord ((c.eval L s1).2 && (c.eval L s1).1 == 0)).toNat :=
        andE_eval σ1 hD (bin_eval σ1 hV (cw_eval σ1 0))
      obtain ⟨σ2, r2, e2, f2⟩ := step_okAnd enc1 hex d
      refine ⟨σ2, runs_seq r0 (runs_seq rl (runs_ite_true
        (ne_zero_of_true ((pv_eval σ1 hlf).trans hl1)) r2)), ?_, k1.step f2 (by lomega)⟩
      show Enc L σ2 (mloop L c (mexec L b) n true s)
      rw [hml, mloop_zero]
      exact e2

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

/-- The translation of `p`, with one `live` flag for each loop nesting depth. -/
def fragStmt (L : Layout) (p : FStmt) : PureStmt (nPorts L + (p.depth + 3)) :=
  trS L (p.depth + 3) p 0

/-- The region of `p` on the state ports. -/
def fragRegion (L : Layout) (p : FStmt) : Region (nPorts L) (nPorts L) :=
  wrap L (p.depth + 3) (lowerPanToRegion (fragStmt L p))

/-! ## Shape of the translation

Constants and loop counts are words and shift amounts are below `64`: `Sim.stmtOk`, which is
what `Sim.pureStmt_agrees` asks of a pure statement. -/

section Shape

open Sim

variable {k : Nat}

theorem expOk_cw (w : Word) : expOk (cw (k := k) w) := w.isLt

theorem expOk_cb (b : Bool) : expOk (cb (k := k) b) := expOk_cw _

theorem expOk_andE {a b : PureExp k} (ha : expOk a) (hb : expOk b) : expOk (andE a b) :=
  ⟨trivial, ha, hb⟩

theorem expOk_notE {a : PureExp k} (ha : expOk a) : expOk (notE a) := ⟨trivial, ha, expOk_cw 1⟩

theorem expOk_maskE {h a : PureExp k} (hh : expOk h) (ha : expOk a) : expOk (maskE h a) :=
  ⟨trivial, ⟨trivial, expOk_cw 0, hh⟩, ha⟩

theorem expOk_muxE {h a b : PureExp k} (hh : expOk h) (ha : expOk a) (hb : expOk b) :
    expOk (muxE h a b) :=
  ⟨trivial, hb, expOk_maskE hh ⟨trivial, ha, hb⟩⟩

theorem expOk_cmpE (c : Cmp) {a b : PureExp k} (ha : expOk a) (hb : expOk b) :
    expOk (cmpE c a b) := by
  cases c <;> simp [cmpE, notE, expOk, opOk, expOk_cw, ha, hb]

theorem expOk_shiftE (sh : Shift) {a : PureExp k} (n : Nat) (hn : n < 64) (ha : expOk a) :
    expOk (shiftE sh a n) := by
  cases sh with
  | Lsl => exact ⟨hn, ha, expOk_cw 0⟩
  | Lsr => exact ⟨hn, ha, expOk_cw 0⟩
  | Asr =>
    have hs : expOk (PureExp.bin .sub (cw 0) (PureExp.bin (.lsr 63) a (cw 0))) :=
      ⟨trivial, expOk_cw 0, (by decide : 63 < 64), ha, expOk_cw 0⟩
    exact ⟨trivial, ⟨hn, ⟨trivial, ha, hs⟩, expOk_cw 0⟩, hs⟩
  | Ror =>
    by_cases h0 : n = 0
    · simpa [shiftE, h0] using ha
    · simp only [shiftE, h0, ↓reduceIte]
      exact ⟨trivial, ⟨hn, ha, expOk_cw 0⟩, (by show 64 - n < 64; omega), ha, expOk_cw 0⟩

theorem expOk_loadD {A : PureExp k} (hA : expOk A) : ∀ (n : Nat) (b : Word), expOk (loadD A n b)
  | 0, _ => expOk_cb false
  | n + 1, b => ⟨trivial, ⟨trivial, hA, expOk_cw b⟩, expOk_loadD hA n (b + 8)⟩

variable (L : Layout) (m : Nat)

theorem expOk_loadV {A : PureExp (nPorts L + m)} (hA : expOk A) :
    ∀ (n j : Nat) (b : Word), expOk (loadV L m A n j b)
  | 0, _, _ => expOk_cw 0
  | n + 1, j, b =>
    expOk_muxE ⟨trivial, hA, expOk_cw b⟩ trivial (expOk_loadV hA n (j + 1) (b + 8))

theorem expOk_trV : ∀ e : FExp, e.WF L → expOk (trV L m e)
  | .const w, _ => expOk_cw w
  | .var _, _ => trivial
  | .load a, h => expOk_loadV L m (expOk_trV a h) _ _ _
  | .op o a b, h => ⟨by cases o <;> trivial, expOk_trV a h.1, expOk_trV b h.2⟩
  | .mul a b, h => ⟨trivial, expOk_trV a h.1, expOk_trV b h.2⟩
  | .cmp c a b, h => expOk_cmpE c (expOk_trV a h.1) (expOk_trV b h.2)
  | .shift sh a n, h => expOk_shiftE sh n h.1 (expOk_trV a h.2)

theorem expOk_trD : ∀ e : FExp, e.WF L → expOk (trD L m e)
  | .const _, _ => expOk_cb true
  | .var _, _ => expOk_cb true
  | .load a, h => expOk_andE (expOk_trD a h) (expOk_loadD (expOk_trV L m a h) _ _)
  | .op _ a b, h => expOk_andE (expOk_trD a h.1) (expOk_trD b h.2)
  | .mul a b, h => expOk_andE (expOk_trD a h.1) (expOk_trD b h.2)
  | .cmp _ a b, h => expOk_andE (expOk_trD a h.1) (expOk_trD b h.2)
  | .shift _ a _, h => expOk_trD a h.2

theorem stmtOk_okAnd {e : PureExp (nPorts L + m)} (he : expOk e) : stmtOk (okAnd L m e) :=
  expOk_andE trivial he

theorem stmtOk_storeCells : ∀ (n j : Nat) (b : Word), stmtOk (storeCells L m n j b)
  | 0, _, _ => trivial
  | n + 1, j, b =>
    ⟨expOk_muxE (expOk_andE trivial ⟨trivial, trivial, expOk_cw b⟩) trivial trivial,
      expOk_andE trivial (expOk_notE ⟨trivial, trivial, expOk_cw b⟩),
      stmtOk_storeCells n (j + 1) (b + 8)⟩

/-- The translation of a well-formed statement whose loop bounds are words has word constants,
word loop counts and shift amounts below `64`. -/
theorem stmtOk_trS : ∀ (p : FStmt) (lv : Nat), p.WF L → p.BoundsWord → stmtOk (trS L m p lv)
  | .skip, _, _, _ => trivial
  | .assign _ e, _, h, _ => ⟨stmtOk_okAnd L m (expOk_trD L m e h.2), expOk_trV L m e h.2⟩
  | .store a v, _, h, _ =>
    ⟨expOk_trV L m a h.1, expOk_trV L m v h.2,
      stmtOk_okAnd L m (expOk_andE (expOk_trD L m a h.1) (expOk_trD L m v h.2)), expOk_cb true,
      stmtOk_storeCells L m _ _ _, stmtOk_okAnd L m (expOk_notE trivial)⟩
  | .seq a b, lv, h, hb => ⟨stmtOk_trS a lv h.1 hb.1, stmtOk_trS b lv h.2 hb.2⟩
  | .ite c t e, lv, h, hb =>
    ⟨stmtOk_okAnd L m (expOk_trD L m c h.1), expOk_trV L m c h.1, stmtOk_trS t lv h.2.1 hb.1,
      stmtOk_trS e lv h.2.2 hb.2⟩
  | .while _ c b, lv, h, hb =>
    ⟨expOk_cb true,
      ⟨hb.1, trivial,
        ⟨stmtOk_okAnd L m (expOk_trD L m c h.1), expOk_trV L m c h.1,
          ⟨stmtOk_okAnd L m ⟨trivial, trivial, expOk_cw 0⟩, ⟨trivial, trivial, expOk_cw 1⟩,
            stmtOk_trS b (lv + 1) h.2 hb.2⟩,
          expOk_cb false⟩,
        trivial⟩,
      trivial,
      stmtOk_okAnd L m
        (expOk_andE (expOk_trD L m c h.1) ⟨trivial, expOk_trV L m c h.1, expOk_cw 0⟩),
      trivial⟩

theorem repsOk_storeCells : ∀ (n j : Nat) (b : Word), (storeCells L m n j b).repsOk
  | 0, _, _ => trivial
  | n + 1, j, b => ⟨trivial, trivial, repsOk_storeCells n (j + 1) (b + 8)⟩

/-- Every loop count of the translation is a word when every loop bound is. -/
theorem repsOk_trS : ∀ (p : FStmt) (lv : Nat), p.BoundsWord → (trS L m p lv).repsOk
  | .skip, _, _ => trivial
  | .assign _ _, _, _ => ⟨trivial, trivial⟩
  | .store _ _, _, _ =>
    ⟨trivial, trivial, trivial, trivial, repsOk_storeCells L m _ _ _, trivial⟩
  | .seq a b, lv, hb => ⟨repsOk_trS a lv hb.1, repsOk_trS b lv hb.2⟩
  | .ite _ t e, lv, hb => ⟨trivial, repsOk_trS t lv hb.1, repsOk_trS e lv hb.2⟩
  | .while _ _ b, lv, hb =>
    ⟨trivial,
      ⟨hb.1, ⟨trivial, ⟨trivial, trivial, repsOk_trS b (lv + 1) hb.2⟩, trivial⟩, trivial⟩,
      trivial, trivial⟩

end Shape

theorem fragStmt_stmtOk (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord) :
    Sim.stmtOk (fragStmt L p) :=
  stmtOk_trS L _ p 0 hwf hb

theorem fragStmt_repsOk (L : Layout) (p : FStmt) (hb : p.BoundsWord) : (fragStmt L p).repsOk :=
  repsOk_trS L _ p 0 hb

/-- **The region computes the unrolled semantics.** The loop bounds must be words: a `rep`
counts in a word, so `lowerPanToRegion_sound` asks for `repsOk`. -/
theorem fragRegion_eval (L : Layout) (p : FStmt) (s : MSt) (hs : s.Shaped L) (hwf : p.WF L)
    (hb : p.BoundsWord) :
    (fragRegion L p).eval (encode L s) = encode L (mexec L p true s) :=
  wrap_eval L _ (fragStmt L p) (fragStmt_repsOk L p hb) _ _ fun σ hσ => by
    obtain ⟨σ', r, e, -⟩ := trS_runs L (p.depth + 3) p 0 0 σ s hwf hb (by omega) hs
      ((enc_iff L σ s).2 hσ)
    exact ⟨σ', r, (enc_iff L σ' _).1 e⟩

/-! ## Tooth -/

def regionToothLayout : Layout := ⟨1, 0, 0⟩

/-- `x0 := x0 < 0`, a signed comparison. -/
def signedLess : FStmt := .assign 0 (.cmp .Less (.var 0) (.const 0))

/-- The translation of `signedLess` with the comparison `c` in place of the signed one. -/
def signedLessWith (c : Cmp) : PureStmt (nPorts regionToothLayout + 3) :=
  .seq (okAnd regionToothLayout 3 (andE (cb true) (cb true)))
    (sset regionToothLayout 3 0 (cmpE c (pv regionToothLayout 3 0) (cw 0)))

/-- Translating the signed `Less` as the unsigned `Lower` is not `mexec`: from `x0 = -1` the
statement leaves `x0 = 1`, and the region of the unsigned comparison leaves `0`. -/
#tooth tooth_signed_less_as_unsigned :
    fragStmt regionToothLayout signedLess = signedLessWith .Less ∧
    (wrap regionToothLayout 3 (lowerPanToRegion (signedLessWith .Lower))).eval
        (encode regionToothLayout ⟨[-1], [], 0, true⟩) ≠
      encode regionToothLayout (mexec regionToothLayout signedLess true ⟨[-1], [], 0, true⟩) :=
  ⟨rfl, fun h => by
    have := congrFun h ⟨0, by decide⟩
    revert this
    decide⟩

end PanZk.Compile
