import Dsig.Piop.Core
import Dsig.Category.HypergraphOptic
import Dsig.Tactics.StdAxioms

/-! # A Pancake fragment and open regions, each lowered to the other

Words are `Nat`s below `W64 = 2^64` with panLang's wrapping operations. The fragment of CakeML's
Pancake (`PExp`, `PStmt`, evaluated with fuel by `evalPan`) and the regions `Region a b`, typed by
their port counts, are those of `crates/dsig-hypergraph/src/pancake_catena_weld.rs`.

* Arithmetic modulo `P = 2^61 - 2^54 + 1` in panLang operations: `red64_eq`, `fpAdd_eq` and the
  21-step radix-8 multiplier `fpMul_eq`, with the same for their programs (`red64Stmt_spec`,
  `fpAddStmt_spec`, `fpMulStmt_spec`). `forN_inv` is the rule for counted loops.
* `lowerPanToRegion_sound`: a program of assignments, conditionals and counted loops over `k`
  variables leaves the values its region computes.
* `emitRegionToPan_sound`: the program emitted for a region over memory cells writes the region's
  outputs.
* On the fragment `TReg` over `Fp61`, reverse-mode differentiation is the transpose of the derivative
  (`TReg.vjp_adjoint`), and `TReg.toRegion_eval` ties it to word regions.
* `URegion` is the untyped form the Rust builds. `checkShape_sound`: an accepted term runs without a
  port error. `Region.toU_run`: the untyped form of a region runs to the region's value.
-/
namespace Dsig.Compiler.PanCatenaWeld

open Dsig.Piop
open Dsig.Category
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Words, panLang binary operations and the prime -/


/-- `2^64`. -/
def W64 : Nat := 18446744073709551616
/-- The prime `p61 = 2^61 - 2^54 + 1`. -/
def P : Nat := 2287828610704211969

theorem W64_eq : W64 = 2 ^ 64 := by decide
theorem P_eq : P = 2 ^ 61 - 2 ^ 54 + 1 := by decide
theorem P_eq_p61 : P = p61 := rfl

/-- Word operations: `asm$binop`, `ast$shift` and `cmp` of panLang, with unsigned division and remainder. -/
inductive BOp where
  | add | sub | mul | div | rem | and | or | xor
  | shl (k : Nat) | lsr (k : Nat) | asr (k : Nat)
  | ltu | notLower | eq | ne
  deriving DecidableEq, Repr

/-- Alias for `BOp.shl` matching `PShift.lsl`. -/
abbrev BOp.lsl : Nat → BOp := BOp.shl

/-- Wrapping 64-bit semantics. A comparison returns 1 or 0; a shift ignores its second operand; `asr`
extends bit 63. Division by 0 gives `W64 - 1` and the remainder `a % W64`, as `WeldRegion.udiv` and
`urem` and the Rust `udivrem` do. -/
def evalBOp : BOp → Nat → Nat → Nat
  | .add, a, b => (a + b) % W64
  | .sub, a, b => (a % W64 + (W64 - b % W64)) % W64
  | .mul, a, b => (a * b) % W64
  | .div, a, b => if b % W64 = 0 then W64 - 1 else (a % W64) / (b % W64)
  | .rem, a, b => if b % W64 = 0 then a % W64 else (a % W64) % (b % W64)
  | .and, a, b => (a &&& b) % W64
  | .or, a, b => (a ||| b) % W64
  | .xor, a, b => (a ^^^ b) % W64
  | .shl k, a, _ => (a * 2 ^ k) % W64
  | .lsr k, a, _ => (a % W64) / 2 ^ k
  | .asr k, a, _ =>
    let x := a % W64
    if x < 9223372036854775808 then x / 2 ^ k else x / 2 ^ k + (W64 - 2 ^ (64 - k))
  | .ltu, a, b => if a % W64 < b % W64 then 1 else 0
  | .notLower, a, b => if b % W64 ≤ a % W64 then 1 else 0
  | .eq, a, b => if a % W64 = b % W64 then 1 else 0
  | .ne, a, b => if a % W64 = b % W64 then 0 else 1

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-- `omega` after unfolding the two numeric constants. -/
macro "womega" : tactic => `(tactic| (try simp only [W64, P] at *) <;> omega)

theorem asr_neg_lt (x k : Nat) (hx : x < W64) : x / 2 ^ k + (W64 - 2 ^ (64 - k)) < W64 := by
  by_cases hk : 64 ≤ k
  · have hsub : 64 - k = 0 := by omega
    have hpow : W64 ≤ 2 ^ k := by
      rw [W64_eq]
      exact Nat.pow_le_pow_right (by decide) hk
    have hdiv : x / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)
    rw [hsub, hdiv]
    simp only [Nat.pow_zero, Nat.zero_add]
    womega
  · have hlt : k < 64 := by omega
    have hW : W64 = 2 ^ (64 - k) * 2 ^ k := by
      rw [W64_eq, ← Nat.pow_add, show 64 - k + k = 64 by omega]
    have hdiv : x / 2 ^ k < 2 ^ (64 - k) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      exact hW ▸ hx
    have hle : 2 ^ (64 - k) ≤ W64 := by
      rw [W64_eq]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem evalBOp_lt (op : BOp) (a b : Nat) : evalBOp op a b < W64 := by
  cases op <;> simp only [evalBOp] <;> (try split) <;>
    first
    | exact Nat.mod_lt _ (by decide)
    | decide
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
    | exact asr_neg_lt _ _ (Nat.mod_lt _ (by decide))

/-! ## 2. The Pancake fragment -/


/-- Variables and memory, both total. -/
structure State where
  vars : Nat → Nat
  mem : Nat → Nat

def State.setVar (s : State) (x : Nat) (v : Nat) : State :=
  { s with vars := fun y => if y = x then v else s.vars y }

def State.store (s : State) (a : Nat) (v : Nat) : State :=
  { s with mem := fun b => if b = a then v else s.mem b }

@[simp] theorem setVar_eq (s : State) (x : Nat) (v : Nat) : (s.setVar x v).vars x = v := by
  simp [State.setVar]
theorem setVar_ne (s : State) (x y : Nat) (v : Nat) (h : y ≠ x) : (s.setVar x v).vars y = s.vars y := by
  simp [State.setVar, h]
@[simp] theorem setVar_mem (s : State) (x : Nat) (v : Nat) : (s.setVar x v).mem = s.mem := rfl
@[simp] theorem store_vars (s : State) (a : Nat) (v : Nat) : (s.store a v).vars = s.vars := rfl
@[simp] theorem store_eq (s : State) (a : Nat) (v : Nat) : (s.store a v).mem a = v := by
  simp [State.store]
theorem store_ne (s : State) (a b : Nat) (v : Nat) (h : b ≠ a) : (s.store a v).mem b = s.mem b := by
  simp [State.store, h]

/-- Expressions; `load` reads the cell at an address. -/
inductive PExp where
  | const (n : Nat)
  | var (x : Nat)
  | bin (op : BOp) (a b : PExp)
  | load (addr : PExp)
  deriving Repr

def PExp.eval (s : State) : PExp → Nat
  | .const n => n
  | .var x => s.vars x
  | .bin op a b => evalBOp op (a.eval s) (b.eval s)
  | .load a => s.mem (a.eval s)

/-- `base + var i`, an address computed in Pancake. -/
def PExp.addr (base : Nat) (i : Nat) : PExp := .bin .add (.const base) (.var i)

/-- Statements. -/
inductive PStmt where
  | skip
  | assign (x : Nat) (e : PExp)
  | store (addr val : PExp)
  | seq (a b : PStmt)
  | ite (c : PExp) (t e : PStmt)
  | while (c : PExp) (body : PStmt)
  deriving Repr

/-- Evaluation with fuel, one unit per constructor; `none` when it runs out. `ite` and `while` test for a
nonzero condition, as `panSem` does. -/
def evalPan : Nat → PStmt → State → Option State
  | 0, _, _ => none
  | _ + 1, .skip, s => some s
  | _ + 1, .assign x e, s => some (s.setVar x (e.eval s))
  | _ + 1, .store a v, s => some (s.store (a.eval s) (v.eval s))
  | f + 1, .seq a b, s =>
    match evalPan f a s with
    | some s' => evalPan f b s'
    | none => none
  | f + 1, .ite c t e, s => if c.eval s ≠ 0 then evalPan f t s else evalPan f e s
  | f + 1, .while c b, s =>
    if c.eval s ≠ 0 then
      match evalPan f b s with
      | some s' => evalPan f (.while c b) s'
      | none => none
    else some s

theorem evalPan_mono : ∀ (f : Nat) (st : PStmt) (s s' : State),
    evalPan f st s = some s' → evalPan (f + 1) st s = some s'
  | 0, _, _, _, h => by simp [evalPan] at h
  | f + 1, st, s, s', h => by
    cases st with
    | skip => simpa [evalPan] using h
    | assign x e => simpa [evalPan] using h
    | store a v => simpa [evalPan] using h
    | seq a b =>
      simp only [evalPan] at h ⊢
      cases ha : evalPan f a s with
      | none => simp [ha] at h
      | some s1 =>
        rw [ha] at h
        rw [evalPan_mono f a s s1 ha]
        exact evalPan_mono f b s1 s' h
    | ite c t e =>
      simp only [evalPan] at h ⊢
      split
      · rename_i hc; rw [ite_t hc] at h; exact evalPan_mono f t s s' h
      · rename_i hc; rw [ite_f hc] at h; exact evalPan_mono f e s s' h
    | «while» c b =>
      simp only [evalPan] at h ⊢
      split
      · rename_i hc
        rw [ite_t hc] at h
        cases hb : evalPan f b s with
        | none => simp [hb] at h
        | some s1 =>
          rw [hb] at h
          rw [evalPan_mono f b s s1 hb]
          exact evalPan_mono f _ s1 s' h
      · rename_i hc; rw [ite_f hc] at h; exact h

theorem evalPan_mono_le {f g : Nat} (hfg : f ≤ g) {st : PStmt} {s s' : State}
    (h : evalPan f st s = some s') : evalPan g st s = some s' := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact evalPan_mono _ _ _ _ ih

/-- `st` takes `s` to `s'` on some fuel (hence on all larger fuel, `evalPan_mono_le`). -/
def Runs (st : PStmt) (s s' : State) : Prop := ∃ f, evalPan f st s = some s'

theorem Runs.det {st : PStmt} {s s₁ s₂ : State} (h₁ : Runs st s s₁) (h₂ : Runs st s s₂) : s₁ = s₂ := by
  obtain ⟨f₁, h₁⟩ := h₁
  obtain ⟨f₂, h₂⟩ := h₂
  have a := evalPan_mono_le (Nat.le_max_left f₁ f₂) h₁
  have b := evalPan_mono_le (Nat.le_max_right f₁ f₂) h₂
  rw [a] at b; exact Option.some.inj b

theorem runs_skip (s : State) : Runs .skip s s := ⟨1, rfl⟩
theorem runs_assign (x : Nat) (e : PExp) (s : State) : Runs (.assign x e) s (s.setVar x (e.eval s)) := ⟨1, rfl⟩
theorem runs_store (a v : PExp) (s : State) : Runs (.store a v) s (s.store (a.eval s) (v.eval s)) := ⟨1, rfl⟩

theorem runs_seq {a b : PStmt} {s s1 s2 : State} (ha : Runs a s s1) (hb : Runs b s1 s2) :
    Runs (.seq a b) s s2 := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨max f g + 1, ?_⟩
  simp only [evalPan]
  rw [evalPan_mono_le (Nat.le_max_left f g) hf]
  exact evalPan_mono_le (Nat.le_max_right f g) hg

theorem runs_ite_true {c : PExp} {t e : PStmt} {s s' : State} (hc : c.eval s ≠ 0) (ht : Runs t s s') :
    Runs (.ite c t e) s s' := by
  obtain ⟨f, hf⟩ := ht
  exact ⟨f + 1, by simp only [evalPan]; rw [ite_t hc]; exact hf⟩

theorem runs_ite_false {c : PExp} {t e : PStmt} {s s' : State} (hc : c.eval s = 0) (he : Runs e s s') :
    Runs (.ite c t e) s s' := by
  obtain ⟨f, hf⟩ := he
  exact ⟨f + 1, by simp only [evalPan]; rw [ite_f (by simpa using hc)]; exact hf⟩

theorem runs_while_false {c : PExp} {b : PStmt} {s : State} (hc : c.eval s = 0) :
    Runs (.while c b) s s :=
  ⟨1, by simp only [evalPan]; rw [ite_f (by simpa using hc)]⟩

theorem runs_while_step {c : PExp} {b : PStmt} {s s1 s2 : State} (hc : c.eval s ≠ 0)
    (hb : Runs b s s1) (hw : Runs (.while c b) s1 s2) : Runs (.while c b) s s2 := by
  obtain ⟨f, hf⟩ := hb
  obtain ⟨g, hg⟩ := hw
  refine ⟨max f g + 1, ?_⟩
  simp only [evalPan]
  rw [ite_t hc, evalPan_mono_le (Nat.le_max_left f g) hf]
  exact evalPan_mono_le (Nat.le_max_right f g) hg

/-- Right-nested sequence of statements. -/
def seqList : List PStmt → PStmt
  | [] => .skip
  | st :: rest => .seq st (seqList rest)

/-- `i = 0; while i <+ n { body; i = i + 1 }`. -/
def forN (i : Nat) (n : Nat) (body : PStmt) : PStmt :=
  .seq (.assign i (.const 0))
    (.while (.bin .ltu (.var i) (.const n)) (.seq body (.assign i (.bin .add (.var i) (.const 1)))))

/-- If `Inv k` holds at the head of iteration `k`, with the counter at `k`, and the body preserves it and
the counter, then after the loop `Inv n` holds and the counter is `n`. -/
theorem forN_inv (i : Nat) (n : Nat) (body : PStmt) (hn : n < W64) (Inv : Nat → State → Prop)
    (step : ∀ k t, k < n → t.vars i = k → Inv k t →
      ∃ t', Runs body t t' ∧ t'.vars i = k ∧ Inv (k + 1) (t'.setVar i (k + 1)))
    (s : State) (h0 : Inv 0 (s.setVar i 0)) :
    ∃ s', Runs (forN i n body) s s' ∧ Inv n s' ∧ s'.vars i = n := by
  have loop : ∀ d k t, k + d = n → t.vars i = k → Inv k t →
      ∃ s', Runs (.while (.bin .ltu (.var i) (.const n))
        (.seq body (.assign i (.bin .add (.var i) (.const 1))))) t s' ∧ Inv n s' ∧ s'.vars i = n := by
    intro d
    induction d with
    | zero =>
      intro k t hk hi hinv
      refine ⟨t, runs_while_false ?_, ?_, ?_⟩
      · simp only [PExp.eval, evalBOp, hi]; rw [ite_f]; womega
      · have : k = n := by omega
        subst this; exact hinv
      · omega
    | succ d ih =>
      intro k t hk hi hinv
      obtain ⟨t', hb, hti, hinv'⟩ := step k t (by omega) hi hinv
      have hinc : (PExp.bin .add (.var i) (.const 1)).eval t' = k + 1 := by
        simp only [PExp.eval, evalBOp, hti]
        womega
      obtain ⟨s', hr, hs'⟩ := ih (k + 1) (t'.setVar i (k + 1)) (by omega) (by simp) hinv'
      refine ⟨s', runs_while_step ?_ (runs_seq hb ?_) hr, hs'⟩
      · simp only [PExp.eval, evalBOp, hi]; rw [ite_t]; · decide
        womega
      · have := runs_assign i (.bin .add (.var i) (.const 1)) t'
        rw [hinc] at this; exact this
  obtain ⟨s', hr, hs⟩ := loop n 0 (s.setVar i 0) (by omega) (by simp) h0
  exact ⟨s', runs_seq (runs_assign i (.const 0) s) (by simpa [PExp.eval] using hr), hs⟩

/-- `F` applied `n` times. -/
def iterate {α : Type} (F : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iterate F n (F a)

theorem iterate_succ' {α : Type} (F : α → α) : ∀ (n : Nat) (a : α), iterate F (n + 1) a = F (iterate F n a)
  | 0, _ => rfl
  | n + 1, a => by
    show iterate F (n + 1) (F a) = F (iterate F (n + 1) a)
    rw [iterate_succ' F n (F a)]; rfl

theorem iterate_add {α : Type} (F : α → α) : ∀ (n m : Nat) (a : α),
    iterate F (n + m) a = iterate F m (iterate F n a)
  | n, 0, a => rfl
  | n, m + 1, a => by
    rw [← Nat.add_assoc, iterate_succ', iterate_succ', iterate_add F n m a]

/-- If the body applies `F` to a view of the state that does not see the counter, the loop applies it `n`
times. -/
theorem forN_iterate {α : Type} (i : Nat) (n : Nat) (body : PStmt) (hn : n < W64)
    (view : State → α) (F : α → α)
    (hview : ∀ t x v, x = i → view (t.setVar x v) = view t)
    (hbody : ∀ t, ∃ t', Runs body t t' ∧ t'.vars i = t.vars i ∧ view t' = F (view t))
    (s : State) :
    ∃ s', Runs (forN i n body) s s' ∧ view s' = iterate F n (view s) ∧ s'.vars i = n := by
  obtain ⟨s', hr, hinv, hi⟩ := forN_inv i n body hn (fun k t => view t = iterate F k (view s))
    (by
      intro k t _ hti hinv
      obtain ⟨t', hb, hi', hv⟩ := hbody t
      refine ⟨t', hb, by rw [hi', hti], ?_⟩
      rw [hview _ _ _ rfl, hv, hinv, iterate_succ'])
    s (by rw [hview _ _ _ rfl]; rfl)
  exact ⟨s', hr, hinv, hi⟩

/-! ## 3. Prime-field helpers in panLang arithmetic -/

/-- Reduction of a 64-bit word modulo `P` using `2^61 ≡ 2^54 - 1 (mod P)`:
`q = x >>> 61; r = x - (q << 61); y = r + (q << 54) - q; if y >=+ P then y - P else y`. -/
def red64 (x : Nat) : Nat :=
  let q := x / 2305843009213693952
  let r := x - q * 2305843009213693952
  let y := r + q * 18014398509481984 - q
  if P ≤ y then y - P else y

theorem red64_eq (x : Nat) (hx : x < W64) : red64 x = x % P := by
  unfold red64; simp only []; split <;> womega

/-- `s = a + b; if s >=+ P then s - P`. -/
def fpAdd (a b : Nat) : Nat := if P ≤ a + b then a + b - P else a + b

theorem fpAdd_eq (a b : Nat) (ha : a < P) (hb : b < P) : fpAdd a b = (a + b) % P := by
  unfold fpAdd; split <;> womega

/-- One radix-8 Horner step on `(acc, bb)`:
`c = bb >>> 61; bb = bb << 3; acc = red64(acc * 8); acc = red64(acc + a * c)`. -/
def fpMulStep (a : Nat) (st : Nat × Nat) : Nat × Nat :=
  (red64 (red64 (st.1 * 8) + a * (st.2 / 2305843009213693952)), (st.2 * 8) % W64)

/-- `acc = 0; bb = b << 1;` then 21 steps (the 63 bits below the top bit of `b << 1`). -/
def fpMul (a b : Nat) : Nat := (iterate (fpMulStep a) 21 (0, (b * 2) % W64)).1

theorem digit_lemma (k : Nat) (hk : k ≤ 20) (b : Nat) :
    ((b * 2 * 8 ^ k) % W64) / 2305843009213693952 = (b / 8 ^ (20 - k)) % 8 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨
      k = 19 ∨ k = 20 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (simp only [Nat.reduceSub, Nat.reducePow, W64]; omega)

theorem mod_mul_mod' (x c m : Nat) : (x % m * c) % m = (x * c) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem fpMul_invariant (a b : Nat) (ha : a < P) (hb : b < P) :
    ∀ k, k ≤ 21 → iterate (fpMulStep a) k (0, (b * 2) % W64) =
      ((a * (b / 8 ^ (21 - k))) % P, (b * 2 * 8 ^ k) % W64)
  | 0, _ => by
    have h0 : b / 8 ^ 21 = 0 := Nat.div_eq_of_lt (by womega)
    simp [iterate, h0]
  | k + 1, hk => by
    rw [iterate_succ', fpMul_invariant a b ha hb k (by omega)]
    simp only [fpMulStep, Prod.mk.injEq]
    have hacc : a * (b / 8 ^ (21 - k)) % P < P := Nat.mod_lt _ (by decide)
    have hc : b * 2 * 8 ^ k % W64 / 2305843009213693952 = (b / 8 ^ (20 - k)) % 8 :=
      digit_lemma k (by omega) b
    have hc8 : (b / 8 ^ (20 - k)) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hac : a * ((b / 8 ^ (20 - k)) % 8) ≤ a * 7 := Nat.mul_le_mul_left _ (by omega)
    refine ⟨?_, ?_⟩
    · rw [hc, red64_eq (a * (b / 8 ^ (21 - k)) % P * 8) (by womega)]
      have h1 : a * (b / 8 ^ (21 - k)) % P * 8 % P < P := Nat.mod_lt _ (by decide)
      rw [red64_eq _ (by womega), Nat.mod_add_mod, Nat.add_mod, mod_mul_mod', ← Nat.add_mod]
      have hsplit : b / 8 ^ (20 - k) = b / 8 ^ (21 - (k + 1)) := by
        congr 2; omega
      rw [← hsplit]
      have hdm := Nat.div_add_mod (b / 8 ^ (20 - k)) 8
      have hdd : b / 8 ^ (20 - k) / 8 = b / 8 ^ (21 - k) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        congr 2; omega
      rw [hdd] at hdm
      conv => rhs; rw [← hdm]
      rw [Nat.mul_add, Nat.mul_comm 8 (b / 8 ^ (21 - k)), Nat.mul_assoc]
    · rw [mod_mul_mod', Nat.pow_succ, Nat.mul_assoc (b * 2)]

theorem fpMul_eq (a b : Nat) (ha : a < P) (hb : b < P) : fpMul a b = (a * b) % P := by
  unfold fpMul
  rw [fpMul_invariant a b ha hb 21 (by omega)]
  simp

/-! ### The helpers as `PStmt`s -/

/-- Evaluate variable reads through `setVar`s, discharging disequalities of variable ids. -/
macro "vsimp" : tactic =>
  `(tactic| simp (disch := omega) only [PExp.eval, PExp.addr, evalBOp, setVar_eq, setVar_ne, setVar_mem, store_vars, Nat.reducePow])

/-- `dst = src % P`, with three scratch variables from `base`. -/
def red64Stmt (base dst src : Nat) : PStmt :=
  .seq (.assign base (.bin (.lsr 61) (.var src) (.const 0)))
  (.seq (.assign (base + 1) (.bin .sub (.var src) (.bin (.shl 61) (.var base) (.const 0))))
  (.seq (.assign (base + 2) (.bin .sub (.bin .add (.var (base + 1)) (.bin (.shl 54) (.var base) (.const 0)))
      (.var base)))
  (.ite (.bin .ltu (.var (base + 2)) (.const P)) (.assign dst (.var (base + 2)))
      (.assign dst (.bin .sub (.var (base + 2)) (.const P))))))

/-- Frame: `s'` agrees with `s` on every variable outside `dst` and the scratch block
`[base, base + w)`, and on all of memory. -/
def Frame (base w dst : Nat) (s s' : State) : Prop :=
  s'.mem = s.mem ∧ ∀ v, v ≠ dst → (v < base ∨ base + w ≤ v) → s'.vars v = s.vars v

theorem red64Stmt_spec (base dst src : Nat) (s : State) (hs : s.vars src < W64)
    (hsrc : src < base ∨ base + 3 ≤ src) :
    ∃ s', Runs (red64Stmt base dst src) s s' ∧ s'.vars dst = s.vars src % P ∧ Frame base 3 dst s s' := by
  have hx := hs
  by_cases hY : s.vars src - s.vars src / 2305843009213693952 * 2305843009213693952 +
      s.vars src / 2305843009213693952 * 18014398509481984 - s.vars src / 2305843009213693952 < P
  · refine ⟨_, runs_seq (runs_assign _ _ _) (runs_seq (runs_assign _ _ _) (runs_seq (runs_assign _ _ _)
      (runs_ite_true ?_ (runs_assign _ _ _)))), ?_, ⟨rfl, fun v h1 h2 => ?_⟩⟩
    · vsimp; split <;> womega
    · vsimp; womega
    · vsimp
  · refine ⟨_, runs_seq (runs_assign _ _ _) (runs_seq (runs_assign _ _ _) (runs_seq (runs_assign _ _ _)
      (runs_ite_false ?_ (runs_assign _ _ _)))), ?_, ⟨rfl, fun v h1 h2 => ?_⟩⟩
    · vsimp; split <;> womega
    · vsimp; womega
    · vsimp

/-! ### Rules that execute one statement and continue -/

theorem cps_skip {Q : State → Prop} {s : State} (h : Q s) : ∃ s', Runs .skip s s' ∧ Q s' :=
  ⟨s, runs_skip s, h⟩

theorem cps_gen {a rest : PStmt} {Q : State → Prop} {s s1 : State} (ha : Runs a s s1)
    (h : ∃ s', Runs rest s1 s' ∧ Q s') : ∃ s', Runs (.seq a rest) s s' ∧ Q s' := by
  obtain ⟨s', hr, hq⟩ := h
  exact ⟨s', runs_seq ha hr, hq⟩

theorem cps_assign {x : Nat} {e : PExp} {rest : PStmt} {Q : State → Prop} {s : State}
    (h : ∃ s', Runs rest (s.setVar x (e.eval s)) s' ∧ Q s') :
    ∃ s', Runs (.seq (.assign x e) rest) s s' ∧ Q s' :=
  cps_gen (runs_assign x e s) h

theorem cps_store {a v : PExp} {rest : PStmt} {Q : State → Prop} {s : State}
    (h : ∃ s', Runs rest (s.store (a.eval s) (v.eval s)) s' ∧ Q s') :
    ∃ s', Runs (.seq (.store a v) rest) s s' ∧ Q s' :=
  cps_gen (runs_store a v s) h

theorem cps_red64 (base dst src : Nat) {rest : PStmt} {Q : State → Prop} {s : State}
    (hs : s.vars src < W64) (hsrc : src < base ∨ base + 3 ≤ src)
    (k : ∀ s1, s1.vars dst = s.vars src % P → Frame base 3 dst s s1 → ∃ s', Runs rest s1 s' ∧ Q s') :
    ∃ s', Runs (.seq (red64Stmt base dst src) rest) s s' ∧ Q s' := by
  obtain ⟨s1, r1, v1, f1⟩ := red64Stmt_spec base dst src s hs hsrc
  exact cps_gen r1 (k s1 v1 f1)

/-- `base = a + b; if base <+ P { dst = base } else { dst = base - P }`. -/
def fpAddStmt (base dst a b : Nat) : PStmt :=
  .seq (.assign base (.bin .add (.var a) (.var b)))
    (.ite (.bin .ltu (.var base) (.const P)) (.assign dst (.var base))
      (.assign dst (.bin .sub (.var base) (.const P))))

theorem fpAddStmt_spec (base dst a b : Nat) (s : State) (ha : s.vars a < P) (hb : s.vars b < P) :
    ∃ s', Runs (fpAddStmt base dst a b) s s' ∧ s'.vars dst = (s.vars a + s.vars b) % P ∧
      Frame base 1 dst s s' := by
  by_cases hY : s.vars a + s.vars b < P
  · refine ⟨_, runs_seq (runs_assign _ _ _) (runs_ite_true ?_ (runs_assign _ _ _)), ?_,
      ⟨rfl, fun v h1 h2 => ?_⟩⟩
    · vsimp; split <;> womega
    · vsimp; womega
    · vsimp
  · refine ⟨_, runs_seq (runs_assign _ _ _) (runs_ite_false ?_ (runs_assign _ _ _)), ?_,
      ⟨rfl, fun v h1 h2 => ?_⟩⟩
    · vsimp; split <;> womega
    · vsimp; womega
    · vsimp

theorem cps_fpAdd (base dst a b : Nat) {rest : PStmt} {Q : State → Prop} {s : State}
    (ha : s.vars a < P) (hb : s.vars b < P)
    (k : ∀ s1, s1.vars dst = (s.vars a + s.vars b) % P → Frame base 1 dst s s1 →
      ∃ s', Runs rest s1 s' ∧ Q s') :
    ∃ s', Runs (.seq (fpAddStmt base dst a b) rest) s s' ∧ Q s' := by
  obtain ⟨s1, r1, v1, f1⟩ := fpAddStmt_spec base dst a b s ha hb
  exact cps_gen r1 (k s1 v1 f1)

/-- Body of the `fpMul` loop; scratch `base + 0 .. base + 8`
(`a, bb, acc, c, counter, tmp, red64 × 3`). -/
def fpMulBody (base : Nat) : PStmt :=
  .seq (.assign (base + 3) (.bin (.lsr 61) (.var (base + 1)) (.const 0)))
  (.seq (.assign (base + 1) (.bin (.shl 3) (.var (base + 1)) (.const 0)))
  (.seq (.assign (base + 5) (.bin .mul (.var (base + 2)) (.const 8)))
  (.seq (red64Stmt (base + 6) (base + 2) (base + 5))
  (.seq (.assign (base + 5) (.bin .add (.var (base + 2)) (.bin .mul (.var base) (.var (base + 3)))))
  (.seq (red64Stmt (base + 6) (base + 2) (base + 5)) .skip)))))

/-- `dst = a * b % P`, with nine scratch variables from `base`. -/
def fpMulStmt (base dst a b : Nat) : PStmt :=
  .seq (.assign base (.var a))
  (.seq (.assign (base + 1) (.bin (.shl 1) (.var b) (.const 0)))
  (.seq (.assign (base + 2) (.const 0))
  (.seq (forN (base + 4) 21 (fpMulBody base))
  (.assign dst (.var (base + 2))))))

theorem fpMulBody_spec (base va A B : Nat) (t : State) (h0 : t.vars base = va)
    (h1 : t.vars (base + 1) = B) (h2 : t.vars (base + 2) = A) (hva : va < P) (hA : A < P) (hB : B < W64) :
    ∃ t', Runs (fpMulBody base) t t' ∧
      (t'.vars (base + 2) = (fpMulStep va (A, B)).1 ∧ t'.vars (base + 1) = (fpMulStep va (A, B)).2 ∧
      t'.mem = t.mem ∧ ∀ v, (v < base + 1 ∨ v = base + 4 ∨ base + 9 ≤ v) → t'.vars v = t.vars v) := by
  unfold fpMulBody
  apply cps_assign; apply cps_assign; apply cps_assign
  refine cps_red64 _ _ _ (by vsimp; womega) (by omega) (fun t4 hv4 hf4 => ?_)
  apply cps_assign
  have e0 : t4.vars base = va := by rw [hf4.2 base (by omega) (by omega)]; vsimp; exact h0
  have e3 : t4.vars (base + 3) = B / 2305843009213693952 := by
    rw [hf4.2 (base + 3) (by omega) (by omega)]; vsimp; rw [h1]; womega
  have e2 : t4.vars (base + 2) = A * 8 % P := by
    rw [hv4]; vsimp; rw [h2, Nat.mod_eq_of_lt (show A * 8 < W64 by womega)]
  have e1 : t4.vars (base + 1) = B * 8 % W64 := by
    rw [hf4.2 (base + 1) (by omega) (by omega)]; vsimp; rw [h1]; all_goals womega
  have hc : B / 2305843009213693952 < 8 := by womega
  have hac : va * (B / 2305843009213693952) ≤ va * 7 := Nat.mul_le_mul_left _ (by omega)
  have hA8 : A * 8 % P < P := Nat.mod_lt _ (by decide)
  refine cps_red64 _ _ _ ?_ (by omega) (fun t5 hv5 hf5 => cps_skip ⟨?_, ?_, ?_, fun v hv => ?_⟩)
  · vsimp; exact Nat.mod_lt _ (by decide)
  · rw [hv5]; vsimp; rw [e0, e2, e3]
    simp only [fpMulStep]
    rw [red64_eq (A * 8) (by womega), red64_eq (A * 8 % P + va * (B / 2305843009213693952)) (by womega)]
    rw [Nat.mod_eq_of_lt (show va * (B / 2305843009213693952) < W64 by womega),
      Nat.mod_eq_of_lt (show A * 8 % P + va * (B / 2305843009213693952) < W64 by womega)]
  · rw [hf5.2 (base + 1) (by omega) (by omega)]; vsimp; rw [e1]; rfl
  · simp only [hf5.1, hf4.1, setVar_mem]
  · rw [hf5.2 v (by omega) (by omega)]; vsimp
    rw [hf4.2 v (by omega) (by omega)]; vsimp

theorem cps_forN (i : Nat) (n : Nat) (body : PStmt) {rest : PStmt} {Q : State → Prop} {s : State}
    (hn : n < W64) (Inv : Nat → State → Prop)
    (step : ∀ k t, k < n → t.vars i = k → Inv k t →
      ∃ t', Runs body t t' ∧ t'.vars i = k ∧ Inv (k + 1) (t'.setVar i (k + 1)))
    (h0 : Inv 0 (s.setVar i 0))
    (k : ∀ s1, Inv n s1 → s1.vars i = n → ∃ s', Runs rest s1 s' ∧ Q s') :
    ∃ s', Runs (.seq (forN i n body) rest) s s' ∧ Q s' := by
  obtain ⟨s1, r1, i1, c1⟩ := forN_inv i n body hn Inv step s h0
  exact cps_gen r1 (k s1 i1 c1)

theorem fpMulStmt_spec (base dst a b : Nat) (s : State) (ha : s.vars a < P) (hb : s.vars b < P)
    (hbv : b < base ∨ base + 9 ≤ b) :
    ∃ s', Runs (fpMulStmt base dst a b) s s' ∧ s'.vars dst = (s.vars a * s.vars b) % P ∧
      Frame base 9 dst s s' := by
  unfold fpMulStmt
  apply cps_assign; apply cps_assign; apply cps_assign
  have hcl := fpMul_invariant (s.vars a) (s.vars b) ha hb
  refine cps_forN (base + 4) 21 (fpMulBody base) (by decide)
    (fun k t => t.vars base = s.vars a ∧
      t.vars (base + 2) = (iterate (fpMulStep (s.vars a)) k (0, (s.vars b * 2) % W64)).1 ∧
      t.vars (base + 1) = (iterate (fpMulStep (s.vars a)) k (0, (s.vars b * 2) % W64)).2 ∧
      t.mem = s.mem ∧ ∀ v, (v < base ∨ base + 9 ≤ v) → t.vars v = s.vars v) ?_ ?_ ?_
  · intro k t hk hti ⟨i0, i2, i1, im, iv⟩
    have hk' := hcl k (by omega)
    have hA : (iterate (fpMulStep (s.vars a)) k (0, (s.vars b * 2) % W64)).1 < P := by
      rw [hk']; exact Nat.mod_lt _ (by decide)
    have hB : (iterate (fpMulStep (s.vars a)) k (0, (s.vars b * 2) % W64)).2 < W64 := by
      rw [hk']; exact Nat.mod_lt _ (by decide)
    obtain ⟨t', r, v2, v1, vm, vf⟩ := fpMulBody_spec base (s.vars a) _ _ t i0 i1 i2 ha hA hB
    refine ⟨t', r, by rw [vf _ (by omega)]; exact hti, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
    · vsimp; rw [vf _ (by omega)]; exact i0
    · vsimp; rw [v2, iterate_succ']
    · vsimp; rw [v1, iterate_succ']
    · simp only [setVar_mem, vm, im]
    · vsimp; rw [vf _ (by omega)]; exact iv v hv
  · refine ⟨?_, ?_, ?_, rfl, fun v hv => ?_⟩
    · vsimp
    · vsimp; rfl
    · vsimp; rfl
    · vsimp
  · intro s1 ⟨i0, i2, i1, im, iv⟩ _
    refine ⟨_, runs_assign _ _ _, ?_, ⟨?_, fun v h1 h2 => ?_⟩⟩
    · vsimp; rw [i2]; exact fpMul_eq _ _ ha hb
    · simp only [setVar_mem, im]
    · vsimp; exact iv v h2

/-! ## 4. Regions -/

/-- The sum of `f` over `Fin n`. -/
def nsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + nsum n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

/-- A region with `a` input and `b` output ports. `wire f` sends input `f j` to output `j`. `gamma t e` reads
its condition on the last port. `theta n body` runs `body` `n` times. `matVec` and `hadamard` are modulo
`P`. `lut` reads 0 outside its table. `optic fwd rev` evaluates as `fwd`; `rev` is carried for the reverse
pass, and nothing here relates the two. -/
inductive Region : Nat → Nat → Type where
  | prim (op : BOp) : Region 2 1
  | const (c : Nat) : Region 0 1
  | wire {a b : Nat} (f : Fin b → Fin a) : Region a b
  | seq {a b c : Nat} (f : Region a b) (g : Region b c) : Region a c
  | par {a b c d : Nat} (f : Region a b) (g : Region c d) : Region (a + c) (b + d)
  | gamma {n m : Nat} (t e : Region n m) : Region (n + 1) m
  | theta {k : Nat} (n : Nat) (body : Region k k) : Region k k
  | matVec (rows cols : Nat) (M : Fin rows → Fin cols → Nat) : Region cols rows
  | hadamard (n : Nat) : Region (n + n) n
  | lut (table : List Nat) : Region 1 1
  | optic {a b : Nat} (fwd : Region a b) (rev : Region (a + b) a) : Region a b

/-- The outputs of a region. -/
def Region.eval : {a b : Nat} → Region a b → (Fin a → Nat) → (Fin b → Nat)
  | _, _, .prim op, v => fun _ => evalBOp op (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
  | _, _, .const c, _ => fun _ => c
  | _, _, .wire f, v => fun j => v (f j)
  | _, _, .seq f g, v => g.eval (f.eval v)
  | _, _, .par f g, v => appendVec (f.eval (fstVec v)) (g.eval (sndVec v))
  | _, _, .gamma (n := n) t e, v =>
    if v (Fin.last n) ≠ 0 then t.eval (fun i => v i.castSucc) else e.eval (fun i => v i.castSucc)
  | _, _, .theta n body, v => iterate body.eval n v
  | _, _, .matVec _ cols M, v => fun i => nsum cols (fun j => M i j * v j) % P
  | _, _, .hadamard _, v => fun i => (fstVec v i * sndVec v i) % P
  -- Totalized table read: indices `>= table.length` evaluate to `0` (matched by `emitRegionToPan`).
  | _, _, .lut table, v => fun _ => table.getD (v ⟨0, by decide⟩) 0
  | _, _, .optic fwd _, v => fwd.eval v

def Region.idR (n : Nat) : Region n n := .wire id

def Region.swapR (m n : Nat) : Region (m + n) (n + m) :=
  .wire fun j => if h : j.1 < n then ⟨m + j.1, by omega⟩ else ⟨j.1 - n, by omega⟩

/-- Laws of composition, as equalities of evaluations. -/
theorem seq_assoc {a b c d : Nat} (f : Region a b) (g : Region b c) (h : Region c d) :
    (Region.seq (.seq f g) h).eval = (Region.seq f (.seq g h)).eval := rfl

theorem id_seq {a b : Nat} (f : Region a b) : (Region.seq (.idR a) f).eval = f.eval := rfl
theorem seq_id {a b : Nat} (f : Region a b) : (Region.seq f (.idR b)).eval = f.eval := rfl

theorem par_interchange {a b c d e g : Nat} (f₁ : Region a b) (f₂ : Region b c)
    (h₁ : Region d e) (h₂ : Region e g) :
    (Region.par (.seq f₁ f₂) (.seq h₁ h₂)).eval = (Region.seq (.par f₁ h₁) (.par f₂ h₂)).eval := by
  funext v
  simp only [Region.eval, fstVec_appendVec, sndVec_appendVec]

theorem swap_swap (m n : Nat) : (Region.seq (.swapR m n) (.swapR n m)).eval = (Region.idR (m + n)).eval := by
  funext v j
  simp only [Region.eval, Region.swapR, Region.idR, id]
  congr 1
  apply Fin.ext
  by_cases h1 : j.1 < m
  · have h3 : ¬ (n + j.1 < n) := by omega
    simp [h1, h3]
  · have h2 : ¬ (j.1 - m + n < n) := by omega
    simp only [h1, ↓reduceDIte]
    split <;> simp_all <;> omega

theorem theta_add {k : Nat} (n m : Nat) (r : Region k k) :
    (Region.theta (n + m) r).eval = (Region.seq (.theta n r) (.theta m r)).eval := by
  funext v
  exact iterate_add _ n m v

theorem gamma_seq_natural {n m c : Nat} (t e : Region n m) (g : Region m c) :
    (Region.seq (.gamma t e) g).eval = (Region.gamma (.seq t g) (.seq e g)).eval := by
  funext v
  simp only [Region.eval]
  split <;> rfl

/-! ### Reverse-mode differentiation over `Fp61` -/

/-- Wiring, matrix products and pointwise products over `Fp61`. -/
inductive TReg : Nat → Nat → Type where
  | wire {a b : Nat} (f : Fin b → Fin a) : TReg a b
  | matVec (rows cols : Nat) (M : Fin rows → Fin cols → Fp61) : TReg cols rows
  | hadamard (n : Nat) : TReg (n + n) n
  | seq {a b c : Nat} (f : TReg a b) (g : TReg b c) : TReg a c
  | par {a b c d : Nat} (f : TReg a b) (g : TReg c d) : TReg (a + c) (b + d)

def TReg.eval : {a b : Nat} → TReg a b → Vec Fp61 a → Vec Fp61 b
  | _, _, .wire f, x => fun j => x (f j)
  | _, _, .matVec _ cols M, x => fun i => finSum cols (fun j => mul (M i j) (x j))
  | _, _, .hadamard _, x => fun i => mul (fstVec x i) (sndVec x i)
  | _, _, .seq f g, x => g.eval (f.eval x)
  | _, _, .par f g, x => appendVec (f.eval (fstVec x)) (g.eval (sndVec x))

/-- The derivative at `x` applied to `dx`. -/
def TReg.jvp : {a b : Nat} → TReg a b → Vec Fp61 a → Vec Fp61 a → Vec Fp61 b
  | _, _, .wire f, _, dx => fun j => dx (f j)
  | _, _, .matVec _ cols M, _, dx => fun i => finSum cols (fun j => mul (M i j) (dx j))
  | _, _, .hadamard _, x, dx => fun i =>
    add (mul (fstVec x i) (sndVec dx i)) (mul (sndVec x i) (fstVec dx i))
  | _, _, .seq f g, x, dx => g.jvp (f.eval x) (f.jvp x dx)
  | _, _, .par f g, x, dx => appendVec (f.jvp (fstVec x) (fstVec dx)) (g.jvp (sndVec x) (sndVec dx))

/-- The transpose of the derivative at `x` applied to `dy`: sum over the readers of a wire, the transposed
matrix, the products weighted by the other factor, and composition in the opposite order. -/
def TReg.rev : {a b : Nat} → TReg a b → Vec Fp61 a → Vec Fp61 b → Vec Fp61 a
  | _, _, .wire f, _, dy => scatterSum f dy
  | _, _, .matVec rows _ M, _, dy => fun j => finSum rows (fun i => mul (M i j) (dy i))
  | _, _, .hadamard _, x, dy =>
    appendVec (fun i => mul (dy i) (sndVec x i)) (fun i => mul (dy i) (fstVec x i))
  | _, _, .seq f g, x, dy => f.rev x (g.rev (f.eval x) dy)
  | _, _, .par f g, x, dy => appendVec (f.rev (fstVec x) (fstVec dy)) (g.rev (sndVec x) (sndVec dy))

/-- The forward pass, which keeps its input, and the reverse pass. -/
def TReg.optic {a b : Nat} (f : TReg a b) : AdjointOptic Fp61 a b where
  Tape := Vec Fp61 a
  fwd := fun x => (x, f.eval x)
  rev := fun (x, dy) => f.rev x dy

/-- The reverse pass of `f ; g` is that of `g` at `f`'s output, then that of `f`. Holds by definition. -/
theorem optic_seq_rev {a b c : Nat} (f : TReg a b) (g : TReg b c) (x : Vec Fp61 a) (dy : Vec Fp61 c) :
    (TReg.seq f g).optic.rev (x, dy) = f.optic.rev (x, g.optic.rev ((f.optic.fwd x).2, dy)) := rfl

/-- The composition of the two optics has the reverse pass of the optic of `f ; g`. Holds by definition. -/
theorem optic_seq_eq_composeOptic {a b c : Nat} (f : TReg a b) (g : TReg b c)
    (x : Vec Fp61 a) (dy : Vec Fp61 c) :
    (composeOptic f.optic g.optic).rev ((x, f.eval x), dy) = (TReg.seq f g).optic.rev (x, dy) := rfl

theorem vec_split {R : Type} {m n : Nat} (w : Vec R (m + n)) : w = appendVec (fstVec w) (sndVec w) := by
  funext i
  by_cases h : i.1 < m
  · simp [appendVec, fstVec, h]
  · simp only [appendVec, h, ↓reduceDIte, sndVec]
    exact congrArg w (Fin.ext (by dsimp only; omega))

theorem bilinear_swap {R : Type} [LawfulCommRing R] (rows cols : Nat) (M : Fin rows → Fin cols → R)
    (x : Vec R cols) (q : Vec R rows) :
    dot q (fun i => finSum cols (fun j => mul (M i j) (x j))) =
      dot (fun j => finSum rows (fun i => mul (M i j) (q i))) x := by
  unfold dot
  have h1 : (fun i => mul (q i) (finSum cols (fun j => mul (M i j) (x j)))) =
      (fun i => finSum cols (fun j => mul (mul (M i j) (q i)) (x j))) := by
    funext i; rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [← mul_assoc, mul_comm (q i) (M i j)]
  have h2 : (fun j => mul (finSum rows (fun i => mul (M i j) (q i))) (x j)) =
      (fun j => finSum rows (fun i => mul (mul (M i j) (q i)) (x j))) := by
    funext j; rw [← finSum_mul_right]
  rw [h1, h2, finSum_comm]

/-- The reverse pass is the transpose of the derivative: `⟨dy, J dx⟩ = ⟨Jᵀ dy, dx⟩` at every `x`. -/
theorem TReg.vjp_adjoint : ∀ {a b : Nat} (f : TReg a b) (x dx : Vec Fp61 a) (dy : Vec Fp61 b),
    dot dy (f.jvp x dx) = dot (f.rev x dy) dx
  | _, _, .wire f, _, dx, dy => by
    simp only [TReg.jvp, TReg.rev]
    rw [dot_comm (scatterSum f dy) dx, dot_scatterSum]
    unfold dot
    exact finSum_congr fun j => mul_comm _ _
  | _, _, .matVec rows cols M, _, dx, dy => by
    simp only [TReg.jvp, TReg.rev]
    exact bilinear_swap rows cols M dx dy
  | _, _, .hadamard n, x, dx, dy => by
    have := mulGateOptic_tangent_adjoint n x dx dy
    simp only [mulGateOptic] at this
    simp only [TReg.jvp, TReg.rev]
    exact this
  | _, _, .seq f g, x, dx, dy => by
    simp only [TReg.jvp, TReg.rev]
    rw [TReg.vjp_adjoint g, TReg.vjp_adjoint f]
  | _, _, .par f g, x, dx, dy => by
    simp only [TReg.jvp, TReg.rev]
    conv => lhs; rw [vec_split dy]
    conv => rhs; rw [vec_split dx]
    rw [dot_appendVec, dot_appendVec, TReg.vjp_adjoint f, TReg.vjp_adjoint g]

/-! ### Word regions and the field fragment agree -/

theorem ofNat_mul' (x y : Nat) : Fp61.ofNat (x * y) = mul (Fp61.ofNat x) (Fp61.ofNat y) := by
  apply Fp61.ext
  show x * y % p61 = (x % p61) * (y % p61) % p61
  rw [Nat.mul_mod]

theorem ofNat_mod (x : Nat) : Fp61.ofNat (x % P) = Fp61.ofNat x := by
  apply Fp61.ext
  show x % P % p61 = x % p61
  rw [P_eq_p61, Nat.mod_mod]

theorem ofNat_val (z : Fp61) : Fp61.ofNat z.val = z := by
  apply Fp61.ext
  show z.val % p61 = z.val
  exact Nat.mod_eq_of_lt z.isLt

theorem ofNat_nsum : ∀ (n : Nat) (f : Fin n → Nat),
    Fp61.ofNat (nsum n f) = finSum n (fun i => Fp61.ofNat (f i))
  | 0, _ => rfl
  | n + 1, f => by
    simp only [nsum, finSum]
    rw [Fp61.ofNat_add, ofNat_nsum n]; rfl

/-- `⟨M x, q⟩ ≡ ⟨x, Mᵀ q⟩ (mod P)` for the word-level matrix products. -/
theorem matVec_adjoint_modP (rows cols : Nat) (M : Fin rows → Fin cols → Nat)
    (x : Fin cols → Nat) (q : Fin rows → Nat) :
    nsum rows (fun i => (Region.matVec rows cols M).eval x i * q i) % P =
      nsum cols (fun j => x j * (Region.matVec cols rows (fun j i => M i j)).eval q j) % P := by
  have key : Fp61.ofNat (nsum rows (fun i => (Region.matVec rows cols M).eval x i * q i)) =
      Fp61.ofNat (nsum cols (fun j => x j * (Region.matVec cols rows (fun j i => M i j)).eval q j)) := by
    simp only [Region.eval, ofNat_nsum, ofNat_mul', ofNat_mod]
    have := bilinear_swap rows cols (fun i j => Fp61.ofNat (M i j)) (fun j => Fp61.ofNat (x j))
      (fun i => Fp61.ofNat (q i))
    unfold dot at this
    rw [finSum_congr (fun i => mul_comm _ _)] at this
    rw [this]
    exact finSum_congr (fun j => mul_comm _ _)
  have := congrArg Fp61.val key
  simpa [Fp61.ofNat, P_eq_p61] using this

/-- The word region of a term. -/
def TReg.toRegion : {a b : Nat} → TReg a b → Region a b
  | _, _, .wire f => .wire f
  | _, _, .matVec rows cols M => .matVec rows cols (fun i j => (M i j).val)
  | _, _, .hadamard n => .hadamard n
  | _, _, .seq f g => .seq f.toRegion g.toRegion
  | _, _, .par f g => .par f.toRegion g.toRegion

/-- On inputs below `P` the word region computes the term. -/
theorem TReg.toRegion_eval : ∀ {a b : Nat} (f : TReg a b) (v : Fin a → Nat), (∀ i, v i < P) →
    ∀ j, f.toRegion.eval v j = (f.eval (fun i => Fp61.ofNat (v i)) j).val
  | _, _, .wire f, v, hv, j => by
    simp only [TReg.toRegion, Region.eval, TReg.eval]
    exact (Nat.mod_eq_of_lt (hv (f j))).symm
  | _, _, .matVec rows cols M, v, _, j => by
    simp only [TReg.toRegion, Region.eval, TReg.eval]
    have h : Fp61.ofNat (nsum cols (fun j' => (M j j').val * v j')) =
        finSum cols (fun j' => mul (M j j') (Fp61.ofNat (v j'))) := by
      rw [ofNat_nsum]; exact finSum_congr (fun i => by rw [ofNat_mul', ofNat_val])
    rw [← h]; rfl
  | _, _, .hadamard n, v, hv, j => by
    simp only [TReg.toRegion, Region.eval, TReg.eval]
    show fstVec v j * sndVec v j % P = (fstVec v j % p61) * (sndVec v j % p61) % p61
    rw [P_eq_p61, ← Nat.mul_mod]
  | _, _, .seq f g, v, hv, j => by
    simp only [TReg.toRegion, Region.eval, TReg.eval]
    have hf := TReg.toRegion_eval f v hv
    rw [TReg.toRegion_eval g _ (fun i => by rw [hf]; exact (f.eval _ i).isLt) j]
    congr 2; funext i; rw [hf, ofNat_val]
  | _, _, .par f g, v, hv, j => by
    simp only [TReg.toRegion, Region.eval, TReg.eval]
    have hf := TReg.toRegion_eval f (fstVec v) (fun i => hv _)
    have hg := TReg.toRegion_eval g (sndVec v) (fun i => hv _)
    unfold appendVec
    split
    · rw [hf]; rfl
    · rw [hg]; rfl

/-! ## 5. From Pancake to regions (`pan_to_rvsdg` in Rust) -/

/-- Expressions over `k` variables, without loads. -/
inductive PureExp (k : Nat) where
  | const (c : Nat)
  | var (x : Fin k)
  | bin (op : BOp) (a b : PureExp k)

/-- Assignments, sequences, conditionals and counted loops over `k` variables. -/
inductive PureStmt (k : Nat) where
  | assign (x : Fin k) (e : PureExp k)
  | seq (a b : PureStmt k)
  | ite (c : PureExp k) (t e : PureStmt k)
  | rep (n : Nat) (body : PureStmt k)

def PureExp.toP {k : Nat} : PureExp k → PExp
  | .const c => .const c
  | .var x => .var x.val
  | .bin op a b => .bin op a.toP b.toP

/-- The program of a statement. A loop at nesting depth `d` counts in variable `k + d`. -/
def PureStmt.toP {k : Nat} : PureStmt k → Nat → PStmt
  | .assign x e, _ => .assign x.val e.toP
  | .seq a b, d => .seq (a.toP d) (b.toP d)
  | .ite c t e, d => .ite c.toP (t.toP d) (e.toP d)
  | .rep n b, d => forN (k + d) n (b.toP (d + 1))

/-- Every loop bound is a word. -/
def PureStmt.repsOk {k : Nat} : PureStmt k → Prop
  | .assign _ _ => True
  | .seq a b => a.repsOk ∧ b.repsOk
  | .ite _ t e => t.repsOk ∧ e.repsOk
  | .rep n b => n < W64 ∧ b.repsOk

/-- `k → k + k` copy of every port. -/
def dupR (k : Nat) : Region k (k + k) :=
  .wire fun j => if h : j.1 < k then ⟨j.1, h⟩ else ⟨j.1 - k, by omega⟩

theorem fst_dup {k : Nat} (v : Fin k → Nat) : fstVec ((dupR k).eval v) = v := by
  funext i; simp [dupR, Region.eval, fstVec, i.2]

theorem snd_dup {k : Nat} (v : Fin k → Nat) : sndVec ((dupR k).eval v) = v := by
  funext i
  have h : ¬ (k + i.1 < k) := by omega
  simp [dupR, Region.eval, sndVec, h]

/-- The region of an expression. -/
def lowerExp {k : Nat} : PureExp k → Region k 1
  | .const c => .seq (.wire (fun j : Fin 0 => j.elim0)) (.const c)
  | .var x => .wire (fun _ => x)
  | .bin op a b => .seq (dupR k) (.seq (.par (lowerExp a) (lowerExp b)) (.prim op))

/-- The region of a statement: the values of the `k` variables before and after. -/
def lowerPanToRegion {k : Nat} : PureStmt k → Region k k
  | .assign x e => .seq (dupR k) (.seq (.par (.idR k) (lowerExp e))
      (.wire fun j => if j = x then Fin.last k else j.castSucc))
  | .seq a b => .seq (lowerPanToRegion a) (lowerPanToRegion b)
  | .ite c t e => .seq (dupR k) (.seq (.par (.idR k) (lowerExp c)) (.gamma (lowerPanToRegion t) (lowerPanToRegion e)))
  | .rep n b => .theta n (lowerPanToRegion b)

/-- The environment of a state. -/
def restrict (k : Nat) (s : State) : Fin k → Nat := fun x => s.vars x.val

/-- The region of an expression computes it. -/
theorem lowerExp_sound {k : Nat} : ∀ (e : PureExp k) (s : State),
    e.toP.eval s = (lowerExp e).eval (restrict k s) ⟨0, by decide⟩
  | .const c, _ => rfl
  | .var x, _ => rfl
  | .bin op a b, s => by
    simp only [PureExp.toP, PExp.eval, lowerExp, Region.eval, fst_dup, snd_dup]
    rw [lowerExp_sound a s, lowerExp_sound b s]
    rfl

theorem appendVec_last {k : Nat} (v : Fin k → Nat) (c : Fin 1 → Nat) :
    appendVec v c (Fin.last k) = c ⟨0, by decide⟩ := by
  simp [appendVec, Fin.last]

theorem appendVec_castSucc {k : Nat} (v : Fin k → Nat) (c : Fin 1 → Nat) (i : Fin k) :
    appendVec v c i.castSucc = v i := by
  simp [appendVec, Fin.castSucc, i.2]

/-- The program of a statement runs to a state whose variables are the region's outputs on those it started
with, and changes no counter of an enclosing loop. Loop bounds must be words. -/
theorem lowerPanToRegion_sound {k : Nat} : ∀ (st : PureStmt k) (d : Nat) (s : State), st.repsOk →
    ∃ s', Runs (st.toP d) s s' ∧ restrict k s' = (lowerPanToRegion st).eval (restrict k s) ∧
      ∀ v, k ≤ v → v < k + d → s'.vars v = s.vars v
  | .assign x e, _, s, _ => by
    refine ⟨_, runs_assign _ _ _, ?_, fun v h1 _ => setVar_ne _ _ _ _ (by have := x.2; omega)⟩
    funext y
    simp only [restrict, lowerPanToRegion, Region.eval, Region.idR, fst_dup, snd_dup, id]
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte, setVar_eq]
      rw [appendVec_last, ← lowerExp_sound]
    · rw [ite_f hy, appendVec_castSucc, setVar_ne _ _ _ _ (fun h => hy (Fin.ext h))]
  | .seq a b, d, s, ⟨ha, hb⟩ => by
    obtain ⟨s1, r1, e1, f1⟩ := lowerPanToRegion_sound a d s ha
    obtain ⟨s2, r2, e2, f2⟩ := lowerPanToRegion_sound b d s1 hb
    refine ⟨s2, runs_seq r1 r2, ?_, fun v h1 h2 => by rw [f2 v h1 h2, f1 v h1 h2]⟩
    simp only [lowerPanToRegion, Region.eval]; rw [e2, e1]
  | .ite c t e, d, s, ⟨ht, he⟩ => by
    have hreg : ∀ (r₁ r₂ : Region k k),
        (Region.seq (dupR k) (.seq (.par (.idR k) (lowerExp c)) (.gamma r₁ r₂))).eval (restrict k s) =
          if c.toP.eval s ≠ 0 then r₁.eval (restrict k s) else r₂.eval (restrict k s) := by
      intro r₁ r₂
      simp only [Region.eval, Region.idR, fst_dup, snd_dup, id, appendVec_last, appendVec_castSucc]
      rw [← lowerExp_sound]
    by_cases hc : c.toP.eval s ≠ 0
    · obtain ⟨s1, r1, e1, f1⟩ := lowerPanToRegion_sound t d s ht
      refine ⟨s1, runs_ite_true hc r1, ?_, f1⟩
      simp only [lowerPanToRegion]; rw [hreg, ite_t hc, e1]
    · obtain ⟨s1, r1, e1, f1⟩ := lowerPanToRegion_sound e d s he
      refine ⟨s1, runs_ite_false (by simpa using hc) r1, ?_, f1⟩
      simp only [lowerPanToRegion]; rw [hreg, ite_f hc, e1]
  | .rep n b, d, s, ⟨hn, hb⟩ => by
    obtain ⟨s', r, ⟨inv, fr⟩, _⟩ := forN_inv (k + d) n (b.toP (d + 1)) hn
      (fun j t => restrict k t = iterate (lowerPanToRegion b).eval j (restrict k s) ∧
        ∀ v, k ≤ v → v < k + d → t.vars v = s.vars v)
      (by
        intro j t _ hti ⟨hinv, hfr⟩
        obtain ⟨t', r', e', f'⟩ := lowerPanToRegion_sound b (d + 1) t hb
        refine ⟨t', r', by rw [f' _ (by omega) (by omega)]; exact hti, ?_, fun v h1 h2 => ?_⟩
        · funext y
          simp only [restrict]
          rw [setVar_ne _ _ _ _ (by have := y.2; omega), iterate_succ', ← hinv, ← e']; rfl
        · rw [setVar_ne _ _ _ _ (by omega), f' v h1 (by omega), hfr v h1 h2])
      s ⟨by funext y; simp only [restrict]; rw [setVar_ne _ _ _ _ (by have := y.2; omega)]; rfl,
        fun v _ h2 => setVar_ne _ _ _ _ (by omega)⟩
    exact ⟨s', r, inv, fr⟩

/-! ## 6. From regions to Pancake (`rvsdg_to_pancake` in Rust) -/

/-- Write `dst + t := src t` for `t = 0, …, m - 1`. -/
def cellWrites (dst : Nat) (src : Nat → PExp) : Nat → PStmt
  | 0 => .skip
  | m + 1 => .seq (cellWrites dst src m) (.store (.const (dst + m)) (src m))

theorem cellWrites_spec (dst : Nat) (src : Nat → PExp) (val : Nat → Nat) (s : State) :
    ∀ m, (∀ t, t < m → ∀ s1 : State, s1.vars = s.vars →
        (∀ x, (x < dst ∨ dst + m ≤ x) → s1.mem x = s.mem x) → (src t).eval s1 = val t) →
      ∃ s', Runs (cellWrites dst src m) s s' ∧ (∀ t, t < m → s'.mem (dst + t) = val t) ∧
        (∀ x, (x < dst ∨ dst + m ≤ x) → s'.mem x = s.mem x) ∧ s'.vars = s.vars
  | 0, _ => ⟨s, runs_skip s, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ => rfl, rfl⟩
  | m + 1, hsrc => by
    obtain ⟨s1, r1, w1, f1, v1⟩ := cellWrites_spec dst src val s m
      (fun t ht s2 hv hm => hsrc t (by omega) s2 hv (fun x hx => hm x (by omega)))
    have hval : (src m).eval s1 = val m :=
      hsrc m (by omega) s1 v1 (fun x hx => f1 x (by omega))
    refine ⟨_, runs_seq r1 (runs_store _ _ _), fun t ht => ?_, fun x hx => ?_, by simp [v1]⟩
    · simp only [PExp.eval]
      by_cases htm : t = m
      · subst htm; rw [store_eq, hval]
      · rw [store_ne _ _ _ _ (by omega), w1 t (by omega)]
    · simp only [PExp.eval]
      rw [store_ne _ _ _ _ (by omega), f1 x (by omega)]

/-- The number of scratch cells the region's program uses, from `hp`. -/
def Region.foot : {a b : Nat} → Region a b → Nat
  | _, _, .seq (b := m) f g => m + max f.foot g.foot
  | _, _, .par f g => max f.foot g.foot
  | _, _, .gamma t e => max t.foot e.foot
  | _, _, .theta (k := k) _ body => k + body.foot
  | _, _, .matVec rows cols _ => rows * cols
  | _, _, .lut table => table.length
  | _, _, .optic fwd _ => fwd.foot
  | _, _, _ => 0

/-- Constants, table entries and loop bounds are words. -/
def Region.wf : {a b : Nat} → Region a b → Prop
  | _, _, .const c => c < W64
  | _, _, .seq f g => f.wf ∧ g.wf
  | _, _, .par f g => f.wf ∧ g.wf
  | _, _, .gamma t e => t.wf ∧ e.wf
  | _, _, .theta n body => n < W64 ∧ body.wf
  | _, _, .lut table => table.length < W64 ∧ ∀ x ∈ table, x < W64
  | _, _, .optic fwd _ => fwd.wf
  | _, _, _ => True

theorem getD_lt (bound : Nat) : ∀ (l : List Nat) (i : Nat), (∀ x ∈ l, x < bound) → 0 < bound →
    l.getD i 0 < bound
  | [], _, _, h0 => by simp [h0]
  | x :: xs, 0, h, _ => by simpa using h x (by simp)
  | x :: xs, i + 1, h, h0 => by
    simpa using getD_lt bound xs i (fun y hy => h y (by simp [hy])) h0

theorem iterate_lt {k : Nat} (F : (Fin k → Nat) → (Fin k → Nat))
    (hF : ∀ v, (∀ i, v i < W64) → ∀ i, F v i < W64) :
    ∀ n v, (∀ i, v i < W64) → ∀ i, iterate F n v i < W64
  | 0, _, hv => hv
  | n + 1, v, hv => iterate_lt F hF n (F v) (hF v hv)

/-- Region outputs are words when the inputs are. -/
theorem Region.eval_lt : ∀ {a b : Nat} (r : Region a b), r.wf → ∀ (v : Fin a → Nat),
    (∀ i, v i < W64) → ∀ j, r.eval v j < W64
  | _, _, .prim op, _, v, _, _ => evalBOp_lt op _ _
  | _, _, .const _, h, _, _, _ => h
  | _, _, .wire _, _, _, hv, _ => hv _
  | _, _, .seq f g, h, v, hv, j => by
    have h' : f.wf ∧ g.wf := h
    exact g.eval_lt h'.2 _ (f.eval_lt h'.1 v hv) j
  | _, _, .par f g, h, v, hv, j => by
    have ⟨hf, hg⟩ : f.wf ∧ g.wf := h
    simp only [Region.eval, appendVec]
    split
    · exact f.eval_lt hf _ (fun _ => hv _) _
    · exact g.eval_lt hg _ (fun _ => hv _) _
  | _, _, .gamma t e, h, v, hv, j => by
    have ⟨ht, he⟩ : t.wf ∧ e.wf := h
    simp only [Region.eval]
    split
    · exact t.eval_lt ht _ (fun _ => hv _) _
    · exact e.eval_lt he _ (fun _ => hv _) _
  | _, _, .theta n body, h, v, hv, j => by
    have hb : body.wf := (show n < W64 ∧ body.wf from h).2
    exact iterate_lt _ (body.eval_lt hb) n v hv j
  | _, _, .matVec _ _ _, _, _, _, _ => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  | _, _, .hadamard _, _, _, _, _ => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  | _, _, .lut table, h, _, _, _ =>
    getD_lt W64 table _ (show table.length < W64 ∧ ∀ x ∈ table, x < W64 from h).2 (by decide)
  | _, _, .optic fwd _, h, v, hv, j => fwd.eval_lt h v hv j


/-- One term of a row: `acc += M[i][j] * x[j]`, with `i`, `j`, `acc` in `vd`, `vd + 1`, `vd + 2`. -/
def matVecInner (cols ib hp vd : Nat) : PStmt :=
  .seq (.assign (vd + 3) (.load (PExp.addr ib (vd + 1))))
  (.seq (red64Stmt (vd + 10) (vd + 4) (vd + 3))
  (.seq (.assign (vd + 5) (.load (.bin .add (.bin .add (.const hp) (.bin .mul (.var vd) (.const cols)))
      (.var (vd + 1)))))
  (.seq (fpMulStmt (vd + 13) (vd + 6) (vd + 5) (vd + 4))
  (.seq (fpAddStmt (vd + 22) (vd + 2) (vd + 2) (vd + 6)) .skip))))

/-- One row. -/
def matVecOuter (cols ib ob hp vd : Nat) : PStmt :=
  .seq (.assign (vd + 2) (.const 0))
  (.seq (forN (vd + 1) cols (matVecInner cols ib hp vd))
  (.store (PExp.addr ob vd) (.var (vd + 2))))

/-- The matrix row by row, reduced modulo `P`. -/
def flatM (rows cols : Nat) (M : Fin rows → Fin cols → Nat) (t : Nat) : Nat :=
  if h : t / cols < rows ∧ t % cols < cols then M ⟨t / cols, h.1⟩ ⟨t % cols, h.2⟩ % P else 0

/-- One product. -/
def hadamardBody (n ib ob vd : Nat) : PStmt :=
  .seq (.assign (vd + 3) (.load (PExp.addr ib vd)))
  (.seq (red64Stmt (vd + 10) (vd + 4) (vd + 3))
  (.seq (.assign (vd + 3) (.load (PExp.addr (ib + n) vd)))
  (.seq (red64Stmt (vd + 10) (vd + 5) (vd + 3))
  (.seq (fpMulStmt (vd + 13) (vd + 6) (vd + 4) (vd + 5))
  (.store (PExp.addr ob vd) (.var (vd + 6)))))))

/-- The program of a region: inputs in the `a` cells from `ib`, outputs in the `b` cells from `ob`, scratch
cells from `hp` and scratch variables from `vd`. -/
def emitRegionToPan : {a b : Nat} → Region a b → (ib ob hp vd : Nat) → PStmt
  | _, _, .prim op, ib, ob, _, _ =>
    .store (.const ob) (.bin op (.load (.const ib)) (.load (.const (ib + 1))))
  | _, _, .const c, _, ob, _, _ => .store (.const ob) (.const c)
  | _, b, .wire f, ib, ob, _, _ =>
    cellWrites ob (fun t => if h : t < b then .load (.const (ib + (f ⟨t, h⟩).1)) else .const 0) b
  | _, _, .seq (b := m) f g, ib, ob, hp, vd =>
    .seq (emitRegionToPan f ib hp (hp + m) vd) (emitRegionToPan g hp ob (hp + m) vd)
  | _, _, .par (a := a₁) (b := b₁) f g, ib, ob, hp, vd =>
    .seq (emitRegionToPan f ib ob hp vd) (emitRegionToPan g (ib + a₁) (ob + b₁) hp vd)
  | _, _, .gamma (n := n) t e, ib, ob, hp, vd =>
    .ite (.load (.const (ib + n))) (emitRegionToPan t ib ob hp vd) (emitRegionToPan e ib ob hp vd)
  | _, _, .theta (k := k) n body, ib, ob, hp, vd =>
    .seq (cellWrites ob (fun t => .load (.const (ib + t))) k)
      (forN vd n (.seq (emitRegionToPan body ob hp (hp + k) (vd + 1))
        (cellWrites ob (fun t => .load (.const (hp + t))) k)))
  | _, _, .matVec rows cols M, ib, ob, hp, vd =>
    .seq (cellWrites hp (fun t => .const (flatM rows cols M t)) (rows * cols))
      (forN vd rows (matVecOuter cols ib ob hp vd))
  | _, _, .hadamard n, ib, ob, _, vd => forN vd n (hadamardBody n ib ob vd)
  -- Guarded table read totalized to `0` on out-of-bounds indices (`lut_emit_spec`).
  | _, _, .lut table, ib, ob, hp, _ =>
    .seq (cellWrites hp (fun t => .const (table.getD t 0)) table.length)
      (.ite (.bin .ltu (.load (.const ib)) (.const table.length))
        (.store (.const ob) (.load (.bin .add (.const hp) (.load (.const ib)))))
        (.store (.const ob) (.const 0)))
  | _, _, .optic fwd _, ib, ob, hp, vd => emitRegionToPan fwd ib ob hp vd

def readMem (s : State) (base n : Nat) : Fin n → Nat := fun j => s.mem (base + j.1)

/-- The outputs are written; every other cell below `hp` and every variable below `vd` is kept. -/
def EmitPost (b ob hp vd : Nat) (out : Fin b → Nat) (s s' : State) : Prop :=
  readMem s' ob b = out ∧ (∀ x, x < hp → (x < ob ∨ ob + b ≤ x) → s'.mem x = s.mem x) ∧
    (∀ v, v < vd → s'.vars v = s.vars v)

theorem cps_fpMul (base dst a b : Nat) {rest : PStmt} {Q : State → Prop} {s : State}
    (ha : s.vars a < P) (hb : s.vars b < P) (hbv : b < base ∨ base + 9 ≤ b)
    (k : ∀ s1, s1.vars dst = (s.vars a * s.vars b) % P → Frame base 9 dst s s1 →
      ∃ s', Runs rest s1 s' ∧ Q s') :
    ∃ s', Runs (.seq (fpMulStmt base dst a b) rest) s s' ∧ Q s' := by
  obtain ⟨s1, r1, v1, f1⟩ := fpMulStmt_spec base dst a b s ha hb hbv
  exact cps_gen r1 (k s1 v1 f1)

def psum (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => psum h j + h j

theorem psum_shift (h : Nat → Nat) : ∀ n, psum h (n + 1) = h 0 + psum (fun j => h (j + 1)) n
  | 0 => by simp [psum]
  | n + 1 => by
    show psum h (n + 1) + h (n + 1) = h 0 + (psum (fun j => h (j + 1)) n + h (n + 1))
    rw [psum_shift h n, Nat.add_assoc]

theorem nsum_psum : ∀ (n : Nat) (h : Nat → Nat), nsum n (fun j => h j.1) = psum h n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [nsum]
    rw [nsum_psum n (fun j => h (j + 1)), psum_shift]

theorem nsum_congr : ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i = g i) → nsum n f = nsum n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [nsum, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [nsum_congr (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

theorem psum_mod_congr (f g : Nat → Nat) : ∀ n, (∀ j, j < n → f j % P = g j % P) →
    psum f n % P = psum g n % P
  | 0, _ => rfl
  | n + 1, h => by
    simp only [psum]
    rw [Nat.add_mod, psum_mod_congr f g n (fun j hj => h j (by omega)), h n (by omega), ← Nat.add_mod]

theorem mul_mod_right' (a b m : Nat) : a * (b % m) % m = a * b % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem flatM_lt (rows cols : Nat) (M : Fin rows → Fin cols → Nat) (t : Nat) : flatM rows cols M t < P := by
  unfold flatM; split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem flatM_eq (rows cols : Nat) (M : Fin rows → Fin cols → Nat) (i j : Nat) (hi : i < rows) (hj : j < cols) :
    flatM rows cols M (i * cols + j) = M ⟨i, hi⟩ ⟨j, hj⟩ % P := by
  have hpos : 0 < cols := by omega
  have hd : (i * cols + j) / cols = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (i * cols + j) % cols = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold flatM
  have hc : (i * cols + j) / cols < rows ∧ (i * cols + j) % cols < cols := by rw [hd, hm]; exact ⟨hi, hj⟩
  split
  · rename_i h
    have e1 : (⟨(i * cols + j) / cols, h.1⟩ : Fin rows) = ⟨i, hi⟩ := Fin.ext hd
    have e2 : (⟨(i * cols + j) % cols, h.2⟩ : Fin cols) = ⟨j, hj⟩ := Fin.ext hm
    rw [e1, e2]
  · exact absurd hc ‹_›

theorem matVec_emit_spec (rows cols : Nat) (M : Fin rows → Fin cols → Nat) (ib ob hp vd : Nat)
    (s : State) (h1 : ib + cols ≤ hp) (h2 : ob + rows ≤ hp) (h3 : ib + cols ≤ ob ∨ ob + rows ≤ ib)
    (hfoot : hp + rows * cols < W64) (hin : ∀ j : Fin cols, s.mem (ib + j.1) < W64) :
    ∃ s', Runs (emitRegionToPan (.matVec rows cols M) ib ob hp vd) s s' ∧
      EmitPost rows ob hp vd ((Region.matVec rows cols M).eval (readMem s ib cols)) s s' := by
  have hcols : 0 < cols ∨ cols = 0 := by omega
  obtain ⟨s1, r1, w1, fr1, vv1⟩ := cellWrites_spec hp (fun t => .const (flatM rows cols M t))
    (flatM rows cols M) s (rows * cols) (fun _ _ _ _ _ => rfl)
  obtain ⟨s', r, ⟨inv, fr, _, vv⟩, _⟩ := forN_inv vd rows (matVecOuter cols ib ob hp vd) (by womega)
    (fun i t => (∀ i', i' < i → t.mem (ob + i') =
        psum (fun j => flatM rows cols M (i' * cols + j) * s.mem (ib + j)) cols % P) ∧
      (∀ x, x < hp → (x < ob ∨ ob + rows ≤ x) → t.mem x = s.mem x) ∧
      (∀ u, u < rows * cols → t.mem (hp + u) = flatM rows cols M u) ∧
      (∀ v, v < vd → t.vars v = s.vars v))
    (by
      intro i t hi hti ⟨hinv, hfr, hblk, hvv⟩
      have hrow : i * cols + cols ≤ rows * cols := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      unfold matVecOuter
      apply cps_assign
      refine cps_forN (vd + 1) cols (matVecInner cols ib hp vd) (by womega)
        (fun j u => u.vars (vd + 2) = psum (fun j => flatM rows cols M (i * cols + j) * s.mem (ib + j)) j % P ∧
          u.vars vd = i ∧ u.mem = t.mem ∧ ∀ v, v < vd → u.vars v = t.vars v) ?_ ?_ ?_
      · intro j u hj huj ⟨hacc, hui, hum, huv⟩
        have hX : s.mem (ib + j) < W64 := hin ⟨j, hj⟩
        have eX : u.mem (ib + j) = s.mem (ib + j) := by rw [hum]; exact hfr _ (by omega) (by omega)
        have hidx : i * cols + j < rows * cols := by omega
        have eM : u.mem (hp + (i * cols + j)) = flatM rows cols M (i * cols + j) := by
          rw [hum]; exact hblk _ hidx
        have hMlt : flatM rows cols M (i * cols + j) < P := flatM_lt rows cols M _
        unfold matVecInner
        apply cps_assign
        refine cps_red64 _ _ _ (by vsimp; rw [huj, Nat.mod_eq_of_lt (show ib + j < W64 by womega), eX]; exact hX)
          (by omega) (fun u1 hv1 hf1 => ?_)
        have g1 : ∀ w, w ≠ vd + 3 → w ≠ vd + 4 → (w < vd + 10 ∨ vd + 13 ≤ w) → u1.vars w = u.vars w := by
          intro w a b c; rw [hf1.2 w b c]; vsimp
        have u1m : u1.mem = u.mem := by rw [hf1.1]; rfl
        have u1x : u1.vars (vd + 4) = s.mem (ib + j) % P := by
          rw [hv1]; vsimp; rw [huj, Nat.mod_eq_of_lt (show ib + j < W64 by womega), eX]
        apply cps_assign
        have u1i : u1.vars vd = i := by rw [g1 vd (by omega) (by omega) (by omega)]; exact hui
        have u1j : u1.vars (vd + 1) = j := by rw [g1 (vd + 1) (by omega) (by omega) (by omega)]; exact huj
        have hm : u1.mem (((hp + u1.vars vd * cols % W64) % W64 + u1.vars (vd + 1)) % W64)
            = flatM rows cols M (i * cols + j) := by
          rw [u1i, u1j, u1m]
          rw [Nat.mod_eq_of_lt (show i * cols < W64 by womega),
            Nat.mod_eq_of_lt (show hp + i * cols < W64 by womega),
            Nat.mod_eq_of_lt (show hp + i * cols + j < W64 by womega), Nat.add_assoc, eM]
        refine cps_fpMul _ _ _ _ (by vsimp; rw [hm]; exact hMlt)
          (by vsimp; rw [u1x]; exact Nat.mod_lt _ (by decide)) (by omega) (fun u2 hv2 hf2 => ?_)
        have g2 : ∀ w, w ≠ vd + 5 → w ≠ vd + 6 → (w < vd + 13 ∨ vd + 22 ≤ w) → u2.vars w = u1.vars w := by
          intro w a b c; rw [hf2.2 w b c]; vsimp
        have u2m : u2.mem = u.mem := by rw [hf2.1]; exact u1m
        have u2p : u2.vars (vd + 6) = flatM rows cols M (i * cols + j) * (s.mem (ib + j) % P) % P := by
          rw [hv2]; vsimp; rw [hm, u1x]
        have u2a : u2.vars (vd + 2) = psum (fun j => flatM rows cols M (i * cols + j) * s.mem (ib + j)) j % P := by
          rw [g2 _ (by omega) (by omega) (by omega), g1 _ (by omega) (by omega) (by omega)]; exact hacc
        refine cps_fpAdd _ _ _ _ (by rw [u2a]; exact Nat.mod_lt _ (by decide))
          (by rw [u2p]; exact Nat.mod_lt _ (by decide)) (fun u3 hv3 hf3 => cps_skip ⟨?_, ?_, ?_, ?_, ?_⟩)
        · rw [hf3.2 _ (by omega) (by omega), g2 _ (by omega) (by omega) (by omega)]; exact u1j
        · vsimp; rw [hv3, u2a, u2p, mul_mod_right', ← Nat.add_mod]; rfl
        · vsimp; rw [hf3.2 _ (by omega) (by omega), g2 _ (by omega) (by omega) (by omega)]; exact u1i
        · simp only [setVar_mem]; rw [hf3.1, u2m, hum]
        · intro v hv
          rw [setVar_ne _ _ _ _ (by omega), hf3.2 _ (by omega) (by omega), g2 _ (by omega) (by omega) (by omega),
            g1 _ (by omega) (by omega) (by omega)]
          exact huv v hv
      · refine ⟨?_, ?_, rfl, fun v hv => ?_⟩
        · vsimp; rfl
        · vsimp; exact hti
        · vsimp
      · intro u ⟨hacc, hui, hum, huv⟩ _
        have hob : (PExp.addr ob vd).eval u = ob + i := by
          simp only [PExp.addr, PExp.eval, evalBOp]; rw [hui]; womega
        refine ⟨_, runs_store _ _ _, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [store_vars]; exact hui
        · intro i' hi'
          simp only [setVar_mem]
          rw [hob]
          by_cases hii : i' = i
          · subst hii; rw [store_eq]; simp only [PExp.eval]; exact hacc
          · rw [store_ne _ _ _ _ (by omega), hum, hinv i' (by omega)]
        · intro x hx hx'
          simp only [setVar_mem]
          rw [hob, store_ne _ _ _ _ (by omega), hum, hfr x hx hx']
        · intro u' hu'
          simp only [setVar_mem]
          rw [hob, store_ne _ _ _ _ (by omega), hum, hblk u' hu']
        · intro v hv
          rw [setVar_ne _ _ _ _ (by omega)]
          simp only [store_vars]
          rw [huv v hv]
          exact hvv v hv)
    s1
    ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      fun x hx hx' => by simp only [setVar_mem]; exact fr1 x (by omega),
      fun u hu => by simp only [setVar_mem]; exact w1 u hu,
      fun v _ => by rw [setVar_ne _ _ _ _ (by omega), vv1]⟩
  refine ⟨s', runs_seq r1 r, ?_, fr, vv⟩
  funext i
  simp only [readMem, Region.eval]
  rw [inv i.1 i.2]
  have hH : nsum cols (fun j => M i j * s.mem (ib + j.1)) =
      psum (fun t => if h : t < cols then M i ⟨t, h⟩ * s.mem (ib + t) else 0) cols := by
    rw [← nsum_psum]
    exact nsum_congr (fun j => by simp [j.2])
  rw [hH]
  apply psum_mod_congr
  intro j hj
  rw [flatM_eq rows cols M i.1 j i.2 hj, mod_mul_mod']
  simp [hj]

theorem hadamard_emit_spec (n ib ob hp vd : Nat) (s : State) (h1 : ib + (n + n) ≤ hp) (h2 : ob + n ≤ hp)
    (h3 : ib + (n + n) ≤ ob ∨ ob + n ≤ ib) (hhp : hp ≤ W64) (hin : ∀ j : Fin (n + n), s.mem (ib + j.1) < W64) :
    ∃ s', Runs (emitRegionToPan (.hadamard n) ib ob hp vd) s s' ∧
      EmitPost n ob hp vd ((Region.hadamard n).eval (readMem s ib (n + n))) s s' := by
  have hinN : ∀ j, j < n + n → s.mem (ib + j) < W64 := fun j hj => hin ⟨j, hj⟩
  obtain ⟨s', r, ⟨inv, fr, vv⟩, _⟩ := forN_inv vd n (hadamardBody n ib ob vd) (by womega)
    (fun i t => (∀ i', i' < i → t.mem (ob + i') = (s.mem (ib + i') * s.mem (ib + n + i')) % P) ∧
      (∀ x, x < hp → (x < ob ∨ ob + n ≤ x) → t.mem x = s.mem x) ∧ (∀ v, v < vd → t.vars v = s.vars v))
    (by
      intro i t hi hti ⟨hinv, hfr, hvv⟩
      have hX := hinN i (by omega)
      have hY := hinN (n + i) (by omega)
      have eX : t.mem (ib + i) = s.mem (ib + i) := hfr _ (by omega) (by omega)
      have eY : t.mem (ib + n + i) = s.mem (ib + (n + i)) := by
        rw [hfr _ (by omega) (by omega), Nat.add_assoc]
      unfold hadamardBody
      apply cps_assign
      refine cps_red64 _ _ _ (by vsimp; rw [hti, Nat.mod_eq_of_lt (show ib + i < W64 by womega), eX]; exact hX) (by omega)
        (fun t1 hv1 hf1 => ?_)
      have t1vd : t1.vars vd = i := by rw [hf1.2 vd (by omega) (by omega)]; vsimp; exact hti
      have t1m : t1.mem = t.mem := by rw [hf1.1]; rfl
      have t1x : t1.vars (vd + 4) = s.mem (ib + i) % P := by
        rw [hv1]; vsimp; rw [hti, Nat.mod_eq_of_lt (show ib + i < W64 by womega), eX]
      apply cps_assign
      refine cps_red64 _ _ _ (by vsimp; rw [t1vd, t1m, Nat.mod_eq_of_lt (show ib + n + i < W64 by womega), eY]; exact hY)
        (by omega) (fun t2 hv2 hf2 => ?_)
      have t2vd : t2.vars vd = i := by rw [hf2.2 vd (by omega) (by omega)]; vsimp; exact t1vd
      have t2m : t2.mem = t.mem := by rw [hf2.1]; exact t1m
      have t2x : t2.vars (vd + 4) = s.mem (ib + i) % P := by
        rw [hf2.2 (vd + 4) (by omega) (by omega)]; vsimp; exact t1x
      have t2y : t2.vars (vd + 5) = s.mem (ib + (n + i)) % P := by
        rw [hv2]; vsimp; rw [t1vd, t1m, Nat.mod_eq_of_lt (show ib + n + i < W64 by womega), eY]
      refine cps_fpMul _ _ _ _ (by rw [t2x]; exact Nat.mod_lt _ (by decide))
        (by rw [t2y]; exact Nat.mod_lt _ (by decide)) (by omega) (fun t3 hv3 hf3 => ?_)
      have t3vd : t3.vars vd = i := by rw [hf3.2 vd (by omega) (by omega)]; exact t2vd
      have t3m : t3.mem = t.mem := by rw [hf3.1]; exact t2m
      have hob : (PExp.addr ob vd).eval t3 = ob + i := by
        simp only [PExp.addr, PExp.eval, evalBOp]; rw [t3vd]; womega
      refine ⟨_, runs_store _ _ _, ?_, ?_, ?_, ?_⟩
      · simp only [store_vars]; exact t3vd
      · intro i' hi'
        simp only [setVar_mem]
        rw [hob]
        by_cases hii : i' = i
        · subst hii
          rw [store_eq]; simp only [PExp.eval]
          rw [hv3, t2x, t2y, ← Nat.mul_mod, Nat.add_assoc]
        · rw [store_ne _ _ _ _ (by omega), t3m, hinv i' (by omega)]
      · intro x hx hx'
        simp only [setVar_mem]
        rw [hob, store_ne _ _ _ _ (by omega), t3m, hfr x hx hx']
      · intro v hv
        rw [setVar_ne _ _ _ _ (by omega)]
        simp only [store_vars]
        rw [hf3.2 v (by omega) (by omega), hf2.2 v (by omega) (by omega)]
        vsimp
        rw [hf1.2 v (by omega) (by omega)]
        vsimp
        exact hvv v hv)
    s ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun v hv => setVar_ne _ _ _ _ (by omega)⟩
  refine ⟨s', r, ?_, fr, vv⟩
  funext j
  simp only [readMem, Region.eval, fstVec, sndVec]
  rw [inv j.1 j.2, Nat.add_assoc]

theorem getD_ge : ∀ (l : List Nat) (i : Nat), l.length ≤ i → l.getD i 0 = 0
  | [], _, _ => by simp
  | _ :: xs, 0, h => by simp at h
  | _ :: xs, i + 1, h => by simpa using getD_ge xs i (by simp at h; omega)

theorem lut_emit_spec (table : List Nat) (ib ob hp vd : Nat) (s : State) (h1 : ib + 1 ≤ hp) (_h2 : ob + 1 ≤ hp)
    (_h3 : ib + 1 ≤ ob ∨ ob + 1 ≤ ib) (hfoot : hp + table.length ≤ W64) (hlen : table.length < W64)
    (hin : ∀ j : Fin 1, s.mem (ib + j.1) < W64) :
    ∃ s', Runs (emitRegionToPan (.lut table) ib ob hp vd) s s' ∧
      EmitPost 1 ob hp vd ((Region.lut table).eval (readMem s ib 1)) s s' := by
  obtain ⟨s1, r1, w1, fr1, vv1⟩ := cellWrites_spec hp (fun t => .const (table.getD t 0))
    (fun t => table.getD t 0) s table.length (fun _ _ _ _ _ => rfl)
  have hib : s1.mem ib = s.mem ib := fr1 ib (by omega)
  have hidx : s.mem ib < W64 := by simpa using hin ⟨0, by decide⟩
  have hread : (Region.lut table).eval (readMem s ib 1) ⟨0, by decide⟩ = table.getD (s.mem ib) 0 := by
    simp [Region.eval, readMem]
  by_cases hlt : s.mem ib < table.length
  · refine ⟨_, runs_seq r1 (runs_ite_true ?_ (runs_store _ _ _)), ?_, fun x hx hx' => ?_, fun v _ => ?_⟩
    · simp only [PExp.eval, evalBOp, hib]; rw [ite_t (by womega)]; decide
    · funext j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hj
      simp only [readMem, Nat.add_zero, PExp.eval, store_eq, evalBOp, hib]
      rw [hread, Nat.mod_eq_of_lt (show hp + s.mem ib < W64 by omega), w1 _ hlt]
    · simp only [PExp.eval]; rw [store_ne _ _ _ _ (by omega), fr1 x (by omega)]
    · simp only [store_vars]; rw [vv1]
  · refine ⟨_, runs_seq r1 (runs_ite_false ?_ (runs_store _ _ _)), ?_, fun x hx hx' => ?_, fun v _ => ?_⟩
    · simp only [PExp.eval, evalBOp, hib]; rw [ite_f (by womega)]
    · funext j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hj
      simp only [readMem, Nat.add_zero, PExp.eval, store_eq]
      rw [hread, getD_ge _ _ (by omega)]
    · simp only [PExp.eval]; rw [store_ne _ _ _ _ (by omega), fr1 x (by omega)]
    · simp only [store_vars]; rw [vv1]

/-- For a well-formed region whose input, output and scratch cells are disjoint and addressable, and whose
inputs are words, the program terminates and satisfies `EmitPost` with the region's value. -/
theorem emitRegionToPan_sound : ∀ {a b : Nat} (r : Region a b) (ib ob hp vd : Nat) (s : State),
    r.wf → ib + a ≤ hp → ob + b ≤ hp → (ib + a ≤ ob ∨ ob + b ≤ ib) → hp + r.foot < W64 →
    (∀ j : Fin a, s.mem (ib + j.1) < W64) →
    ∃ s', Runs (emitRegionToPan r ib ob hp vd) s s' ∧ EmitPost b ob hp vd (r.eval (readMem s ib a)) s s'
  | _, _, .prim op, ib, ob, hp, vd, s, _, h1, h2, h3, _, _ => by
    refine ⟨_, runs_store _ _ _, ?_, fun x _ hx => store_ne _ _ _ _ (by simp only [PExp.eval]; omega),
      fun _ _ => rfl⟩
    funext j
    have hj : j.1 = 0 := by omega
    simp only [readMem, hj, Nat.add_zero, PExp.eval, store_eq, Region.eval]
  | _, _, .const c, ib, ob, hp, vd, s, _, h1, h2, h3, _, _ => by
    refine ⟨_, runs_store _ _ _, ?_, fun x _ hx => store_ne _ _ _ _ (by simp only [PExp.eval]; omega),
      fun _ _ => rfl⟩
    funext j
    have hj : j.1 = 0 := by omega
    simp only [readMem, hj, Nat.add_zero, PExp.eval, store_eq, Region.eval]
  | a, b, .wire f, ib, ob, hp, vd, s, _, h1, h2, h3, _, _ => by
    obtain ⟨s', r, w, fr, vv⟩ := cellWrites_spec ob
      (fun t => if h : t < b then .load (.const (ib + (f ⟨t, h⟩).1)) else .const 0)
      (fun t => if h : t < b then s.mem (ib + (f ⟨t, h⟩).1) else 0) s b
      (by
        intro t ht s1 _ hm
        simp only [ht, ↓reduceDIte, PExp.eval]
        exact hm _ (by have := (f ⟨t, ht⟩).2; omega))
    refine ⟨s', r, ?_, fun x _ hx => fr x hx, fun v _ => by rw [vv]⟩
    funext j
    simp only [readMem, Region.eval]
    rw [w j.1 j.2]; simp [j.2]
  | _, _, .seq (a := a) (b := m) (c := c) f g, ib, ob, hp, vd, s, hw, h1, h2, h3, hfoot, hin => by
    have ⟨hf, hg⟩ : f.wf ∧ g.wf := hw
    have hfo : hp + (m + max f.foot g.foot) < W64 := hfoot
    obtain ⟨s1, r1, e1, fr1, vv1⟩ := emitRegionToPan_sound f ib hp (hp + m) vd s hf (by omega) (by omega)
      (by omega) (by have := Nat.le_max_left f.foot g.foot; omega) hin
    obtain ⟨s2, r2, e2, fr2, vv2⟩ := emitRegionToPan_sound g hp ob (hp + m) vd s1 hg (by omega) (by omega)
      (by omega) (by have := Nat.le_max_right f.foot g.foot; omega)
      (fun j => by
        have := congrFun e1 j
        simp only [readMem] at this
        rw [this]; exact f.eval_lt hf _ hin j)
    refine ⟨s2, runs_seq r1 r2, ?_, fun x hx hx' => ?_, fun v hv => by rw [vv2 v hv, vv1 v hv]⟩
    · rw [e2, e1]; rfl
    · rw [fr2 x (by omega) hx', fr1 x (by omega) (by omega)]
  | _, _, .par (a := a₁) (b := b₁) (c := a₂) (d := b₂) f g, ib, ob, hp, vd, s, hw, h1, h2, h3, hfoot, hin => by
    have ⟨hf, hg⟩ : f.wf ∧ g.wf := hw
    have hfo : hp + max f.foot g.foot < W64 := hfoot
    obtain ⟨s1, r1, e1, fr1, vv1⟩ := emitRegionToPan_sound f ib ob hp vd s hf (by omega) (by omega)
      (by omega) (by have := Nat.le_max_left f.foot g.foot; omega) (fun j => hin ⟨j.1, by omega⟩)
    have hsnd : readMem s1 (ib + a₁) a₂ = sndVec (readMem s ib (a₁ + a₂)) := by
      funext j
      simp only [readMem, sndVec]
      rw [fr1 _ (by omega) (by omega), Nat.add_assoc]
    obtain ⟨s2, r2, e2, fr2, vv2⟩ := emitRegionToPan_sound g (ib + a₁) (ob + b₁) hp vd s1 hg (by omega)
      (by omega) (by omega) (by have := Nat.le_max_right f.foot g.foot; omega)
      (fun j => by
        have := congrFun hsnd j
        simp only [readMem] at this
        rw [this]; exact hin _)
    refine ⟨s2, runs_seq r1 r2, ?_, fun x hx hx' => ?_, fun v hv => by rw [vv2 v hv, vv1 v hv]⟩
    · funext j
      simp only [Region.eval, appendVec]
      split
      · rename_i hj
        have := congrFun e1 ⟨j.1, hj⟩
        simp only [readMem] at this ⊢
        rw [fr2 _ (by omega) (by omega), this]; rfl
      · rename_i hj
        have := congrFun e2 ⟨j.1 - b₁, by omega⟩
        simp only [readMem] at this ⊢
        rw [show ob + j.1 = ob + b₁ + (j.1 - b₁) by omega, this, hsnd]
    · rw [fr2 x hx (by omega), fr1 x hx (by omega)]
  | _, _, .gamma (n := n) t e, ib, ob, hp, vd, s, hw, h1, h2, h3, hfoot, hin => by
    have ⟨ht, he⟩ : t.wf ∧ e.wf := hw
    have hfo : hp + max t.foot e.foot < W64 := hfoot
    by_cases hc : s.mem (ib + n) ≠ 0
    · obtain ⟨s1, r1, e1, fr1, vv1⟩ := emitRegionToPan_sound t ib ob hp vd s ht (by omega) h2
        (by omega) (by have := Nat.le_max_left t.foot e.foot; omega) (fun j => hin ⟨j.1, by omega⟩)
      refine ⟨s1, runs_ite_true (by simpa [PExp.eval] using hc) r1, ?_, fr1, vv1⟩
      have hc' : readMem s ib (n + 1) (Fin.last n) ≠ 0 := hc
      rw [e1]; simp only [Region.eval, hc', ne_eq, not_false_eq_true, ↓reduceIte]; rfl
    · obtain ⟨s1, r1, e1, fr1, vv1⟩ := emitRegionToPan_sound e ib ob hp vd s he (by omega) h2
        (by omega) (by have := Nat.le_max_right t.foot e.foot; omega) (fun j => hin ⟨j.1, by omega⟩)
      refine ⟨s1, runs_ite_false (by simpa [PExp.eval] using hc) r1, ?_, fr1, vv1⟩
      have hc' : readMem s ib (n + 1) (Fin.last n) = 0 := by
        show s.mem (ib + n) = 0; simpa using hc
      rw [e1]; simp only [Region.eval, hc', ne_eq, not_true_eq_false, ↓reduceIte]; rfl
  | _, _, .theta (k := k) n body, ib, ob, hp, vd, s, hw, h1, h2, h3, hfoot, hin => by
    have ⟨hn, hb⟩ : n < W64 ∧ body.wf := hw
    have hfo : hp + (k + body.foot) < W64 := hfoot
    obtain ⟨s1, r1, w1, fr1, vv1⟩ := cellWrites_spec ob (fun t => .load (.const (ib + t)))
      (fun t => s.mem (ib + t)) s k
      (fun t ht s2 _ hm => by simp only [PExp.eval]; exact hm _ (by omega))
    have hin1 : readMem s1 ob k = readMem s ib k := by
      funext j; simp only [readMem]; rw [w1 j.1 j.2]
    obtain ⟨s', r, ⟨inv, fr, vv⟩, _⟩ := forN_inv vd n _ hn
      (fun j t => readMem t ob k = iterate body.eval j (readMem s ib k) ∧
        (∀ x, x < hp → (x < ob ∨ ob + k ≤ x) → t.mem x = s.mem x) ∧ (∀ v, v < vd → t.vars v = s.vars v))
      (by
        intro j t _ hti ⟨hinv, hfr, hvv⟩
        have hlt : ∀ i : Fin k, t.mem (ob + i.1) < W64 := fun i => by
          have := congrFun hinv i
          simp only [readMem] at this
          rw [this]
          exact iterate_lt _ (body.eval_lt hb) j _ hin i
        obtain ⟨t1, rt1, et1, frt1, vvt1⟩ := emitRegionToPan_sound body ob hp (hp + k) (vd + 1) t hb
          (by omega) (by omega) (by omega) (by omega) hlt
        obtain ⟨t2, rt2, wt2, frt2, vvt2⟩ := cellWrites_spec ob (fun t => .load (.const (hp + t)))
          (fun i => t1.mem (hp + i)) t1 k
          (fun i hi s2 _ hm => by simp only [PExp.eval]; exact hm _ (by omega))
        refine ⟨t2, runs_seq rt1 rt2, by rw [vvt2, vvt1 vd (by omega), hti], ?_, ?_, ?_⟩
        · funext i
          simp only [readMem, setVar_mem]
          rw [wt2 i.1 i.2, iterate_succ', ← hinv, ← et1]; rfl
        · intro x hx hx'
          simp only [setVar_mem]
          rw [frt2 x hx', frt1 x (by omega) (by omega), hfr x hx hx']
        · intro v hv
          rw [setVar_ne _ _ _ _ (by omega), vvt2, vvt1 v (by omega), hvv v hv])
      s1
      ⟨hin1,
        fun x _ hx => by simp only [setVar_mem]; exact fr1 x hx,
        fun v hv => by rw [setVar_ne _ _ _ _ (by omega), vv1]⟩
    exact ⟨s', runs_seq r1 r, inv, fr, vv⟩
  | _, _, .matVec rows cols M, ib, ob, hp, vd, s, _, h1, h2, h3, hfoot, hin =>
    matVec_emit_spec rows cols M ib ob hp vd s h1 h2 h3 hfoot hin
  | _, _, .hadamard n, ib, ob, hp, vd, s, _, h1, h2, h3, hfoot, hin =>
    hadamard_emit_spec n ib ob hp vd s h1 h2 h3 (by simp only [Region.foot] at hfoot; omega) hin
  | _, _, .lut table, ib, ob, hp, vd, s, hw, h1, h2, h3, hfoot, hin =>
    lut_emit_spec table ib ob hp vd s h1 h2 h3 (Nat.le_of_lt hfoot)
      (show table.length < W64 ∧ ∀ x ∈ table, x < W64 from hw).1 hin
  | _, _, .optic fwd _, ib, ob, hp, vd, s, hw, h1, h2, h3, hfoot, hin =>
    emitRegionToPan_sound fwd ib ob hp vd s hw h1 h2 h3 hfoot hin

/-! ## 7. The untyped form -/

/-- The form the Rust builds, with ports counted at run time. `wire a f` has `f.length` outputs, output `j`
reading input `f[j] < a`; `matVec` carries its matrix row by row. -/
inductive URegion where
  | prim (op : BOp)
  | const (c : Nat)
  | wire (a : Nat) (f : List Nat)
  | seq (f g : URegion)
  | par (f g : URegion)
  | gamma (t e : URegion)
  | theta (n : Nat) (body : URegion)
  | matVec (rows cols : Nat) (M : List Nat)
  | hadamard (n : Nat)
  | lut (table : List Nat)
  deriving Repr

/-- The numbers of inputs and outputs, or `none` if two parts do not fit. -/
def checkShape : URegion → Option (Nat × Nat)
  | .prim _ => some (2, 1)
  | .const _ => some (0, 1)
  | .wire a f => if f.all (· < a) then some (a, f.length) else none
  | .seq f g =>
    match checkShape f, checkShape g with
    | some (a, b), some (b', c) => if b = b' then some (a, c) else none
    | _, _ => none
  | .par f g =>
    match checkShape f, checkShape g with
    | some (a, b), some (c, d) => some (a + c, b + d)
    | _, _ => none
  | .gamma t e =>
    match checkShape t, checkShape e with
    | some (n, m), some (n', m') => if n = n' ∧ m = m' then some (n + 1, m) else none
    | _, _ => none
  | .theta _ body =>
    match checkShape body with
    | some (k, k') => if k = k' then some (k, k) else none
    | none => none
  | .matVec rows cols M => if M.length = rows * cols then some (cols, rows) else none
  | .hadamard n => some (n + n, n)
  | .lut _ => some (1, 1)

def runIter (F : List Nat → Option (List Nat)) : Nat → List Nat → Option (List Nat)
  | 0, xs => some xs
  | n + 1, xs => match F xs with
    | some ys => runIter F n ys
    | none => none

/-- Evaluation, `none` when a port count is wrong. -/
def URegion.run : URegion → List Nat → Option (List Nat)
  | .prim op, xs => match xs with
    | [x, y] => some [evalBOp op x y]
    | _ => none
  | .const c, xs => if xs.length = 0 then some [c] else none
  | .wire a f, xs => if xs.length = a ∧ f.all (· < a) then some (f.map (fun i => xs.getD i 0)) else none
  | .seq f g, xs => match f.run xs with
    | some ys => g.run ys
    | none => none
  | .par f g, xs => match checkShape f with
    | some (a, _) => match f.run (xs.take a), g.run (xs.drop a) with
      | some ys, some zs => some (ys ++ zs)
      | _, _ => none
    | none => none
  | .gamma t e, xs => match xs.reverse with
    | [] => none
    | p :: rest => if p ≠ 0 then t.run rest.reverse else e.run rest.reverse
  | .theta n body, xs => runIter body.run n xs
  | .matVec rows cols M, xs =>
    if xs.length = cols ∧ M.length = rows * cols then
      some (List.ofFn fun i : Fin rows => psum (fun j => M.getD (i.1 * cols + j) 0 * xs.getD j 0) cols % P)
    else none
  | .hadamard n, xs =>
    if xs.length = n + n then some (List.ofFn fun i : Fin n => xs.getD i.1 0 * xs.getD (n + i.1) 0 % P)
    else none
  | .lut table, xs => match xs with
    | [x] => some [table.getD x 0]
    | _ => none

theorem runIter_len (F : List Nat → Option (List Nat)) (k : Nat)
    (hF : ∀ xs, xs.length = k → ∃ ys, F xs = some ys ∧ ys.length = k) :
    ∀ n xs, xs.length = k → ∃ ys, runIter F n xs = some ys ∧ ys.length = k
  | 0, xs, h => ⟨xs, rfl, h⟩
  | n + 1, xs, h => by
    obtain ⟨ys, hy, hl⟩ := hF xs h
    simp only [runIter, hy]
    exact runIter_len F k hF n ys hl

/-- An accepted term, run on as many inputs as inferred, gives as many outputs as inferred. -/
theorem checkShape_sound : ∀ (u : URegion) (a b : Nat), checkShape u = some (a, b) →
    ∀ xs : List Nat, xs.length = a → ∃ ys, u.run xs = some ys ∧ ys.length = b
  | .prim op, a, b, h, xs, hx => by
    simp only [checkShape, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match xs, hx with
    | [x, y], _ => exact ⟨_, rfl, rfl⟩
  | .const c, a, b, h, xs, hx => by
    simp only [checkShape, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[c], by simp [URegion.run, hx], rfl⟩
  | .wire a' f, a, b, h, xs, hx => by
    simp only [checkShape] at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨f.map (fun i => xs.getD i 0), ?_, ?_⟩
      · simp only [URegion.run]; rw [ite_t ⟨hx, hf⟩]
      · simp
    · simp at h
  | .seq f g, a, c, h, xs, hx => by
    simp only [checkShape] at h
    split at h
    · rename_i a₁ b₁ b₂ c₁ hf hg
      split at h
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ys, hy, hyl⟩ := checkShape_sound f _ _ hf xs hx
        obtain ⟨zs, hz, hzl⟩ := checkShape_sound g _ _ hg ys (by rw [hyl, hb])
        exact ⟨zs, by simp [URegion.run, hy, hz], hzl⟩
      · simp at h
    · simp at h
  | .par f g, ac, bd, h, xs, hx => by
    simp only [checkShape] at h
    split at h
    · rename_i a₁ b₁ c₁ d₁ hf hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ys, hy, hyl⟩ := checkShape_sound f _ _ hf (xs.take a₁) (by simp [hx])
      obtain ⟨zs, hz, hzl⟩ := checkShape_sound g _ _ hg (xs.drop a₁) (by simp [hx])
      exact ⟨ys ++ zs, by simp [URegion.run, hf, hy, hz], by simp [hyl, hzl]⟩
    · simp at h
  | .gamma t e, a, b, h, xs, hx => by
    simp only [checkShape] at h
    split at h
    · rename_i n₁ m₁ n₂ m₂ ht he
      split at h
      · rename_i hnm
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := hnm
        simp only [URegion.run]
        split
        · rename_i hr
          have h1 : xs.reverse.length = ([] : List Nat).length := congrArg List.length hr
          rw [List.length_reverse, hx] at h1; simp at h1
        · rename_i p rest hr
          have hl : rest.reverse.length = n₁ := by
            have h1 : xs.reverse.length = (p :: rest).length := congrArg List.length hr
            rw [List.length_reverse, List.length_cons, hx] at h1
            rw [List.length_reverse]; omega
          split
          · exact checkShape_sound t _ _ ht _ hl
          · exact checkShape_sound e _ _ he _ hl
      · simp at h
    · simp at h
  | .theta n body, a, b, h, xs, hx => by
    simp only [checkShape] at h
    split at h
    · rename_i k k' hb
      split at h
      · rename_i hk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hk
        exact runIter_len _ k (fun ys hys => checkShape_sound body k k hb ys hys) n xs hx
      · simp at h
    · simp at h
  | .matVec rows cols M, a, b, h, xs, hx => by
    simp only [checkShape] at h
    split at h
    · rename_i hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨List.ofFn fun i : Fin rows => psum (fun j => M.getD (i.1 * cols + j) 0 * xs.getD j 0) cols % P,
        ?_, ?_⟩
      · simp only [URegion.run]; rw [ite_t ⟨hx, hM⟩]
      · simp
    · simp at h
  | .hadamard n, a, b, h, xs, hx => by
    simp only [checkShape, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨List.ofFn fun i : Fin n => xs.getD i.1 0 * xs.getD (n + i.1) 0 % P, ?_, ?_⟩
    · simp only [URegion.run]; rw [ite_t hx]
    · simp
  | .lut table, a, b, h, xs, hx => by
    simp only [checkShape, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match xs, hx with
    | [x], _ => exact ⟨_, rfl, rfl⟩

/-- Entry `t` of the matrix row by row. -/
def flatRaw (rows cols : Nat) (M : Fin rows → Fin cols → Nat) (t : Nat) : Nat :=
  if h : t / cols < rows ∧ t % cols < cols then M ⟨t / cols, h.1⟩ ⟨t % cols, h.2⟩ else 0

/-- The untyped form of a region. An `optic` keeps its forward part. -/
def Region.toU : {a b : Nat} → Region a b → URegion
  | _, _, .prim op => .prim op
  | _, _, .const c => .const c
  | a, _, .wire f => .wire a (List.ofFn fun j => (f j).1)
  | _, _, .seq f g => .seq f.toU g.toU
  | _, _, .par f g => .par f.toU g.toU
  | _, _, .gamma t e => .gamma t.toU e.toU
  | _, _, .theta n body => .theta n body.toU
  | _, _, .matVec rows cols M => .matVec rows cols ((List.range (rows * cols)).map (flatRaw rows cols M))
  | _, _, .hadamard n => .hadamard n
  | _, _, .lut table => .lut table
  | _, _, .optic fwd _ => fwd.toU

/-- The untyped form of a region has its port counts. -/
theorem Region.toU_shape : ∀ {a b : Nat} (r : Region a b), checkShape r.toU = some (a, b)
  | _, _, .prim _ | _, _, .const _ | _, _, .hadamard _ | _, _, .lut _ => rfl
  | _, _, .wire f => by simp [Region.toU, checkShape]
  | _, _, .seq f g => by simp [Region.toU, checkShape, f.toU_shape, g.toU_shape]
  | _, _, .par f g => by simp [Region.toU, checkShape, f.toU_shape, g.toU_shape]
  | _, _, .gamma t e => by simp [Region.toU, checkShape, t.toU_shape, e.toU_shape]
  | _, _, .theta _ body => by simp [Region.toU, checkShape, body.toU_shape]
  | _, _, .matVec _ _ _ => by simp [Region.toU, checkShape]
  | _, _, .optic fwd _ => fwd.toU_shape

private theorem getD_ofFn {n : Nat} (v : Fin n → Nat) (i : Nat) (h : i < n) :
    (List.ofFn v).getD i 0 = v ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem take_ofFn_fst {a c : Nat} (v : Fin (a + c) → Nat) :
    (List.ofFn v).take a = List.ofFn (fstVec v) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [fstVec]

private theorem drop_ofFn_snd {a c : Nat} (v : Fin (a + c) → Nat) :
    (List.ofFn v).drop a = List.ofFn (sndVec v) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [sndVec]

private theorem ofFn_appendVec {b d : Nat} (x : Fin b → Nat) (y : Fin d → Nat) :
    List.ofFn x ++ List.ofFn y = List.ofFn (appendVec x y) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases h : i < b
    · rw [List.getElem_append_left (by simpa using h)]
      simp [appendVec, h]
    · rw [List.getElem_append_right (by simpa using h)]
      simp [appendVec, h]

private theorem flatRaw_eq (rows cols : Nat) (M : Fin rows → Fin cols → Nat) (i j : Nat)
    (hi : i < rows) (hj : j < cols) : flatRaw rows cols M (i * cols + j) = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hd : (i * cols + j) / cols = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (i * cols + j) % cols = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold flatRaw
  split
  · congr 1 <;> simp only [hd, hm]
  · rename_i h
    exact absurd ⟨by rw [hd]; exact hi, by rw [hm]; exact hj⟩ h

/-- The untyped form of a region, run on its inputs as a list, gives the region's outputs. -/
theorem Region.toU_run : ∀ {a b : Nat} (r : Region a b) (v : Fin a → Nat),
    r.toU.run (List.ofFn v) = some (List.ofFn (r.eval v))
  | _, _, .prim op, v => by
    simp [Region.toU, URegion.run, Region.eval, List.ofFn_succ]
  | _, _, .const c, v => by simp [Region.toU, URegion.run, Region.eval, List.ofFn_succ]
  | _, _, .wire f, v => by
    simp only [Region.toU, URegion.run]
    rw [ite_t (by simp)]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, Region.eval]
      exact getD_ofFn v _ _
  | _, _, .seq f g, v => by
    simp only [Region.toU, URegion.run, f.toU_run v]
    exact g.toU_run _
  | _, _, .par f g, v => by
    simp only [Region.toU, URegion.run, f.toU_shape, take_ofFn_fst, drop_ofFn_snd, f.toU_run,
      g.toU_run, ofFn_appendVec, Region.eval]
  | _, _, .gamma (n := n) t e, v => by
    have hr : (List.ofFn v).reverse = v (Fin.last n) :: (List.ofFn fun i : Fin n => v i.castSucc).reverse := by
      rw [List.ofFn_succ_last, List.reverse_append]
      rfl
    simp only [Region.toU, URegion.run, hr, List.reverse_reverse, Region.eval]
    by_cases h : v (Fin.last n) = 0
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
      exact e.toU_run _
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      exact t.toU_run _
  | _, _, .theta n body, v => by
    simp only [Region.toU, URegion.run, Region.eval]
    have hb := body.toU_run
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      simp only [runIter, hb v, iterate]
      exact ih _
  | _, _, .matVec rows cols M, v => by
    simp only [Region.toU, URegion.run]
    rw [ite_t (by simp)]
    congr 2
    funext i
    have hH : nsum cols (fun j => M i j * v j) =
        psum (fun t => if h : t < cols then M i ⟨t, h⟩ * v ⟨t, h⟩ else 0) cols := by
      rw [← nsum_psum]
      exact nsum_congr (fun j => by simp [j.2])
    simp only [Region.eval, hH]
    apply psum_mod_congr
    intro j hj
    have hrow : i.1 * cols + cols ≤ rows * cols := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.2
    have hget : ((List.range (rows * cols)).map (flatRaw rows cols M)).getD (i.1 * cols + j) 0 =
        flatRaw rows cols M (i.1 * cols + j) := by
      have hlt : i.1 * cols + j < rows * cols := by omega
      simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget, flatRaw_eq rows cols M i.1 j i.2 hj, getD_ofFn v j hj]
    simp [hj]
  | _, _, .hadamard n, v => by
    simp only [Region.toU, URegion.run]
    rw [ite_t (by simp)]
    congr 2
    funext i
    rw [getD_ofFn v i.1 (by omega), getD_ofFn v (n + i.1) (by omega)]
    rfl
  | _, _, .lut table, v => by simp [Region.toU, URegion.run, Region.eval, List.ofFn_succ]
  | _, _, .optic fwd _, v => by simpa only [Region.toU, Region.eval] using fwd.toU_run v

/-! ### Examples -/

/-- `(a, b) ↦ (b, a + b)`. -/
def fibBody : Region 2 2 :=
  .seq (.wire (fun j : Fin 3 => if j.1 = 0 then ⟨1, by decide⟩ else if j.1 = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩))
    (.par (.idR 1) (.prim .add))

def v01 : Fin 2 → Nat := fun i => if i.1 = 0 then 0 else 1

/-- One output fed to two inputs is refused by `checkShape`, and running it fails. -/
example :
    checkShape (.seq (.prim .sub) (.prim .add)) = none ∧
      (URegion.seq (.prim .sub) (.prim .add)).run [5, 3] = none := by decide

/-- Swapping the operands of `sub` passes the shape check and changes the result. -/
example :
    (Region.seq (.swapR 1 1) (.prim .sub)).eval (fun i => if i.1 = 0 then 5 else 3) ⟨0, by decide⟩ =
        W64 - 2 ∧
      (Region.prim .sub).eval (fun i => if i.1 = 0 then 5 else 3) ⟨0, by decide⟩ = 2 := by decide

/-- Swapping the two loop variables after each step changes the result. -/
example :
    (Region.theta 3 fibBody).eval v01 ⟨0, by decide⟩ = 2 ∧
      (Region.theta 3 (.seq fibBody (.swapR 1 1))).eval v01 ⟨0, by decide⟩ = 3 := by decide

/-- A loop body that drops a variable is refused, and running it fails. -/
example :
    checkShape (.theta 3 (.prim .add)) = none ∧ (URegion.theta 3 (.prim .add)).run [0, 1] = none := by
  decide

/-- A 2 × 2 matrix with three entries, or fed three ports, is refused, and running it fails. -/
example :
    checkShape (.matVec 2 2 [1, 2, 3]) = none ∧ (URegion.matVec 2 2 [1, 2, 3]).run [1, 1] = none ∧
      checkShape (.seq (.wire 1 [0, 0, 0]) (.matVec 2 2 [1, 2, 3, 4])) = none ∧
      (URegion.seq (.wire 1 [0, 0, 0]) (.matVec 2 2 [1, 2, 3, 4])).run [7] = none ∧
      checkShape (.seq (.wire 1 [0, 0]) (.matVec 2 2 [1, 2, 3, 4])) = some (1, 2) := by decide

/-- Division, remainder, unsigned `>=` and the shifts at their edge cases. -/
example :
    evalBOp .div 17 5 = 3 ∧ evalBOp .rem 17 5 = 2 ∧
      evalBOp .div 42 0 = W64 - 1 ∧ evalBOp .rem 42 0 = 42 ∧
      evalBOp .notLower 5 5 = 1 ∧ evalBOp .notLower 6 5 = 1 ∧ evalBOp .notLower 4 5 = 0 ∧
      evalBOp (.lsl 3) 5 0 = 40 ∧ evalBOp (.lsr 1) (W64 - 2) 0 = 9223372036854775807 ∧
      evalBOp (.asr 1) (W64 - 2) 0 = W64 - 1 ∧ evalBOp (.asr 1) 14 0 = 7 ∧
      evalBOp (.asr 64) (W64 - 1) 0 = W64 - 1 ∧ evalBOp (.asr 64) 14 0 = 0 := by decide

#assert_std_axioms lowerPanToRegion_sound emitRegionToPan_sound TReg.vjp_adjoint checkShape_sound
  Region.toU_run

end Dsig.Compiler.PanCatenaWeld
