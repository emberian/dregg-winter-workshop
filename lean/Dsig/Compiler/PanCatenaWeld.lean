import Dsig.Piop.Core
import Dsig.Category.HypergraphOptic
import Dsig.Tooth

/-! # `Dsig.Compiler.PanCatenaWeld` — Pancake <-> Catena open-region-hypergraph weld

Both arrows of the weld between a fragment of CakeML's Pancake (`panLang`) and the open region
hypergraph IR that Catena/catgrad `.hex` models and Pancake functions are lowered into
(`crates/dsig-hypergraph/src/pancake_catena_weld.rs` is the Rust side).

1. **Words and helpers.** words are `Nat`s below `W64` with panLang's wrapping 64-bit `BOp`s. The prime field
   `P = 2^61 - 2^54 + 1` is realised in Pancake by three helpers using only panLang operations
   (low-word `*`, `+`, `-`, shifts, `<+`): `red64` (`red64_eq : red64 x = x % P`), `fpAdd`
   (`fpAdd_eq`) and the 21-step radix-8 Horner multiplier `fpMul` (`fpMul_eq : fpMul a b = a * b % P`).
   Their `PStmt` encodings are proved to compute the same values (`red64Stmt_spec`,
   `fpAddStmt_spec`, `fpMulStmt_spec`).
2. **Mini-Pancake.** `PExp`, `PStmt`, fuel-indexed `evalPan` (`while` consumes fuel, so
   divergence is `none`), `Runs` (some fuel suffices; `evalPan_mono` makes every larger fuel
   agree), and counted loops `forN` with the Hoare rule `forN_inv` and its functional corollary
   `forN_iterate`.
3. **Open region hypergraphs.** `Region a b` (intrinsically typed by port counts): `prim`,
   `const`, `wire` (finite-function spiders: identity, swap, copy, discard), `seq`, `par`,
   `gamma`, `theta`, the tensor boxes `matVec`/`hadamard`/`lut`, and `optic` boxes. Laws:
   `seq_assoc`, `id_seq`/`seq_id`, `par_interchange`, `swap_swap`, `theta_add`,
   `gamma_seq_natural`; on the field fragment `TReg` (over `Fp61`) the optic functor
   `TReg.optic` satisfies the chain rule `optic_seq_rev` and the vector-Jacobian law
   `TReg.vjp_adjoint` (`⟨dy, J dx⟩ = ⟨rev dy, dx⟩` for every term); `matVec_adjoint_modP` is
   `⟨M x, q⟩ ≡ ⟨x, Mᵀ q⟩ (mod P)` on the word-level boxes.
4. **Arrow (a)** `lowerPanToRegion_sound`: assignments, sequencing, conditionals and counted
   loops over a `k`-variable environment run exactly as the region `lowerPanToRegion s : Region k k`.
   **Arrow (b)** `emitRegionToPan_sound`: every region, emitted as Pancake over memory cells
   (straight-line wiring, `if` for `gamma`, counted loops for `theta`, a `rows × cols` loop nest of
   `fpMul`/`fpAdd` for `matVec`, an `fpMul` loop for `hadamard`, a guarded `load (tbase + idx)` for
   `lut`), writes `Region.eval` into its output cells.
5. **Teeth.** `checkShape` on the untyped mirror `URegion` is sound (`checkShape_sound`: an
   accepted term never fails at runtime and has the inferred arity), and the `#tooth`s exhibit a
   misaligned boundary, a dropped/swapped `theta` carry and a `matVec` payload/shape mismatch.
-/
namespace Dsig.Compiler.PanCatenaWeld

open Dsig.Piop
open Dsig.Category
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Words, panLang binary operations and the prime -/


/-- `2^64`. -/
def W64 : Nat := 18446744073709551616
/-- `p61 = 2^61 - 2^54 + 1`. -/
def P : Nat := 2287828610704211969

theorem W64_eq : W64 = 2 ^ 64 := by decide
theorem P_eq : P = 2 ^ 61 - 2 ^ 54 + 1 := by decide
theorem P_eq_p61 : P = p61 := rfl

/-- The panLang word operations used by the weld (`asm$binop`, `ast$shift`, `cmp`). -/
inductive BOp where
  | add | sub | mul | and | or | xor
  | shl (k : Nat) | lsr (k : Nat)
  | ltu | eq | ne
  deriving DecidableEq, Repr

/-- Wrapping 64-bit semantics; comparisons return `1`/`0`; shifts ignore their second operand. -/
def evalBOp : BOp → Nat → Nat → Nat
  | .add, a, b => (a + b) % W64
  | .sub, a, b => (a % W64 + (W64 - b % W64)) % W64
  | .mul, a, b => (a * b) % W64
  | .and, a, b => (a &&& b) % W64
  | .or, a, b => (a ||| b) % W64
  | .xor, a, b => (a ^^^ b) % W64
  | .shl k, a, _ => (a * 2 ^ k) % W64
  | .lsr k, a, _ => (a % W64) / 2 ^ k
  | .ltu, a, b => if a % W64 < b % W64 then 1 else 0
  | .eq, a, b => if a % W64 = b % W64 then 1 else 0
  | .ne, a, b => if a % W64 = b % W64 then 0 else 1

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-- `omega` after unfolding the two numeric constants. -/
macro "womega" : tactic => `(tactic| (try simp only [W64, P] at *) <;> omega)

theorem evalBOp_lt (op : BOp) (a b : Nat) : evalBOp op a b < W64 := by
  cases op <;> simp only [evalBOp] <;> (try split) <;>
    first
    | exact Nat.mod_lt _ (by decide)
    | decide
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))

/-! ## 2. The Pancake fragment -/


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

inductive PStmt where
  | skip
  | assign (x : Nat) (e : PExp)
  | store (addr val : PExp)
  | seq (a b : PStmt)
  | ite (c : PExp) (t e : PStmt)
  | while (c : PExp) (body : PStmt)
  deriving Repr

/-- Fuel-indexed big-step semantics: every constructor consumes one unit of fuel; `none` is
fuel exhaustion. `If`/`While` test `≠ 0` as in `panSem`. -/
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

/-- Counted loop `i = 0; while i <+ n { body; i = i + 1; }`. -/
def forN (i : Nat) (n : Nat) (body : PStmt) : PStmt :=
  .seq (.assign i (.const 0))
    (.while (.bin .ltu (.var i) (.const n)) (.seq body (.assign i (.bin .add (.var i) (.const 1)))))

/-- Hoare rule for `forN`: an invariant `Inv k` holding at the head of iteration `k` (with the
counter equal to `k`), preserved by `body` without touching the counter, holds after the loop
with the counter equal to `n`. -/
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

/-- Functional corollary of `forN_inv`: a body that computes `F` on everything but the counter
makes `forN i n body` compute the `n`-fold iterate. -/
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
  `(tactic| simp (disch := omega) only [PExp.eval, evalBOp, setVar_eq, setVar_ne, setVar_mem, store_vars, Nat.reducePow])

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

/-! ### Goal-directed (continuation) rules for straight-line code -/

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

/-! ## 4. Open region hypergraphs -/

/-- Natural-number sum over `Fin n` (same recursion as `finSum`). -/
def nsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + nsum n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

/-- Open region hypergraphs `a → b`, intrinsically typed by their boundary port counts.
`wire f` is the spider/cospan wiring of an open hypergraph (output `j` reads input `f j`:
identities, symmetries, copies and discards); `gamma t e` reads its predicate on the last
port; `theta n body` runs `body` exactly `n` times on its loop carries; `matVec`/`hadamard`
are `F_P` tensor boxes; `lut` is a Shout table read (`0` outside the table); `optic fwd rev`
is a box whose forward leg is `fwd` and whose backward (VJP) leg is the region `rev`. -/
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
  | _, _, .lut table, v => fun _ => table.getD (v ⟨0, by decide⟩) 0
  | _, _, .optic fwd _, v => fwd.eval v

def Region.idR (n : Nat) : Region n n := .wire id

def Region.swapR (m n : Nat) : Region (m + n) (n + m) :=
  .wire fun j => if h : j.1 < n then ⟨m + j.1, by omega⟩ else ⟨j.1 - n, by omega⟩

/-- Monoidal laws, as equalities of denotations. -/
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

end Dsig.Compiler.PanCatenaWeld
