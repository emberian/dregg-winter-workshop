import PanZk.Zkvm.WordCompile
import PanZk.Layerless.ConservationKernel

/-!
# `PanZk.Layerless.WprgEmit` — the conservation kernel compiled to `WPRG` bytes

The fixed-shape (`K = 4`) conservation kernel is written once, as a pure word program
(`PureStmt 25`). It is lowered by the verified `lowerPanToRegion` arrow to a `Region 25 25`, then by
`PanZk.Zkvm.WordCompile.compileWordRegion` to a 64-bit `WordCircuit`, and serialized by the `WPRG`
v1 codec. There is no second hand-written copy of the kernel: a prover or verifier loads
`conservationKernelWprg`.

Word layout of the 25 input/output words:

| words | meaning |
|---|---|
| `0, 1` | input-sum accumulator `(lo, hi)` (scratch; overwritten) |
| `2, 3` | output-sum accumulator `(lo, hi)` (scratch; overwritten) |
| `4` | verdict (output: `1` accept, `0` reject) |
| `5, 6` | fee-seen flag and carry/compare scratch (overwritten) |
| `7, 8` | native asset id, burned fee |
| `9 + 4i .. 12 + 4i` | leg `i`: `asset_id`, amount, direction (`≠ 0` creates a note), `sameNext` |

The two-word accumulators hold `lo + 2^64·hi` with explicit carry rows, so `K = 4` amounts plus
the fee never wrap (`ConservationKernel.run_sum_lt`).

Main results:
* `lower_eval_execEnv`: the region denotation of any `PureStmt` is its direct environment
  semantics.
* `kernel_exec`: the verdict word of the program equals `accepts true` of the decoded legs.
* `conservationWprg_sound_iff`: a satisfying 64-bit word trace of the compiled circuit with
  verdict word `1` exists **iff** the decoded legs carry a canonical run declaration and conserve
  every asset (`accepts_iff`).
* `conservationKernelWprg_decode`: the shipped bytes decode back to exactly that circuit.
-/

namespace PanZk.Layerless.WprgEmit

open Dsig.Compiler.PanCatenaWeld
open PanZk.Zkvm.WordCompile
open PanZk.Layerless.Conservation

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## 1. Direct environment semantics of the pure word fragment -/

def evalEnv {k : Nat} : PureExp k → (Fin k → Nat) → Nat
  | .const c, _ => c
  | .var x, v => v x
  | .bin op a b, v => evalBOp op (evalEnv a v) (evalEnv b v)

def execEnv {k : Nat} : PureStmt k → (Fin k → Nat) → (Fin k → Nat)
  | .assign x e, v => fun j => if j = x then evalEnv e v else v j
  | .seq a b, v => execEnv b (execEnv a v)
  | .ite c t e, v => if evalEnv c v ≠ 0 then execEnv t v else execEnv e v
  | .rep n b, v => iterate (execEnv b) n v

theorem lowerExp_evalEnv {k : Nat} : ∀ (e : PureExp k) (v : Fin k → Nat),
    (lowerExp e).eval v ⟨0, by decide⟩ = evalEnv e v
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .bin op a b, v => by
    simp only [lowerExp, Region.eval, fst_dup, snd_dup, evalEnv]
    rw [← lowerExp_evalEnv a v, ← lowerExp_evalEnv b v]
    rfl

/-- **The region arrow computes the environment semantics (`lower_eval_execEnv`).** -/
theorem lower_eval_execEnv {k : Nat} : ∀ s : PureStmt k, (lowerPanToRegion s).eval = execEnv s
  | .assign x e => by
    funext v y
    simp only [lowerPanToRegion, Region.eval, Region.idR, fst_dup, snd_dup, id, execEnv]
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte]
      rw [appendVec_last, lowerExp_evalEnv]
    · rw [ite_f hy, appendVec_castSucc, ite_f hy]
  | .seq a b => by
    funext v
    simp only [lowerPanToRegion, Region.eval, execEnv, lower_eval_execEnv a, lower_eval_execEnv b]
  | .ite c t e => by
    funext v
    simp only [lowerPanToRegion, Region.eval, Region.idR, fst_dup, snd_dup, id, appendVec_last,
      appendVec_castSucc, execEnv, lower_eval_execEnv t, lower_eval_execEnv e]
    rw [lowerExp_evalEnv]
  | .rep n b => by
    funext v
    simp only [lowerPanToRegion, Region.eval, execEnv, lower_eval_execEnv b]

/-! ## 2. The kernel as a word program -/

/-- Word index `n` of the 25-word environment. -/
def fv (n : Nat) : Fin 25 := ⟨n % 25, Nat.mod_lt _ (by decide)⟩

def ev (n : Nat) : PureExp 25 := .var (fv n)
def bop (op : BOp) (a b : PureExp 25) : PureExp 25 := .bin op a b
def asg (n : Nat) (e : PureExp 25) : PureStmt 25 := .assign (fv n) e
def skipS : PureStmt 25 := asg 6 (ev 6)

/-- `(lo, hi) += x` with an explicit carry word in scratch word `6`. -/
def addTo (lo hi m : Nat) : PureStmt 25 :=
  .seq (asg lo (bop .add (ev lo) (ev m)))
    (.seq (asg 6 (bop .ltu (ev lo) (ev m))) (asg hi (bop .add (ev hi) (ev 6))))

/-- `ok := ok & (word a == word b)` through scratch word `6`. -/
def andEq (a b : Nat) : PureStmt 25 :=
  .seq (asg 6 (bop .eq (ev a) (ev b))) (asg 4 (bop .and (ev 4) (ev 6)))

/-- `ok := ok & (word a <u word b)`. -/
def andLtu (a b : Nat) : PureStmt 25 :=
  .seq (asg 6 (bop .ltu (ev a) (ev b))) (asg 4 (bop .and (ev 4) (ev 6)))

/-- Close the run whose asset is word `a`: burn the fee into the output sum if `a` is native,
compare both accumulator words, and reset. -/
def closeS (a : Nat) : PureStmt 25 :=
  .seq (.ite (bop .eq (ev a) (ev 7)) (.seq (addTo 2 3 8) (asg 5 (.const 1))) skipS)
    (.seq (andEq 0 2)
      (.seq (andEq 1 3)
        (.seq (asg 0 (.const 0)) (.seq (asg 1 (.const 0))
          (.seq (asg 2 (.const 0)) (asg 3 (.const 0)))))))

/-- Add leg `i`'s amount to the output or input accumulator. -/
def addLegS (i : Nat) : PureStmt 25 :=
  .ite (ev (11 + 4 * i)) (addTo 2 3 (10 + 4 * i)) (addTo 0 1 (10 + 4 * i))

/-- A non-last leg `i`: accumulate, then either continue the run (asset must equal the next
leg's) or close it and check the strict boundary `asset_i < asset_{i+1}`. -/
def legS (i : Nat) : PureStmt 25 :=
  .seq (addLegS i)
    (.ite (ev (12 + 4 * i)) (andEq (9 + 4 * i) (13 + 4 * i))
      (.seq (closeS (9 + 4 * i)) (andLtu (9 + 4 * i) (13 + 4 * i))))

def lastS : PureStmt 25 := .seq (addLegS 3) (closeS 21)

def initS : PureStmt 25 :=
  .seq (asg 0 (.const 0)) (.seq (asg 1 (.const 0)) (.seq (asg 2 (.const 0))
    (.seq (asg 3 (.const 0)) (.seq (asg 4 (.const 1)) (asg 5 (.const 0))))))

/-- `ok := ok & (seen | fee == 0)`. -/
def finalS : PureStmt 25 :=
  .seq (asg 6 (bop .eq (ev 8) (.const 0)))
    (.seq (asg 6 (bop .or (ev 5) (ev 6))) (asg 4 (bop .and (ev 4) (ev 6))))

/-- The `K = 4` conservation kernel. -/
def kernelS : PureStmt 25 :=
  .seq initS (.seq (legS 0) (.seq (legS 1) (.seq (legS 2) (.seq lastS finalS))))

/-! ## 3. Decoding the input words -/

def legOf (v : Fin 25 → Nat) (i : Nat) : Leg :=
  ⟨v (fv (9 + 4 * i)), v (fv (10 + 4 * i)), decide (v (fv (11 + 4 * i)) ≠ 0),
    decide (v (fv (12 + 4 * i)) ≠ 0)⟩

def legsOf (v : Fin 25 → Nat) : List Leg := [legOf v 0, legOf v 1, legOf v 2, legOf v 3]

def tgtOf (v : Fin 25 → Nat) : Target := Target.fee (v (fv 7)) (v (fv 8))

/-! ## 4. Word-level gadget facts -/

theorem evalBOp_add_lt (a b : Nat) : evalBOp .add a b < W64 := by
  simp only [evalBOp]; exact Nat.mod_lt _ (by decide)

theorem evalBOp_eq_of_lt {a b : Nat} (ha : a < W64) (hb : b < W64) :
    evalBOp .eq a b = if a = b then 1 else 0 := by
  simp [evalBOp, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evalBOp_ltu_of_lt {a b : Nat} (ha : a < W64) (hb : b < W64) :
    evalBOp .ltu a b = if a < b then 1 else 0 := by
  simp [evalBOp, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evalBOp_and01 (b c : Bool) :
    evalBOp .and (if b then 1 else 0) (if c then 1 else 0) = if (b && c) then 1 else 0 := by
  cases b <;> cases c <;> decide

theorem evalBOp_or01 (b c : Bool) :
    evalBOp .or (if b then 1 else 0) (if c then 1 else 0) = if (b || c) then 1 else 0 := by
  cases b <;> cases c <;> decide

theorem ite01_lt (b : Bool) : (if b then 1 else 0) < W64 := by
  cases b <;> decide

/-- **Two-word carry addition (`add128_step`).** -/
theorem add128_step (lo hi x : Nat) (hlo : lo < W64) (hx : x < W64) (hh : hi + 1 < W64) :
    evalBOp .add lo x < W64 ∧
      evalBOp .add hi (evalBOp .ltu (evalBOp .add lo x) x) ≤ hi + 1 ∧
      evalBOp .add lo x + W64 * evalBOp .add hi (evalBOp .ltu (evalBOp .add lo x) x) =
        lo + W64 * hi + x := by
  have hs : evalBOp .add lo x < W64 := evalBOp_add_lt lo x
  rw [evalBOp_ltu_of_lt hs hx]
  have hadd : evalBOp .add lo x = (lo + x) % W64 := rfl
  rw [hadd] at hs ⊢
  by_cases hc : (lo + x) % W64 < x
  · simp only [hc, ↓reduceIte]
    have h1 : evalBOp .add hi 1 = (hi + 1) % W64 := rfl
    rw [h1]
    simp only [W64] at *
    omega
  · simp only [hc, ↓reduceIte]
    have h0 : evalBOp .add hi 0 = (hi + 0) % W64 := rfl
    rw [h0]
    simp only [W64] at *
    omega

/-! ## 5. Block specifications -/

/-- The abstract kernel state `s` is held in words `0..5` of `v`, with accumulator high words at
most `n`. -/
structure Enc (v : Fin 25 → Nat) (s : KSt) (n : Nat) : Prop where
  cLo : v (fv 0) < W64
  dLo : v (fv 2) < W64
  cHi : v (fv 1) ≤ n
  dHi : v (fv 3) ≤ n
  cred : v (fv 0) + W64 * v (fv 1) = s.cred
  deb : v (fv 2) + W64 * v (fv 3) = s.deb
  ok : v (fv 4) = if s.ok then 1 else 0
  seen : v (fv 5) = if s.seen then 1 else 0

/-- Words `7..24` (the inputs) agree with `v0`. -/
def Agree (v v0 : Fin 25 → Nat) : Prop := ∀ j : Fin 25, 7 ≤ j.val → v j = v0 j

theorem Enc.mono {v : Fin 25 → Nat} {s : KSt} {n m : Nat} (h : Enc v s n) (hnm : n ≤ m) :
    Enc v s m :=
  ⟨h.cLo, h.dLo, Nat.le_trans h.cHi hnm, Nat.le_trans h.dHi hnm, h.cred, h.deb, h.ok, h.seen⟩

@[simp] theorem execEnv_asg (n : Nat) (e : PureExp 25) (v : Fin 25 → Nat) :
    execEnv (asg n e) v = fun j => if j = fv n then evalEnv e v else v j := rfl

@[simp] theorem execEnv_seq (a b : PureStmt 25) (v : Fin 25 → Nat) :
    execEnv (.seq a b) v = execEnv b (execEnv a v) := rfl

@[simp] theorem execEnv_ite (c : PureExp 25) (a b : PureStmt 25) (v : Fin 25 → Nat) :
    execEnv (.ite c a b) v = if evalEnv c v ≠ 0 then execEnv a v else execEnv b v := rfl

@[simp] theorem evalEnv_ev (n : Nat) (v : Fin 25 → Nat) : evalEnv (ev n) v = v (fv n) := rfl
@[simp] theorem evalEnv_bop (op : BOp) (a b : PureExp 25) (v : Fin 25 → Nat) :
    evalEnv (bop op a b) v = evalBOp op (evalEnv a v) (evalEnv b v) := rfl
@[simp] theorem evalEnv_const (c : Nat) (v : Fin 25 → Nat) :
    evalEnv (.const c : PureExp 25) v = c := rfl

theorem addTo_spec (lo hi m : Nat) (v : Fin 25 → Nat)
    (h1 : fv lo ≠ fv hi) (h2 : fv lo ≠ fv 6) (h3 : fv hi ≠ fv 6)
    (h4 : fv m ≠ fv lo) (h5 : fv m ≠ fv hi) (h6 : fv m ≠ fv 6)
    (hl : v (fv lo) < W64) (hx : v (fv m) < W64) (hh : v (fv hi) + 1 < W64) :
    execEnv (addTo lo hi m) v (fv lo) < W64 ∧
      execEnv (addTo lo hi m) v (fv hi) ≤ v (fv hi) + 1 ∧
      execEnv (addTo lo hi m) v (fv lo) + W64 * execEnv (addTo lo hi m) v (fv hi) =
        v (fv lo) + W64 * v (fv hi) + v (fv m) ∧
      ∀ j, j ≠ fv lo → j ≠ fv hi → j ≠ fv 6 → execEnv (addTo lo hi m) v j = v j := by
  have h1' := Ne.symm h1
  have h2' := Ne.symm h2
  have h3' := Ne.symm h3
  have h4' := Ne.symm h4
  have h5' := Ne.symm h5
  have h6' := Ne.symm h6
  obtain ⟨a1, a2, a3⟩ := add128_step (v (fv lo)) (v (fv hi)) (v (fv m)) hl hx hh
  simp only [addTo, execEnv_seq, execEnv_asg, evalEnv_bop, evalEnv_ev, ite_true, h1, h2, h3,
    h4, h5, h6, h1', h2', h3', h4', h5', h6', ite_false]
  refine ⟨a1, a2, a3, fun j hj1 hj2 hj3 => ?_⟩
  simp [hj1, hj2, hj3]

/-! ### Frame: a program only changes the words it assigns -/

def writes {k : Nat} : PureStmt k → List (Fin k)
  | .assign x _ => [x]
  | .seq a b => writes a ++ writes b
  | .ite _ t e => writes t ++ writes e
  | .rep _ b => writes b

theorem iterate_frame {α : Type} (F : (Fin 25 → α) → (Fin 25 → α)) (j : Fin 25)
    (hF : ∀ v, F v j = v j) : ∀ (n : Nat) (v : Fin 25 → α), iterate F n v j = v j
  | 0, _ => rfl
  | n + 1, v => by
    show iterate F n (F v) j = v j
    rw [iterate_frame F j hF n (F v), hF]

theorem execEnv_frame : ∀ (s : PureStmt 25) (v : Fin 25 → Nat) (j : Fin 25),
    j ∉ writes s → execEnv s v j = v j
  | .assign x _, v, j, h => by
    have : j ≠ x := fun e => h (by simp [writes, e])
    simp [execEnv, this]
  | .seq a b, v, j, h => by
    simp only [writes, List.mem_append, not_or] at h
    simp only [execEnv]
    rw [execEnv_frame b _ j h.2, execEnv_frame a v j h.1]
  | .ite c t e, v, j, h => by
    simp only [writes, List.mem_append, not_or] at h
    simp only [execEnv]
    split
    · exact execEnv_frame t v j h.1
    · exact execEnv_frame e v j h.2
  | .rep n b, v, j, h => by
    simp only [writes] at h
    exact iterate_frame (execEnv b) j (fun w => execEnv_frame b w j h) n v

theorem agree_of_writes (s : PureStmt 25) (h : ∀ x ∈ writes s, x.val < 7) (v v0 : Fin 25 → Nat)
    (hv : Agree v v0) : Agree (execEnv s v) v0 := by
  intro j hj
  rw [execEnv_frame s v j (fun hm => by have := h j hm; omega)]
  exact hv j hj

theorem fv_val {n : Nat} (h : n < 25) : (fv n).val = n := by simp [fv, Nat.mod_eq_of_lt h]

theorem fv_ne {a b : Nat} (ha : a < 25) (hb : b < 25) (h : a ≠ b) : fv a ≠ fv b := by
  intro e; apply h; rw [← fv_val ha, ← fv_val hb, e]

theorem agree_read {v v0 : Fin 25 → Nat} (hv : Agree v v0) {n : Nat} (h7 : 7 ≤ n) (h25 : n < 25) :
    v (fv n) = v0 (fv n) := hv (fv n) (by rw [fv_val h25]; exact h7)

/-! ### Comparison gadgets -/

theorem andEq_spec (a b : Nat) (v : Fin 25 → Nat) (ok : Bool)
    (hok : v (fv 4) = if ok then 1 else 0) (ha : v (fv a) < W64) (hb : v (fv b) < W64) :
    execEnv (andEq a b) v (fv 4) = (if (ok && decide (v (fv a) = v (fv b))) then 1 else 0) ∧
      ∀ j, j ≠ fv 4 → j ≠ fv 6 → execEnv (andEq a b) v j = v j := by
  have h46 : fv 4 ≠ fv 6 := by decide
  refine ⟨?_, fun j h1 h2 => by simp [andEq, h1, h2]⟩
  simp only [andEq, execEnv_seq, execEnv_asg, evalEnv_bop, evalEnv_ev, ite_true, h46, ite_false]
  rw [hok, evalBOp_eq_of_lt ha hb]
  have : (if v (fv a) = v (fv b) then 1 else 0) = (if decide (v (fv a) = v (fv b)) then 1 else 0) := by
    by_cases h : v (fv a) = v (fv b) <;> simp [h]
  rw [this, evalBOp_and01]

theorem andLtu_spec (a b : Nat) (v : Fin 25 → Nat) (ok : Bool)
    (hok : v (fv 4) = if ok then 1 else 0) (ha : v (fv a) < W64) (hb : v (fv b) < W64) :
    execEnv (andLtu a b) v (fv 4) = (if (ok && decide (v (fv a) < v (fv b))) then 1 else 0) ∧
      ∀ j, j ≠ fv 4 → j ≠ fv 6 → execEnv (andLtu a b) v j = v j := by
  have h46 : fv 4 ≠ fv 6 := by decide
  refine ⟨?_, fun j h1 h2 => by simp [andLtu, h1, h2]⟩
  simp only [andLtu, execEnv_seq, execEnv_asg, evalEnv_bop, evalEnv_ev, ite_true, h46, ite_false]
  rw [hok, evalBOp_ltu_of_lt ha hb]
  have : (if v (fv a) < v (fv b) then 1 else 0) = (if decide (v (fv a) < v (fv b)) then 1 else 0) := by
    by_cases h : v (fv a) < v (fv b) <;> simp [h]
  rw [this, evalBOp_and01]

/-! ### Block lemmas -/

theorem initS_spec (v : Fin 25 → Nat) : Enc (execEnv initS v) KSt.init 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [initS, KSt.init, W64, show fv 0 ≠ fv 1 by decide, show fv 0 ≠ fv 2 by decide,
      show fv 0 ≠ fv 3 by decide, show fv 0 ≠ fv 4 by decide, show fv 0 ≠ fv 5 by decide,
      show fv 1 ≠ fv 2 by decide, show fv 1 ≠ fv 3 by decide, show fv 1 ≠ fv 4 by decide,
      show fv 1 ≠ fv 5 by decide, show fv 2 ≠ fv 3 by decide, show fv 2 ≠ fv 4 by decide,
      show fv 2 ≠ fv 5 by decide, show fv 3 ≠ fv 4 by decide, show fv 3 ≠ fv 5 by decide,
      show fv 4 ≠ fv 5 by decide, show fv 1 ≠ fv 0 by decide, show fv 2 ≠ fv 0 by decide,
      show fv 3 ≠ fv 0 by decide, show fv 4 ≠ fv 0 by decide, show fv 5 ≠ fv 0 by decide,
      show fv 2 ≠ fv 1 by decide, show fv 3 ≠ fv 1 by decide, show fv 4 ≠ fv 1 by decide,
      show fv 5 ≠ fv 1 by decide, show fv 3 ≠ fv 2 by decide, show fv 4 ≠ fv 2 by decide,
      show fv 5 ≠ fv 2 by decide, show fv 4 ≠ fv 3 by decide, show fv 5 ≠ fv 3 by decide,
      show fv 5 ≠ fv 4 by decide]

theorem addLegS_spec (i : Nat) (hi : i ≤ 3) (v v0 : Fin 25 → Nat) (s : KSt) (n : Nat)
    (he : Enc v s n) (hag : Agree v v0) (hin : ∀ j, v0 j < W64) (hn : n + 1 < W64) :
    Enc (execEnv (addLegS i) v) (addLeg (legOf v0 i) s) (n + 1) := by
  have hamt := agree_read hag (n := 10 + 4 * i) (by omega) (by omega)
  have hout := agree_read hag (n := 11 + 4 * i) (by omega) (by omega)
  have hx : v (fv (10 + 4 * i)) < W64 := hamt ▸ hin _
  have ne := fun (a b : Nat) (ha : a < 25) (hb : b < 25) (h : a ≠ b) => fv_ne ha hb h
  simp only [addLegS, execEnv_ite, evalEnv_ev]
  by_cases ho : v0 (fv (11 + 4 * i)) = 0
  · -- consumes a note: input accumulator
    have hl : (legOf v0 i).isOut = false := by simp [legOf, ho]
    simp only [hout, ho, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4⟩ := addTo_spec 0 1 (10 + 4 * i) v (by decide) (by decide) (by decide)
      (ne _ _ (by omega) (by decide) (by omega)) (ne _ _ (by omega) (by decide) (by omega))
      (ne _ _ (by omega) (by decide) (by omega)) he.cLo hx (by have := he.cHi; omega)
    have k2 := a4 (fv 2) (by decide) (by decide) (by decide)
    have k3 := a4 (fv 3) (by decide) (by decide) (by decide)
    have k4 := a4 (fv 4) (by decide) (by decide) (by decide)
    have k5 := a4 (fv 5) (by decide) (by decide) (by decide)
    refine ⟨a1, k2 ▸ he.dLo, by have := he.cHi; omega, by rw [k3]; have := he.dHi; omega, ?_,
      ?_, ?_, ?_⟩
    · rw [a3, he.cred, addLeg_cred, hl, hamt]; simp [legOf]
    · rw [k2, k3, he.deb, addLeg_deb, hl]; simp
    · rw [k4, he.ok, addLeg_ok]
    · rw [k5, he.seen, addLeg_seen]
  · -- creates a note: output accumulator
    have hl : (legOf v0 i).isOut = true := by simp [legOf, ho]
    simp only [hout, ho, ne_eq, not_false_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4⟩ := addTo_spec 2 3 (10 + 4 * i) v (by decide) (by decide) (by decide)
      (ne _ _ (by omega) (by decide) (by omega)) (ne _ _ (by omega) (by decide) (by omega))
      (ne _ _ (by omega) (by decide) (by omega)) he.dLo hx (by have := he.dHi; omega)
    have k0 := a4 (fv 0) (by decide) (by decide) (by decide)
    have k1 := a4 (fv 1) (by decide) (by decide) (by decide)
    have k4 := a4 (fv 4) (by decide) (by decide) (by decide)
    have k5 := a4 (fv 5) (by decide) (by decide) (by decide)
    refine ⟨k0 ▸ he.cLo, a1, by rw [k1]; have := he.cHi; omega, by have := he.dHi; omega, ?_,
      ?_, ?_, ?_⟩
    · rw [k0, k1, he.cred, addLeg_cred, hl]; simp
    · rw [a3, he.deb, addLeg_deb, hl, hamt]; simp [legOf]
    · rw [k4, he.ok, addLeg_ok]
    · rw [k5, he.seen, addLeg_seen]

theorem writes_closeS (a : Nat) : writes (closeS a) = writes (closeS 0) := rfl

theorem writes_closeS_lt (a : Nat) : ∀ x ∈ writes (closeS a), x.val < 7 := by
  rw [writes_closeS]; decide

theorem writes_addLegS_lt (i : Nat) : ∀ x ∈ writes (addLegS i), x.val < 7 := by
  rw [show writes (addLegS i) = writes (addLegS 0) from rfl]; decide

theorem writes_legS_lt (i : Nat) : ∀ x ∈ writes (legS i), x.val < 7 := by
  rw [show writes (legS i) = writes (legS 0) from rfl]; decide

/-- Reading a word that four trailing zero-assignments to words `0..3` do not touch. -/
theorem resets_read (w : Fin 25 → Nat) (j : Fin 25) (h0 : j ≠ fv 0) (h1 : j ≠ fv 1) (h2 : j ≠ fv 2)
    (h3 : j ≠ fv 3) :
    execEnv (asg 3 (.const 0)) (execEnv (asg 2 (.const 0)) (execEnv (asg 1 (.const 0))
      (execEnv (asg 0 (.const 0)) w))) j = w j := by
  simp [h0, h1, h2, h3]

theorem resets_zero (w : Fin 25 → Nat) (j : Nat) (hj : j < 4) :
    execEnv (asg 3 (.const 0)) (execEnv (asg 2 (.const 0)) (execEnv (asg 1 (.const 0))
      (execEnv (asg 0 (.const 0)) w))) (fv j) = 0 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> decide

theorem pair_eq_iff {a b c d : Nat} (ha : a < W64) (hc : c < W64) :
    (decide (a = c) && decide (b = d)) = (a + W64 * b == c + W64 * d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp only [W64] at *
  omega

theorem closeS_spec (a : Nat) (ha : 7 ≤ a) (ha' : a < 25) (v v0 : Fin 25 → Nat) (s : KSt) (n : Nat)
    (he : Enc v s n) (hag : Agree v v0) (hin : ∀ j, v0 j < W64) (hn : n + 1 < W64) :
    Enc (execEnv (closeS a) v) (closeRun (tgtOf v0) (v0 (fv a)) s) 0 := by
  have hA := agree_read hag ha ha'
  have h7 := agree_read hag (n := 7) (by decide) (by decide)
  have h8 := agree_read hag (n := 8) (by decide) (by decide)
  have hAw : v (fv a) < W64 := hA ▸ hin _
  have h7w : v (fv 7) < W64 := h7 ▸ hin _
  have h8w : v (fv 8) < W64 := h8 ▸ hin _
  simp only [closeS, execEnv_seq]
  generalize hv1 : execEnv (.ite (bop .eq (ev a) (ev 7)) (.seq (addTo 2 3 8) (asg 5 (.const 1))) skipS) v = v1
  have P1 : v1 (fv 0) = v (fv 0) ∧ v1 (fv 1) = v (fv 1) ∧ v1 (fv 4) = v (fv 4) ∧
      v1 (fv 2) < W64 ∧
      v1 (fv 2) + W64 * v1 (fv 3) = s.deb + (if v0 (fv a) = v0 (fv 7) then v0 (fv 8) else 0) ∧
      v1 (fv 5) = (if (s.seen || decide (v0 (fv a) = v0 (fv 7))) then 1 else 0) := by
    rw [← hv1, execEnv_ite]
    have hcond : evalEnv (bop .eq (ev a) (ev 7)) v = if v0 (fv a) = v0 (fv 7) then 1 else 0 := by
      simp only [evalEnv_bop, evalEnv_ev]
      rw [evalBOp_eq_of_lt hAw h7w, hA, h7]
    by_cases hq : v0 (fv a) = v0 (fv 7)
    · rw [if_pos (by rw [hcond, if_pos hq]; decide)]
      simp only [hq, decide_true, Bool.or_true, ↓reduceIte, execEnv_seq, execEnv_asg, evalEnv_const]
      obtain ⟨a1, _, a3, a4⟩ := addTo_spec 2 3 8 v (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) he.dLo h8w (by have := he.dHi; omega)
      have k0 := a4 (fv 0) (by decide) (by decide) (by decide)
      have k1 := a4 (fv 1) (by decide) (by decide) (by decide)
      have k4 := a4 (fv 4) (by decide) (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_neg (by decide)]; exact k0
      · rw [if_neg (by decide)]; exact k1
      · rw [if_neg (by decide)]; exact k4
      · rw [if_neg (by decide)]; exact a1
      · rw [if_neg (by decide), if_neg (by decide), a3, he.deb, h8]
      · simp
    · rw [if_neg (by rw [hcond, if_neg hq]; decide)]
      simp only [hq, ↓reduceIte, skipS, execEnv_asg, evalEnv_ev, decide_false, Bool.or_false,
        Nat.add_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_neg (by decide)]
      · rw [if_neg (by decide)]
      · rw [if_neg (by decide)]
      · rw [if_neg (by decide)]; exact he.dLo
      · rw [if_neg (by decide), if_neg (by decide)]; exact he.deb
      · rw [if_neg (by decide)]; exact he.seen
  obtain ⟨p0, p1, p4, p2, pdeb, p5⟩ := P1
  -- first comparison
  have hok1 : v1 (fv 4) = if s.ok then 1 else 0 := p4.trans he.ok
  obtain ⟨q4, q⟩ := andEq_spec 0 2 v1 s.ok hok1 (p0 ▸ he.cLo) p2
  generalize hv2 : execEnv (andEq 0 2) v1 = v2 at q4 q
  have hv2_1 : v2 (fv 1) = v1 (fv 1) := q (fv 1) (by decide) (by decide)
  have hv2_3 : v2 (fv 3) = v1 (fv 3) := q (fv 3) (by decide) (by decide)
  have hv2_5 : v2 (fv 5) = v1 (fv 5) := q (fv 5) (by decide) (by decide)
  have hlt1 : v2 (fv 1) < W64 := by rw [hv2_1, p1]; have := he.cHi; simp only [W64] at *; omega
  have hlt3 : v2 (fv 3) < W64 := by
    rw [hv2_3]
    have hd := pdeb
    have := he.deb
    have hb := hin (fv 8)
    have := he.dHi
    have := he.dLo
    simp only [W64] at *
    split at hd <;> omega
  obtain ⟨r4, r⟩ := andEq_spec 1 3 v2 _ q4 hlt1 hlt3
  generalize hv3 : execEnv (andEq 1 3) v2 = v3 at r4 r
  have hv3_5 : v3 (fv 5) = v1 (fv 5) := (r (fv 5) (by decide) (by decide)).trans hv2_5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [resets_zero v3 0 (by decide)]; decide
  · rw [resets_zero v3 2 (by decide)]; decide
  · rw [resets_zero v3 1 (by decide)]; exact Nat.le_refl 0
  · rw [resets_zero v3 3 (by decide)]; exact Nat.le_refl 0
  · rw [resets_zero v3 0 (by decide), resets_zero v3 1 (by decide)]; rfl
  · rw [resets_zero v3 2 (by decide), resets_zero v3 3 (by decide)]; rfl
  · rw [resets_read v3 (fv 4) (by decide) (by decide) (by decide) (by decide), r4, hv2_1, hv2_3,
      Bool.and_assoc, pair_eq_iff (p0 ▸ he.cLo) p2, p0, p1, he.cred, pdeb]
    simp only [closeRun, tgtOf, Target.fee]
    by_cases hq : v0 (fv a) = v0 (fv 7) <;> simp [hq]
  · rw [resets_read v3 (fv 5) (by decide) (by decide) (by decide) (by decide), hv3_5, p5]
    rfl

theorem legS_spec (i : Nat) (hi : i < 3) (v v0 : Fin 25 → Nat) (s : KSt) (n : Nat)
    (he : Enc v s n) (hag : Agree v v0) (hin : ∀ j, v0 j < W64) (hn : n + 3 < W64) :
    Enc (execEnv (legS i) v)
        (stepWith true (tgtOf v0) (legOf v0 i) (legOf v0 (i + 1)).asset s) (n + 1) ∧
      Agree (execEnv (legS i) v) v0 := by
  refine ⟨?_, agree_of_writes (legS i) (writes_legS_lt i) v v0 hag⟩
  have h1 := addLegS_spec i (by omega) v v0 s n he hag hin (by omega)
  have hag1 := agree_of_writes (addLegS i) (writes_addLegS_lt i) v v0 hag
  simp only [legS, execEnv_seq]
  generalize hw : execEnv (addLegS i) v = w at h1 hag1
  have hsame := agree_read hag1 (n := 12 + 4 * i) (by omega) (by omega)
  have hnext : (legOf v0 (i + 1)).asset = v0 (fv (13 + 4 * i)) := by
    simp only [legOf]
    have : 9 + 4 * (i + 1) = 13 + 4 * i := by omega
    rw [this]
  have hla : (legOf v0 i).asset = v0 (fv (9 + 4 * i)) := rfl
  have hA : w (fv (9 + 4 * i)) < W64 := by
    rw [agree_read hag1 (by omega) (by omega)]; exact hin _
  have hA' : w (fv (13 + 4 * i)) < W64 := by
    rw [agree_read hag1 (by omega) (by omega)]; exact hin _
  rw [hnext, execEnv_ite]
  by_cases hs : v0 (fv (12 + 4 * i)) = 0
  · -- the run closes after leg `i`
    rw [if_neg (by simp only [evalEnv_ev]; rw [hsame, hs]; decide)]
    have hl : (legOf v0 i).sameNext = false := by simp [legOf, hs]
    simp only [execEnv_seq]
    have hc := closeS_spec (9 + 4 * i) (by omega) (by omega) w v0 _ (n + 1) h1 hag1 hin (by omega)
    have hagc := agree_of_writes (closeS (9 + 4 * i)) (writes_closeS_lt _) w v0 hag1
    generalize hwc : execEnv (closeS (9 + 4 * i)) w = wc at hc hagc
    have hB : wc (fv (9 + 4 * i)) = v0 (fv (9 + 4 * i)) := agree_read hagc (by omega) (by omega)
    have hB' : wc (fv (13 + 4 * i)) = v0 (fv (13 + 4 * i)) := agree_read hagc (by omega) (by omega)
    obtain ⟨l4, lf⟩ := andLtu_spec (9 + 4 * i) (13 + 4 * i) wc _ hc.ok (hB ▸ hin _) (hB' ▸ hin _)
    have k0 := lf (fv 0) (by decide) (by decide)
    have k1 := lf (fv 1) (by decide) (by decide)
    have k2 := lf (fv 2) (by decide) (by decide)
    have k3 := lf (fv 3) (by decide) (by decide)
    have k5 := lf (fv 5) (by decide) (by decide)
    have hst : stepWith true (tgtOf v0) (legOf v0 i) (v0 (fv (13 + 4 * i))) s =
        { closeRun (tgtOf v0) (v0 (fv (9 + 4 * i))) (addLeg (legOf v0 i) s) with
          ok := (closeRun (tgtOf v0) (v0 (fv (9 + 4 * i))) (addLeg (legOf v0 i) s)).ok &&
            decide (v0 (fv (9 + 4 * i)) < v0 (fv (13 + 4 * i))) } := by
      simp only [stepWith, hl, boundaryOk, hla, Bool.false_eq_true, ↓reduceIte]
    rw [hst]
    refine ⟨k0 ▸ hc.cLo, k2 ▸ hc.dLo, by rw [k1]; have := hc.cHi; omega,
      by rw [k3]; have := hc.dHi; omega, by rw [k0, k1]; exact hc.cred, by rw [k2, k3]; exact hc.deb,
      ?_, by rw [k5]; exact hc.seen⟩
    rw [l4, hB, hB']
  · -- the run continues into leg `i + 1`
    rw [if_pos (by simp only [evalEnv_ev]; rw [hsame]; exact hs)]
    have hl : (legOf v0 i).sameNext = true := by simp [legOf, hs]
    have hB : w (fv (9 + 4 * i)) = v0 (fv (9 + 4 * i)) := agree_read hag1 (by omega) (by omega)
    have hB' : w (fv (13 + 4 * i)) = v0 (fv (13 + 4 * i)) := agree_read hag1 (by omega) (by omega)
    obtain ⟨l4, lf⟩ := andEq_spec (9 + 4 * i) (13 + 4 * i) w _ h1.ok hA hA'
    have k0 := lf (fv 0) (by decide) (by decide)
    have k1 := lf (fv 1) (by decide) (by decide)
    have k2 := lf (fv 2) (by decide) (by decide)
    have k3 := lf (fv 3) (by decide) (by decide)
    have k5 := lf (fv 5) (by decide) (by decide)
    have hst : stepWith true (tgtOf v0) (legOf v0 i) (v0 (fv (13 + 4 * i))) s =
        { addLeg (legOf v0 i) s with
          ok := (addLeg (legOf v0 i) s).ok && decide (v0 (fv (9 + 4 * i)) = v0 (fv (13 + 4 * i))) } := by
      simp only [stepWith, hl, hla, ↓reduceIte]
    rw [hst]
    refine ⟨k0 ▸ h1.cLo, k2 ▸ h1.dLo, by rw [k1]; exact h1.cHi, by rw [k3]; exact h1.dHi,
      by rw [k0, k1]; exact h1.cred, by rw [k2, k3]; exact h1.deb, ?_, by rw [k5]; exact h1.seen⟩
    rw [l4, hB, hB']

theorem lastS_spec (v v0 : Fin 25 → Nat) (s : KSt) (n : Nat)
    (he : Enc v s n) (hag : Agree v v0) (hin : ∀ j, v0 j < W64) (hn : n + 3 < W64) :
    Enc (execEnv lastS v) (closeRun (tgtOf v0) (legOf v0 3).asset (addLeg (legOf v0 3) s)) 0 ∧
      Agree (execEnv lastS v) v0 := by
  have h1 := addLegS_spec 3 (by decide) v v0 s n he hag hin (by omega)
  have hag1 := agree_of_writes (addLegS 3) (writes_addLegS_lt 3) v v0 hag
  simp only [lastS, execEnv_seq]
  exact ⟨closeS_spec 21 (by decide) (by decide) _ v0 _ (n + 1) h1 hag1 hin (by omega),
    agree_of_writes (closeS 21) (writes_closeS_lt 21) _ v0 hag1⟩

theorem finalS_spec (v v0 : Fin 25 → Nat) (s : KSt) (n : Nat)
    (he : Enc v s n) (hag : Agree v v0) (hin : ∀ j, v0 j < W64) :
    execEnv finalS v (fv 4) = if (s.ok && (s.seen || decide (0 = v0 (fv 8)))) then 1 else 0 := by
  have h8 := agree_read hag (n := 8) (by decide) (by decide)
  have h46 : fv 4 ≠ fv 6 := by decide
  have h56 : fv 5 ≠ fv 6 := by decide
  simp only [finalS, execEnv_seq, execEnv_asg, evalEnv_bop, evalEnv_ev, evalEnv_const, ite_true,
    h46, h56, ite_false]
  rw [evalBOp_eq_of_lt (h8 ▸ hin _) (by decide), h8, he.ok, he.seen]
  have : (if v0 (fv 8) = 0 then 1 else 0) = (if decide (0 = v0 (fv 8)) then 1 else 0) := by
    by_cases h : v0 (fv 8) = 0
    · simp [h]
    · have h' : ¬ 0 = v0 (fv 8) := fun e => h e.symm
      simp [h, h']
  rw [this, evalBOp_or01, evalBOp_and01]

/-- **The program's verdict word is the kernel's verdict (`kernel_exec`).** -/
theorem kernel_exec (v0 : Fin 25 → Nat) (hin : ∀ j, v0 j < W64) :
    execEnv kernelS v0 (fv 4) = if accepts true (tgtOf v0) (legsOf v0) then 1 else 0 := by
  have e0 := initS_spec v0
  have a0 : Agree (execEnv initS v0) v0 :=
    agree_of_writes initS (by decide) v0 v0 (fun _ _ => rfl)
  obtain ⟨e1, a1⟩ := legS_spec 0 (by decide) _ v0 _ 0 e0 a0 hin (by decide)
  obtain ⟨e2, a2⟩ := legS_spec 1 (by decide) _ v0 _ 1 e1 a1 hin (by decide)
  obtain ⟨e3, a3⟩ := legS_spec 2 (by decide) _ v0 _ 2 e2 a2 hin (by decide)
  obtain ⟨e4, a4⟩ := lastS_spec _ v0 _ 3 e3 a3 hin (by decide)
  have hf := finalS_spec _ v0 _ 0 e4 a4 hin
  simp only [kernelS, execEnv_seq]
  rw [hf]
  rfl

/-! ## 6. Compilation to a word circuit and `WPRG` bytes -/

def kernelRegion : Region 25 25 := lowerPanToRegion kernelS

theorem kernelS_constsOk : kernelS.constsOk := by
  simp [kernelS, initS, legS, lastS, finalS, addLegS, closeS, addTo, andEq, andLtu, skipS, asg, ev,
    bop, PureStmt.constsOk, PureExp.constsOk, BOp.IsWord, W64]

theorem kernelRegion_isWord : kernelRegion.IsWord := lowerPanToRegion_isWord kernelS kernelS_constsOk

/-- The compiled `K = 4` conservation kernel. -/
def conservationCircuit : WordCircuit := compileWordRegion kernelRegion

/-- The shipped bytes: deterministic little-endian `WPRG` v1. -/
def conservationKernelWprg : ByteArray := encodeWordCircuitWprg conservationCircuit

theorem conservationCircuit_eq : conservationCircuit = compileWordRegion kernelRegion := rfl

theorem bitvec_toNat_lt (x : BitVec 64) : x.toNat < W64 := by
  have := x.isLt; simpa [W64] using this

/-- **Soundness and completeness of the compiled kernel (`conservationWprg_sound_iff`).** For any
64-bit input words, the compiled circuit has a satisfying word trace that carries those inputs and
outputs verdict `1` **iff** the decoded legs declare canonical runs and conserve every asset
against the turn's native-fee target. -/
theorem conservationWprg_sound_iff (ins : Fin 25 → BitVec 64) :
    (∃ w : Nat → BitVec 64, (∀ i : Fin 25, w i.val = ins i) ∧ conservationCircuit.Sat w ∧
        w (conservationCircuit.outputOffset + 4) = 1#64) ↔
      (WellRun (legsOf fun i => (ins i).toNat) ∧
        Conserves (tgtOf fun i => (ins i).toNat) (legsOf fun i => (ins i).toNat)) := by
  rw [← accepts_iff, conservationCircuit_eq]
  have hk := kernel_exec (fun i => (ins i).toNat) (fun j => bitvec_toNat_lt (ins j))
  have hreg : ∀ x, kernelRegion.eval x = execEnv kernelS x :=
    fun x => congrFun (lower_eval_execEnv kernelS) x
  have h4v : (fv 4).val = 4 := rfl
  constructor
  · rintro ⟨w, hw, hsat, hout⟩
    obtain ⟨_, hOut⟩ := word_region_eval kernelRegion kernelRegion_isWord w hsat
    have h4 := hOut (fv 4)
    have hfun : (fun i : Fin 25 => (w i.val).toNat) = fun i => (ins i).toNat :=
      funext fun i => by rw [hw]
    rw [hfun, hreg, hk, h4v, hout] at h4
    cases hacc : accepts true (tgtOf fun i => (ins i).toNat) (legsOf fun i => (ins i).toNat)
    · rw [hacc] at h4; simp at h4
    · rfl
  · intro hacc
    obtain ⟨w, hw, hsat, hOut⟩ := word_region_complete kernelRegion kernelRegion_isWord ins
    refine ⟨w, hw, hsat, ?_⟩
    have h4 := hOut (fv 4)
    rw [hreg, hk, hacc, h4v] at h4
    apply BitVec.eq_of_toNat_eq
    exact h4

set_option maxRecDepth 100000 in
/-- All `WPRG` header counts and word indices of the compiled kernel fit in 32 bits. -/
theorem conservationCircuit_fitsU32 : conservationCircuit.FitsU32 := by
  unfold WordCircuit.FitsU32
  have hn : conservationCircuit.numWords < 2 ^ 32 := by decide +kernel
  refine ⟨hn, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact fun lin hl t ht =>
    Nat.lt_trans (compileWordRegion_bounded kernelRegion kernelRegion_isWord lin hl t ht) hn

/-- **The shipped bytes decode to exactly the verified circuit (`conservationKernelWprg_decode`).** -/
theorem conservationKernelWprg_decode :
    decodeWordCircuitWprg conservationKernelWprg = .ok conservationCircuit :=
  decodeWordCircuitWprg_encode _ conservationCircuit_fitsU32

set_option maxRecDepth 100000 in
/-- Shape of the compiled kernel: 465 words, 440 word `AND` rows, no multiplication rows. -/
theorem conservationCircuit_shape :
    conservationCircuit.numWords = 465 ∧ conservationCircuit.inputWords = 25 ∧
      conservationCircuit.andRows.length = 440 ∧ conservationCircuit.mulRows.length = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 7. Concrete teeth -/

/-- Input words: native asset `1`, fee `2`; legs `(1, 7, in)`, `(1, 5, out)`, `(9, 40, in)`,
`(9, 40, out)` with runs `{0,1}` and `{2,3}`. -/
def honestEnv : Fin 25 → Nat := fun j =>
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 7, 0, 1, 1, 5, 1, 0, 9, 40, 0, 1, 9, 40, 1, 0].getD j.val 0

/-- The same turn with the native asset split into two runs and the boundary `1 ≤ 1`: the
compiled strict kernel rejects it. -/
def splitEnv : Fin 25 → Nat := fun j =>
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 7, 0, 0, 1, 5, 1, 0, 9, 40, 0, 1, 9, 40, 1, 0].getD j.val 0

theorem tooth_honest_accepted : execEnv kernelS honestEnv (fv 4) = 1 := by decide +kernel

theorem tooth_split_rejected : execEnv kernelS splitEnv (fv 4) = 0 := by decide +kernel

end PanZk.Layerless.WprgEmit
