import Dsig.Verifier.WordRowsCRecv
import Dsig.Verifier.WordRowsCRun

/-! # The compiled word-row receiver as a straight-line program

`Dsig.Verifier.WordRowsC.receive` reads the statement's words for its control flow and a field
value only through `isZero`, so for a fixed statement it is a straight-line program in the
operations, with the challenges (the point is the challenges), the prover's messages and two
constants of the field as inputs. This module records it, as `WiringCRecvRecord` records the
wiring's receiver, for any number of lane variables (word `7`).

* `instRecvTree w`: the recording instance of `WordRowsC.RecvOps` on `WiringCRecord.TreeOf w` with
  the token `Trace.RTok`: the evaluator's operations as `WordRowsCRecord.instTree` (`strideSum`
  the wiring's compiled `WiringC.strideSum` recorded at `WiringCRecord.instTree w` on the scratch
  list), `recv` and `draw` pushing and logging their leaves, `assertZero` recording the tree,
  `node i` the constant `cst 3 i 0` and `inv` the constant `cst 4 0 0`: the receiver inverts one
  value, `a² + a` at `a = node 2` (`WordRowsCRecv.invArg`), and `AtEnv.inv` says the constant is
  its inverse.
* `evalHom`: tree evaluation is a `WordRowsCRecv.RHom` to `WordRowsCDyn.model` at an environment
  the leaves read (`AtEnv`).
* `recordReceive w`: the program of the receiver from an empty scratch list (as
  `word_rows_lean::receive` starts it): `Trace.linearizeAll` of the asserted trees and the value
  `v` it ends with.
* `recordReceive_ok`, `recordReceive_out`: the model run accepts iff every asserted register
  replays to zero, and the output register replays to the run's last entry. -/

namespace Dsig.Verifier.WordRowsCRecvRecord

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit
open Dsig.Verifier.WordRowsCRecord (Hom)
open Dsig.Verifier.WiringCRecord (TreeOf eqTree_at)
open Dsig.Verifier.WordRowsCRecv (RHom receive_hom invArg)
open Dsig.Compiler.Trace
open Dsig.Piop

set_option autoImplicit false

/-! ## The recording instance -/

/-- The recording instance of the word-row receiver over the statement's words `w`. -/
instance instRecvTree (w : UInt64 → UInt64) : RecvOps (TreeOf w) RTok where
  mul := mkMul
  add := mkAdd
  zero := zeroT
  one := oneT
  coord i := .leaf (.coord i)
  eq b n i := eqTree b n.toNat i.toNat
  word := w
  push t h := { t with s := t.s.push h }
  get t i := t.s.getD i.toNat zeroT
  len t := UInt64.ofNat t.s.size
  isZero _ := false
  addEqMul a h b n i := mkAdd a (mkMul h (eqTree b n.toNat i.toNat))
  strideSum t zb K wb n base stride count :=
    { t with s := WiringC.strideSum (H := TreeOf w) t.s zb K wb n base stride count }
  recv t tag k := { t with
    s := t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray
    ev := t.ev ++ ((List.range k.toNat).map fun i => TEv.recv tag.toNat t.d i).toArray }
  draw t := { t with s := t.s.push (.leaf (.draw t.d)), d := t.d + 1, ev := t.ev.push (.draw t.d) }
  assertZero t h := { t with asserts := t.asserts.push h }
  node i := .leaf (.cst 3 i 0)
  inv _ := .leaf (.cst 4 0 0)

variable {F : Type} [LawfulField F]

open Dsig.Verifier.WordRowsCDyn (Env St Model model isZeroB isZeroB_iff)
open CommRingOps

/-- The leaves read the environment: coordinate `i` and challenge `d` are the challenges drawn,
    value `i` of message `tag` after `d` challenges is the prover's, `cst 3 i 0` is the node `i`
    and `cst 4 0 0` the inverse of `a² + a` at `a = node 2` (constants the key fixes); and the
    environment's zero test is `false`, the recording instance's. -/
structure AtEnv (I : Interp F) (env : Env F) : Prop where
  coord : ∀ i, I.coord i = env.ch.getD i.toNat zero
  recv : ∀ tag d i, I.recv tag d i = (env.P (env.ch.take d) tag).getD i zero
  draw : ∀ d, I.draw d = env.ch.getD d zero
  isZ : ∀ v, env.isZ v = false
  node : ∀ i, I.cst 3 i 0 = env.nd i
  inv : I.cst 4 0 0 = LawfulField.inv (add (mul (env.nd 2) (env.nd 2)) (env.nd 2))

/-- A token's state at the model. -/
noncomputable def evalTok (I : Interp F) (t : RTok) : St F :=
  ⟨t.s.toList.map (Tree.eval I), t.d, @decide (∀ a ∈ t.asserts.toList, a.eval I = zero)
    (Classical.propDecidable _)⟩

theorem getD_eval (I : Interp F) (s : Array Tree) (i : Nat) :
    (s.getD i zeroT).eval I = (s.toList.map (Tree.eval I)).getD i zero := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases s[i]? <;> rfl

/-- The wiring's evaluator on the scratch list: tree evaluation is a `WiringCRecord.Hom` from the
    wiring's recording instance to its model at the challenges with the environment's zero test. -/
theorem wiringHom {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    WiringCRecord.Hom (H₁ := TreeOf env.w) (T₁ := Array Tree) (H₂ := WiringCSound.Model env.wenv) (T₂ := List F)
      (Tree.eval I) (fun t => t.toList.map (Tree.eval I)) where
  mul a b := mkMul_eval _ a b
  add a b := mkAdd_eval _ a b
  zero := rfl
  one := rfl
  coord i := hI.coord i
  eq b n i := eqTree_at hI.coord b n i
  word _ := rfl
  push t h := (congrArg (List.map _) Array.toList_push).trans (List.map_append ..)
  get t i := getD_eval I t i.toNat
  len t := by simp [WiringC.Ops.len]
  isZero h := hI.isZ (h.eval I)
  addEqMul a h b n i :=
    (mkAdd_eval I a _).trans (congrArg _ ((mkMul_eval I h _).trans (congrArg _ (eqTree_at hI.coord b n i))))

/-- **Tree evaluation is a map of instances** to the model at an environment the leaves read. -/
theorem evalHom {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    RHom (H₁ := TreeOf env.w) (T₁ := RTok) (H₂ := Model env) (T₂ := St F) (Tree.eval I) (evalTok I) where
  mul a b := mkMul_eval _ a b
  add a b := mkAdd_eval _ a b
  zero := rfl
  one := rfl
  coord i := hI.coord i
  eq b n i := eqTree_at hI.coord b n i
  word _ := rfl
  push t h := by
    show (⟨(t.s.push h).toList.map (Tree.eval I), t.d, _⟩ : St F) = ⟨t.s.toList.map (Tree.eval I) ++ [h.eval I], t.d, _⟩
    congr 1
    exact (congrArg (List.map _) Array.toList_push).trans (List.map_append ..)
  get t i := getD_eval I t.s i.toNat
  len t := by simp [evalTok, Ops.len]
  isZero h := hI.isZ (h.eval I)
  addEqMul a h b n i :=
    (mkAdd_eval I a _).trans (congrArg _ ((mkMul_eval I h _).trans (congrArg _ (eqTree_at hI.coord b n i))))
  strideSum t zb K wb n base stride count := by
    show (⟨(WiringC.strideSum (H := TreeOf env.w) t.s zb K wb n base stride count).toList.map (Tree.eval I), t.d, _⟩ : St F) =
      ⟨WiringC.strideSum (H := WiringCSound.Model env.wenv) (t.s.toList.map (Tree.eval I)) zb K wb n base stride count,
        t.d, _⟩
    congr 1
    exact WiringCRecord.strideSum_hom (wiringHom hI) t.s zb K wb n base stride count
  recv t tag k := by
    show (⟨(t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray).toList.map
        (Tree.eval I), t.d, _⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ (List.range k.toNat).map fun i =>
        (env.P (env.ch.take t.d) tag.toNat).getD i zero, t.d, _⟩
    congr 1
    refine (congrArg (List.map (Tree.eval I)) (Array.toList_append ..)).trans ?_
    rw [List.map_append, List.toList_toArray, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hI.recv _ _ _
  draw t := by
    show (⟨(t.s.push (.leaf (.draw t.d))).toList.map (Tree.eval I), t.d + 1, _⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ [env.ch.getD t.d zero], t.d + 1, _⟩
    rw [Array.toList_push, List.map_append]
    simp only [List.map_cons, List.map_nil, Tree.eval, Leaf.eval, hI.draw]
    rfl
  assertZero t h := by
    show (⟨t.s.toList.map (Tree.eval I), t.d,
        @decide (∀ a ∈ (t.asserts.push h).toList, a.eval I = zero) (Classical.propDecidable _)⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I), t.d,
        (@decide (∀ a ∈ t.asserts.toList, a.eval I = zero) (Classical.propDecidable _)) &&
          isZeroB (h.eval I)⟩
    congr 1
    have e : (t.asserts.push h).toList = t.asserts.toList ++ [show Tree from h] := Array.toList_push
    rw [Bool.eq_iff_iff, Bool.and_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _), isZeroB_iff, e]
    simp only [List.mem_append, or_imp, forall_and]
    exact and_congr_right fun _ => ⟨fun k => k h (List.mem_singleton_self _),
      fun k x hx => (List.mem_singleton.1 hx) ▸ k⟩
  node i := hI.node i
  inv := hI.inv

/-! ## The program -/

/-- The recorded receiver's final token, from an empty scratch list. -/
def recordedTok (w : UInt64 → UInt64) : RTok :=
  receive (H := TreeOf w) (RTok.start #[])

/-- The recorded receiver: the asserted trees, and the value `v` it ends with. -/
def recordedRoots (w : UInt64 → UInt64) : List Tree × List Tree :=
  let t := recordedTok w
  (t.asserts.toList, t.s.toList.drop (t.s.size - 1))

/-- The transcript events the recorded receiver makes, in order: the outer challenges, the outer
    rounds, the three final values, `γ`, the inner rounds, the value `v`. -/
def recordedEvents (w : UInt64 → UInt64) : List TEv :=
  (recordedTok w).ev.toList

/-- **The program of the word-row receiver**: `linearizeAll` of the asserted trees and the
    output; the asserted trees' registers come first. -/
def recordReceive (w : UInt64 → UInt64) : Array Step × List Nat :=
  linearizeAll ((recordedRoots w).1 ++ (recordedRoots w).2)

theorem recordReceive_def (w : UInt64 → UInt64) :
    recordReceive w = linearizeAll ((recordedRoots w).1 ++ (recordedRoots w).2) := rfl

/-- The model's run of the receiver from an empty scratch list (`WordRowsCEnd.run_model`'s). -/
noncomputable def modelRun (env : Env F) : St F :=
  receive (H := Model env) (⟨[], 0, true⟩ : St F)

theorem modelRun_eq {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    modelRun env = evalTok I (recordedTok env.w) := by
  have e := receive_hom (evalHom hI) (@WordRowsCRun.recvOk_words (TreeOf env.w) RTok (Model env) (St F)
    (instRecvTree env.w).toOps _ fun _ => rfl) (RTok.start #[])
  have e0 : evalTok I (RTok.start #[]) = (⟨[], 0, true⟩ : St F) := by
    simp [evalTok, RTok.start]
  rw [e0] at e
  exact e.symm

/-- **The recorded word-row receiver accepts exactly when the compiled receiver does.** For every
    environment whose zero test is `false` and whose challenges, messages and constants the leaves
    read (`AtEnv`), the model run has every `assertZero` hold iff every asserted register of
    `recordReceive env.w` replays to zero. -/
theorem recordReceive_ok {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    (modelRun env).ok = true ↔
      ∀ k < (recordedRoots env.w).1.length,
        (replay I (recordReceive env.w).1).getD ((recordReceive env.w).2.getD k 0) zero = zero := by
  rw [modelRun_eq hI, recordReceive_def]
  show @decide _ (Classical.propDecidable _) = true ↔ _
  have e : (recordedRoots env.w).1 = (recordedTok env.w).asserts.toList := rfl
  rw [← e]
  constructor
  · intro h k hk
    rw [linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk]
    exact @of_decide_eq_true _ (Classical.propDecidable _) h _ (List.getElem_mem hk)
  · intro h
    refine @decide_eq_true _ (Classical.propDecidable _) fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := h k hk
    rwa [linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk] at this

/-- **The recorded output is the compiled receiver's**: the output register replays to the model
    run's last entry, the segment's value `v`. -/
theorem recordReceive_out {I : Interp F} {env : Env F} (hI : AtEnv I env)
    (k : Nat) (hk : k < (recordedRoots env.w).2.length) :
    (replay I (recordReceive env.w).1).getD
        ((recordReceive env.w).2.getD ((recordedRoots env.w).1.length + k) 0) zero =
      (let r := modelRun env; r.s.drop (r.s.length - 1)).getD k zero := by
  rw [recordReceive_def, linearizeAll_eval I _ _ (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [modelRun_eq hI]
  generalize hR : recordedTok env.w = R at hk ⊢
  have e : (recordedRoots env.w).2 = R.s.toList.drop (R.s.size - 1) := by
    rw [← hR]; rfl
  simp only [e] at hk ⊢
  simp only [evalTok, List.length_map, Array.length_toList, ← List.map_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

#assert_std_axioms evalHom recordReceive_ok recordReceive_out

end Dsig.Verifier.WordRowsCRecvRecord
