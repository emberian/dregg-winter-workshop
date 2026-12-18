import Dsig.Verifier.WiringCRecv
import Dsig.Verifier.WiringCDyn

/-! # The compiled wiring receiver as a straight-line program

`Dsig.Verifier.WiringC.receive` reads the statement's words and its `UInt64` arguments for its
control flow and a field value only through `isZero`, so for a fixed statement it is a
straight-line program in the operations, with the challenges (which are also the point's
coordinates) and the prover's messages as inputs. This module records it, as
`ClaimBatchCRecv` records the claim batch's receiver.

* `instRecvTree w`: the recording instance of `WiringC.RecvOps` on `WiringCRecord.TreeOf w` with
  the token `Trace.RTok`: the evaluator's operations as `WiringCRecord.instTree`, `recv` pushing
  the leaves `recv tag d i`, `draw` the leaf `draw d`, both logging their events, `assertZero`
  recording the tree.
* `evalHom`: tree evaluation is a `WiringCRecv.RHom` to `WiringCDyn.model` at an environment
  whose zero test is `false` and whose challenges and messages the leaves read (`AtEnv`).
* `recordReceive w bw nB`: the program of the receiver from an empty scratch list (as
  `wiring_lean::receive` starts it): `Trace.linearizeAll` of the asserted trees and the `nB`
  block values it ends with.
* `recordReceive_ok`, `recordReceive_out`: for every environment the leaves read, the model run
  accepts iff every asserted register replays to zero, and the output registers replay to the
  run's last `nB` entries, the blocks' values. With `WiringCRun.receive_model` this is the
  wiring's acceptance condition. -/

namespace Dsig.Verifier.WiringCRecvRecord

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Verifier.WiringCRecord (Hom TreeOf eqTree_at)
open Dsig.Verifier.WiringCRecv (RHom receive_hom)
open Dsig.Compiler.Trace
open Dsig.Piop

set_option autoImplicit false

/-! ## The recording instance -/

/-- The recording instance of the wiring's receiver over the statement's words `w`. -/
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
  recv t tag k := { t with
    s := t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray
    ev := t.ev ++ ((List.range k.toNat).map fun i => TEv.recv tag.toNat t.d i).toArray }
  draw t := { t with s := t.s.push (.leaf (.draw t.d)), d := t.d + 1, ev := t.ev.push (.draw t.d) }
  assertZero t h := { t with asserts := t.asserts.push h }

variable {F : Type} [LawfulCommRing F]

open Dsig.Verifier.WiringCDyn (Env St Model model isZeroB isZeroB_iff)

/-- The leaves read the environment: coordinate `i` and challenge `d` are the challenges drawn
    (the wiring's point is its challenges), value `i` of message `tag` after `d` challenges is the
    prover's; and the environment's zero test is `false`, the recording instance's. -/
structure AtEnv (I : Interp F) (env : Env F) : Prop where
  coord : ∀ i, I.coord i = env.ch.getD i.toNat CommRingOps.zero
  recv : ∀ tag d i, I.recv tag d i = (env.P (env.ch.take d) tag).getD i CommRingOps.zero
  draw : ∀ d, I.draw d = env.ch.getD d CommRingOps.zero
  isZ : ∀ v, env.isZ v = false

/-- A token's state at the model. -/
noncomputable def evalTok (I : Interp F) (t : RTok) : St F :=
  ⟨t.s.toList.map (Tree.eval I), t.d, @decide (∀ a ∈ t.asserts.toList, a.eval I = CommRingOps.zero)
    (Classical.propDecidable _)⟩

theorem getD_eval (I : Interp F) (s : Array Tree) (i : Nat) :
    (s.getD i zeroT).eval I = (s.toList.map (Tree.eval I)).getD i CommRingOps.zero := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases s[i]? <;> rfl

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
  recv t tag k := by
    show (⟨(t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray).toList.map
        (Tree.eval I), t.d, _⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ (List.range k.toNat).map fun i =>
        (env.P (env.ch.take t.d) tag.toNat).getD i CommRingOps.zero, t.d, _⟩
    congr 1
    refine (congrArg (List.map (Tree.eval I)) (Array.toList_append ..)).trans ?_
    rw [List.map_append, List.toList_toArray, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hI.recv _ _ _
  draw t := by
    show (⟨(t.s.push (.leaf (.draw t.d))).toList.map (Tree.eval I), t.d + 1, _⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ [env.ch.getD t.d CommRingOps.zero], t.d + 1, _⟩
    rw [Array.toList_push, List.map_append]
    simp only [List.map_cons, List.map_nil, Tree.eval, Leaf.eval, hI.draw]
    rfl
  assertZero t h := by
    show (⟨t.s.toList.map (Tree.eval I), t.d,
        @decide (∀ a ∈ (t.asserts.push h).toList, a.eval I = CommRingOps.zero) (Classical.propDecidable _)⟩ : St F) =
      ⟨t.s.toList.map (Tree.eval I), t.d,
        (@decide (∀ a ∈ t.asserts.toList, a.eval I = CommRingOps.zero) (Classical.propDecidable _)) &&
          isZeroB (h.eval I)⟩
    congr 1
    have e : (t.asserts.push h).toList = t.asserts.toList ++ [show Tree from h] := Array.toList_push
    rw [Bool.eq_iff_iff, Bool.and_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _), isZeroB_iff, e]
    simp only [List.mem_append, or_imp, forall_and]
    exact and_congr_right fun _ => ⟨fun k => k h (List.mem_singleton_self _),
      fun k x hx => (List.mem_singleton.1 hx) ▸ k⟩

/-! ## The program -/

/-- The recorded receiver's final token, from an empty scratch list. -/
def recordedTok (w : UInt64 → UInt64) (bw nB : UInt64) : RTok :=
  receive (H := TreeOf w) (RTok.start #[]) bw nB

/-- The recorded receiver: the asserted trees, and the `nB` entries it ends with (the blocks'
    values). -/
def recordedRoots (w : UInt64 → UInt64) (bw nB : UInt64) : List Tree × List Tree :=
  let t := recordedTok w bw nB
  (t.asserts.toList, t.s.toList.drop (t.s.size - nB.toNat))

/-- The transcript events the recorded receiver makes, in order: the `μ` constraint challenges,
    the shares, then per block its rounds and its value. -/
def recordedEvents (w : UInt64 → UInt64) (bw nB : UInt64) : List TEv :=
  (recordedTok w bw nB).ev.toList

/-- **The program of the wiring's receiver**: `linearizeAll` of the asserted trees and the
    outputs; the asserted trees' registers come first. -/
def recordReceive (w : UInt64 → UInt64) (bw nB : UInt64) : Array Step × List Nat :=
  linearizeAll ((recordedRoots w bw nB).1 ++ (recordedRoots w bw nB).2)

theorem recordReceive_def (w : UInt64 → UInt64) (bw nB : UInt64) :
    recordReceive w bw nB = linearizeAll ((recordedRoots w bw nB).1 ++ (recordedRoots w bw nB).2) := rfl

/-- The model's run of the receiver from an empty scratch list (`WiringCRun.receive_model`'s). -/
noncomputable def modelRun (env : Env F) (bw nB : UInt64) : St F :=
  receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB

theorem modelRun_eq {I : Interp F} {env : Env F} (hI : AtEnv I env) (bw nB : UInt64) :
    modelRun env bw nB = evalTok I (recordedTok env.w bw nB) := by
  have e := receive_hom (evalHom hI) (RTok.start #[]) bw nB
  have e0 : evalTok I (RTok.start #[]) = (⟨[], 0, true⟩ : St F) := by
    simp [evalTok, RTok.start]
  rw [e0] at e
  exact e.symm

/-- **The recorded wiring receiver accepts exactly when the compiled receiver does.** For every
    environment whose zero test is `false` and whose challenges and messages the leaves read
    (`AtEnv`), the model run has every `assertZero` hold iff every asserted register of
    `recordReceive env.w bw nB` replays to zero. -/
theorem recordReceive_ok {I : Interp F} {env : Env F} (hI : AtEnv I env) (bw nB : UInt64) :
    (modelRun env bw nB).ok = true ↔
      ∀ k < (recordedRoots env.w bw nB).1.length,
        (replay I (recordReceive env.w bw nB).1).getD
          ((recordReceive env.w bw nB).2.getD k 0) CommRingOps.zero = CommRingOps.zero := by
  rw [modelRun_eq hI, recordReceive_def]
  show @decide _ (Classical.propDecidable _) = true ↔ _
  have e : (recordedRoots env.w bw nB).1 = (recordedTok env.w bw nB).asserts.toList := rfl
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

/-- **The recorded outputs are the compiled receiver's**: the output registers replay to the
    model run's last `nB` entries (the blocks' values, `WiringCRun.receive_model`). -/
theorem recordReceive_out {I : Interp F} {env : Env F} (hI : AtEnv I env) (bw nB : UInt64)
    (k : Nat) (hk : k < (recordedRoots env.w bw nB).2.length) :
    (replay I (recordReceive env.w bw nB).1).getD
        ((recordReceive env.w bw nB).2.getD ((recordedRoots env.w bw nB).1.length + k) 0)
        CommRingOps.zero =
      (let r := modelRun env bw nB; r.s.drop (r.s.length - nB.toNat)).getD k CommRingOps.zero := by
  rw [recordReceive_def, linearizeAll_eval I _ _ (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [modelRun_eq hI]
  generalize hR : recordedTok env.w bw nB = R at hk ⊢
  have e : (recordedRoots env.w bw nB).2 = R.s.toList.drop (R.s.size - nB.toNat) := by
    rw [← hR]; rfl
  simp only [e] at hk ⊢
  simp only [evalTok, List.length_map, Array.length_toList, ← List.map_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

#assert_std_axioms evalHom recordReceive_ok recordReceive_out

end Dsig.Verifier.WiringCRecvRecord
