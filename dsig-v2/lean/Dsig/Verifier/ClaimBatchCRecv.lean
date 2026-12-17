import Dsig.Verifier.ClaimBatchCDyn

/-! # The compiled claim-batch receiver as a straight-line program

`Dsig.Verifier.ClaimBatchC.receive` reads the layout's words, `K` and `defer` for its control
flow and a field value only through `isZero` (in the weight, where `false` is allowed). So for a
fixed statement it is a straight-line program in the operations, with the claims' values, the
point's coordinates and the transcript's received values and challenges as inputs. This module
records it, as `Dsig.Verifier.IntMulCRecord` records the multiplier's receiver.

* `RHom φ ψ`: a `ClaimBatchCRecord.Hom` that also commutes with `recv`, `draw`, `assertZero`,
  `absorb` and `absorbWord`. Each definition of the receiver is carried through it, up to
  `receive_hom`.
* `instTree w`: the recording instance on `WiringCRecord.TreeOf w` with the token `Trace.RTok`:
  the weight's operations as `ClaimBatchCRecord.instTree`, `recv` pushing the leaves
  `recv tag d i`, `draw` the leaf `draw d`, `assertZero` recording the tree; `absorb` and
  `absorbWord` change nothing (as at the model: what is absorbed is the transcript's business,
  the layout's port relation).
* `evalHom`: tree evaluation is an `RHom` to `ClaimBatchCDyn.model` at an environment whose zero
  test is `false` and whose point, messages and challenges the leaves read (`AtEnv`).
* `recordReceive w K defer init`: the program from the scratch list `init` (the claims' values,
  and in the deferred form their weights): `Trace.linearizeAll` of the asserted trees and the
  two entries it ends with (the weight `Σ_i γ^i t_i` and `e`).
* `recordReceive_ok`, `recordReceive_out`: for every environment, the model run from `init`'s
  values accepts iff every asserted register replays to zero, and the two output registers
  replay to its last two entries. With `ClaimBatchCRun.receive_model` this is the claim batch's
  acceptance condition. -/

namespace Dsig.Verifier.ClaimBatchCRecv

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit top
open Dsig.Verifier.ClaimBatchCRecord (Hom)
open Dsig.Verifier.WiringCRecord (TreeOf)
open Dsig.Compiler.Trace
open Dsig.Piop

set_option autoImplicit false

/-- A map of instances of `RecvOps` that commutes with every operation. -/
structure RHom {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop
    extends Hom φ ψ where
  recv : ∀ t tag k, ψ (RecvOps.recv (H := H₁) t tag k) = RecvOps.recv (H := H₂) (ψ t) tag k
  draw : ∀ t, ψ (RecvOps.draw (H := H₁) t) = RecvOps.draw (H := H₂) (ψ t)
  assertZero : ∀ t h, ψ (RecvOps.assertZero t h) = RecvOps.assertZero (ψ t) (φ h)
  absorb : ∀ t tag h, ψ (RecvOps.absorb t tag h) = RecvOps.absorb (ψ t) tag (φ h)
  absorbWord : ∀ t tag w, ψ (RecvOps.absorbWord (H := H₁) t tag w) = RecvOps.absorbWord (H := H₂) (ψ t) tag w

section hom

variable {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : RHom φ ψ)
include hφ

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

theorem top_hom (t : T₁) : φ (ClaimBatchC.top (H := H₁) t) = ClaimBatchC.top (H := H₂) (ψ t) := by
  unfold ClaimBatchC.top; rw [hφ.get, hφ.len]

theorem absorbFrom_hom (tag e i : UInt64) (t : T₁) :
    ψ (absorbFrom (H := H₁) tag e i t) = absorbFrom (H := H₂) tag e i (ψ t) := by
  conv => lhs; rw [absorbFrom]
  conv => rhs; rw [absorbFrom]
  by_cases h : i < e
  · simp only [h, ↓reduceDIte]
    rw [absorbFrom_hom tag e (i + 1), hφ.absorb, hφ.get]
  · simp only [h, ↓reduceDIte]
termination_by (e - i).toNat
decreasing_by exact sub_succ_lt h

theorem rlcGo_hom (t : T₁) (b K : UInt64) (γ : H₁) (i : UInt64) (pw acc : H₁) :
    φ (rlcGo t b K γ i pw acc) = rlcGo (ψ t) b K (φ γ) i (φ pw) (φ acc) := by
  conv => lhs; rw [rlcGo]
  conv => rhs; rw [rlcGo]
  by_cases h : i < K
  · simp only [h, ↓reduceDIte]
    rw [rlcGo_hom t b K γ (i + 1), hφ.mul, hφ.add, hφ.mul, hφ.get]
  · simp only [h, ↓reduceDIte]
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt h

theorem roundNext_hom (claim c0 c2 r : H₁) :
    φ (roundNext claim c0 c2 r) = roundNext (φ claim) (φ c0) (φ c2) (φ r) := by
  unfold roundNext; simp only [hφ.add, hφ.mul]

theorem rounds_hom (k : UInt64) (t : T₁) : ψ (rounds (H := H₁) k t) = rounds (H := H₂) k (ψ t) := by
  conv => lhs; rw [rounds]
  conv => rhs; rw [rounds]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte]
    rw [rounds_hom (k - 1)]
    simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, roundNext_hom hφ, hφ.get, top_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

/-- **The claim batch's receiver is straight-line in the operations.** -/
theorem receive_hom (t : T₁) (K : UInt64) (defer : Bool) :
    ψ (receive (H := H₁) t K defer) = receive (H := H₂) (ψ t) K defer := by
  unfold receive
  rw [ClaimBatchCRecord.wordsOk_hom hφ.toHom]
  split
  · rw [hφ.assertZero, ClaimBatchCRecord.one_hom hφ.toHom]
  extract_lets t1 gB t2 γ t3 t4 eB t5 e w t6 t1' gB' t2' γ' t3' t4' eB' t5' e' w' t6'
  have h1 : ψ t1 = t1' := by simp only [t1, t1', absorbFrom_hom hφ, hφ.absorbWord]
  have hgB : gB = gB' := by simp only [gB, gB', ← h1, hφ.len]
  have h2 : ψ t2 = t2' := by simp only [t2, t2', hφ.draw, h1]
  have hγ : φ γ = γ' := by simp only [γ, γ', hφ.get, h2, hgB]
  have h3 : ψ t3 = t3' := by
    simp only [t3, t3', hφ.push, rlcGo_hom hφ, h2, hγ, ClaimBatchCRecord.one_hom hφ.toHom,
      ClaimBatchCRecord.zero_hom hφ.toHom]
  have h4 : ψ t4 = t4' := by
    simp only [t4, t4', rounds_hom hφ, h3, ncVars, ClaimBatchCRecord.rd_hom hφ.toHom]
  have heB : eB = eB' := by simp only [eB, eB', ← h4, hφ.len]
  have h5 : ψ t5 = t5' := by simp only [t5, t5', hφ.recv, h4]
  have he : φ e = e' := by simp only [e, e', hφ.get, h5, heB]
  have hw : φ w = w' := by
    simp only [w, w', apply_ite φ, rlcGo_hom hφ, h5, hγ, ClaimBatchCRecord.one_hom hφ.toHom,
      ClaimBatchCRecord.zero_hom hφ.toHom, ClaimBatchCRecord.batchWeight_hom hφ.toHom]
  have h6 : ψ t6 = t6' := by simp only [t6, t6', hφ.assertZero, h5, hφ.add, hφ.mul, hφ.get, heB, he, hw]
  rw [hφ.push, hφ.push, h6, hw, he]

end hom

/-! ## The recording instance -/

/-- The recording instance over the layout's words `w`. -/
instance instTree (w : UInt64 → UInt64) : RecvOps (TreeOf w) RTok where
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
  recv t tag k := { t with
    s := t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray
    ev := t.ev ++ ((List.range k.toNat).map fun i => TEv.recv tag.toNat t.d i).toArray }
  draw t := { t with s := t.s.push (.leaf (.draw t.d)), d := t.d + 1, ev := t.ev.push (.draw t.d) }
  assertZero t h := { t with asserts := t.asserts.push h }
  absorb t tag h := { t with ev := t.ev.push (.absorb tag.toNat h) }
  absorbWord t tag w := { t with ev := t.ev.push (.absorbWord tag.toNat w) }

variable {F : Type} [LawfulCommRing F]

open Dsig.Verifier.ClaimBatchCDyn (Env Model model isZeroB isZeroB_iff)

/-- The leaves read the environment: the point (the claims' points, then the challenges), the
    prover's messages and the challenges; and the environment's zero test is `false`, the
    recording instance's. -/
structure AtEnv (I : Interp F) (env : Env F) : Prop where
  coord : ∀ i, I.coord i = env.x.getD i.toNat CommRingOps.zero
  recv : ∀ tag d i, I.recv tag d i = (env.P (env.ch.take d) tag).getD i CommRingOps.zero
  draw : ∀ d, I.draw d = env.ch.getD d CommRingOps.zero
  isZ : ∀ v, env.isZ v = false

/-- A token's state at the model. -/
noncomputable def evalTok (I : Interp F) (t : RTok) : ClaimBatchCDyn.St F :=
  ⟨t.s.toList.map (Tree.eval I), t.d, @decide (∀ a ∈ t.asserts.toList, a.eval I = CommRingOps.zero)
    (Classical.propDecidable _)⟩

theorem getD_eval (I : Interp F) (s : Array Tree) (i : Nat) :
    (s.getD i zeroT).eval I = (s.toList.map (Tree.eval I)).getD i CommRingOps.zero := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases s[i]? <;> rfl

/-- **Tree evaluation is a map of instances** to the model at an environment the leaves read. -/
theorem evalHom {I : Interp F} {env : Env F} (hI : AtEnv I env) :
    RHom (H₁ := TreeOf env.w) (T₁ := RTok) (H₂ := Model env) (T₂ := ClaimBatchCDyn.St F) (Tree.eval I) (evalTok I) where
  mul a b := mkMul_eval _ a b
  add a b := mkAdd_eval _ a b
  zero := rfl
  one := rfl
  coord i := hI.coord i
  eq b n i := by
    show (eqTree b n.toNat i.toNat).eval I = _
    rw [eqTree_eval I n.toNat b i.toNat]
    congr 1
    exact List.map_congr_left fun u _ => hI.coord _
  word _ := rfl
  push t h := by
    show (⟨(t.s.push h).toList.map (Tree.eval I), t.d, _⟩ : ClaimBatchCDyn.St F) = ⟨t.s.toList.map (Tree.eval I) ++ [h.eval I], t.d, _⟩
    congr 1
    exact (congrArg (List.map _) Array.toList_push).trans (List.map_append ..)
  get t i := getD_eval I t.s i.toNat
  len t := by simp [evalTok, Ops.len]
  isZero h := hI.isZ (h.eval I)
  recv t tag k := by
    show (⟨(t.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.d i)).toArray).toList.map
        (Tree.eval I), t.d, _⟩ : ClaimBatchCDyn.St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ (List.range k.toNat).map fun i =>
        (env.P (env.ch.take t.d) tag.toNat).getD i CommRingOps.zero, t.d, _⟩
    congr 1
    refine (congrArg (List.map (Tree.eval I)) (Array.toList_append ..)).trans ?_
    rw [List.map_append, List.toList_toArray, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hI.recv _ _ _
  draw t := by
    show (⟨(t.s.push (.leaf (.draw t.d))).toList.map (Tree.eval I), t.d + 1, _⟩ : ClaimBatchCDyn.St F) =
      ⟨t.s.toList.map (Tree.eval I) ++ [env.ch.getD t.d CommRingOps.zero], t.d + 1, _⟩
    rw [Array.toList_push, List.map_append]
    simp only [List.map_cons, List.map_nil, Tree.eval, Leaf.eval, hI.draw]
    rfl
  assertZero t h := by
    show (⟨t.s.toList.map (Tree.eval I), t.d,
        @decide (∀ a ∈ (t.asserts.push h).toList, a.eval I = CommRingOps.zero) (Classical.propDecidable _)⟩ : ClaimBatchCDyn.St F) =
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
  absorb _ _ _ := rfl
  absorbWord _ _ _ := rfl

/-- The recorded receiver from the scratch list `init`: the asserted trees, and the two entries
    it ends with. -/
def recordedRoots (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) : List Tree × List Tree :=
  let t := receive (H := TreeOf w) (RTok.start init) K defer
  (t.asserts.toList, t.s.toList.drop (t.s.size - 2))

/-- The transcript events the recorded receiver makes, in order: the count `K` absorbed, the
    claims' values absorbed, then the rounds' messages and challenges. -/
def recordedEvents (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) : List TEv :=
  (receive (H := TreeOf w) (RTok.start init) K defer).ev.toList

/-- **The program of the claim batch's receiver**: `linearizeAll` of the asserted trees and the
    two outputs; the asserted trees' registers come first. -/
def recordReceive (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) : Array Step × List Nat :=
  linearizeAll ((recordedRoots w K defer init).1 ++ (recordedRoots w K defer init).2)

theorem recordReceive_def (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) :
    recordReceive w K defer init =
      linearizeAll ((recordedRoots w K defer init).1 ++ (recordedRoots w K defer init).2) := rfl

theorem recordedRoots_fst (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) :
    (recordedRoots w K defer init).1 =
      (receive (H := TreeOf w) (RTok.start init) K defer).asserts.toList := rfl

/-- The model's run of the receiver from the values `vs`. -/
noncomputable def modelRun (env : Env F) (K : UInt64) (defer : Bool) (vs : List F) : ClaimBatchCDyn.St F :=
  receive (H := Model env) (⟨vs, 0, true⟩ : ClaimBatchCDyn.St F) K defer

theorem modelRun_eq {I : Interp F} {env : Env F} (hI : AtEnv I env) (K : UInt64) (defer : Bool)
    (init : Array Tree) :
    modelRun env K defer (init.toList.map (Tree.eval I)) =
      evalTok I (receive (H := TreeOf env.w) (RTok.start init) K defer) := by
  have e := receive_hom (evalHom hI) (RTok.start init) K defer
  have e0 : evalTok I (RTok.start init) = (⟨init.toList.map (Tree.eval I), 0, true⟩ : ClaimBatchCDyn.St F) := by
    simp [evalTok, RTok.start]
  rw [e0] at e
  exact e.symm

/-- **The recorded claim batch accepts exactly when the compiled receiver does.** For every
    environment whose zero test is `false` and leaves reading it (`AtEnv`), and every starting
    scratch list `init`, the model run from `init`'s values has every `assertZero` hold iff every
    asserted register of `recordReceive env.w K defer init` replays to zero. -/
theorem recordReceive_ok {I : Interp F} {env : Env F} (hI : AtEnv I env) (K : UInt64) (defer : Bool)
    (init : Array Tree) :
    (modelRun env K defer (init.toList.map (Tree.eval I))).ok = true ↔
      ∀ k < (recordedRoots env.w K defer init).1.length,
        (replay I (recordReceive env.w K defer init).1).getD
          ((recordReceive env.w K defer init).2.getD k 0) CommRingOps.zero = CommRingOps.zero := by
  rw [modelRun_eq hI, recordReceive_def]
  show @decide _ (Classical.propDecidable _) = true ↔ _
  rw [← recordedRoots_fst]
  constructor
  · intro h k hk
    rw [linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk]
    exact @of_decide_eq_true _ (Classical.propDecidable _) h _ (List.getElem_mem hk)
  · intro h
    refine @decide_eq_true _ (Classical.propDecidable _) fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := h k hk
    rwa [linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk] at this

/-- **The recorded outputs are the compiled receiver's**: the weight `Σ_i γ^i t_i` and `e`, the
    model run's last two entries. -/
theorem recordReceive_out {I : Interp F} {env : Env F} (hI : AtEnv I env) (K : UInt64) (defer : Bool)
    (init : Array Tree) (k : Nat) (hk : k < (recordedRoots env.w K defer init).2.length) :
    (replay I (recordReceive env.w K defer init).1).getD
        ((recordReceive env.w K defer init).2.getD ((recordedRoots env.w K defer init).1.length + k) 0)
        CommRingOps.zero =
      (let r := modelRun env K defer (init.toList.map (Tree.eval I)); r.s.drop (r.s.length - 2)).getD k
        CommRingOps.zero := by
  rw [recordReceive_def, linearizeAll_eval I _ _ (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [modelRun_eq hI]
  generalize hR : receive (H := TreeOf env.w) (RTok.start init) K defer = R at hk ⊢
  have e : (recordedRoots env.w K defer init).2 = R.s.toList.drop (R.s.size - 2) := by
    rw [← hR]; rfl
  simp only [e] at hk ⊢
  simp only [evalTok, List.length_map, Array.length_toList, ← List.map_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

#assert_std_axioms receive_hom recordReceive_ok recordReceive_out

end Dsig.Verifier.ClaimBatchCRecv
