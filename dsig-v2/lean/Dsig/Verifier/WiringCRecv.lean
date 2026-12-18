import Dsig.Verifier.WiringCRecord

/-! # The compiled wiring receiver is straight-line in its operations

`Dsig.Verifier.WiringC.receive` reads the statement's words and its `UInt64` arguments for its
control flow, and a field value only through `isZero`. So a map of instances that commutes with
every operation, the receiver's included, carries its run: `receive_hom`, as
`ClaimBatchCRecv.receive_hom` for the claim batch.

* `RHom φ ψ`: a `WiringCRecord.Hom` that also commutes with `recv`, `draw` and `assertZero`.
* `focusHom_lift`: a `Hom` of the run's operations is one of the operations at a block's focused
  point (`WiringC.instFocus`), so `WiringCRecord.evalAt_hom` carries each block's weight.
* `receive_hom`: the receiver, through `drawN`, `sumFrom`, `rounds`, `recvBlocks`,
  `checkBlocks` and `pushValues`. -/

namespace Dsig.Verifier.WiringCRecv

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Verifier.WiringCRecord (Hom)

set_option autoImplicit false

/-- A map of instances of `RecvOps` that commutes with every operation. -/
structure RHom {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop
    extends Hom φ ψ where
  recv : ∀ t tag k, ψ (RecvOps.recv (H := H₁) t tag k) = RecvOps.recv (H := H₂) (ψ t) tag k
  draw : ∀ t, ψ (RecvOps.draw (H := H₁) t) = RecvOps.draw (H := H₂) (ψ t)
  assertZero : ∀ t h, ψ (RecvOps.assertZero t h) = RecvOps.assertZero (ψ t) (φ h)

section focus

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

variable (mu pb v sel : UInt64)

theorem focusCoord_hom (i : UInt64) :
    φ (focusCoord (H := H₁) mu pb v sel i) = focusCoord (H := H₂) mu pb v sel i := by
  unfold focusCoord
  split
  · exact hφ.coord _
  split
  · exact hφ.coord _
  split
  · exact hφ.one
  · exact hφ.zero

theorem focusProd_hom (b n i u : UInt64) (acc : H₁) :
    φ (focusProd (H := H₁) mu pb v sel b n i u acc) = focusProd (H := H₂) mu pb v sel b n i u (φ acc) := by
  conv => lhs; rw [focusProd]
  conv => rhs; rw [focusProd]
  by_cases h : u < n
  · simp only [h, ↓reduceDIte]
    rw [focusProd_hom b n i (u + 1), hφ.mul, WiringCRecord.eqBit_hom hφ, focusCoord_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (n - u).toNat
decreasing_by exact sub_succ_lt h

theorem focusEq_hom (b n i : UInt64) :
    φ (focusEq (H := H₁) mu pb v sel b n i) = focusEq (H := H₂) mu pb v sel b n i := by
  unfold focusEq
  split
  · exact hφ.eq _ _ _
  split
  · split
    · exact hφ.zero
    · dsimp only
      split
      · exact hφ.one
      · exact hφ.eq _ _ _
  · rw [focusProd_hom hφ, WiringCRecord.one_hom hφ]

theorem focusAddEqMul_hom (a h : H₁) (b n i : UInt64) :
    φ (focusAddEqMul (H := H₁) mu pb v sel a h b n i) = focusAddEqMul (H := H₂) mu pb v sel (φ a) (φ h) b n i := by
  unfold focusAddEqMul
  split
  · exact hφ.addEqMul _ _ _ _ _
  split
  · split
    · rfl
    · dsimp only
      split
      · exact hφ.add _ _
      · exact hφ.addEqMul _ _ _ _ _
  · rw [hφ.add, hφ.mul, focusProd_hom hφ, WiringCRecord.one_hom hφ]

/-- **A map of the run's operations is one of the operations at a block's focused point.** -/
theorem focusHom_lift :
    Hom (H₁ := Focus H₁ mu pb v sel) (T₁ := T₁) (H₂ := Focus H₂ mu pb v sel) (T₂ := T₂) φ ψ where
  mul a b := hφ.mul (H₁ := H₁) (H₂ := H₂) a b
  add a b := hφ.add (H₁ := H₁) (H₂ := H₂) a b
  zero := hφ.zero
  one := hφ.one
  coord i := focusCoord_hom hφ mu pb v sel i
  eq b n i := focusEq_hom hφ mu pb v sel b n i
  word i := hφ.word i
  push t h := hφ.push t h
  get t i := hφ.get t i
  len t := hφ.len t
  isZero h := hφ.isZero h
  addEqMul a h b n i := focusAddEqMul_hom hφ mu pb v sel a h b n i

end focus

section hom

variable {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : RHom φ ψ)
include hφ

theorem drawN_hom (k : UInt64) (t : T₁) : ψ (drawN (H := H₁) k t) = drawN (H := H₂) k (ψ t) := by
  conv => lhs; rw [drawN]
  conv => rhs; rw [drawN]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte]
    rw [drawN_hom (k - 1), hφ.draw]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

theorem sumFrom_hom (t : T₁) (sb nB i : UInt64) (acc : H₁) :
    φ (sumFrom t sb nB i acc) = sumFrom (ψ t) sb nB i (φ acc) := by
  conv => lhs; rw [sumFrom]
  conv => rhs; rw [sumFrom]
  by_cases h : i < nB
  · simp only [h, ↓reduceDIte]
    rw [sumFrom_hom t sb nB (i + 1), hφ.add, hφ.get]
  · simp only [h, ↓reduceDIte]
termination_by (nB - i).toNat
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
    simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, roundNext_hom hφ, hφ.get, WiringCRecord.top_hom hφ.toHom]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

theorem blkVars_hom (bw i : UInt64) : blkVars (H := H₁) bw i = blkVars (H := H₂) bw i :=
  WiringCRecord.rd_hom hφ.toHom _

theorem blkOff_hom (bw i : UInt64) : blkOff (H := H₁) bw i = blkOff (H := H₂) bw i :=
  WiringCRecord.rd_hom hφ.toHom _

theorem recvBlocks_hom (sb bw nB i : UInt64) (t : T₁) :
    ψ (recvBlocks (H := H₁) sb bw nB i t) = recvBlocks (H := H₂) sb bw nB i (ψ t) := by
  conv => lhs; rw [recvBlocks]
  conv => rhs; rw [recvBlocks]
  by_cases h : i < nB
  · simp only [h, ↓reduceDIte]
    rw [recvBlocks_hom sb bw nB (i + 1), hφ.recv, rounds_hom hφ, hφ.push, hφ.get, blkVars_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt h

theorem checkBlocks_hom (mu n bw nB i p pb : UInt64) (t : T₁) :
    ψ (checkBlocks (H := H₁) mu n bw nB i p pb t) = checkBlocks (H := H₂) mu n bw nB i p pb (ψ t) := by
  conv => lhs; rw [checkBlocks]
  conv => rhs; rw [checkBlocks]
  by_cases h : i < nB
  · simp only [h, ↓reduceDIte]
    rw [← hφ.len]
    split
    · rw [blkVars_hom hφ bw i, blkOff_hom hφ bw i]
      have hl := focusHom_lift hφ.toHom mu pb (blkVars (H := H₂) bw i) (shr (blkOff (H := H₂) bw i) (blkVars (H := H₂) bw i))
      rw [checkBlocks_hom mu n bw nB (i + 1), hφ.assertZero, WiringCRecord.evalAt_hom hl, hφ.add, hφ.get]
      erw [hφ.mul, hφ.get, WiringCRecord.top_hom hl, WiringCRecord.evalAt_hom hl]
    · rw [hφ.assertZero, WiringCRecord.one_hom hφ.toHom]
  · simp only [h, ↓reduceDIte]
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt h

theorem pushValues_hom (bw nB i p : UInt64) (t : T₁) :
    ψ (pushValues (H := H₁) bw nB i p t) = pushValues (H := H₂) bw nB i p (ψ t) := by
  conv => lhs; rw [pushValues]
  conv => rhs; rw [pushValues]
  by_cases h : i < nB
  · simp only [h, ↓reduceDIte]
    rw [pushValues_hom bw nB (i + 1), hφ.push, hφ.get, blkVars_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt h

theorem blocksOk_hom (n bw nB i : UInt64) : blocksOk (H := H₁) n bw nB i = blocksOk (H := H₂) n bw nB i := by
  conv => lhs; rw [blocksOk]
  conv => rhs; rw [blocksOk]
  by_cases h : i < nB
  · simp only [h, ↓reduceDIte, blkVars_hom hφ, blocksOk_hom n bw nB (i + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt h

theorem recvOk_hom (bw nB : UInt64) : recvOk (H := H₁) bw nB = recvOk (H := H₂) bw nB := by
  unfold recvOk
  rw [WiringCRecord.muOf_hom hφ.toHom, WiringCRecord.rd_hom hφ.toHom, blocksOk_hom hφ]

/-- **The wiring's receiver is straight-line in the operations.** -/
theorem receive_hom (t : T₁) (bw nB : UInt64) :
    ψ (receive (H := H₁) t bw nB) = receive (H := H₂) (ψ t) bw nB := by
  unfold receive
  rw [recvOk_hom hφ]
  split
  · rw [hφ.assertZero, WiringCRecord.one_hom hφ.toHom]
  extract_lets mu n t1 sb t2 t3 t4 p t5 mu' n' t1' sb' t2' t3' t4' p' t5'
  have hmu : mu = mu' := WiringCRecord.muOf_hom hφ.toHom
  have hn : n = n' := WiringCRecord.rd_hom hφ.toHom 0
  have h1 : ψ t1 = t1' := by simp only [t1, t1', drawN_hom hφ, hmu]
  have hsb : sb = sb' := by simp only [sb, sb', ← h1, hφ.len]
  have h2 : ψ t2 = t2' := by simp only [t2, t2', hφ.recv, h1]
  have h3 : ψ t3 = t3' := by simp only [t3, t3', WiringCRecord.evalAt_hom hφ.toHom, h2, hmu]
  have h4 : ψ t4 = t4' := by
    simp only [t4, t4', hφ.assertZero, sumFrom_hom hφ, WiringCRecord.top_hom hφ.toHom, h3, hsb]
  have hp : p = p' := by simp only [p, p', ← h4, hφ.len]
  have h5 : ψ t5 = t5' := by simp only [t5, t5', recvBlocks_hom hφ, h4, hsb]
  rw [pushValues_hom hφ, checkBlocks_hom hφ, h5, hmu, hn, hp]

end hom

#assert_std_axioms focusHom_lift receive_hom

end Dsig.Verifier.WiringCRecv
