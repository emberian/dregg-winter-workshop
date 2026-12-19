import Dsig.Verifier.WordRowsCRecord

/-! # The compiled word-row receiver is straight-line in its operations

`Dsig.Verifier.WordRowsC.receive` reads the statement's words for its control flow and a field
value only through `isZero`, so a map of instances that commutes with every operation, the
receiver's included, carries its run (`receive_hom`), as `ClaimBatchCRecv.receive_hom` and
`WiringCRecv.receive_hom` do for theirs.

* `RHom φ ψ`: a `WordRowsCRecord.Hom` that also commutes with `recv`, `draw`, `assertZero` and
  `node`, and agrees on the one value the receiver inverts (`invArg`, a constant of the field:
  the recording instance reads it as a constant, `WordRowsCRecvRecord`).
* `focusHom_lift`: a `Hom` of the run's operations is one of the operations at a focused point
  (`WordRowsC.instFocus`), and `shiftHom_lift` one of the operations over the words from an offset
  on (`WordRowsC.instShifted`, the linear rows' statement), so `weightAt_hom` and `constAt_hom`
  carry the weights the receiver evaluates there.
* `receive_hom`: the receiver. Its first check `recvOk` reads only the statement's words; the
  theorem takes that the two instances agree on it (`hrecv`), which for two instances whose
  `word` is the same function holds by `rfl`. -/

namespace Dsig.Verifier.WordRowsCRecv

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit
open Dsig.Verifier.WordRowsCRecord (Hom)

set_option autoImplicit false

/-- The one value `receive` inverts: `a² + a` at the node `a = node 2`, the Lagrange denominator
    of its degree-three rounds (`cubicNext`). -/
def invArg (H : Type) {T : Type} [RecvOps H T] : H :=
  Ops.add (Ops.mul (RecvOps.node (T := T) 2) (RecvOps.node (T := T) 2)) (RecvOps.node (T := T) 2)

/-- A map of instances of `RecvOps` that commutes with every operation, and agrees on the inverse
    of the one value the receiver inverts. -/
structure RHom {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop
    extends Hom φ ψ where
  recv : ∀ t tag k, ψ (RecvOps.recv (H := H₁) t tag k) = RecvOps.recv (H := H₂) (ψ t) tag k
  draw : ∀ t, ψ (RecvOps.draw (H := H₁) t) = RecvOps.draw (H := H₂) (ψ t)
  assertZero : ∀ t h, ψ (RecvOps.assertZero t h) = RecvOps.assertZero (ψ t) (φ h)
  node : ∀ i, φ (RecvOps.node (T := T₁) i) = RecvOps.node (T := T₂) i
  inv : φ (RecvOps.inv (T := T₁) (invArg H₁)) = RecvOps.inv (T := T₂) (invArg H₂)

section focus

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

variable (a1 n1 a2 n2 g ns : UInt64)

theorem eqBit_hom (x : H₁) (b : Bool) : φ (WordRowsC.eqBit x b) = WordRowsC.eqBit (φ x) b := by
  unfold WordRowsC.eqBit; split
  · rfl
  · rw [hφ.add, WordRowsCRecord.one_hom hφ]

theorem focusCoord_hom (i : UInt64) :
    φ (focusCoord (H := H₁) a1 n1 a2 n2 g ns i) = focusCoord (H := H₂) a1 n1 a2 n2 g ns i := by
  unfold focusCoord
  split
  · exact hφ.coord _
  split
  · exact hφ.coord _
  split
  · split
    · exact WordRowsCRecord.one_hom hφ
    split
    · exact hφ.coord _
    · rw [hφ.mul, hφ.coord]
  · exact WordRowsCRecord.zero_hom hφ

theorem focusProd_hom (b n i u : UInt64) (acc : H₁) :
    φ (focusProd (H := H₁) a1 n1 a2 n2 g ns b n i u acc) = focusProd (H := H₂) a1 n1 a2 n2 g ns b n i u (φ acc) := by
  conv => lhs; rw [focusProd]
  conv => rhs; rw [focusProd]
  by_cases h : u < n
  · simp only [h, ↓reduceDIte]
    rw [focusProd_hom b n i (u + 1), hφ.mul, eqBit_hom hφ, focusCoord_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (n - u).toNat
decreasing_by exact sub_succ_lt h

theorem focusEq_hom (b n i : UInt64) :
    φ (focusEq (H := H₁) a1 n1 a2 n2 g ns b n i) = focusEq (H := H₂) a1 n1 a2 n2 g ns b n i := by
  unfold focusEq
  split
  · exact hφ.eq _ _ _
  split
  · exact hφ.eq _ _ _
  · rw [focusProd_hom hφ, WordRowsCRecord.one_hom hφ]

theorem focusAddEqMul_hom (a h : H₁) (b n i : UInt64) :
    φ (focusAddEqMul (H := H₁) a1 n1 a2 n2 g ns a h b n i)
      = focusAddEqMul (H := H₂) a1 n1 a2 n2 g ns (φ a) (φ h) b n i := by
  unfold focusAddEqMul
  split
  · exact hφ.addEqMul _ _ _ _ _
  split
  · exact hφ.addEqMul _ _ _ _ _
  · rw [hφ.add, hφ.mul, focusProd_hom hφ, WordRowsCRecord.one_hom hφ]

theorem focusStrideSum_hom (t : T₁) (zb K wb n base stride count : UInt64) :
    ψ (focusStrideSum (H := H₁) a1 n1 a2 n2 g ns t zb K wb n base stride count)
      = focusStrideSum (H := H₂) a1 n1 a2 n2 g ns (ψ t) zb K wb n base stride count := by
  unfold focusStrideSum
  split
  · exact hφ.strideSum _ _ _ _ _ _ _ _
  · rw [hφ.push, WordRowsCRecord.sum_hom hφ]
    simp only [WordRowsCRecord.mulz_hom hφ, focusEq_hom hφ]

/-- **A map of the run's operations is one of the operations at a focused point.** -/
theorem focusHom_lift :
    Hom (H₁ := Focus H₁ a1 n1 a2 n2 g ns) (T₁ := T₁) (H₂ := Focus H₂ a1 n1 a2 n2 g ns) (T₂ := T₂) φ ψ where
  mul a b := hφ.mul (H₁ := H₁) (H₂ := H₂) a b
  add a b := hφ.add (H₁ := H₁) (H₂ := H₂) a b
  zero := hφ.zero
  one := hφ.one
  coord i := focusCoord_hom hφ a1 n1 a2 n2 g ns i
  eq b n i := focusEq_hom hφ a1 n1 a2 n2 g ns b n i
  word i := hφ.word i
  push t h := hφ.push t h
  get t i := hφ.get t i
  len t := hφ.len t
  isZero h := hφ.isZero h
  addEqMul a h b n i := focusAddEqMul_hom hφ a1 n1 a2 n2 g ns a h b n i
  strideSum t zb K wb n base stride count := focusStrideSum_hom hφ a1 n1 a2 n2 g ns t zb K wb n base stride count

end focus

section shifted

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ) (b : UInt64)
include hφ

/-- A `Hom` is one of the operations over the words from `b` on (`WordRowsC.instShifted`). -/
theorem shiftHom_lift :
    Hom (H₁ := Shifted H₁ b) (T₁ := T₁) (H₂ := Shifted H₂ b) (T₂ := T₂) φ ψ where
  mul a c := hφ.mul (H₁ := H₁) (H₂ := H₂) a c
  add a c := hφ.add (H₁ := H₁) (H₂ := H₂) a c
  zero := hφ.zero
  one := hφ.one
  coord i := hφ.coord i
  eq c n i := hφ.eq c n i
  word i := hφ.word (b + i)
  push t h := hφ.push t h
  get t i := hφ.get t i
  len t := hφ.len t
  isZero h := hφ.isZero h
  addEqMul a h c n i := hφ.addEqMul a h c n i
  strideSum t zb K wb n base stride count := hφ.strideSum t zb K wb n base stride count

end shifted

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

theorem cubicNext_hom (c a claim m0 m1 m2 r : H₁) :
    φ (cubicNext c a claim m0 m1 m2 r) = cubicNext (φ c) (φ a) (φ claim) (φ m0) (φ m1) (φ m2) (φ r) := by
  unfold cubicNext; simp only [hφ.add, hφ.mul, WordRowsCRecord.one_hom hφ.toHom]

theorem cubicRounds_hom (c a : H₁) (k : UInt64) (t : T₁) :
    ψ (cubicRounds c a k t) = cubicRounds (φ c) (φ a) k (ψ t) := by
  conv => lhs; rw [cubicRounds]
  conv => rhs; rw [cubicRounds]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte]
    rw [cubicRounds_hom c a (k - 1)]
    simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, cubicNext_hom hφ, hφ.get,
      WordRowsCRecord.top_hom hφ.toHom]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

theorem roundNext_hom (claim c0 c2 r : H₁) :
    φ (roundNext claim c0 c2 r) = roundNext (φ claim) (φ c0) (φ c2) (φ r) := by
  unfold roundNext; simp only [hφ.add, hφ.mul]

theorem quadRounds_hom (k : UInt64) (t : T₁) : ψ (quadRounds (H := H₁) k t) = quadRounds (H := H₂) k (ψ t) := by
  conv => lhs; rw [quadRounds]
  conv => rhs; rw [quadRounds]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte]
    rw [quadRounds_hom (k - 1)]
    simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, roundNext_hom hφ, hφ.get, WordRowsCRecord.top_hom hφ.toHom]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

theorem eqRun_hom (a b k : UInt64) : φ (eqRun (H := H₁) a b k) = eqRun (H := H₂) a b k := by
  unfold eqRun
  exact WordRowsCRecord.loop_map φ k _ _
    (fun acc u => by simp only [hφ.mul, hφ.add, hφ.coord, WordRowsCRecord.one_hom hφ.toHom]) 0 _ _
    (WordRowsCRecord.one_hom hφ.toHom)

theorem eqJ_hom (b : UInt64) : φ (eqJ (H := H₁) b) = eqJ (H := H₂) b := by
  unfold eqJ
  exact WordRowsCRecord.loop_map φ 6 _ _
    (fun acc u => by simp only [hφ.mul, hφ.add, hφ.coord, WordRowsCRecord.one_hom hφ.toHom]) 0 _ _
    (WordRowsCRecord.one_hom hφ.toHom)

/-- **The word-row receiver is straight-line in the operations**, for two instances that agree on
its first check (`hrecv`: it reads only the statement's words). -/
theorem receive_hom (hrecv : recvOk H₁ = recvOk H₂) (t : T₁) :
    ψ (receive (H := H₁) t) = receive (H := H₂) (ψ t) := by
  unfold receive
  rw [hrecv]
  split
  · rw [hφ.assertZero, WordRowsCRecord.one_hom hφ.toHom]
  have hrv : rowVarsOf H₁ = rowVarsOf H₂ := WordRowsCRecord.rowVarsOf_hom hφ.toHom
  have hwv : wordVarsOf H₁ = wordVarsOf H₂ := by unfold wordVarsOf; rw [WordRowsCRecord.rd_hom hφ.toHom]
  have hl : lanesOf H₁ = lanesOf H₂ := WordRowsCRecord.rd_hom hφ.toHom 7
  have hb : linOf H₁ = linOf H₂ := WordRowsCRecord.rd_hom hφ.toHom 8
  have hnL : linVars H₁ = linVars H₂ := by
    unfold linVars
    rw [← hb, WordRowsCRecord.rowVarsOf_hom (shiftHom_lift hφ.toHom (linOf H₁))]
  extract_lets rv wv n N b nL t1 a t2 fB t3 fa fb fc t4 G t5 γ γ3 t6 t7 cP t7L t8 t9 vB t10 v ρB t11 wP t11L t12
    rv' wv' n' N' b' nL' t1' a' t2' fB' t3' fa' fb' fc' t4' G' t5' γ' γ3' t6' t7' cP' t7L' t8' t9' vB' t10' v' ρB' t11'
    wP' t11L' t12'
  have erv : rv = rv' := hrv
  have ewv : wv = wv' := hwv
  have eb : b = b' := hb
  have enL : nL = nL' := hnL
  have en : n = n' := by simp only [n, n', erv]
  have eN : N = N' := by simp only [N, N', en, hl]
  have eG : G = G' := by simp only [G, G', eN, enL]
  have eρB : ρB = ρB' := by simp only [ρB, ρB', eG]
  have h1 : ψ t1 = t1' := by
    simp only [t1, t1', hφ.push, drawN_hom hφ, eN, WordRowsCRecord.zero_hom hφ.toHom]
  have ha : φ a = a' := hφ.node 2
  have hc : φ (RecvOps.inv (T := T₁) (Ops.add (Ops.mul a a) a)) =
      RecvOps.inv (T := T₂) (Ops.add (Ops.mul a' a') a') := hφ.inv
  have h2 : ψ t2 = t2' := by
    simp only [t2, t2', cubicRounds_hom hφ, h1, hc, ha, eN]
  have hfB : fB = fB' := by simp only [fB, fB', ← h2, hφ.len]
  have h3 : ψ t3 = t3' := by simp only [t3, t3', hφ.recv, h2]
  have hfa : φ fa = fa' := by simp only [fa, fa', hφ.get, h3, hfB]
  have hfb : φ fb = fb' := by simp only [fb, fb', hφ.get, h3, hfB]
  have hfc : φ fc = fc' := by simp only [fc, fc', hφ.get, h3, hfB]
  have h4 : ψ t4 = t4' := by simp only [t4, t4', drawN_hom hφ, h3, enL]
  have h5 : ψ t5 = t5' := by simp only [t5, t5', hφ.draw, h4]
  have hγ : φ γ = γ' := by simp only [γ, γ', WordRowsCRecord.top_hom hφ.toHom, h5]
  have hγ3 : φ γ3 = γ3' := by simp only [γ3, γ3', hφ.mul, hγ]
  have h6 : ψ t6 = t6' := by
    simp only [t6, t6', hφ.assertZero, h5, hφ.add, hφ.mul, hφ.get, hfB, hfa, hfb, hfc, eqJ_hom hφ, eqRun_hom hφ,
      eN, en, hl, erv]
  have h7 : ψ t7 = t7' := by
    simp only [t7, t7']
    rw [WordRowsCRecord.constAt_hom (focusHom_lift hφ.toHom N n N n G 3), h6, erv, eN, en, eG]
  have hcP : φ cP = cP' := by simp only [cP, cP', WordRowsCRecord.top_hom hφ.toHom, h7]
  have h7L : ψ t7L = t7L' := by
    simp only [t7L, t7L', ← eb]
    split
    · rw [hφ.push, h7, WordRowsCRecord.zero_hom hφ.toHom]
    · rw [WordRowsCRecord.constAt_hom (shiftHom_lift (focusHom_lift hφ.toHom (2 * N) nL (2 * N) nL G 3) b),
        h7, eN, enL, eG, eb]
  have h8 : ψ t8 = t8' := by
    simp only [t8, t8', hφ.push, hφ.add, hφ.mul, hfa, hfb, hfc, hγ, hγ3, hcP, WordRowsCRecord.top_hom hφ.toHom, h7L]
  have h9 : ψ t9 = t9' := by simp only [t9, t9', quadRounds_hom hφ, h8, ewv]
  have hvB : vB = vB' := by simp only [vB, vB', ← h9, hφ.len]
  have h10 : ψ t10 = t10' := by simp only [t10, t10', hφ.recv, h9]
  have hv : φ v = v' := by simp only [v, v', hφ.get, h10, hvB]
  have h11 : ψ t11 = t11' := by
    simp only [t11, t11']
    rw [WordRowsCRecord.weightAt_hom (focusHom_lift hφ.toHom N n ρB (n + 6 + wv) G 3), h10, erv,
      ewv, eN, en, eρB, eG]
  have hwP : φ wP = wP' := by simp only [wP, wP', WordRowsCRecord.top_hom hφ.toHom, h11]
  have h11L : ψ t11L = t11L' := by
    simp only [t11L, t11L', ← eb]
    split
    · rw [hφ.push, h11, WordRowsCRecord.zero_hom hφ.toHom]
    · rw [WordRowsCRecord.weightAt_hom (shiftHom_lift (focusHom_lift hφ.toHom (2 * N) nL ρB (nL + 6 + wv)
        G 3) b), h11, eN, enL, eρB, ewv, eG, eb]
  have h12 : ψ t12 = t12' := by
    simp only [t12, t12', hφ.assertZero, h11L, ← hφ.len, apply_ite φ, hφ.add, hφ.mul, hφ.get, hvB, hv, hwP, hγ3,
      WordRowsCRecord.top_hom hφ.toHom, WordRowsCRecord.one_hom hφ.toHom]
  rw [hφ.push, h12, hv]

end hom

#assert_std_axioms focusHom_lift shiftHom_lift receive_hom

end Dsig.Verifier.WordRowsCRecv
