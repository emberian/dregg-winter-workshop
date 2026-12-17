/-! # `UnifiedStepCo`'s proof-dependent verifier, as scalar code: the sum-check kernels

The kernels of `Dsig.Verifier.UnifiedDyn.dyn` (the proof-dependent part of
`UnifiedStepCo::verify_with`, `dsig-sheetpan/src/unified.rs`) written so that
`lean -c` turns them into C that needs no Lean runtime, in the form of
`Dsig.Verifier.WiringC`: every value is a `UInt64`, every loop a tail call,
field elements are handles that the operations of `Ops` combine, and what
the verifier receives and draws lives in a scratch list that only grows.
`Dsig.Verifier.UnifiedCSound` proves each kernel equal to its
`Dsig.Spine.Sumcheck` function at the model instance, whose operations are
the field's own and whose prover values and challenges are two streams.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on
its own). Operations are a type class specialised at each use and are
`never_extract`.

## The operations

* `mul`, `add`, `sub`, `zero`, `one`: the field; `inv`: `Field::inverse`;
  `node i`: `Field::domain_node(i)`, the interpolation nodes of
  `poly::interpolate_at`.
* `isZero h`: true only if `h` is zero (it may answer false for a zero).
* `word i`: word `i` of the encoded statement.
* `push t h`, `get t i`, `len t`: the scratch list, as in `WiringC`: `push`
  appends `h` and returns the new token, `get t i` is entry `i` for `i`
  below `len t`; in the compiled code a token is the list's length. The
  list is never shortened or overwritten, and an implementation refuses a
  stale token or a read at or past it (it marks the evaluation failed).
* `recv t`: absorbs the next value the prover sent into the transcript and
  pushes it. `draw t`: draws the next challenge from the transcript and
  pushes it. The order of `recv` and `draw` calls is the transcript's order.
* `assertZero t h`: the evaluation is marked failed unless `h` is zero; the
  token is unchanged. A failed check does not branch the code.
* `tw d0 n step i` and `basis d0 n step u`: twiddle `i` of FFT step `step`
  and entry `u` of its basis (zero past the basis) in
  `Subspaces::coset(d0, n)`, embedded in the field; an implementation serves
  them from tables, as `WiringC` serves `eq`.

## The kernels

* `eqVec t xb yb n`: `poly::eq_eval` of the `n` entries from `xb` and from
  `yb`.
* `cubicRounds t claim vars`: `vars` rounds of `verify_rounds` at degree
  three from `claim`: per round three received values, one drawn
  challenge and the reduced claim (`interpolate_at` of
  `[m0, claim - m0, m1, m2]` at nodes `0 .. 3`), five entries a round after
  the pushed `claim`.
* `quadRounds t claim vars`: `vars` rounds of `verify_quad_inner` from
  `claim`: per round `c0`, `c2` received, one challenge drawn and
  `quad_next_claim`, four entries a round after the pushed `claim`.
* `quartRounds t claim q`: the `q` rounds of one FFT-GKR layer
  (`Radix4FftGkrSpec::verify_in`): per round `c0 c2 c3 c4` received, one
  challenge drawn and `deg4_monomial_next_claim`, six entries a round.

Each kernel's result is the last entry (`top`).
-/

namespace Dsig.Verifier.UnifiedC

set_option autoImplicit false

@[extern "su_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_sub", never_extract] opaque cSub : UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "su_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "su_inv", never_extract] opaque cInv : UInt64 → UInt64 → UInt64
@[extern "su_node", never_extract] opaque cNode : UInt64 → UInt64 → UInt64
@[extern "su_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "su_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_is_zero", never_extract] opaque cIsZero : UInt64 → UInt64 → Bool
@[extern "su_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64
@[extern "su_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "su_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_tw", never_extract] opaque cTw : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_basis", never_extract] opaque cBasis : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the kernels are written over: handles `H`, scratch tokens `T`. -/
class Ops (H : Type) (T : outParam Type) where
  mul : H → H → H
  add : H → H → H
  sub : H → H → H
  zero : H
  one : H
  inv : H → H
  node : UInt64 → H
  word : UInt64 → UInt64
  push : T → H → T
  get : T → UInt64 → H
  len : T → UInt64
  isZero : H → Bool
  recv : T → T
  draw : T → T
  assertZero : T → H → T
  tw : UInt64 → UInt64 → UInt64 → UInt64 → H
  basis : UInt64 → UInt64 → UInt64 → UInt64 → H

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cSub cx, cZero cx, cOne cx, cInv cx, cNode cx, cWord cx, cPush cx, cGet cx, fun t => t,
    cIsZero cx, cRecv cx, cDraw cx, cAssertZero cx, cTw cx, cBasis cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

/-- `f (… (f acc i) …) (n - 1)`. -/
@[specialize] def loop {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) : α :=
  if h : i < n then loop n f (i + 1) (f acc i) else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

section ops

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:65 " ⊟ " => Ops.sub
local infixl:70 " ⊠ " => Ops.mul

@[inline] def one : H := Ops.one
@[inline] def zero : H := Ops.zero

/-- The last entry of the scratch list: a kernel's result. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- `1 - x - y + x y + x y` for entry `k` of the vectors from `xb` and `yb`. -/
@[inline] def eqTerm (t : T) (xb yb k : UInt64) : H :=
  let x : H := Ops.get t (xb + k)
  let y : H := Ops.get t (yb + k)
  one ⊟ x ⊟ y ⊞ x ⊠ y ⊞ x ⊠ y

theorem pred_lt {k : UInt64} (h : 0 < k) : (k - 1).toNat < k.toNat := by
  have h' : 0 < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- `eqTerm 0 ⊠ (eqTerm 1 ⊠ (… ⊠ (eqTerm (k - 1) ⊠ acc)))`. -/
@[specialize] def eqFrom (t : T) (xb yb : UInt64) (k : UInt64) (acc : H) : H :=
  if h : 0 < k then eqFrom t xb yb (k - 1) (eqTerm t xb yb (k - 1) ⊠ acc) else acc
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `Π_k (1 - x_k - y_k + x_k y_k + x_k y_k)` over the `n` entries from `xb` and from `yb`,
    the last factor innermost (`poly::eq_eval`). -/
@[specialize] def eqVec (t : T) (xb yb n : UInt64) : H := eqFrom t xb yb n one

/-- `interpolate_at` of `[m0, claim - m0, m1, m2]` at nodes `0 .. 3`, at `r`: one round of
    `verify_rounds` at degree three, in the order `poly::interpolate_at` computes it. -/
@[inline] def cubicNext (claim m0 m1 m2 r : H) : H :=
  let n0 : H := Ops.node 0
  let n1 : H := Ops.node 1
  let n2 : H := Ops.node 2
  let n3 : H := Ops.node 3
  let e1 := claim ⊟ m0
  let d0 := one ⊠ (n0 ⊟ n1) ⊠ (n0 ⊟ n2) ⊠ (n0 ⊟ n3)
  let d1 := one ⊠ (n1 ⊟ n0) ⊠ (n1 ⊟ n2) ⊠ (n1 ⊟ n3)
  let d2 := one ⊠ (n2 ⊟ n0) ⊠ (n2 ⊟ n1) ⊠ (n2 ⊟ n3)
  let d3 := one ⊠ (n3 ⊟ n0) ⊠ (n3 ⊟ n1) ⊠ (n3 ⊟ n2)
  let dInv := Ops.inv (one ⊠ d0 ⊠ d1 ⊠ d2 ⊠ d3)
  zero
    ⊞ m0 ⊠ (dInv ⊠ (one ⊠ d1 ⊠ d2 ⊠ d3)) ⊠ (one ⊠ (r ⊟ n1) ⊠ (r ⊟ n2) ⊠ (r ⊟ n3))
    ⊞ e1 ⊠ (dInv ⊠ (one ⊠ d0 ⊠ d2 ⊠ d3)) ⊠ (one ⊠ (r ⊟ n0) ⊠ (r ⊟ n2) ⊠ (r ⊟ n3))
    ⊞ m1 ⊠ (dInv ⊠ (one ⊠ d0 ⊠ d1 ⊠ d3)) ⊠ (one ⊠ (r ⊟ n0) ⊠ (r ⊟ n1) ⊠ (r ⊟ n3))
    ⊞ m2 ⊠ (dInv ⊠ (one ⊠ d0 ⊠ d1 ⊠ d2)) ⊠ (one ⊠ (r ⊟ n0) ⊠ (r ⊟ n1) ⊠ (r ⊟ n2))

/-- One degree-three round on top of `t`, whose last entry is the claim: receive the message's
    three values, draw the challenge, push the reduced claim. -/
@[inline] def cubicRound (t : T) : T :=
  let c : H := top t
  let t4 := Ops.draw (H := H) (Ops.recv (H := H) (Ops.recv (H := H) (Ops.recv (H := H) t)))
  let L := Ops.len (H := H) t4
  Ops.push t4 (cubicNext c (Ops.get t4 (L - 4)) (Ops.get t4 (L - 3)) (Ops.get t4 (L - 2)) (Ops.get t4 (L - 1)))

/-- `vars` rounds of `verify_rounds` at degree three from `claim`, pushed: the claim, then per
    round `m0 m1 m2 r claim'`. The reduced claim is the last entry. -/
@[specialize] def cubicRounds (t : T) (claim : H) (vars : UInt64) : T :=
  loop vars (fun (t' : T) _ => cubicRound (H := H) t') 0 (Ops.push t claim)

/-- `quad_next_claim`: `c0 + (claim + c2 + c2 r) r`. -/
@[inline] def quadNext (claim c0 c2 r : H) : H := c0 ⊞ (claim ⊞ c2 ⊞ c2 ⊠ r) ⊠ r

/-- One degree-two round on top of `t`: receive `c0` and `c2`, draw the challenge, push the next
    claim. -/
@[inline] def quadRound (t : T) : T :=
  let c : H := top t
  let t3 := Ops.draw (H := H) (Ops.recv (H := H) (Ops.recv (H := H) t))
  let L := Ops.len (H := H) t3
  Ops.push t3 (quadNext c (Ops.get t3 (L - 3)) (Ops.get t3 (L - 2)) (Ops.get t3 (L - 1)))

/-- `vars` rounds of `verify_quad_inner` from `claim`, pushed: the claim, then per round
    `c0 c2 r claim'`. The reduced claim is the last entry. -/
@[specialize] def quadRounds (t : T) (claim : H) (vars : UInt64) : T :=
  loop vars (fun (t' : T) _ => quadRound (H := H) t') 0 (Ops.push t claim)

/-- `deg4_monomial_next_claim` as `Radix4FftGkrSpec::verify_in` writes it, linear in the claim and
    the message `[c0, c2, c3, c4]`. -/
@[inline] def quartNext (claim c0 c2 c3 c4 r : H) : H :=
  let r2 := r ⊠ r
  c0 ⊞ claim ⊠ r ⊞ c2 ⊠ (r2 ⊞ r) ⊞ c3 ⊠ (r2 ⊠ r ⊞ r) ⊞ c4 ⊠ (r2 ⊠ r2 ⊞ r)

/-- One round of an FFT-GKR layer on top of `t`: receive `c0 c2 c3 c4`, draw the challenge, push
    the next claim. -/
@[inline] def quartRound (t : T) : T :=
  let c : H := top t
  let t5 := Ops.draw (H := H) (Ops.recv (H := H) (Ops.recv (H := H) (Ops.recv (H := H) (Ops.recv (H := H) t))))
  let L := Ops.len (H := H) t5
  Ops.push t5 (quartNext c (Ops.get t5 (L - 5)) (Ops.get t5 (L - 4)) (Ops.get t5 (L - 3)) (Ops.get t5 (L - 2))
    (Ops.get t5 (L - 1)))

/-- The `q` rounds of an FFT-GKR layer from `claim`, pushed: the claim, then per round
    `c0 c2 c3 c4 r claim'`. The layer's claim is the last entry. -/
@[specialize] def quartRounds (t : T) (claim : H) (q : UInt64) : T :=
  loop q (fun (t' : T) _ => quartRound (H := H) t') 0 (Ops.push t claim)

/-- `acc + Σ_{u < q} rho_u · basis(step, u + off)` over the `q` entries from `rb`: the fold of
    `verify_in` that computes `a_val` (`off = 1`) and `b_val` (`off = 0`). -/
@[specialize] def interpK (t : T) (rb q d0 n step off : UInt64) (acc : H) : H :=
  loop q (fun a u => a ⊞ Ops.get t (rb + u) ⊠ Ops.basis d0 n step (u + off)) 0 acc

/-- The right side of an FFT-GKR layer's final check (`verify_in`): `r_j` the `q` entries from
    `rjb`, the round challenges `rho` the `q` from `rhob`, `rU0`, `rU1` the point's first two
    coordinates and `v00 … v11` the finals, at FFT steps `step0`, `step0 + 1`. -/
@[inline] def layerRhsK (t : T) (rjb rhob q d0 n step0 : UInt64) (rU0 rU1 v00 v01 v10 v11 : H) : H :=
  let aVal := interpK t rhob q d0 n step0 1 (rU0 ⊞ Ops.tw d0 n step0 0)
  let bVal := interpK t rhob q d0 n (step0 + 1) 0 (Ops.tw d0 n (step0 + 1) 0)
  let u1k := rU1 ⊠ Ops.basis d0 n step0 0
  let bU1 := bVal ⊞ rU1
  let aU1k := aVal ⊞ u1k
  let c11 := aVal ⊠ bU1 ⊞ u1k ⊠ (bVal ⊞ one)
  let eq : H := eqVec t rjb rhob q
  v00 ⊠ eq ⊞ v01 ⊠ (bU1 ⊠ eq) ⊞ v10 ⊠ (aU1k ⊠ eq) ⊞ v11 ⊠ (c11 ⊠ eq)

end ops

/-! ## Exports -/

/-- `eqVec` for the evaluation `cx`. -/
@[export su_eq_vec] def eqVecC (cx t xb yb n : UInt64) : UInt64 := eqVec (H := Hd cx) (T := Tk cx) t xb yb n

/-- `cubicRounds` for the evaluation `cx`: the token after it; the reduced claim is the last
    entry. -/
@[export su_cubic_rounds] def cubicRoundsC (cx t claim vars : UInt64) : UInt64 :=
  cubicRounds (H := Hd cx) (T := Tk cx) t claim vars

/-- `quartRounds` for the evaluation `cx`. -/
@[export su_quart_rounds] def quartRoundsC (cx t claim q : UInt64) : UInt64 :=
  quartRounds (H := Hd cx) (T := Tk cx) t claim q

/-- `quadRounds` for the evaluation `cx`. -/
@[export su_quad_rounds] def quadRoundsC (cx t claim vars : UInt64) : UInt64 :=
  quadRounds (H := Hd cx) (T := Tk cx) t claim vars

end Dsig.Verifier.UnifiedC
