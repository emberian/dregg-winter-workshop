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
@[extern "su_gf", never_extract] opaque cGf : UInt64 → UInt64 → UInt64
@[extern "su_corr", never_extract] opaque cCorr : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "su_weight", never_extract] opaque cWeight : UInt64 → UInt64 → UInt64 → UInt64 → UInt64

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
  gf : UInt64 → H
  corr : T → UInt64 → UInt64 → H
  weight : T → UInt64 → UInt64 → H

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cSub cx, cZero cx, cOne cx, cInv cx, cNode cx, cWord cx, cPush cx, cGet cx, fun t => t,
    cIsZero cx, cRecv cx, cDraw cx, cAssertZero cx, cTw cx, cBasis cx, cGf cx, cCorr cx, cWeight cx⟩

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

/-! ## Moving entries, sums and products -/

/-- `n` challenges drawn, pushed. -/
@[specialize] def draws (t : T) (n : UInt64) : T := loop n (fun (t' : T) _ => Ops.draw (H := H) t') 0 t

/-- `n` values received, pushed. -/
@[specialize] def recvs (t : T) (n : UInt64) : T := loop n (fun (t' : T) _ => Ops.recv (H := H) t') 0 t

/-- Push copies of the entries `b, b + st, …, b + st (n - 1)`. -/
@[specialize] def gather (t : T) (b st n : UInt64) : T :=
  loop n (fun (t' : T) k => Ops.push t' (Ops.get t' (b + st * k) : H)) 0 t

/-- Push copies of the entries `b, b - 1, …, b - (n - 1)`. -/
@[specialize] def gatherRev (t : T) (b n : UInt64) : T :=
  loop n (fun (t' : T) k => Ops.push t' (Ops.get t' (b - k) : H)) 0 t

/-- `x ^ n`. -/
@[specialize] def powK (x : H) (n : UInt64) : H := loop n (fun a _ => a ⊠ x) 0 one

/-- `Σ_{k < n} f k`. -/
@[inline] def sumK (n : UInt64) (f : UInt64 → H) : H := loop n (fun a k => a ⊞ f k) 0 zero

/-- The product of the `n` entries from `b`. -/
@[inline] def prodK (t : T) (b n : UInt64) : H := loop n (fun a k => a ⊠ Ops.get t (b + k)) 0 one

/-- Bit `u` of `x`. -/
@[inline] def bit (x u : UInt64) : Bool := u < 64 && (x >>> u) &&& 1 == 1

/-- Entry `idx` of `poly::eq_table` of the `n` entries from `b`. -/
@[inline] def eqAtK (t : T) (b n idx : UInt64) : H :=
  loop n (fun a i => a ⊠ (if bit idx i then Ops.get t (b + i) else one ⊟ Ops.get t (b + i))) 0 one

/-! ## The outer sum-check -/

/-- `suf_1_r[v] = Π_{v ≤ q < m} (1 - r_q)` over the `m` entries `r` from `rb`. -/
@[inline] def suffixK (t : T) (rb v m : UInt64) : H :=
  if v ≤ m then loop (m - v) (fun a k => a ⊠ (one ⊟ Ops.get t (rb + v + k))) 0 one else one

/-- The merged ragged outer sum-check of `k` regions over `m` variables and its terminal check
    (`verify_prefix_in` step 1), on top of `t`: `tau` (`m`) and `alpha` drawn, the degree-three
    rounds from zero, the `3 k` finals received, `r_outer` gathered after them, and
    `f_outer + Σ_j (va vb + vc) alpha^j eq(tau, r) suf[v_j] = 0` asserted, `v_j` word
    `vb + j`. -/
@[specialize] def outerK (t : T) (k m vb : UInt64) : T :=
  let tb := Ops.len (H := H) t
  let t2 := cubicRounds (draws (H := H) t (m + 1)) (zero : H) m
  let f : H := top t2
  let t3 := recvs (H := H) t2 (3 * k)
  let fb := tb + m + 2 + 5 * m
  let rb := fb + 3 * k
  let t4 := gather (H := H) t3 (tb + m + 5) 5 m
  let alpha : H := Ops.get t4 (tb + m)
  let e : H := eqVec t4 tb rb m
  Ops.assertZero t4 (f ⊞ sumK k fun j =>
    (Ops.get t4 (fb + 3 * j) ⊠ Ops.get t4 (fb + 3 * j + 1) ⊞ Ops.get t4 (fb + 3 * j + 2)) ⊠
      (powK alpha j ⊠ e ⊠ suffixK t4 rb (Ops.word (H := H) (vb + j)) m))

/-! ## The FFT-GKR verifier -/

/-- The next layer's claim from the finals and the two betas (`Radix4FftGkr.foldFinals`). -/
@[inline] def foldK (b0 b1 v00 v01 v10 v11 : H) : H :=
  let lo := v00 ⊠ (one ⊞ b0) ⊞ v01 ⊠ b0
  let hi := v10 ⊠ (one ⊞ b0) ⊞ v11 ⊠ b0
  lo ⊠ (one ⊞ b1) ⊞ hi ⊠ b1

/-- Layer `l` of `Radix4FftGkrSpec::verify_in` on top of `t`, whose last `d + 1` entries are the
    point `r` and the claim: the layer's `q = d - 2 l - 2` rounds, their challenges gathered,
    the four finals received, the final check asserted, `beta0` and `beta1` drawn, then the next
    point `rho ++ [beta0, beta1] ++ r[2 + q ..]` and the next claim pushed. `nsub` is the
    subspace count of `Subspaces::coset(d0, nsub)`, `tf` the step of layer zero. -/
@[specialize] def fftLayer (d d0 nsub tf : UInt64) (t : T) (l : UInt64) : T :=
  let L := Ops.len (H := H) t
  let rb := L - d - 1
  let q := d - 2 * l - 2
  let t1 := quartRounds t (top t : H) q
  let claim : H := top t1
  let rhob := L + 1 + 6 * q
  let fb := rhob + q
  let t3 := recvs (H := H) (gather (H := H) t1 (L + 5) 6 q) 4
  let v00 : H := Ops.get t3 fb
  let v01 : H := Ops.get t3 (fb + 1)
  let v10 : H := Ops.get t3 (fb + 2)
  let v11 : H := Ops.get t3 (fb + 3)
  let rhs := layerRhsK t3 (rb + 2) rhob q d0 nsub (tf + 2 * l) (Ops.get t3 rb) (Ops.get t3 (rb + 1))
    v00 v01 v10 v11
  let t5 := draws (H := H) (Ops.assertZero t3 (claim ⊞ rhs)) 2
  let b0 : H := Ops.get t5 (fb + 4)
  let b1 : H := Ops.get t5 (fb + 5)
  let t8 := gather (H := H) (gather (H := H) (gather (H := H) t5 rhob 1 q) (fb + 4) 1 2) (rb + 2 + q) 1 (d - 2 - q)
  Ops.push t8 (foldK b0 b1 v00 v01 v10 v11)

/-- `Radix4FftGkrSpec::verify_in` on top of `t`: `r0` (`d`) and `r_batch` (`bv`) drawn, `cw_val`
    received, then `nl` layers from the point `r0` and the claim `cw_val`. The last `d + 1`
    entries are the last point and the coefficients' claim. -/
@[specialize] def fftK (t : T) (d bv d0 nsub tf nl : UInt64) : T :=
  let e1 := Ops.len (H := H) t
  let t1 := gather (H := H) (Ops.recv (H := H) (draws (H := H) t (d + bv))) e1 1 d
  loop nl (fun (t' : T) l => fftLayer (H := H) d d0 nsub tf t' l) 0 (Ops.push t1 (Ops.get t1 (e1 + d + bv) : H))

/-! ## The statement's words

| word | |
|---|---|
| 0, 1 | `k_w`, `k_be`: the word and the extension regions |
| 2 | `Layout::bit_vars` |
| 3 | the extension regions' tail draws |
| 4, 5, 6 | `link_dims` |
| 7 .. 11 | the FFT-GKR spec: `d0`, `total_folds`, `final_vars`, `log_inv_rate`, `batch_vars` |
| 12 | the number of prior claims |
| 13 | the number of pinned words |
| 14 | 1 when the spec has a transcript part, else 0 |
| 15 | 1 when the spec has a squeeze part, else 0 |
| 16 | 1 when the spec has an FFT-GKR part, else 0 (then words 7 .. 11 are not used) |
| 17 .. | each region's `outer_vars` (word regions, then extension regions), then the pinned words |

The scratch list starts with the prior claims, claim `i` at `i (bit_vars + 1)`: its point
(`bit_vars` entries), then its value. -/

/-- Word `i` of the statement. -/
@[inline] def wd (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := Ops.word (H := H) i

/-- `max_outer_vars`: the largest of the `k` regions' outer variables. -/
@[inline] def maxOuterK (H : Type) {T : Type} [Ops H T] (k : UInt64) : UInt64 :=
  loop k (fun a j => if a < wd H (17 + j) then wd H (17 + j) else a) 0 0

/-- The words' counts are below `2 ^ 16`, what makes the index arithmetic of `dynK` exact, and the
    three part words are 0 or 1. -/
@[inline] def wordsOkK (H : Type) {T : Type} [Ops H T] : Bool :=
  loop 17 (fun ok i => ok && wd H i < 65536) 0 true &&
    loop (wd H 0 + wd H 1) (fun ok j => ok && wd H (17 + j) < 65536) 0 true && wd H 14 < 2 && wd H 15 < 2 &&
    wd H 16 < 2

/-- Word `i` of the FFT-GKR spec: zero when the spec has no such part, whose point and claims then
    take no room. -/
@[inline] def fftW (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := if wd H 16 == 0 then 0 else wd H i

/-- One region's part of the inner target, its finals at `fb + 3 j`: `(va + vb g + vc g^2)
    alpha_in^e`. -/
@[inline] def finalK (t : T) (g aIn : H) (fb j e : UInt64) : H :=
  (Ops.get t (fb + 3 * j) ⊞ Ops.get t (fb + 3 * j + 1) ⊠ g ⊞ Ops.get t (fb + 3 * j + 2) ⊠ (g ⊠ g)) ⊠
    powK aIn e

/-- **The proof-dependent part of `UnifiedStepCo::verify_with`** (`UnifiedDyn.dyn`) on the
    scratch list holding the prior claims: the outer sum-check and its terminal check (skipped
    without regions), the FFT-GKR verifier (skipped when the spec has no such part), the draws of `alpha_in`, the gammas and the rest of
    the linear query, the inner target `hidden`, the inner degree-two rounds from `hidden`, the
    table value received, then the coordinates `r_outer`, `r0`, `r_batch`, `r_coeffs`, `rho`
    and the query draws pushed (`UnifiedDyn.Out.coords`), the static values `c = corr` and
    `w = weight` read there, and the final check
    `f + c Π rho + table_val (w + Σ_i alpha_in^i eq(z_i, rho)) = 0` asserted, where `f` is the
    inner rounds' claim from `hidden` (from `hidden + c` it is `f + c Π rho`). The table value
    is pushed last. -/
@[specialize] def dynK (t : T) : T :=
  let nW := wd H 0
  let nE := wd H 1
  let bv := wd H 2
  let lr := wd H 4
  let fv := fftW H 9
  let bb := fftW H 11
  let np := wd H 12
  let k := nW + nE
  let m := maxOuterK H k
  let t1 := if k == 0 then t else outerK (H := H) t k m 17
  let e1 := Ops.len (H := H) t1
  let fb := e1 - m - 3 * k
  let d := fv + fftW H 10
  let t2 := if wd H 16 == 0 then t1 else fftK (H := H) t1 d bb (wd H 7) (wd H 8 + fv) (wd H 8) (fv / 2)
  let a := Ops.len (H := H) t2
  let gw := a + 1
  let gb := gw + (if nW == 0 then 0 else 1)
  let tr := gb + (if nE == 0 then 0 else 1) + wd H 3 + 6
  let nq := tr + lr + wd H 5 + wd H 6 + 2 + 2 * wd H 14 + wd H 15 - a
  let t3 := draws (H := H) t2 nq
  let aIn : H := Ops.get t3 a
  let head : H :=
    sumK np (fun i => powK aIn i ⊠ Ops.get t3 (i * (bv + 1) + bv)) ⊞
      sumK nW (fun j => finalK t3 (Ops.get t3 gw) aIn fb j (np + j)) ⊞
      sumK nE (fun j => finalK t3 (Ops.get t3 gb) aIn (fb + 3 * nW) j (np + nW + j)) ⊞
      powK aIn (np + k) ⊠ Ops.get t3 (tr + lr + wd H 5 + wd H 6 + 1) ⊠
        sumK (wd H 13) (fun i => eqAtK t3 tr lr i ⊠ Ops.gf (wd H (17 + k + i)))
  let hid : H :=
    if wd H 16 == 0 then head
    else head ⊞ Ops.get t3 (e1 + d + bb) ⊠ powK aIn (np + k + 1) ⊞ Ops.get t3 (a - 1) ⊠ powK aIn (np + k + 2)
  let q0 := Ops.len (H := H) t3
  let t4 := quadRounds t3 hid bv
  let fH : H := top t4
  let t5 := Ops.recv (H := H) t4
  let tv : H := Ops.get t5 (q0 + 1 + 4 * bv)
  let cb := Ops.len (H := H) t5
  let t10 := gather (H := H) (gather (H := H) (gatherRev (H := H) (gather (H := H) (gather (H := H) t5
    (e1 - m) 1 m) e1 1 (d + bb)) (a - 2) fv) (q0 + 3) 4 bv) a 1 nq
  let nc := m + d + bb + fv + bv + nq
  let rhoB := cb + m + d + bb + fv
  let pw : H := sumK np fun i => powK aIn i ⊠ eqVec t10 (i * (bv + 1)) rhoB bv
  let t11 := Ops.assertZero t10
    (fH ⊞ Ops.corr t10 cb nc ⊠ prodK t10 rhoB bv ⊞ tv ⊠ (Ops.weight t10 cb nc ⊞ pw))
  Ops.push t11 tv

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

/-- `wordsOkK` of the evaluation's statement words: 1 when they may be passed to `su_dyn`. -/
@[export su_words_ok] def wordsOkC (cx : UInt64) : UInt64 := if wordsOkK (Hd cx) then 1 else 0

/-- `dynK` for the evaluation `cx` from the token after the prior claims: the token after it. The
    evaluation is accepted when no `assertZero` failed; its table claim is the point `rho` in the
    pushed coordinates and the last entry. -/
@[export su_dyn] def dynC (cx t : UInt64) : UInt64 := dynK (H := Hd cx) (T := Tk cx) t

end Dsig.Verifier.UnifiedC
