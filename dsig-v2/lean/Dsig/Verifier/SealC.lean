/-! # The hiding product check, as scalar code

A hiding run of a compiled receiver (`dsig-slab` `hidden::Recorder`) carries the values the prover
sent padded by bank slots, and every product of two carried values is the proof's padded product
wire. After the receiver, the verifier checks those products (the SEAL): it absorbs the products and
the cross terms, draws `e`, absorbs the opened values, and states two linear facts per product,
each a query on the mask bank. This module is that check, written so that `lean -c` turns it into C
that needs no Lean runtime, in the form of `Dsig.Verifier.IntMulC`: every value is a handle, every
loop a tail call, and every effect goes through a token. It imports nothing beyond the prelude.

## The operations (extern prefix `se_`)

* `mul`, `add`: the field on handles; a carried value times a public one is the carried value
  scaled, a sum with a carried value is carried.
* `word i`: word `i` of the run's words (below), zero past them.
* `get t i`: entry `i < t` of the scratch list.
* `recv t tag k`: the next `k` values of the seal's message `tag` (`0` the products, `1` the cross
  terms, `2` the opened values), absorbed and pushed as public values.
* `draw t`: the transcript's next challenge, pushed.
* `assertZero t h`: `h` is zero; for a carried `h` this records the bank query `h = 0`.
* `factor j i`: the carried value of factor `i ∈ {0, 1}` of the run's product `j`, in the order the
  receiver multiplied.
* `slot s`: the carried value of bank slot `s` alone.
* `query i`: the carried value of the bank query `i` the hiding verifier recorded (each states
  that its value is zero under the bank), in the order recorded.

## The words

| word | |
|---|---|
| 0 | `base`, the run's first bank slot |
| 1 | `sends`, the number of values the run received |
| 2 | `p`, the number of products |

Product `j`'s slots are `s = base + sends + 3 j` (its wire's pad), `s + 1` (`α_j`) and `s + 2`
(`τ_j`, the cross term's pad). With `a, b` its factors, `w_j` the product, `x_j` the cross term,
`z_j` the opened value: `a e + slot(s + 1) + z_j = 0` and
`b z_j + (w_j + slot s) e + (x_j + slot(s + 2)) = 0`.

## The bank fold

`fold` ends the hiding verifier: on the words `[n]`, `n` the number of bank queries recorded by
every run, its product check and the claim batch, it draws `λ` (none when `n = 0`) and states one
fact, `Σ_{i < n} λ^i q_i = 0`; for a carried sum that is the one bank query the opening proves as a
word claim (`dsig-slab` `zk::fold_bank_queries`'s order: query `0` at `λ^0`). -/

namespace Dsig.Verifier.SealC

set_option autoImplicit false

@[extern "se_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "se_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "se_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "se_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "se_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "se_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "se_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64
@[extern "se_factor", never_extract] opaque cFactor : UInt64 → UInt64 → UInt64 → UInt64
@[extern "se_slot", never_extract] opaque cSlot : UInt64 → UInt64 → UInt64
@[extern "se_query", never_extract] opaque cQuery : UInt64 → UInt64 → UInt64

/-- The operations the check is written over: handles `H`, scratch tokens `T`. -/
class Ops (H : Type) (T : outParam Type) where
  mul : H → H → H
  add : H → H → H
  word : UInt64 → UInt64
  get : T → UInt64 → H
  recv : T → UInt64 → UInt64 → T
  draw : T → T
  assertZero : T → H → T
  factor : UInt64 → UInt64 → H
  slot : UInt64 → H
  query : UInt64 → H

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cWord cx, cGet cx, cRecv cx, cDraw cx, cAssertZero cx, cFactor cx, cSlot cx, cQuery cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

section ops

variable {H T : Type} [Ops H T]

/-- Product `j`'s first fact: `a e + α_j + z_j`, `a` its first factor, `α_j` the carried value of
slot `s + 1`. -/
@[inline] def opens (s : UInt64) (e z : H) (j : UInt64) : H :=
  Ops.add (Ops.add (Ops.mul (Ops.factor (T := T) j 0) e) (Ops.slot (T := T) (s + 1))) z

/-- Product `j`'s second fact: `b z_j + w'_j e + x'_j`, `w'_j` the product's padded wire (`w_j`
plus slot `s`) and `x'_j` the cross term plus slot `s + 2`. -/
@[inline] def ties (s : UInt64) (e z w x : H) (j : UInt64) : H :=
  Ops.add (Ops.add (Ops.mul (Ops.factor (T := T) j 1) z) (Ops.mul (Ops.add w (Ops.slot (T := T) s)) e))
    (Ops.add x (Ops.slot (T := T) (s + 2)))

/-- The facts of products `j .. p`, the products at scratch `0 .. p`, the cross terms at
`p .. 2 p`, `e` at `2 p`, the opened values from `2 p + 1`; for each, `opens` then `ties`. -/
def checkFrom (H : Type) {T : Type} [Ops H T] (o p : UInt64) (j : UInt64) (t : T) : T :=
  if _h : j < p then
    let s := o + 3 * j
    let e : H := Ops.get t (2 * p)
    let z : H := Ops.get t (2 * p + 1 + j)
    let t1 := Ops.assertZero t (opens (T := T) s e z j)
    let t2 := Ops.assertZero t1 (ties s e z (Ops.get t j) (Ops.get t (p + j)) j)
    checkFrom H o p (j + 1) t2
  else t
termination_by (p - j).toNat
decreasing_by exact sub_succ_lt _h

/-- **The product check** of a hiding run: nothing when it made no product; else receive the
products and the cross terms, draw `e`, receive the opened values, and state each product's two
facts in order. -/
def check (H : Type) {T : Type} [Ops H T] (t : T) : T :=
  let p := Ops.word H 2
  if p == 0 then t else
  let t1 := Ops.draw H (Ops.recv H (Ops.recv H t 0 p) 1 p)
  checkFrom H (Ops.word H 0 + Ops.word H 1) p 0 (Ops.recv H t1 2 p)

/-- The queries `i .. n` folded onto `acc`, query `i` at `pw` and each next one at `λ` times it:
`acc + Σ_{i ≤ j < n} pw λ^(j - i) q_j`. -/
def foldFrom (H : Type) {T : Type} [Ops H T] (n : UInt64) (lam : H) (i : UInt64) (acc pw : H) : H :=
  if _h : i < n then
    foldFrom H n lam (i + 1) (Ops.add acc (Ops.mul pw (Ops.query (T := T) i))) (Ops.mul pw lam)
  else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt _h

/-- **The bank fold**: nothing when no query was recorded; else draw `λ` and state
`q_0 + λ q_1 + ... + λ^(n-1) q_(n-1) = 0`. -/
def fold (H : Type) {T : Type} [Ops H T] (t : T) : T :=
  let n := Ops.word H 0
  if n == 0 then t else
  let t1 := Ops.draw H t
  let lam : H := Ops.get t1 0
  Ops.assertZero t1 (foldFrom H n lam 1 (Ops.query (T := T) 0) lam)

end ops

/-! ## Exports -/

/-- The product check of the evaluation `cx` from the token `t` (`check`); the token after it. -/
@[export se_seal] def sealC (cx t : UInt64) : UInt64 := check (Hd cx) (T := Tk cx) t

/-- The bank fold of the evaluation `cx` from the empty scratch list `t` (`fold`); the token after it. -/
@[export se_fold] def foldC (cx t : UInt64) : UInt64 := fold (Hd cx) (T := Tk cx) t

end Dsig.Verifier.SealC
