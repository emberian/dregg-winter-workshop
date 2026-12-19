/-! # `ArxCo`'s receiver, as scalar code

The receiver of the batched add-rotate-xor coprocessor (`ArxCo::verify_in`,
`dsig-slab/src/arx.rs`, with `skip::verify`, `skip::final_weights` and the positions sum-check)
written so that `lean -c` turns it into C that needs no Lean runtime, in the form of
`Dsig.Verifier.IntMulC`: every value is a `UInt64`, every loop a tail call, field elements are
handles that the operations of `Ops` combine, and every vector a kernel reads lives in a scratch
list that only grows. `Dsig.Verifier.ArxCSound` proves the kernels equal to their sums at the
model instance, whose operations are those of a commutative ring and whose scratch list is a
list.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own). Operations
are a type class specialised at each use and are `never_extract`.

## The operations

* `mul`, `add`, `sub`, `zero`, `one`: the field `GF(2^320)`; `inv h`: the inverse of a public
  value (`BinExt::inverse`); `node i`: `Field::domain_node(i)`, the nodes `poly::interpolate_at`
  interpolates a round's values at.
* `skipPt j`: the skip domain's point `j < 256` (`SkipDomain::point`: `S` then `Λ`, Lean
  `Dsig.Compiler.ArxSkip.skipPoint`); `pinPt i`: the pinned coordinate `i < 8`
  (`SkipDomain::pin_point`, Lean `pinPoint`).
* `eqIdx t b n i`: `eq((x_b, …, x_(b+n-1)), i)`, `x` the scratch entries `b .. b + n` below the
  token `t`, the low variable first: the product over `u < n` of `x_(b+u)` for a set bit `u` of
  `i` and `1 - x_(b+u)` for a clear one (`poly::eq_table`). `n ≤ 64`.
* `word i`: word `i` of the statement (below).
* `push t h`, `get t i`, `len t`: the scratch list, as in `IntMulC`: `push` appends `h` when `t`
  is the list's length and returns the new token, `get t i` is entry `i` for `i` below `len t`;
  in the compiled code a token is the list's length.
* `recv t tag k`: absorbs the next `k` values the prover sent as one message under the
  transcript label of `tag` (`Algebra::recv`) and pushes them. `draw t`: draws the next challenge
  and pushes it. The order of `recv` and `draw` calls is the transcript's order. Tags: `0` the
  skip message, `1` a row round, `2` a part's finals, `3` a positions round, `4` the values.
* `assertZero t h`: the evaluation is marked failed unless `h` is zero (`Algebra::zero`); the
  token is unchanged.

## The statement's words

```
0 w   1 n (inputs)   2 N (ops)   3 Q (outputs)   4 M (parts)   5 A (advice words)
6 sa   7 sb (0 when the slot is one segment)   8 kv (constraint variables)   9 terms
10 .. 10 + M          log2 of each part's instances, largest first
opsAt = 10 + M        per op four words: tag, a, b, c
                        0 add i j | 1 addc i c | 2 lin c first count | 3 andx i j k
                        4 mul i j | 5 mulhi i j | 6 copy i | 7 sub i j | 8 ltu i j
                        9 andc i c | 10 sar i k
outsAt = opsAt + 4 N  the output registers
constAt = outsAt + Q  per register (inputs, then ops) its word when every slot word is zero
termsAt = constAt + n + N   per lin term two words: register, shift (tag 256 + k;
                            tags 0 id, 1 rotr, 2 shr, 3 shl)
```

`wordsOk` checks every reference, count and derived value (`A`, `sa`, `sb`, `kv`, the constant
words) against the program.

## The receiver

`receive` follows `ArxCo::verify_in` after the public header (`ArxCo::bind`'s absorptions, which
the caller makes): the drawn coordinates of `τ` (its first `min 8 V` are `pinPt`) and `α`; the
skip message and `λ`; `Q(λ) = Σ_i sent_i point_weights(λ)_(128+i)` (`lagTab`); `V` row rounds of
degree three; each part's finals and the check `reduced + Σ_m finW_m (fa fb + fc) = 0`; `γ`; the
positions sum-check of degree two from `Σ_m γ^(3m) (cst + fa + γ fb + γ² fc)`; the values; and
the check `reduced + Σ_m γ^(3m) (vA_m W_A~(ρ) + vB_m W_B~(ρ)) = 0`.

The slot weights are not tabulated. Every operand of a constraint is affine in the slot's bits
over `GF(2)`, so `sides · (A~, B~, C~)` is an affine function `f` of the slot, and the weight of a
sub-slot at `ρ` is `f` at the slot whose bits are `eq(ρ, pos)` on the sub-slot and zero elsewhere,
less `f(0)`. `regsFrom` runs the program forward over such a slot (every register's bits as
field values, the constants left out), `runSum` sums the constraints' operands against the bit
weights; `cstSum` is `f(0)`, read from the constant words. The receiver's result is the scratch
list ending in the row point `s` (`V` entries), `ρ` (`sa + h` entries) and the values.
-/

namespace Dsig.Verifier.ArxC

set_option autoImplicit false

@[extern "ax_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_sub", never_extract] opaque cSub : UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "ax_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "ax_inv", never_extract] opaque cInv : UInt64 → UInt64 → UInt64
@[extern "ax_node", never_extract] opaque cNode : UInt64 → UInt64 → UInt64
@[extern "ax_skip_pt", never_extract] opaque cSkipPt : UInt64 → UInt64 → UInt64
@[extern "ax_pin_pt", never_extract] opaque cPinPt : UInt64 → UInt64 → UInt64
@[extern "ax_eq_idx", never_extract] opaque cEqIdx : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "ax_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "ax_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_eq_push", never_extract] opaque cEqPush : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_dot", never_extract] opaque cDot : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_vadd", never_extract] opaque cVadd : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "ax_msum", never_extract] opaque cMsum : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the receiver is written over: handles `H`, scratch tokens `T`. -/
class Ops (H : Type) (T : outParam Type) where
  mul : H → H → H
  add : H → H → H
  sub : H → H → H
  zero : H
  one : H
  inv : H → H
  node : UInt64 → H
  skipPt : UInt64 → H
  pinPt : UInt64 → H
  eqIdx : T → UInt64 → UInt64 → UInt64 → H
  word : UInt64 → UInt64
  push : T → H → T
  get : T → UInt64 → H
  len : T → UInt64
  recv : T → UInt64 → UInt64 → T
  draw : T → T
  assertZero : T → H → T
  eqPush : T → UInt64 → UInt64 → T
  dot : T → UInt64 → UInt64 → UInt64 → H
  vadd : T → UInt64 → UInt64 → UInt64 → UInt64 → T
  msum : T → UInt64 → UInt64 → UInt64 → H

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cSub cx, cZero cx, cOne cx, cInv cx, cNode cx, cSkipPt cx, cPinPt cx,
    cEqIdx cx, cWord cx, cPush cx, cGet cx, fun t => t, cRecv cx, cDraw cx, cAssertZero cx,
    cEqPush cx, cDot cx, cVadd cx, cMsum cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

theorem seg_lt {s e w : UInt64} (h : s < w) :
    (w - (if s < e && e ≤ w then e else s + 1)).toNat < (w - s).toNat := by
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 := UInt64.lt_iff_toNat_lt.1 hc.1
    have h2 := UInt64.le_iff_toNat_le.1 hc.2
    rw [UInt64.toNat_sub_of_le _ _ hc.2, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
    omega
  · exact sub_succ_lt h

theorem pred_lt {k : UInt64} (h : 0 < k) : (k - 1).toNat < k.toNat := by
  have h' : 0 < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- `f (… (f acc i) …) (n - 1)`. -/
@[specialize] def loop {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) : α :=
  if h : i < n then loop n f (i + 1) (f acc i) else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-- `Σ_{i < n} f i` in `UInt64`. -/
@[inline] def sumW (n : UInt64) (f : UInt64 → UInt64) : UInt64 := loop n (fun acc i => acc + f i) 0 0

/-- Whether `f i` holds for every `i < n`. -/
@[inline] def allW (n : UInt64) (f : UInt64 → Bool) : Bool := loop n (fun acc i => acc && f i) 0 true

/-- `⌈log₂ x⌉` (`x.next_power_of_two().trailing_zeros()`), zero for `x ≤ 1`. -/
@[inline] def clog2 (x : UInt64) : UInt64 := if x ≤ 1 then 0 else UInt64.log2 (x - 1) + 1

/-- The larger of two words. -/
@[inline] def maxW (a b : UInt64) : UInt64 := if a < b then b else a

/-! ## The statement -/

section statement

variable (H : Type) {T : Type} [Ops H T]

@[inline] def rd (i : UInt64) : UInt64 := Ops.word H i

@[inline] def wOf : UInt64 := rd H 0
@[inline] def nIn : UInt64 := rd H 1
@[inline] def nOps : UInt64 := rd H 2
@[inline] def nOut : UInt64 := rd H 3
@[inline] def parts : UInt64 := rd H 4
@[inline] def nAdv : UInt64 := rd H 5
@[inline] def saOf : UInt64 := rd H 6
@[inline] def sbOf : UInt64 := rd H 7
@[inline] def kvOf : UInt64 := rd H 8
@[inline] def nTerms : UInt64 := rd H 9
@[inline] def lpOf (m : UInt64) : UInt64 := rd H (10 + m)

@[inline] def opsAt : UInt64 := 10 + parts H
@[inline] def tagOf (o : UInt64) : UInt64 := rd H (opsAt H + 4 * o)
@[inline] def opA (o : UInt64) : UInt64 := rd H (opsAt H + 4 * o + 1)
@[inline] def opB (o : UInt64) : UInt64 := rd H (opsAt H + 4 * o + 2)
@[inline] def opC (o : UInt64) : UInt64 := rd H (opsAt H + 4 * o + 3)
@[inline] def outsAt : UInt64 := opsAt H + 4 * nOps H
@[inline] def outReg (q : UInt64) : UInt64 := rd H (outsAt H + q)
@[inline] def constAt : UInt64 := outsAt H + nOut H
@[inline] def c0 (r : UInt64) : UInt64 := rd H (constAt H + r)
@[inline] def termsAt : UInt64 := constAt H + nIn H + nOps H
@[inline] def termReg (u : UInt64) : UInt64 := rd H (termsAt H + 2 * u)
@[inline] def termCode (u : UInt64) : UInt64 := rd H (termsAt H + 2 * u + 1)

/-- One advice word for every op but `lin`, `andc` and `sar`. -/
@[inline] def advised (o : UInt64) : UInt64 :=
  let tg := tagOf H o
  if tg == 2 || tg == 9 || tg == 10 then 0 else 1

/-- The variable of the half of a row an instance occupies: one for `w = 32`. -/
@[inline] def hvOf : UInt64 := if wOf H == 32 then 1 else 0

/-- Whether the slot is split into sub-slots A and B. -/
@[inline] def split : Bool := sbOf H != 0

/-- The place of slot word `k` (inputs, advice, outputs) among the committed words
(`ArxProgram::committed_index`). -/
@[inline] def committed (k : UInt64) : UInt64 :=
  if !split H || nIn H + nAdv H ≤ k then k
  else if k < nIn H then nAdv H + k
  else k - nIn H

/-- The slot position of bit `b` of slot word `k`. -/
@[inline] def slotPos (k b : UInt64) : UInt64 := committed H k * wOf H + b

/-- The register mask. -/
@[inline] def maskW : UInt64 := if wOf H == 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< wOf H) - 1

/-- A word under a term's shift (`Sh::apply`). -/
@[inline] def shApply (code x : UInt64) : UInt64 :=
  let w := wOf H
  let k := code &&& 255
  let tg := code >>> 8
  if tg == 0 then x
  else if tg == 1 then (if k % w == 0 then x else ((x >>> k) ||| (x <<< (w - k))) &&& maskW H)
  else if tg == 2 then (if w ≤ k then 0 else x >>> k)
  else (if w ≤ k then 0 else (x <<< k) &&& maskW H)

/-- `x` shifted right arithmetically by `k < w` within `w` bits (`ArxOp::Sar`). -/
@[inline] def sarW (x k : UInt64) : UInt64 :=
  let w := wOf H
  if (x >>> (w - 1)) &&& 1 == 1 then (x >>> k) ||| (maskW H &&& ~~~(maskW H >>> k)) else x >>> k

/-- Op `o`'s register with every slot word zero, from the constant words of its operands. -/
@[inline] def constOp (o : UInt64) : UInt64 :=
  let tg := tagOf H o
  if tg == 0 then c0 H (opA H o) ^^^ c0 H (opB H o)
  else if tg == 1 then c0 H (opA H o) ^^^ opB H o
  else if tg == 2 then
    loop (opC H o) (fun acc u => acc ^^^ shApply H (termCode H (opB H o + u)) (c0 H (termReg H (opB H o + u)))) 0
      (opA H o)
  else if tg == 3 then c0 H (opC H o)
  else if tg == 7 then (c0 H (opA H o) ^^^ (c0 H (opB H o) ^^^ maskW H)) ^^^ 1
  else if tg == 8 then 1
  else if tg == 9 then c0 H (opA H o) &&& opB H o
  else if tg == 10 then sarW H (c0 H (opA H o)) (opB H o)
  else 0

/-- A register `r` read by op `o`: below `n + o`. -/
@[inline] def regOk (o r : UInt64) : Bool := r < nIn H + o

/-- Op `o`'s words name earlier registers, in-range terms and constants of `w` bits. -/
@[inline] def opOk (o : UInt64) : Bool :=
  let tg := tagOf H o
  let a := opA H o
  let b := opB H o
  let c := opC H o
  let m := maskW H
  if tg == 0 then regOk H o a && regOk H o b
  else if tg == 1 then regOk H o a && b &&& m == b
  else if tg == 2 then
    a &&& m == a && b ≤ nTerms H && c ≤ nTerms H - b &&
      allW c fun u =>
        let code := termCode H (b + u)
        let k := code &&& 255
        let tg' := code >>> 8
        regOk H o (termReg H (b + u)) && tg' ≤ 3 && (if tg' == 0 then k == 0 else k < wOf H)
  else if tg == 3 then regOk H o a && regOk H o b && regOk H o c
  else if tg == 4 || tg == 5 then wOf H == 64 && regOk H o a && regOk H o b
  else if tg == 7 || tg == 8 then regOk H o a && regOk H o b
  else if tg == 9 then regOk H o a && b &&& m == b
  else if tg == 10 then regOk H o a && b < wOf H
  else tg == 6 && regOk H o a

/-- Sub-slot A's variables, and sub-slot B's (`0` when the slot is one segment), as
`ArxProgram::split` computes them from the slot's bits. -/
@[inline] def splitOk : Bool :=
  let bits := (nIn H + nAdv H + nOut H) * wOf H
  let full := clog2 bits
  let pow2 := bits &&& (bits - 1) == 0
  let hasMul := sumW (nOps H) (fun o => if tagOf H o == 4 then 1 else 0) != 0
  let sb := maxW 6 (clog2 (bits - (1 <<< (full - 1))))
  if pow2 || hasMul || full - 1 ≤ sb then saOf H == full && sbOf H == 0
  else saOf H == full - 1 && sbOf H == sb

/-- **The statement's words are a program and an instance shape.** Every count is small, every
reference is to an earlier register, `A`, `sa`, `sb`, `kv` are the program's, the constant words
are the program run on a zero slot, and the parts' sizes are distinct powers of two, largest first,
each at least the instances of a row. The bounds keep every position the receiver computes far
below `2^64`. -/
def wordsOk : Bool :=
  let w := wOf H
  let n := nIn H
  let N := nOps H
  let Q := nOut H
  let M := parts H
  let hv := hvOf H
  (w == 32 || w == 64) && n < 0x1000000 && N < 0x1000000 && Q < 0x1000000 && nTerms H < 0x1000000 &&
    1 ≤ M && M ≤ 64 && 1 ≤ n + nAdv H + Q &&
    nAdv H == sumW N (advised H) &&
    kvOf H == maxW 1 (clog2 (nAdv H + Q)) &&
    splitOk H && saOf H ≤ 40 &&
    allW N (opOk H) &&
    allW Q (fun q => outReg H q < n + N) &&
    allW n (fun r => c0 H r == 0) &&
    allW N (fun o => c0 H (n + o) == constOp H o) &&
    allW M (fun m => hv ≤ lpOf H m && lpOf H m ≤ 40 && (m == 0 || lpOf H m < lpOf H (m - 1)))

end statement

section field

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:65 " ⊟ " => Ops.sub
local infixl:70 " ⊠ " => Ops.mul

@[inline] def zero : H := Ops.zero
@[inline] def one : H := Ops.one

/-- The last entry of the scratch list: a kernel's result. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- `Σ_{i < n} f i`, from the left. -/
@[inline] def sum (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊞ f i) 0 zero

/-- `Π_{i < n} f i`, from the left. -/
@[inline] def prod (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊠ f i) 0 one

/-- Push `f t' i` for `i < n`, `t'` the token before the push. -/
@[inline] def pushAll (t : T) (n : UInt64) (f : T → UInt64 → H) : T :=
  loop n (fun (t' : T) i => Ops.push t' (f t' i)) 0 t

/-- `h^k`. -/
@[inline] def pow (h : H) (k : UInt64) : H := prod k fun _ => h

/-! ## `eq` -/

/-- `1 - x - y + x y + x y` for entry `k` of the vectors from `xb` and `yb`. -/
@[inline] def eqTerm (t : T) (xb yb k : UInt64) : H :=
  let x : H := Ops.get t (xb + k)
  let y : H := Ops.get t (yb + k)
  one ⊟ x ⊟ y ⊞ x ⊠ y ⊞ x ⊠ y

/-- `eqTerm 0 ⊠ (eqTerm 1 ⊠ (… ⊠ (eqTerm (k - 1) ⊠ acc)))`. -/
@[specialize] def eqFrom (t : T) (xb yb : UInt64) (k : UInt64) (acc : H) : H :=
  if h : 0 < k then eqFrom t xb yb (k - 1) (eqTerm t xb yb (k - 1) ⊠ acc) else acc
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `poly::eq_eval` of the `n` entries from `xb` and from `yb`. -/
@[inline] def eqVec (t : T) (xb yb n : UInt64) : H := eqFrom t xb yb n one

/-- `Π_{lo ≤ q < hi} (1 + x_q)`, `x` the entries from `xb`. -/
@[inline] def onePlus (t : T) (xb lo hi : UInt64) : H :=
  prod (hi - lo) fun q => one ⊞ Ops.get t (xb + lo + q)

/-! ## The skip domain's Lagrange weights

`lagTab t lam` pushes, `L` the length of `t` and `z` the entry `lam`: `z + s_k` for `k < 256`
(at `L`), the prefix products `P_j = Π_{k < j} (z + s_k)` for `j ≤ 256` (at `L + 256`), the
suffix products `U_u = Π_{128 - u ≤ k < 128} (z + s_k)` and `Y_u = Π_{256 - u ≤ k < 256}`
for `u ≤ 128` (at `L + 513` and `L + 642`), then the bit weights
`bw_j = c₁₂₈ P_j U_(127-j)` for `j < 128` (at `L + 771`) and the point weights
`pw_i = c₂₅₆ P_(128+i) Y_(127-i)` of `Λ_i` for `i < 128` (at `L + 899`), with
`c_n = (Π_{0 < u < n} s_u)⁻¹`: `SkipDomain::bit_weights` and the upper half of
`SkipDomain::point_weights`. -/

@[inline] def lagBW : UInt64 := 771
@[inline] def lagPW : UInt64 := 899

@[inline] def lagTab (t : T) (lam : UInt64) : T :=
  let L := Ops.len (H := H) t
  let t1 := pushAll (H := H) t 256 fun t' k => Ops.get t' lam ⊞ Ops.skipPt k
  let t2 := pushAll (H := H) t1 257 fun t' j => if j == 0 then one else Ops.get t' (L + 256 + j - 1) ⊠ Ops.get t' (L + j - 1)
  let t3 := pushAll (H := H) t2 129 fun t' u => if u == 0 then one else Ops.get t' (L + 513 + u - 1) ⊠ Ops.get t' (L + 128 - u)
  let t4 := pushAll (H := H) t3 129 fun t' u => if u == 0 then one else Ops.get t' (L + 642 + u - 1) ⊠ Ops.get t' (L + 256 - u)
  let c128 : H := Ops.inv (prod 127 fun u => Ops.skipPt (u + 1))
  let c256 : H := Ops.inv (prod 255 fun u => Ops.skipPt (u + 1))
  let t5 := pushAll (H := H) t4 128 fun t' j => c128 ⊠ (Ops.get t' (L + 256 + j) ⊠ Ops.get t' (L + 513 + 127 - j))
  pushAll (H := H) t5 128 fun t' i => c256 ⊠ (Ops.get t' (L + 256 + 128 + i) ⊠ Ops.get t' (L + 642 + 127 - i))

/-! ## Sum-check rounds

A round of degree `d` sends its values at the nodes `0, 2, …, d` (`poly::interpolate_at`'s
nodes are `node 0 .. node d`); the value at `node 1` is the claim less the value at `node 0`
(`decode_round_evals`). The next claim is the interpolant's value at the challenge
(`Algebra::reduce_round`), in the form of `Dsig.Piop.Twist.interpAt`:
`Σ_i y_i Π_{k ≠ i} (r - node k) / Π_{k ≠ i} (node i - node k)`, the inverses of the
denominators read from the table `denTab` pushes once. -/

/-- `Π_{k < n, k ≠ i} f k`, the first factor innermost (`Dsig.Piop.Twist.prodSkip`). -/
@[inline] def pskip (f : UInt64 → H) (i n : UInt64) : H :=
  loop n (fun acc k => acc ⊠ (if k == i then one else f k)) 0 one

/-- Push `(Π_{k ≠ i} (node i - node k))⁻¹` over the nodes `0 .. d` for `i ≤ d`, for `d = 2`
then `d = 3`: seven entries, the degree-two round's at `0 .. 2`, the degree-three round's at
`3 .. 6`. -/
@[inline] def denTab (t : T) : T :=
  pushAll (H := H) t 7 fun _ e =>
    let n : UInt64 := if e < 3 then 3 else 4
    let i := if e < 3 then e else e - 3
    Ops.inv (pskip (fun k => Ops.node i ⊟ Ops.node k) i n)

/-- The decoded value at node `i` of a round message `m0 m1 m2` against `claim`. -/
@[inline] def decoded (claim m0 m1 m2 : H) (i : UInt64) : H :=
  if i == 0 then m0 else if i == 1 then claim ⊟ m0 else if i == 2 then m1 else m2

/-- `interpolate_at` of `[m0, claim - m0, m1, …]` at the nodes `0 .. n - 1`, at `r`, with the
inverse denominators from `dn`. -/
@[inline] def nodeNext (t : T) (dn n : UInt64) (claim m0 m1 m2 r : H) : H :=
  sum n fun i => decoded claim m0 m1 m2 i ⊠ (pskip (fun k => r ⊟ Ops.node k) i n ⊠ Ops.get t (dn + i))

/-- `vars` rounds of degree three of message `tag` from `claim`, pushed: the claim, then per
round `m0 m1 m2 r claim'`. `dn` is `denTab`'s first entry. -/
@[specialize] def cubicRounds (t : T) (dn : UInt64) (claim : H) (vars tag : UInt64) : T :=
  loop vars (fun (t' : T) _ =>
    let c : H := top t'
    let t4 := Ops.draw (H := H) (Ops.recv (H := H) t' tag 3)
    let L := Ops.len (H := H) t4
    Ops.push t4 (nodeNext t4 (dn + 3) 4 c (Ops.get t4 (L - 4)) (Ops.get t4 (L - 3)) (Ops.get t4 (L - 2))
      (Ops.get t4 (L - 1))))
    0 (Ops.push t claim)

/-- `vars` rounds of degree two of message `tag` from `claim`, pushed: the claim, then per round
`m0 m1 r claim'`. -/
@[specialize] def quadRounds (t : T) (dn : UInt64) (claim : H) (vars tag : UInt64) : T :=
  loop vars (fun (t' : T) _ =>
    let c : H := top t'
    let t3 := Ops.draw (H := H) (Ops.recv (H := H) t' tag 2)
    let L := Ops.len (H := H) t3
    Ops.push t3 (nodeNext t3 dn 3 c (Ops.get t3 (L - 3)) (Ops.get t3 (L - 2)) zero (Ops.get t3 (L - 1))))
    0 (Ops.push t claim)

/-- Push the challenges of `vars` rounds whose first entry (the claim) is at `rb`, each `w`
entries long with its challenge last but one: the sum-check's point, contiguous. -/
@[inline] def pointOf (t : T) (rb w vars : UInt64) : T :=
  pushAll (H := H) t vars fun t' j => Ops.get t' (rb + 1 + w * j + (w - 2))

/-! ## The slot weights

A run reads the slot whose bit at position `pos` is `eq(ρ, pos - lo)` for
`lo ≤ pos < lo + 2^nv` and zero elsewhere: `eqPush` lays `eq(ρ, ·)` out from the entry `tb`
(`xAt`). It keeps the bits of op `o`'s register at `RB + o w` and reads a run of `w` zeros at
`Z`. A slot word lies wholly inside the sub-slot or wholly outside it (`wordFast`) for every
statement `wordsOk` accepts; such a word's bits are `w` consecutive entries (`wordAt`), and an
op whose words are all of that kind is computed a register (`vadd`) or a constraint side
(`dot`) at a time. The bit-by-bit forms (`opBit`, `opTerm`) are the definitions the vector forms
are proved equal to, and run for any other op. -/

/-- The run's slot bit at position `pos`. -/
@[inline] def xAt (t : T) (tb lo nv pos : UInt64) : H :=
  if lo ≤ pos then (if pos - lo < (1 <<< nv) then Ops.get t (tb + (pos - lo)) else zero) else zero

/-- Bit `b` of register `r` in the run. -/
@[inline] def rbit (t : T) (tb lo nv RB r b : UInt64) : H :=
  if r < nIn H then xAt t tb lo nv (slotPos H r b) else Ops.get t (RB + (r - nIn H) * wOf H + b)

/-- Bit `b` of register `r` under the shift `code` (`Sh::apply`; zero where it shifts in). -/
@[inline] def sbit (t : T) (tb lo nv RB r code b : UInt64) : H :=
  let w := wOf H
  let k := code &&& 255
  let tg := code >>> 8
  if tg == 0 then rbit t tb lo nv RB r b
  else if tg == 1 then rbit t tb lo nv RB r ((b + k) % w)
  else if tg == 2 then (if b + k < w then rbit t tb lo nv RB r (b + k) else zero)
  else (if k ≤ b then rbit t tb lo nv RB r (b - k) else zero)

/-- Bit `b` of advice word `a` in the run. -/
@[inline] def abit (t : T) (tb lo nv a b : UInt64) : H := xAt t tb lo nv (slotPos H (nIn H + a) b)

/-- Bit `b` of `L = c ≪ 1`, `c` advice word `a`. -/
@[inline] def carry (t : T) (tb lo nv a b : UInt64) : H := if b == 0 then zero else abit t tb lo nv a (b - 1)

/-- Bit `b` of op `o`'s register, its constant left out: a sum `x ⊕ y ⊕ (c ≪ 1)` (a difference
`x ⊕ ¬y ⊕ (c ≪ 1) ⊕ 1` the same), a comparison `c_(w-1)` at bit 0, a `lin` op its shifted terms,
an AND-XOR `z ⊕ r_k`, a mask `x_b` where the mask is set, an arithmetic shift `x_(min (b + k) (w - 1))`,
a product or copy its advice word. `a` is `o`'s advice index. -/
@[inline] def opBit (t : T) (tb lo nv RB o a b : UInt64) : H :=
  let tg := tagOf H o
  if tg == 0 || tg == 7 then rbit t tb lo nv RB (opA H o) b ⊞ rbit t tb lo nv RB (opB H o) b ⊞ carry t tb lo nv a b
  else if tg == 1 then rbit t tb lo nv RB (opA H o) b ⊞ carry t tb lo nv a b
  else if tg == 2 then
    sum (opC H o) fun u => sbit t tb lo nv RB (termReg H (opB H o + u)) (termCode H (opB H o + u)) b
  else if tg == 3 then abit t tb lo nv a b ⊞ rbit t tb lo nv RB (opC H o) b
  else if tg == 8 then (if b == 0 then abit t tb lo nv a (wOf H - 1) else zero)
  else if tg == 9 then (if (opB H o >>> b) &&& 1 == 1 then rbit t tb lo nv RB (opA H o) b else zero)
  else if tg == 10 then
    rbit t tb lo nv RB (opA H o) (if b + opB H o < wOf H then b + opB H o else wOf H - 1)
  else abit t tb lo nv a b

/-! ### Words a run reads as runs of entries -/

/-- Whether slot word `k` lies wholly inside the run's sub-slot `[lo, lo + 2^nv)` or wholly
outside it. -/
@[inline] def wordFast (lo nv k : UInt64) : Bool :=
  let p := committed H k * wOf H
  let e := lo + (1 <<< nv)
  (lo ≤ p && p + wOf H ≤ e) || p + wOf H ≤ lo || e ≤ p

/-- The entry holding bit 0 of slot word `k` (its bits follow), or the zero run `Z` for a word
outside the sub-slot. -/
@[inline] def wordAt (tb lo nv Z k : UInt64) : UInt64 :=
  let p := committed H k * wOf H
  if lo ≤ p then (if p - lo < (1 <<< nv) then tb + (p - lo) else Z) else Z

/-- Whether register `r`'s bits are a run of entries: an op's always, an input's when
`wordFast`. -/
@[inline] def regFast (lo nv r : UInt64) : Bool := nIn H ≤ r || wordFast (H := H) lo nv r

/-- The entry holding bit 0 of register `r` (`wordAt` for an input). -/
@[inline] def regAt (tb lo nv RB Z r : UInt64) : UInt64 :=
  if r < nIn H then wordAt (H := H) tb lo nv Z r else RB + (r - nIn H) * wOf H

/-- Term `u` of a `lin` op: the entry holding its shifted bit `b`, `Z` where it shifts in zero. -/
@[inline] def termSrc (tb lo nv RB Z u b : UInt64) : UInt64 :=
  let w := wOf H
  let code := termCode H u
  let k := code &&& 255
  let tg := code >>> 8
  let R := regAt (H := H) tb lo nv RB Z (termReg H u)
  if tg == 0 then R + b
  else if tg == 1 then (if b + k % w < w then R + (b + k % w) else R + (b + k % w - w))
  else if tg == 2 then (if b + k < w then R + (b + k) else Z)
  else (if k ≤ b then R + (b - k) else Z)

/-- The first bit after `s` at which term `u`'s source stops being a run, `w` if none. -/
@[inline] def termBrk (u s : UInt64) : UInt64 :=
  let w := wOf H
  let code := termCode H u
  let k := code &&& 255
  let tg := code >>> 8
  let x := if tg == 0 then w else if tg == 1 then w - k % w else if tg == 2 then w - k else k
  if s < x && x < w then x else w

/-- Term `u` of op `o` (zero past its `c` terms): its source at `s`, and its break after `s`. -/
@[inline] def segSrc (tb lo nv RB Z o u s : UInt64) : UInt64 :=
  if u < opC H o then termSrc (H := H) tb lo nv RB Z (opB H o + u) s else Z
@[inline] def segBrk (o u s : UInt64) : UInt64 :=
  if u < opC H o then termBrk (H := H) (opB H o + u) s else wOf H

/-- Push the bits `s ..` of a `lin` op of at most three terms, one segment between breaks at a
time. -/
@[specialize] def linSegs (t : T) (tb lo nv RB Z o s : UInt64) : T :=
  if _h : s < wOf H then
    let e0 := segBrk (H := H) o 0 s
    let e1 := segBrk (H := H) o 1 s
    let e2 := segBrk (H := H) o 2 s
    let e := if e0 < e1 then (if e0 < e2 then e0 else e2) else (if e1 < e2 then e1 else e2)
    let e' := if s < e && e ≤ wOf H then e else s + 1
    linSegs (Ops.vadd (H := H) t (segSrc (H := H) tb lo nv RB Z o 0 s) (segSrc (H := H) tb lo nv RB Z o 1 s)
      (segSrc (H := H) tb lo nv RB Z o 2 s) (e' - s)) tb lo nv RB Z o e'
  else t
termination_by (wOf H - s).toNat
decreasing_by exact seg_lt _h

/-- Whether op `o` (advice index `a`) reads only runs of entries: then `opRegs` and `opTermV`
compute it. -/
@[inline] def opFast (lo nv o a : UInt64) : Bool :=
  let tg := tagOf H o
  let fa := regFast (H := H) lo nv (opA H o)
  let fb := regFast (H := H) lo nv (opB H o)
  let fv := wordFast (H := H) lo nv (nIn H + a)
  if tg == 0 || tg == 7 || tg == 8 then fa && fb && fv
  else if tg == 1 then fa && fv
  else if tg == 2 then
    opC H o ≤ 3 && allW (opC H o) fun u => regFast (H := H) lo nv (termReg H (opB H o + u))
  else if tg == 3 then fa && fb && fv && regFast (H := H) lo nv (opC H o)
  else if tg == 4 || tg == 5 || tg == 6 then fa && fv
  else false

/-- Push op `o`'s register a run at a time (`opFast`). -/
@[inline] def opRegs (t : T) (tb lo nv RB Z o a : UInt64) : T :=
  let w := wOf H
  let tg := tagOf H o
  let ra := regAt (H := H) tb lo nv RB Z (opA H o)
  let rb := regAt (H := H) tb lo nv RB Z (opB H o)
  let av := wordAt (H := H) tb lo nv Z (nIn H + a)
  if tg == 0 || tg == 7 then Ops.vadd (H := H) (Ops.vadd (H := H) t ra rb Z 1) (ra + 1) (rb + 1) av (w - 1)
  else if tg == 1 then Ops.vadd (H := H) (Ops.vadd (H := H) t ra Z Z 1) (ra + 1) av Z (w - 1)
  else if tg == 2 then linSegs (H := H) t tb lo nv RB Z o 0
  else if tg == 3 then Ops.vadd (H := H) t av (regAt (H := H) tb lo nv RB Z (opC H o)) Z w
  else if tg == 8 then Ops.vadd (H := H) (Ops.vadd (H := H) t (av + (w - 1)) Z Z 1) Z Z Z (w - 1)
  else Ops.vadd (H := H) t av Z Z w

/-- Push the registers of ops `o, o + 1, …` (`w` bits each), `a` the advice index of `o`. -/
@[specialize] def regsFrom (t : T) (tb lo nv RB Z o a : UInt64) : T :=
  if _h : o < nOps H then
    regsFrom (if opFast (H := H) lo nv o a then opRegs (H := H) t tb lo nv RB Z o a
      else pushAll (H := H) t (wOf H) fun t' b => opBit t' tb lo nv RB o a b) tb lo nv RB Z (o + 1) (a + advised H o)
  else t
termination_by (nOps H - o).toNat
decreasing_by exact sub_succ_lt _h

/-- Entry `b` of side table `s` for constraint parity `j`; four tables of `2 w` entries from
`cw`: the sides `1, γ, γ², 1 + γ + γ²`. -/
@[inline] def tw (t : T) (cw s j b : UInt64) : H := Ops.get t (cw + (2 * s + j) * wOf H + b)

/-- Push the side tables of the bit weights at `bw`: first `base_(j,b) = Σ_{h < 2^hv}
eq(e, h) bw_(64 j + h w + b)` (`2 w` entries, `e` the `he` entries from `eb`), then for the sides
`1, γ, γ², 1 + γ + γ²` (`γ` entry `g`) that side times `base` (`8 w` entries). -/
@[inline] def sideTabs (t : T) (bw g eb he : UInt64) : T :=
  let w := wOf H
  let L := Ops.len (H := H) t
  let t1 := pushAll (H := H) t (2 * w) fun t' i =>
    let j := i / w
    let b := i % w
    sum (H := H) ((1 : UInt64) <<< hvOf H) fun h => Ops.eqIdx t' eb he h ⊠ Ops.get t' (bw + 64 * j + h * w + b)
  pushAll (H := H) t1 (8 * w) fun t' i =>
    let s := i / (2 * w)
    let gam : H := Ops.get t' g
    let side : H :=
      if s == 0 then one else if s == 1 then gam else if s == 2 then gam ⊠ gam else one ⊞ gam ⊞ gam ⊠ gam
    side ⊠ Ops.get t' (L + i % (2 * w))

/-- Op `o`'s constraint (advice index `a`) against the side tables at `cw`:
`Σ_b T_1 A_b + T_γ B_b + T_γ² C_b` with the operands' constants left out. An addition is
`(x ⊕ L, y ⊕ L, c ⊕ L)` (a subtraction or comparison `(x ⊕ L, ¬y ⊕ L, c ⊕ L)` with
`L = (c ≪ 1) ⊕ 1`, the same up to constants), an AND-XOR `(r_i, r_j, z)`, a copy
`(0, 0, z ⊕ r_i)`; a product has none. -/
@[inline] def opTerm (t : T) (tb lo nv RB cw o a : UInt64) : H :=
  let j := a &&& 1
  let tg := tagOf H o
  if tg == 0 || tg == 7 || tg == 8 then
    sum (wOf H) fun b =>
      tw t cw 0 j b ⊠ rbit t tb lo nv RB (opA H o) b ⊞ tw t cw 1 j b ⊠ rbit t tb lo nv RB (opB H o) b
        ⊞ tw t cw 2 j b ⊠ abit t tb lo nv a b ⊞ tw t cw 3 j b ⊠ carry t tb lo nv a b
  else if tg == 1 then
    sum (wOf H) fun b =>
      tw t cw 0 j b ⊠ rbit t tb lo nv RB (opA H o) b ⊞ tw t cw 2 j b ⊠ abit t tb lo nv a b
        ⊞ tw t cw 3 j b ⊠ carry t tb lo nv a b
  else if tg == 3 then
    sum (wOf H) fun b =>
      tw t cw 0 j b ⊠ rbit t tb lo nv RB (opA H o) b ⊞ tw t cw 1 j b ⊠ rbit t tb lo nv RB (opB H o) b
        ⊞ tw t cw 2 j b ⊠ abit t tb lo nv a b
  else if tg == 6 then
    sum (wOf H) fun b => tw t cw 2 j b ⊠ (abit t tb lo nv a b ⊞ rbit t tb lo nv RB (opA H o) b)
  else zero

/-- `opTerm` as inner products of runs of entries (`opFast`). -/
@[inline] def opTermV (t : T) (tb lo nv RB Z cw o a : UInt64) : H :=
  let w := wOf H
  let j := a &&& 1
  let tg := tagOf H o
  let t0 := cw + j * w
  let t1 := cw + (2 + j) * w
  let t2 := cw + (4 + j) * w
  let t3 := cw + (6 + j) * w
  let ra := regAt (H := H) tb lo nv RB Z (opA H o)
  let rb := regAt (H := H) tb lo nv RB Z (opB H o)
  let av := wordAt (H := H) tb lo nv Z (nIn H + a)
  if tg == 0 || tg == 7 || tg == 8 then
    Ops.dot t t0 ra w ⊞ Ops.dot t t1 rb w ⊞ Ops.dot t t2 av w ⊞ Ops.dot t (t3 + 1) av (w - 1)
  else if tg == 1 then Ops.dot t t0 ra w ⊞ Ops.dot t t2 av w ⊞ Ops.dot t (t3 + 1) av (w - 1)
  else if tg == 3 then Ops.dot t t0 ra w ⊞ Ops.dot t t1 rb w ⊞ Ops.dot t t2 av w
  else if tg == 6 then Ops.dot t t2 av w ⊞ Ops.dot t t2 ra w
  else zero

/-- `acc + Σ_{o' ≥ o advised} eq(s_k, a' ≫ 1) opTerm o' a'`, `s_k` the `kv1` entries from `sk`. -/
@[specialize] def opsSum (t : T) (tb lo nv RB Z cw sk kv1 o a : UInt64) (acc : H) : H :=
  if _h : o < nOps H then
    opsSum t tb lo nv RB Z cw sk kv1 (o + 1) (a + advised H o)
      (if advised H o == 0 then acc
       else acc ⊞ Ops.eqIdx t sk kv1 (a >>> 1) ⊠
         (if opFast (H := H) lo nv o a then opTermV t tb lo nv RB Z cw o a else opTerm t tb lo nv RB cw o a))
  else acc
termination_by (nOps H - o).toNat
decreasing_by exact sub_succ_lt _h

/-- The run's `f` less `f(0)`: the ops' constraints, then each output `q` (constraint `A + q`,
`(0, 0, out_q ⊕ r_o)`). -/
@[inline] def runSum (t : T) (tb lo nv RB Z cw sk kv1 : UInt64) : H :=
  opsSum t tb lo nv RB Z cw sk kv1 0 0 zero
    ⊞ sum (nOut H) fun q =>
      let k := nAdv H + q
      let r := outReg H q
      let ow := nIn H + nAdv H + q
      let tq := cw + (4 + (k &&& 1)) * wOf H
      Ops.eqIdx t sk kv1 (k >>> 1) ⊠
        (if wordFast (H := H) lo nv ow && regFast (H := H) lo nv r then
          Ops.dot t tq (wordAt (H := H) tb lo nv Z ow) (wOf H) ⊞ Ops.dot t tq (regAt (H := H) tb lo nv RB Z r) (wOf H)
        else sum (wOf H) fun b =>
          tw t cw 2 (k &&& 1) b ⊠ (xAt t tb lo nv (slotPos H ow b) ⊞ rbit t tb lo nv RB r b))

/-- `Σ_{b < w, bit b of x} T_s[j][b]`. -/
@[inline] def wdot (t : T) (cw s j x : UInt64) : H := Ops.msum t (cw + (2 * s + j) * wOf H) x (wOf H)

/-- Op `o`'s constraint at the zero slot: its operands' constants against the side tables (a
subtraction's or comparison's `L` contributes `1` to every side). -/
@[inline] def opConst (t : T) (cw o a : UInt64) : H :=
  let j := a &&& 1
  let tg := tagOf H o
  if tg == 0 || tg == 3 then wdot t cw 0 j (c0 H (opA H o)) ⊞ wdot t cw 1 j (c0 H (opB H o))
  else if tg == 1 then wdot t cw 0 j (c0 H (opA H o)) ⊞ wdot t cw 1 j (opB H o)
  else if tg == 7 || tg == 8 then
    wdot t cw 0 j (c0 H (opA H o) ^^^ 1) ⊞ wdot t cw 1 j ((c0 H (opB H o) ^^^ maskW H) ^^^ 1) ⊞ wdot t cw 2 j 1
  else if tg == 6 then wdot t cw 2 j (c0 H (opA H o))
  else zero

/-- `acc + Σ_{o' ≥ o advised} eq(s_k, a' ≫ 1) opConst o' a'`. -/
@[specialize] def constsFrom (t : T) (cw sk kv1 o a : UInt64) (acc : H) : H :=
  if _h : o < nOps H then
    constsFrom t cw sk kv1 (o + 1) (a + advised H o)
      (if advised H o == 0 then acc else acc ⊞ Ops.eqIdx t sk kv1 (a >>> 1) ⊠ opConst t cw o a)
  else acc
termination_by (nOps H - o).toNat
decreasing_by exact sub_succ_lt _h

/-- `f(0)`: the constant of `sides · (A~, B~, C~)` (`group_weights`' constant). -/
@[inline] def cstSum (t : T) (cw sk kv1 : UInt64) : H :=
  constsFrom t cw sk kv1 0 0 zero
    ⊞ sum (nOut H) fun q =>
      let k := nAdv H + q
      Ops.eqIdx t sk kv1 (k >>> 1) ⊠ wdot t cw 2 (k &&& 1) (c0 H (outReg H q))

/-! ## The receiver -/

/-- `final_weights`' entry for part `m` of `v_m` row variables:
`eq(τ, s) α^m Π_{v_m ≤ q < V} (1 + s_q)`. -/
@[inline] def finW (t : T) (eqts : H) (al sb V m vm : UInt64) : H :=
  eqts ⊠ pow (Ops.get t al) m ⊠ onePlus t sb vm V

/-- The row variables `V` of the zerocheck: the constraint pairs' and the largest part's
groups'. -/
@[inline] def rowVars : UInt64 := kvOf H - 1 + lpOf H 0 - hvOf H

/-- **The outer zerocheck** (`Dsig.Compiler.ArxSkipSound.skipZerocheck`): `τ` (pinned prefix,
drawn rest) and `α`; the skip message, `λ`, the inverse denominators and the Lagrange tables
(`denTab`, `lagTab`); `Q(λ)` and the row rounds of degree three; each part's finals and the check
`reduced + Σ_m finW_m (fa fb + fc) = 0`. From `τ`'s first entry at `tau = len t0`, it pushes
`τ` and `α` (`V + 1`), the skip message and `λ` (`129`), `denTab` (`7`) and `lagTab`
(`1027`), the rounds (`1 + 5 V`), the row point (`V`) and the finals (`3 M`). -/
@[inline] def outer (t0 : T) : T :=
  let M := parts H
  let hv := hvOf H
  let kv1 := kvOf H - 1
  let V := rowVars (H := H)
  let d := if V < 8 then V else 8
  -- `τ` (pinned prefix, drawn rest) and `α`
  let tau := Ops.len (H := H) t0
  let t1 := pushAll (H := H) t0 d fun _ i => Ops.pinPt i
  let t2 := loop (V - d) (fun (t' : T) _ => Ops.draw (H := H) t') 0 t1
  let al := tau + V
  let t3 := Ops.draw (H := H) t2
  -- the skip message, `λ`, `Q(λ)`
  let t4 := Ops.recv (H := H) t3 0 128
  let lam := al + 129
  let t5 := Ops.draw (H := H) t4
  let dn := Ops.len (H := H) t5
  let t5' := denTab (H := H) t5
  let lg := Ops.len (H := H) t5'
  let t6 := lagTab (H := H) t5' lam
  let qlam : H := sum 128 fun i => Ops.get t6 (al + 1 + i) ⊠ Ops.get t6 (lg + lagPW + i)
  -- the row rounds and the outer check
  let rc := Ops.len (H := H) t6
  let t7 := cubicRounds t6 dn qlam V 1
  let red1 : H := top t7
  let sB := Ops.len (H := H) t7
  let t8 := pointOf (H := H) t7 rc 5 V
  let fB := Ops.len (H := H) t8
  let t9 := loop M (fun (t' : T) _ => Ops.recv (H := H) t' 2 3) 0 t8
  let eqts := eqVec t9 tau sB V
  Ops.assertZero t9 (red1 ⊞ sum M fun m =>
    finW t9 eqts al sB V m (kv1 + lpOf H m - hv)
      ⊠ (Ops.get t9 (fB + 3 * m) ⊠ Ops.get t9 (fB + 3 * m + 1) ⊞ Ops.get t9 (fB + 3 * m + 2)))

/-- **The key part at the row point**: the side tables at the zero slot, then `cst = cstSum`
pushed (`f(0)`, `group_weights`' constant). It reads the statement words and, on the list, `λ`'s
bit weights at `bw`, `γ` at `g` and the row point `s` at `sB` only: a function of the key and the
challenges, which a verified leaf takes as a claim on the key. -/
@[specialize] def keyCst (t : T) (bw g sB : UInt64) : T :=
  let pc := Ops.len (H := H) t
  let t1 := sideTabs (H := H) t bw g 0 0
  Ops.push t1 (cstSum (H := H) t1 (pc + 2 * wOf H) sB (kvOf H - 1))

/-- **The key part at the positions point**: a run of `w` zeros, then per sub-slot the side
tables, the table of `eq(ρ, ·)` (`eqPush`), the registers (`regsFrom`) and the run's weight
(`runSum`); it pushes sub-slot A's weight `wA`, then B's zero-extended to A's variables `wB`
(zero when the slot is not split). It reads the statement words and, on the list, `λ`'s bit
weights at `bw`, `γ` at `g`, the row point `s` at `sB` and the positions point `ρ` at `rho`
only: a function of the key and the challenges, which a verified leaf takes as a claim on the
key. -/
@[specialize] def keyW (t : T) (bw g sB rho : UInt64) : T :=
  let w := wOf H
  let hv := hvOf H
  let kv1 := kvOf H - 1
  let sa := saOf H
  let sbv := sbOf H
  let sp := split H
  let Z := Ops.len (H := H) t
  let tz := pushAll (H := H) t w fun _ _ => zero
  let ca := Ops.len (H := H) tz
  let t1a := sideTabs (H := H) tz bw g (rho + sa) hv
  let ea := Ops.len (H := H) t1a
  let t1 := Ops.eqPush (H := H) t1a rho sa
  let ra := Ops.len (H := H) t1
  let t2 := regsFrom (H := H) t1 ea 0 sa ra Z 0 0
  let wA : H := runSum t2 ea 0 sa ra Z (ca + 2 * w) sB kv1
  let cb := Ops.len (H := H) t2
  let t3a := if sp then sideTabs (H := H) t2 bw g (rho + sbv) hv else t2
  let eb := Ops.len (H := H) t3a
  let t3 := if sp then Ops.eqPush (H := H) t3a rho sbv else t3a
  let rb := Ops.len (H := H) t3
  let t4 := if sp then regsFrom (H := H) t3 eb (1 <<< sa) sbv rb Z 0 0 else t3
  let z : H := onePlus t4 rho (sbv + hv) (sa + hv)
  let wB : H := if sp then z ⊠ z ⊠ runSum t4 eb (1 <<< sa) sbv rb Z (cb + 2 * w) sB kv1 else zero
  Ops.push (Ops.push t4 wA) wB

/-- **The receiver of `ArxCo::verify_in`**, after the public header: `outer`, then the
positions sum-check and its check, the rounds applied to the key part's values (`keyCst`,
`keyW`). The last `V + (sa + h) + per M` entries of the result are the row point `s`, the
positions point `ρ` and the values (`per` of them per part: sub-slot A's, then B's when the slot
is split). -/
@[specialize] def receive (t0 : T) : T :=
  let M := parts H
  let hv := hvOf H
  let V := rowVars (H := H)
  let sa := saOf H
  let sp := split H
  let per : UInt64 := if sp then 2 else 1
  let P := sa + hv
  -- where `outer` put `λ`'s tables, the row point and the finals
  let tau := Ops.len (H := H) t0
  let dn := tau + V + 130
  let lg := dn + 7
  let sB := lg + 1027 + 1 + 5 * V
  let fB := sB + V
  let t10 := outer (H := H) t0
  -- `γ`, the constant, the positions sum-check's claim
  let g := Ops.len (H := H) t10
  let t11 := Ops.draw (H := H) t10
  let gam : H := Ops.get t11 g
  let g3 := gam ⊠ gam ⊠ gam
  let bw := lg + lagBW
  let t12 := keyCst (H := H) t11 bw g sB
  let cst : H := top t12
  let target := sum M (fun m => pow g3 m ⊠ cst)
    ⊞ sum M fun m =>
      (Ops.get t12 (fB + 3 * m) ⊞ Ops.get t12 (fB + 3 * m + 1) ⊠ gam ⊞ Ops.get t12 (fB + 3 * m + 2) ⊠ (gam ⊠ gam))
        ⊠ pow g3 m
  -- the positions rounds and the values
  let rq := Ops.len (H := H) t12
  let t13 := quadRounds t12 dn target P 3
  let red2 : H := top t13
  let rho := Ops.len (H := H) t13
  let t14 := pointOf (H := H) t13 rq 4 P
  let vB := Ops.len (H := H) t14
  let t15 := Ops.recv (H := H) t14 4 (per * M)
  -- the two sub-slots' weights at `ρ`
  let t19 := keyW (H := H) t15 bw g sB rho
  let n19 := Ops.len (H := H) t19
  let wA : H := Ops.get t19 (n19 - 2)
  let wB : H := Ops.get t19 (n19 - 1)
  -- the positions check
  let t20 := Ops.assertZero t19 (red2 ⊞ sum M fun m =>
    Ops.get t19 (vB + per * m) ⊠ (wA ⊠ pow g3 m)
      ⊞ (if sp then Ops.get t19 (vB + per * m + 1) ⊠ (wB ⊠ pow g3 m) else zero))
  -- the result: `s`, `ρ`, the values
  let t21 := pushAll (H := H) t20 V fun t' i => Ops.get t' (sB + i)
  let t22 := pushAll (H := H) t21 P fun t' i => Ops.get t' (rho + i)
  pushAll (H := H) t22 (per * M) fun t' i => Ops.get t' (vB + i)

end field

/-! ## Exports -/

/-- `wordsOk` of the statement of the evaluation `cx`. -/
@[export ax_words_ok] def wordsOkC (cx : UInt64) : Bool := wordsOk (Hd cx)

/-- The receiver for the evaluation `cx`: the token after it (`receive`). -/
@[export ax_receive] def receiveC (cx t : UInt64) : UInt64 := receive (H := Hd cx) (T := Tk cx) t

/-- The Lagrange tables at the entry `lam` (`lagTab`). -/
@[export ax_lag_tab] def lagTabC (cx t lam : UInt64) : UInt64 := lagTab (H := Hd cx) (T := Tk cx) t lam

end Dsig.Verifier.ArxC
