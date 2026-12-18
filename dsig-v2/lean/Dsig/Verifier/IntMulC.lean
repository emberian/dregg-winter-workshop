/-! # The multiplier's receiver, as scalar code: the public computations

The public computations of `IntMulCo::verify_in` (`dsig-slab/src/intmul.rs`, protocol v3)
written so that `lean -c` turns them into C that needs no Lean runtime, in the form of
`Dsig.Verifier.WiringC` and `Dsig.Verifier.UnifiedC`: every value is a `UInt64`, every loop a
tail call, field elements are handles that the operations of `Ops` combine, and every vector a
kernel reads (a point, the sent columns, a table it built) lives in a scratch list that only
grows. `Dsig.Verifier.IntMulCSound` proves each kernel equal to its sum at the model instance,
whose operations are those of a commutative ring and whose scratch list is a list.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own). Operations
are a type class specialised at each use and are `never_extract`.

## The operations

* `mul`, `add`, `sub`, `zero`, `one`: the challenge field `GF(2^(64 d))`, `d` the statement's
  width word (`5`: `GF(2^320)`; `3`: `GF(2^192)`).
* `isZero h`: true only if `h` is zero (it may answer false for a zero, and does for a value
  the receiver does not see in the clear).
* `frob h j`: `h^(2^j)`, `j` squarings (`intmul::frobenius`). Only public values are squared.
* `gpow o`: `g^u` for the field's generator `g` (of order `2^(64 d) - 1`) and the weight `u`
  whose five little-endian 64-bit limbs are the statement's words `o .. o + 4`
  (`intmul::pow_weight`).
* `basis t j`: `basis(t)^(2^j)`, `basis(t)` the field element with only bit `t` set
  (`intmul::basis_frobenius`), for `t, j < 64 d`.
* `eqIdx t b n i`: `eq((x_b, …, x_(b+n-1)), i)`, the `x` the scratch entries `b .. b + n` below
  the token `t`, the low variable first: the product over `u < n` of `x_(b+u)` for a set bit `u`
  of `i` and `1 - x_(b+u)` for a clear one (`poly::eq_table`; an implementation serves it from
  a table of the run). `n ≤ 64`.
* `word i`: word `i` of the encoded statement.
* `push t h`, `get t i`, `len t`: the scratch list, as in `WiringC`: `push` appends `h` when `t`
  is the list's length and returns the new token, `get t i` is entry `i` for `i` below `len t`;
  in the compiled code a token is the list's length. The list is never shortened or
  overwritten, and an implementation refuses a stale token or a read at or past it (it marks
  the evaluation failed).
* `recv t tag k`: absorbs the next `k` values the prover sent, as the message `tag`
  (`Algebra::recv` with the transcript label of `tag`), and pushes them in order. `draw t`:
  draws the next challenge from the transcript and pushes it. The order of `recv` and `draw`
  calls is the transcript's order.
* `assertZero t h`: the evaluation is marked failed unless `h` is zero (`Algebra::zero`); the
  token is unchanged. A failed check does not branch the code.

## Conventions

A kernel takes a token and returns one; its results are pushed, the last one at `top`. A
vector is a first scratch position and a length. `eq(ρ, i)` reads `i` low bit first, as
`Dsig.Piop.Twist.eqTab`; a tree's leaf `s` sits at slot `s`.

## The kernels

* `eqPts t xb yb n`: `eq_points(x, y) = Π_i (x_i y_i + (1 - x_i)(1 - y_i))`, the first factor
  outermost (`Dsig.Piop.Twist.eqPoints`).
* `colFold t rb kv cb len`: `Σ_{i < len} eq(ρ, i) (ŝ_(cb+i) + 1)`: the public part of a group's
  mask claim `A_g`, `ρ` the `kv` coordinates from `rb`.
* `frobSum t gb kb c0 cb lb`: `Σ_{i < lb} eq(γ, c0 + i) ŝ_(cb + c0 + i)^(2^(lb - 1 - i))`: one
  product's part of the Frobenius step's public claim.
* `twistTab t r1b r2b n J`: for `j < J`, `eq_points(r1^(2^j), r2)`, the twisted point squared
  coordinatewise (`twistAt`).
* `wCols t gb kb c0 lb tb n`: `W_(c0+i)(r2) = eq(γ, c0 + i) eq_points(r1^(2^(lb - 1 - i)), r2)`
  for `i < lb`, from a `twistTab` at `tb`.
* `powTab t h0 cnt`: `h0^(2^s)` for `s < cnt`, each the square of the last.
* `runFold t th eb W cf`: the weights `w~_(R,u)(θ) = Σ_{j < 64} eq(θ, j) η^grp coef(j + 64 u)` of
  the `W` words of a run, `coef` given as a function of the bit.
* `runA`, `runB`, `runC`: `runFold` with the coefficients of an `a_k` (`eq(ρ_a, s) (G_s + 1)`),
  a `b_k` (`W_(c0+s)(r2)`) and a linear run (`eq(ρ_c, leaf + s) (H_s + 1)`).
* `basisTab t th d J`: for `j < J` and `u < d`, `Σ_{j' < 64} eq(θ, j') basis(64 u + j')^(2^j)`.
* `maskCols t bt d eA eC rb kv i0 gb kb c0 lb`: the `d` mask word weights of each column
  `c0 + i`, `i < lb`: `a basis-fold(0) + c basis-fold(j)` with `a = η_A eq(ρ_v, i0 + i)` and
  `c = η_C eq(γ, c0 + i)`, `j = lb - 1 - i`.
* `gatherListed t rw m xb nr count rat stride off W wb`: `Σ_{u < W} w_u Σ_{x < count}
  eq(r, x) eq(ρ_w, word(rat + x stride + off + u))`: one run's part of `Ω~(ρ_w)` over listed rows.
* `gatherStrided t rw s i hi xb nr P tat rowW off W wb`: the same over the strided rows
  `p 2^i + x` naming `hi 2^(s+i) + x 2^s + template(p, off + u)`, in closed form: the sum over
  the instance bits is `eq_points(r_lo, ρ_mid)`.
* `maskGather t rm mm wm cnt`: `Σ_{w < cnt} m_w eq(ρ_m, w)`.
-/

namespace Dsig.Verifier.IntMulC

set_option autoImplicit false

@[extern "im_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_sub", never_extract] opaque cSub : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "im_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "im_is_zero", never_extract] opaque cIsZero : UInt64 → UInt64 → Bool
@[extern "im_frob", never_extract] opaque cFrob : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_gpow", never_extract] opaque cGpow : UInt64 → UInt64 → UInt64
@[extern "im_basis", never_extract] opaque cBasis : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_eq_idx", never_extract] opaque cEqIdx : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "im_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "im_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "im_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the kernels are written over: handles `H`, scratch tokens `T`. -/
class Ops (H : Type) (T : outParam Type) where
  mul : H → H → H
  add : H → H → H
  sub : H → H → H
  zero : H
  one : H
  isZero : H → Bool
  frob : H → UInt64 → H
  gpow : UInt64 → H
  basis : UInt64 → UInt64 → H
  eqIdx : T → UInt64 → UInt64 → UInt64 → H
  word : UInt64 → UInt64
  push : T → H → T
  get : T → UInt64 → H
  len : T → UInt64
  recv : T → UInt64 → UInt64 → T
  draw : T → T
  assertZero : T → H → T

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cSub cx, cZero cx, cOne cx, cIsZero cx, cFrob cx, cGpow cx, cBasis cx,
    cEqIdx cx, cWord cx, cPush cx, cGet cx, fun t => t, cRecv cx, cDraw cx, cAssertZero cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

theorem pred_lt {k : UInt64} (h : 0 < k) : (k - 1).toNat < k.toNat := by
  have h' : 0 < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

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

@[inline] def zero : H := Ops.zero
@[inline] def one : H := Ops.one

/-- The last entry of the scratch list: a kernel's result. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- `Σ_{i < n} f i`, from the left. -/
@[inline] def sum (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊞ f i) 0 zero

/-- Push `f t' i` for `i < n`, `t'` the token before the push. -/
@[inline] def pushAll (t : T) (n : UInt64) (f : T → UInt64 → H) : T :=
  loop n (fun (t' : T) i => Ops.push t' (f t' i)) 0 t

/-- `eq(a, b) = a b + (1 - a)(1 - b)`. -/
@[inline] def eqBit (a b : H) : H := a ⊠ b ⊞ (one ⊟ a) ⊠ (one ⊟ b)

/-- `eqBit` of entries `k` of the vectors from `xb` and `yb`. -/
@[inline] def eqTerm (t : T) (xb yb k : UInt64) : H := eqBit (Ops.get t (xb + k)) (Ops.get t (yb + k))

/-- `eqTerm 0 ⊠ (eqTerm 1 ⊠ (… ⊠ (eqTerm (k - 1) ⊠ acc)))`. -/
@[specialize] def eqFrom (t : T) (xb yb : UInt64) (k : UInt64) (acc : H) : H :=
  if h : 0 < k then eqFrom t xb yb (k - 1) (eqTerm t xb yb (k - 1) ⊠ acc) else acc
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `eq_points` of the `n` entries from `xb` and from `yb`, the first factor outermost. -/
@[inline] def eqPts (t : T) (xb yb n : UInt64) : H := eqFrom t xb yb n one

/-! ## Columns and the Frobenius step -/

/-- `Σ_{i < len} eq(ρ, i) (ŝ_(cb+i) + 1)`, pushed: `ρ` the `kv` entries from `rb`, `ŝ` the
entries from `cb`. -/
@[inline] def colFold (t : T) (rb kv cb len : UInt64) : T :=
  Ops.push t (sum (H := H) len fun i => Ops.eqIdx t rb kv i ⊠ (Ops.get t (cb + i) ⊞ one))

/-- `Σ_{i < lb} eq(γ, c0 + i) ŝ_(cb+c0+i)^(2^(lb-1-i))`, pushed: `γ` the `kb` entries from `gb`. -/
@[inline] def frobSum (t : T) (gb kb c0 cb lb : UInt64) : T :=
  Ops.push t (sum (H := H) lb fun i => Ops.eqIdx t gb kb (c0 + i) ⊠ Ops.frob (Ops.get t (cb + c0 + i)) (lb - 1 - i))

/-- Push block `j` of a twist table: the `n` coordinates of `r1^(2^j)` from `cur` (block `j`'s
first entry) and `eq_points` of them with `r2`. -/
@[inline] def twistBlock (t : T) (cur r2b n : UInt64) : T :=
  Ops.push t (eqPts (H := H) t cur r2b n)

/-- The twist table: for `j < J`, block `j` of `n + 1` entries at `tb + j (n + 1)`: the
coordinates of `r1^(2^j)` (block `0` copies `r1` from `r1b`, block `j + 1` squares block `j`'s),
then `eq_points(r1^(2^j), r2)`. -/
@[specialize] def twistTab (t : T) (r1b r2b n J : UInt64) : T :=
  let tb := Ops.len (H := H) t
  loop J (fun (t' : T) j =>
    let cur := tb + j * (n + 1)
    let t1 := pushAll (H := H) t' n fun t'' i =>
      if j == 0 then Ops.get t'' (r1b + i)
      else
        let x : H := Ops.get t'' (cur - (n + 1) + i)
        x ⊠ x
    twistBlock (H := H) t1 cur r2b n) 0 t

/-- `eq_points(r1^(2^j), r2)` from the twist table at `tb`. -/
@[inline] def twistAt (t : T) (tb n j : UInt64) : H := Ops.get t (tb + j * (n + 1) + n)

/-- `W_(c0+i)(r2) = eq(γ, c0 + i) eq_points(r1^(2^(lb-1-i)), r2)` for `i < lb`, pushed. -/
@[inline] def wCols (t : T) (gb kb c0 lb tb n : UInt64) : T :=
  pushAll (H := H) t lb fun t' i => Ops.eqIdx t' gb kb (c0 + i) ⊠ twistAt t' tb n (lb - 1 - i)

/-! ## The bit batching's word weights -/

/-- `h0^(2^s)` for `s < cnt`, pushed, each the square of the last. -/
@[specialize] def powTab (t : T) (h0 : H) (cnt : UInt64) : T :=
  let pb := Ops.len (H := H) t
  pushAll t cnt fun t' s =>
    if s == 0 then h0
    else
      let x : H := Ops.get t' (pb + s - 1)
      x ⊠ x

/-- The weights of the `W` words of a run, pushed: word `u`'s is
`Σ_{j < 64} eq(θ, j) (η^grp coef(j + 64 u))`, `θ` the six entries from `th`, `η^grp` the entry
`eb`. -/
@[specialize] def runFold (t : T) (th eb W : UInt64) (cf : T → UInt64 → H) : T :=
  pushAll t W fun t' u =>
    sum 64 fun j => Ops.eqIdx t' th 6 j ⊠ (Ops.get t' eb ⊠ cf t' (j + 64 * u))

/-- An `a_k`'s word weights, pushed after the `la` powers `G_s = g^(u 2^(s + lb - 1))`: bit `s`
has the coefficient `eq(ρ_a, s) (G_s + 1)` for `s < la` (`Shape.coefA`), `ρ_a` the `ka`
entries from `rb`, `u` the weight at the statement's words `wo`. -/
@[specialize] def runA (t : T) (th eb rb ka wo la lb W : UInt64) : T :=
  let pb := Ops.len (H := H) t
  let t1 := powTab t (Ops.frob (Ops.gpow wo) (lb - 1) : H) la
  runFold (H := H) t1 th eb W fun t' s =>
    if s < la then Ops.eqIdx t' rb ka s ⊠ (Ops.get t' (pb + s) ⊞ one) else zero

/-- A `b_k`'s word weights: bit `s` has the coefficient `W_(c0+s)(r2)` for `s < lb`, the entries
from `wb` (`wCols`). -/
@[specialize] def runB (t : T) (th eb wb lb W : UInt64) : T :=
  runFold (H := H) t th eb W fun t' s => if s < lb then Ops.get t' (wb + s) else zero

/-- A linear run's word weights, pushed after the `lc` powers `H_s = g^(v 2^s)`: bit `s` has
the coefficient `eq(ρ_c, leaf + s) (H_s + 1)` for `s < lc` (`Shape.coefC`). -/
@[specialize] def runC (t : T) (th eb rb kc wo leaf lc W : UInt64) : T :=
  let pb := Ops.len (H := H) t
  let t1 := powTab t (Ops.gpow wo : H) lc
  runFold (H := H) t1 th eb W fun t' s =>
    if s < lc then Ops.eqIdx t' rb kc (leaf + s) ⊠ (Ops.get t' (pb + s) ⊞ one) else zero

/-- The basis folds, pushed: for `j < J` and `u < d`, entry `tb + d j + u` is
`Σ_{j' < 64} eq(θ, j') basis(64 u + j')^(2^j)`. -/
@[specialize] def basisTab (t : T) (th d J : UInt64) : T :=
  loop J (fun (t' : T) j =>
    pushAll (H := H) t' d fun t'' u => sum 64 fun j' => Ops.eqIdx t'' th 6 j' ⊠ Ops.basis (64 * u + j') j) 0 t

/-- The mask word weights of the columns `c0 + i`, `i < lb`, of one product, pushed `d` per
column: word `u` of column `c0 + i` is `a_i bt(0, u) + c_i bt(lb - 1 - i, u)` with
`a_i = η_A eq(ρ_v, i0 + i)` and `c_i = η_C eq(γ, c0 + i)`, `bt` the basis folds at `bt`, `η_A`
and `η_C` the entries `eA` and `eC`. -/
@[specialize] def maskCols (t : T) (bt d eA eC rb kv i0 gb kb c0 lb : UInt64) : T :=
  loop lb (fun (t' : T) i =>
    pushAll (H := H) t' d fun t'' u =>
      (Ops.get t'' eA ⊠ Ops.eqIdx t'' rb kv (i0 + i)) ⊠ Ops.get t'' (bt + u)
        ⊞ (Ops.get t'' eC ⊠ Ops.eqIdx t'' gb kb (c0 + i)) ⊠ Ops.get t'' (bt + d * (lb - 1 - i) + u)) 0 t

/-! ## The gathers -/

/-- One run's part of `Ω~(ρ_w)` over listed rows, pushed:
`Σ_{u < W} w_u Σ_{x < count} eq(r, x) eq(ρ_w, word(rat + x stride + off + u))`, `ρ_w` the `m`
entries from `rw`, `r` the `nr` from `xb`, `w` the `W` from `wb`. -/
@[inline] def gatherListed (t : T) (rw m xb nr count rat stride off W wb : UInt64) : T :=
  Ops.push t (sum (H := H) W fun u => Ops.get t (wb + u) ⊠
    sum count fun x => Ops.eqIdx t xb nr x ⊠ Ops.eqIdx t rw m (Ops.word H (rat + x * stride + off + u)))

/-- One run's part of `Ω~(ρ_w)` over the strided rows `p 2^i + x` (`p < P`, `x < 2^i`), row
`p 2^i + x` naming the word `hi 2^(s+i) + x 2^s + tmpl(p, off + u)` (`tmpl(p, k)` the statement's
word `tat + p rowW + k`, below `2^s`), pushed: with `ρ_w = (lo, mid, high)` of `s`, `i` and
`m - s - i` coordinates and the row point `r = (r_lo, r_hi)` of `i` and `nr - i`,
`eq(ρ_w, ·) = eq(lo, tmpl) eq(mid, x) eq(high, hi)` and `Σ_x eq(r_lo, x) eq(mid, x) =
eq_points(r_lo, mid)`, so the part is
`eq(high, hi) eq_points(r_lo, mid) Σ_{p < P} eq(r_hi, p) Σ_{u < W} w_u eq(lo, tmpl(p, off + u))`. -/
@[inline] def gatherStrided (t : T) (rw m s i hi xb nr P tat rowW off W wb : UInt64) : T :=
  Ops.push t ((Ops.eqIdx t (rw + s + i) (m - s - i) hi : H) ⊠ eqPts t xb (rw + s) i ⊠
    sum P fun p => Ops.eqIdx t (xb + i) (nr - i) p ⊠
      sum W fun u => Ops.get t (wb + u) ⊠ Ops.eqIdx t rw s (Ops.word H (tat + p * rowW + off + u)))

/-- `Σ_{w < cnt} m_w eq(ρ_m, w)`, pushed: `ρ_m` the `mm` entries from `rm`, `m` the `cnt` from
`wm`. -/
@[inline] def maskGather (t : T) (rm mm wm cnt : UInt64) : T :=
  Ops.push t (sum (H := H) cnt fun w => Ops.get t (wm + w) ⊠ Ops.eqIdx t rm mm w)

end ops

/-! ## The statement

The words `word i` of a multiplier statement (`IntMulCo`, one instance of `G` row groups over
`2^n` rows; `Dsig.Verifier.IntMulCSound.decode` reads them back as a
`Dsig.Spine.IntMulSound.Plan`):

| word | |
|---|---|
| 0 | `n`, the row variables |
| 1 | `m`, the segment's word variables |
| 2 | `G`, the groups |
| 3 | `d`, the challenge field's width in 64-bit words (`5` or `3`) |
| `4 + g` | the first word `o` of group `g`'s record |

Group record at `o`: `count`, `K`, `J`, the kind (0 listed, 1 strided), `at`, then for a strided
group `s`, `i`, `hi`, `P` (four words, zero for a listed one), then `K` products of seven words
(the weight `u` in five little-endian limbs, `la`, `lb`), then `J` linear terms of six (`v` in
five limbs, `lc`). A listed group's row `x` names the words `word(at + x rowW + k)`, `rowW` its
row's words; a strided group has `P 2^i` rows, row `p 2^i + x` naming
`hi 2^(s+i) + x 2^s + word(at + p rowW + k)`. A row's runs are `a_0, b_0, …, a_(K-1), b_(K-1),
c_0, …, c_(J-1)`, each `⌈bits / 64⌉` words. -/

@[inline] def rd (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := Ops.word H i

/-- `Σ_{i < n} f i` in `UInt64`. -/
@[inline] def sumW (n : UInt64) (f : UInt64 → UInt64) : UInt64 := loop n (fun acc i => acc + f i) 0 0

/-- `max_{i < n} f i`, zero for `n = 0`. -/
@[inline] def maxW (n : UInt64) (f : UInt64 → UInt64) : UInt64 :=
  loop n (fun acc i => if f i > acc then f i else acc) 0 0

/-- A tree depth for `x` leaves: `max 1 ⌈log₂ x⌉` (`Dsig.Spine.IntMulSound.depth`). -/
@[inline] def depth (x : UInt64) : UInt64 := if x ≤ 2 then 1 else UInt64.log2 (x - 1) + 1

/-- The words of a run of `b` bits. -/
@[inline] def wordsOf (b : UInt64) : UInt64 := (b + 63) / 64

section statement

variable (H : Type) {T : Type} [Ops H T]

@[inline] def nOf : UInt64 := rd H 0
@[inline] def mOf : UInt64 := rd H 1
@[inline] def gOf : UInt64 := rd H 2
/-- The challenge field's width in words: a mask column's words, a run's most bits `64 d`. -/
@[inline] def dOf : UInt64 := rd H 3
@[inline] def grp (g : UInt64) : UInt64 := rd H (4 + g)
@[inline] def cntOf (o : UInt64) : UInt64 := rd H o
@[inline] def kOf (o : UInt64) : UInt64 := rd H (o + 1)
@[inline] def jOf (o : UInt64) : UInt64 := rd H (o + 2)
@[inline] def kindOf (o : UInt64) : UInt64 := rd H (o + 3)
@[inline] def atOf (o : UInt64) : UInt64 := rd H (o + 4)
@[inline] def sOf (o : UInt64) : UInt64 := rd H (o + 5)
@[inline] def iOf (o : UInt64) : UInt64 := rd H (o + 6)
@[inline] def hiOf (o : UInt64) : UInt64 := rd H (o + 7)
@[inline] def pOf (o : UInt64) : UInt64 := rd H (o + 8)
/-- The record of product `k` of the group at `o`: `u` at `+0 .. +4`, `la`, `lb`. -/
@[inline] def prodAt (o k : UInt64) : UInt64 := o + 9 + 7 * k
@[inline] def laOf (p : UInt64) : UInt64 := rd H (p + 5)
@[inline] def lbOf (p : UInt64) : UInt64 := rd H (p + 6)
/-- The record of linear term `j`: `v` at `+0 .. +4`, `lc`. -/
@[inline] def linAt (o j : UInt64) : UInt64 := o + 9 + 7 * kOf H o + 6 * j
@[inline] def lcOf (q : UInt64) : UInt64 := rd H (q + 5)

/-- The group's columns `Σ_k lb_k` and linear leaves `Σ_j lc_j`, and its trees' depths. -/
@[inline] def lbG (o : UInt64) : UInt64 := sumW (kOf H o) fun k => lbOf H (prodAt o k)
@[inline] def lcG (o : UInt64) : UInt64 := sumW (jOf H o) fun j => lcOf H (linAt H o j)
@[inline] def kbG (o : UInt64) : UInt64 := depth (lbG H o)
@[inline] def kcG (o : UInt64) : UInt64 := depth (lcG H o)
/-- The largest `lb` of the group: the twists its columns take are below it. -/
@[inline] def lbMax (o : UInt64) : UInt64 := maxW (kOf H o) fun k => lbOf H (prodAt o k)

/-- A row's words; where run `a_k`, `b_k` and `c_j` start among them. -/
@[inline] def abWords (o k : UInt64) : UInt64 := sumW k fun k' =>
  wordsOf (laOf H (prodAt o k')) + wordsOf (lbOf H (prodAt o k'))
@[inline] def rowW (o : UInt64) : UInt64 :=
  abWords H o (kOf H o) + sumW (jOf H o) fun j => wordsOf (lcOf H (linAt H o j))
@[inline] def cOffIn (o j : UInt64) : UInt64 :=
  abWords H o (kOf H o) + sumW j fun j' => wordsOf (lcOf H (linAt H o j'))

/-- The products and columns over all groups, and where group `g`'s start. -/
@[inline] def kTot : UInt64 := sumW (gOf H) fun g => kOf H (grp H g)
@[inline] def lbTot : UInt64 := sumW (gOf H) fun g => lbG H (grp H g)
@[inline] def kOff (g : UInt64) : UInt64 := sumW g fun g' => kOf H (grp H g')
@[inline] def cOff (g : UInt64) : UInt64 := sumW g fun g' => lbG H (grp H g')

/-- The record of global product `k`, from group `g` on. -/
def prodFrom (g k : UInt64) : UInt64 :=
  if h : g < gOf H then
    let o := grp H g
    if k < kOf H o then prodAt o k else prodFrom (g + 1) (k - kOf H o)
  else 0
termination_by (gOf H - g).toNat
decreasing_by exact sub_succ_lt h

/-- Tree `t`'s depth in the first batch (`var_g` at `2 g`, `lin_g` at `2 g + 1`) or the second
(`base_k` at `k`). -/
@[inline] def depthOf (second : Bool) (t : UInt64) : UInt64 :=
  if second then depth (laOf H (prodFrom H 0 t))
  else if t % 2 == 0 then kbG H (grp H (t / 2)) else kcG H (grp H (t / 2))

/-- The batch's tree count and depth. -/
@[inline] def treesOf (second : Bool) : UInt64 := if second then kTot H else 2 * gOf H
@[inline] def dMax (second : Bool) : UInt64 := maxW (treesOf H second) (depthOf H second)

/-- Every word a listed row reads and every word a strided row reads is a word of the segment,
the strided groups' templates fit their stride and their rows `2^n`, and the sizes keep every
position the receiver computes far from `2^64`: at most `2^40` rows and words, fewer than `2^10`
groups, `2^10` products and `2^10` linear terms per group, linear runs of at most `2^12` bits, so
no sum, product or loop count below wraps and the scratch list stays under `2^40` entries. The
caps are written as literals: a power of a `UInt64` compiles to a call into the Lean runtime. -/
def planOk : Bool :=
  let n := nOf H
  let m := mOf H
  n ≤ 40 && m ≤ 40 && gOf H < 1024 && 1 ≤ gOf H && 1 ≤ dOf H && dOf H ≤ 5 &&
  (loop (gOf H) (fun ok g =>
    let o := grp H g
    let rw := rowW H o
    ok && o < 1099511627776 && kOf H o < 1024 && jOf H o < 1024 && 1 ≤ kOf H o && 1 ≤ jOf H o &&
      (loop (kOf H o) (fun ok' k => ok' && 1 ≤ laOf H (prodAt o k) && laOf H (prodAt o k) ≤ 64 * dOf H
        && 1 ≤ lbOf H (prodAt o k) && lbOf H (prodAt o k) ≤ 64 * dOf H) 0 true) &&
      (loop (jOf H o) (fun ok' j => ok' && 1 ≤ lcOf H (linAt H o j) && lcOf H (linAt H o j) ≤ 4096) 0 true) &&
      (if kindOf H o == 0 then
        cntOf H o ≤ (1 <<< n) && atOf H o < 1099511627776 &&
          loop (cntOf H o * rw) (fun ok' w => ok' && rd H (atOf H o + w) < (1 <<< m)) 0 true
      else
        kindOf H o == 1 && sOf H o ≤ m && iOf H o ≤ n && sOf H o + iOf H o ≤ m
          && pOf H o ≤ (1 <<< (n - iOf H o))
          && cntOf H o == pOf H o * (1 <<< iOf H o) && hiOf H o < (1 <<< (m - sOf H o - iOf H o))
          && atOf H o < 1099511627776 && pOf H o < 1048576
          && loop (pOf H o * rw) (fun ok' w => ok' && rd H (atOf H o + w) < (1 <<< sOf H o)) 0 true)) 0 true)

/-- The first column of product `k` of group `g` among all columns. -/
@[inline] def colOf (g k : UInt64) : UInt64 :=
  cOff H g + sumW k fun k' => lbOf H (prodAt (grp H g) k')

/-- Run `r` of the group at `o`: its bits, its words, its first word in a row. -/
@[inline] def runBits (o r : UInt64) : UInt64 :=
  if r < 2 * kOf H o then (if r % 2 == 0 then laOf H (prodAt o (r / 2)) else lbOf H (prodAt o (r / 2)))
  else lcOf H (linAt H o (r - 2 * kOf H o))
@[inline] def runOff (o r : UInt64) : UInt64 :=
  if r < 2 * kOf H o then abWords H o (r / 2) + (if r % 2 == 0 then 0 else wordsOf (laOf H (prodAt o (r / 2))))
  else cOffIn H o (r - 2 * kOf H o)

end statement

section dyn

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:65 " ⊟ " => Ops.sub
local infixl:70 " ⊠ " => Ops.mul

/-! ## Sum-check rounds

A round is sent without its linear coefficient: `[c0, c2, c3]` (degree three) or `[c0, c2]`
(degree two). The receiver takes `c1 = claim - c0 - c0 - c2 (- c3)`, so that `p(0) + p(1)` is
the claim, and the next claim is `p(r)` in Horner's form (`Dsig.Piop.UniPoly.eval`). -/

/-- `p(r)` for `p = [c0, claim - 2 c0 - c2 - c3, c2, c3]`. -/
@[inline] def cubicNext (claim c0 c2 c3 r : H) : H :=
  c0 ⊞ r ⊠ ((claim ⊟ c0 ⊟ c0 ⊟ c2 ⊟ c3) ⊞ r ⊠ (c2 ⊞ r ⊠ (c3 ⊞ r ⊠ zero)))

/-- `p(r)` for `p = [c0, claim - 2 c0 - c2, c2]`. -/
@[inline] def quadNext (claim c0 c2 r : H) : H :=
  c0 ⊞ r ⊠ ((claim ⊟ c0 ⊟ c0 ⊟ c2) ⊞ r ⊠ (c2 ⊞ r ⊠ zero))

/-- `vars` degree-three rounds of message `tag` from `claim`, pushed: the claim, then per round
`c0 c2 c3 r claim'`. -/
@[specialize] def cubicRounds (t : T) (claim : H) (vars tag : UInt64) : T :=
  loop vars (fun (t' : T) _ =>
    let c : H := top t'
    let t4 := Ops.draw (H := H) (Ops.recv (H := H) t' tag 3)
    let L := Ops.len (H := H) t4
    Ops.push t4 (cubicNext c (Ops.get t4 (L - 4)) (Ops.get t4 (L - 3)) (Ops.get t4 (L - 2)) (Ops.get t4 (L - 1))))
    0 (Ops.push t claim)

/-- `vars` degree-two rounds of message `tag` from `claim`, pushed: the claim, then per round
`c0 c2 r claim'`. -/
@[specialize] def quadRounds (t : T) (claim : H) (vars tag : UInt64) : T :=
  loop vars (fun (t' : T) _ =>
    let c : H := top t'
    let t3 := Ops.draw (H := H) (Ops.recv (H := H) t' tag 2)
    let L := Ops.len (H := H) t3
    Ops.push t3 (quadNext c (Ops.get t3 (L - 3)) (Ops.get t3 (L - 2)) (Ops.get t3 (L - 1))))
    0 (Ops.push t claim)

/-- Push the challenges of `vars` rounds whose first entry (the claim) is at `rb`, each `w`
entries long with its challenge last but one: the sum-check's point, contiguous. -/
@[inline] def pointOf (t : T) (rb w vars : UInt64) : T :=
  pushAll (H := H) t vars fun t' j => Ops.get t' (rb + 1 + w * j + (w - 2))

/-! ## The batched tree reduction

A batch of `T` trees keeps its state as the last `size` entries of the scratch list
(`stateSize`): the common point `p` (`n + l` entries at layer `l`), every tree's claim `y_t`, and
every tree's leaf point (`n + D` entries each, `D` the batch's depth; zero until the tree's last
layer). -/

@[inline] def stateSize (n T D l : UInt64) : UInt64 := (n + l) + T + T * (n + D)

/-- Whether tree `k` runs at layer `l`, and its rank among the trees that do. -/
@[inline] def active (second : Bool) (l k : UInt64) : Bool := l < depthOf H second k
@[inline] def rank (second : Bool) (l k : UInt64) : UInt64 :=
  sumW k fun k' => if active (H := H) second l k' then 1 else 0

/-- Layer `l` of the batch `second` (`n` row variables, `nt` trees, depth `D`): `β`, its powers,
the batched claim, the cubic rounds over `n + l` variables (message `10` or `12`), the children
(message `11` or `13`), the check `c' = eq(p, y*) Σ β^t a_t b_t`, the line challenge `λ`, and
the next state: the point `y* ++ [λ]`, the claims `a_t + λ (b_t - a_t)` of the trees that ran,
the leaf point of the trees whose last layer this was. -/
@[specialize] def layer (t : T) (second : Bool) (n nt D l : UInt64) : T :=
  let s0 := Ops.len (H := H) t - stateSize n nt D l
  let yB := s0 + n + l
  let lpB := yB + nt
  let t1 := Ops.draw (H := H) t
  let bH := Ops.len (H := H) t1 - 1
  let pwB := Ops.len (H := H) t1
  let t2 := pushAll (H := H) t1 nt fun t' k => if k == 0 then one else Ops.get t' bH ⊠ Ops.get t' (pwB + k - 1)
  let y : H := sum nt fun k =>
    if active (H := H) second l k then Ops.get t2 (pwB + k) ⊠ Ops.get t2 (yB + k) else zero
  let rB := Ops.len (H := H) t2
  let t3 := cubicRounds t2 y (n + l) (if second then 12 else 10)
  let nA := sumW nt fun k => if active (H := H) second l k then 1 else 0
  let cB := Ops.len (H := H) t3
  let t4 := Ops.recv (H := H) t3 (if second then 13 else 11) (2 * nA)
  let ysB := Ops.len (H := H) t4
  let t5 := pointOf (H := H) t4 rB 5 (n + l)
  let e : H := eqPts t5 s0 ysB (n + l)
  let s : H := sum nt fun k =>
    if active (H := H) second l k then
      Ops.get t5 (pwB + k) ⊠ (Ops.get t5 (cB + 2 * rank (H := H) second l k) ⊠ Ops.get t5 (cB + 2 * rank (H := H) second l k + 1))
    else zero
  let t6 := Ops.assertZero t5 ((top t3 : H) ⊟ e ⊠ s)
  let t7 := Ops.draw (H := H) t6
  let lH := Ops.len (H := H) t7 - 1
  let npB := Ops.len (H := H) t7
  let t8 := pushAll (H := H) t7 (n + l + 1) fun t' j => if j < n + l then Ops.get t' (ysB + j) else Ops.get t' lH
  let t9 := pushAll (H := H) t8 nt fun t' k =>
    if active (H := H) second l k then
      let a : H := Ops.get t' (cB + 2 * rank (H := H) second l k)
      let b : H := Ops.get t' (cB + 2 * rank (H := H) second l k + 1)
      a ⊞ Ops.get t' lH ⊠ (b ⊟ a)
    else Ops.get t' (yB + k)
  loop nt (fun (t' : T) k =>
    pushAll (H := H) t' (n + D) fun t'' q =>
      if depthOf H second k == l + 1 then (if q < n + l + 1 then Ops.get t'' (npB + q) else zero)
      else Ops.get t'' (lpB + k * (n + D) + q)) 0 t9

/-- The batch from layer `l`: its remaining `D - l` layers. -/
@[specialize] def layers (second : Bool) (n nt D : UInt64) (l : UInt64) (t : T) : T :=
  if h : l < D then layers second n nt D (l + 1) (layer (H := H) t second n nt D l) else t
termination_by (D - l).toNat
decreasing_by exact sub_succ_lt h

/-- Run the batch `second` from the point at `pb` (`n` entries) and the claims at `yb` (tree
`k`'s at `yb + k / div`): push the starting state, then every layer. The last
`stateSize n nt D D` entries are the leaf claims. -/
@[specialize] def batch (t : T) (second : Bool) (pb yb div : UInt64) : T :=
  let n := nOf H
  let nt := treesOf H second
  let D := dMax H second
  let t1 := pushAll (H := H) t n fun t' j => Ops.get t' (pb + j)
  let t2 := pushAll (H := H) t1 nt fun t' k => Ops.get t' (yb + k / div)
  let t3 := pushAll (H := H) t2 (nt * (n + D)) fun _ _ => zero
  layers (H := H) second n nt D 0 t3

/-- Where tree `k`'s leaf point and claim are in a finished batch whose state starts at `sb`. -/
@[inline] def leafPt (sb n nt D k : UInt64) : UInt64 := sb + (n + D) + nt + k * (n + D)
@[inline] def leafY (sb n D k : UInt64) : UInt64 := sb + (n + D) + k

/-! ## The receiver -/

/-- The columns phase's twist tables, group after group; group `g`'s at `twistPos tb0 n g`. -/
@[inline] def twistPos (tb0 n g : UInt64) : UInt64 := tb0 + sumW g fun g' => lbMax H (grp H g') * (n + 1)

/-- Push `W_c(r2)` of every column, in the order of the columns: the twist tables of every group
(`r1_g` the first `n` coordinates of group `g`'s variable-base leaf point), then `wCols` of every
product. -/
@[specialize] def wAll (t : T) (sb0 n D0 gb kb r2b : UInt64) : T :=
  let gN := gOf H
  let tb0 := Ops.len (H := H) t
  let t1 := loop gN (fun (t' : T) g =>
    twistTab (H := H) t' (leafPt sb0 n (2 * gN) D0 (2 * g)) r2b n (lbMax H (grp H g))) 0 t
  loop gN (fun (t' : T) g =>
    let o := grp H g
    loop (kOf H o) (fun (t'' : T) k =>
      wCols (H := H) t'' gb kb (cOff H g + sumW k (fun k' => lbOf H (prodAt o k'))) (lbOf H (prodAt o k))
        (twistPos (H := H) tb0 n g) n) 0 t') 0 t1

/-- `Σ_c eq(γ, c) ŝ_c^(2^j_c)`, pushed as a running sum: zero, then per product its `frobSum`
and the sum so far. -/
@[specialize] def twistPublic (t : T) (gb kb cb : UInt64) : T :=
  loop (gOf H) (fun (t' : T) g =>
    loop (kOf H (grp H g)) (fun (t'' : T) k =>
      let acc : H := top t''
      let t1 := frobSum (H := H) t'' gb kb (colOf H g k) cb (lbOf H (prodAt (grp H g) k))
      Ops.push t1 (acc ⊞ top t1)) 0 t') 0 (Ops.push t (zero : H))

/-- The weights of run `r` of group `g` at `θ`, pushed (`runA`, `runB`, `runC`). -/
@[specialize] def runWeights (t : T) (sb0 sb1 wcB thB epB : UInt64) (g r : UInt64) : T :=
  let n := nOf H
  let gN := gOf H
  let kN := kTot H
  let o := grp H g
  let kk := kOf H o
  let bits := runBits H o r
  let wN := wordsOf bits
  if r < 2 * kk then
    let k := r / 2
    let p := prodAt o k
    let kg := kOff H g + k
    if r % 2 == 0 then
      runA (H := H) t thB (epB + kg) (leafPt sb1 n kN (dMax H true) kg + n) (depth (laOf H p)) p (laOf H p)
        (lbOf H p) wN
    else runB (H := H) t thB (epB + kN + gN + kg) (wcB + colOf H g k) (lbOf H p) wN
  else
    let j := r - 2 * kk
    runC (H := H) t thB (epB + kN + g) (leafPt sb0 n (2 * gN) (dMax H false) (2 * g + 1) + n) (kcG H o)
      (linAt H o j) (sumW j fun j' => lcOf H (linAt H o j')) (lcOf H (linAt H o j)) wN

/-- Run `r` of group `g`'s part of `Ω~(ρ_w)`, added to the running sum on top of `t`: its
weights at `θ`, then its gather over the group's rows at the run's row point (`r3_k` for an
`a_k`, `r2` for a `b_k`, `r4_g` for a linear run). -/
@[specialize] def gatherRun (sb0 sb1 r2B wcB thB epB rwB : UInt64) (t : T) (g r : UInt64) : T :=
  let n := nOf H
  let m := mOf H
  let gN := gOf H
  let kN := kTot H
  let o := grp H g
  let kk := kOf H o
  let acc : H := top t
  let wN := wordsOf (runBits H o r)
  let wb := Ops.len (H := H) t + (if r < 2 * kk && r % 2 == 0 then laOf H (prodAt o (r / 2))
    else if r < 2 * kk then 0 else lcOf H (linAt H o (r - 2 * kk)))
  let t1 := runWeights (H := H) t sb0 sb1 wcB thB epB g r
  let xb := if r < 2 * kk then
      (if r % 2 == 0 then leafPt sb1 n kN (dMax H true) (kOff H g + r / 2) else r2B)
    else leafPt sb0 n (2 * gN) (dMax H false) (2 * g + 1)
  let off := runOff H o r
  let t2 := if kindOf H o == 0 then
      gatherListed (H := H) t1 rwB m xb n (cntOf H o) (atOf H o) (rowW H o) off wN wb
    else
      gatherStrided (H := H) t1 rwB m (sOf H o) (iOf H o) (hiOf H o) xb n (pOf H o) (atOf H o) (rowW H o) off wN wb
  Ops.push t2 (acc ⊞ top t2)

/-- `Ω~(ρ_w)`, pushed as a running sum over every run of every group. -/
@[specialize] def omegaAt (t : T) (sb0 sb1 r2B wcB thB epB rwB : UInt64) : T :=
  loop (gOf H) (fun (t' : T) g =>
    loop (2 * kOf H (grp H g) + jOf H (grp H g)) (fun (t'' : T) r =>
      gatherRun (H := H) sb0 sb1 r2B wcB thB epB rwB t'' g r) 0 t') 0 (Ops.push t (zero : H))

/-- `Ω_M~(ρ_m)`, pushed: the basis folds, every column's `d` mask word weights, the gather. -/
@[specialize] def omegaMask (t : T) (sb0 thB epB gB rmB : UInt64) : T :=
  let n := nOf H
  let gN := gOf H
  let kN := kTot H
  let lb := lbTot H
  let d := dOf H
  let jM := maxW gN fun g => lbMax H (grp H g)
  let bt := Ops.len (H := H) t
  let t1 := basisTab (H := H) t thB d jM
  let wm := Ops.len (H := H) t1
  let t2 := loop gN (fun (t' : T) g =>
    let o := grp H g
    loop (kOf H o) (fun (t'' : T) k =>
      let i0 := sumW k fun k' => lbOf H (prodAt o k')
      maskCols (H := H) t'' bt d (epB + 2 * kN + gN + g) (epB + 2 * kN + 2 * gN)
        (leafPt sb0 n (2 * gN) (dMax H false) (2 * g) + n) (kbG H o) i0 gB (depth lb) (colOf H g k)
        (lbOf H (prodAt o k))) 0 t') 0 t1
  maskGather (H := H) t2 rmB (depth (d * lb)) wm (d * lb)

/-- The receiver of `IntMulCo::verify_in` (protocol v3). The last `2 + 12 + m + mm` entries
are its result: the segment's value and the mask's, then the segment's point `θ ++ ρ_w` and the
mask's `θ ++ ρ_m`; an evaluation it accepts has no failed `assertZero`. Messages (tags as
`Dsig.Spine.IntMulSound.Plan.chain`): `0` the roots `y0_g`, `10`/`11` the first batch's rounds
and children, `3` the columns `ŝ`, `4` `Q`, `6` the Frobenius rounds, `5` the `Âbar_k` and
`B_k`, `12`/`13` the second batch, `16` the bit rounds, `19` the mask part, `17` the segment
gather's rounds, `18` the segment's value, `20` the mask gather's rounds, `21` the mask's
value. A statement that fails `planOk` fails the evaluation at once. -/
@[specialize] def receive (t : T) : T :=
  if !planOk H then Ops.assertZero t (one : H) else
  let n := nOf H
  let m := mOf H
  let gN := gOf H
  let kN := kTot H
  let lb := lbTot H
  let kb := depth lb
  let mm := depth (dOf H * lb)
  -- 1. the root and the first batch
  let r0B := Ops.len (H := H) t
  let t1 := loop n (fun (t' : T) _ => Ops.draw (H := H) t') 0 t
  let y0B := Ops.len (H := H) t1
  let t2 := Ops.recv (H := H) t1 0 gN
  let t3 := batch (H := H) t2 false r0B y0B 2
  let d0 := dMax H false
  let sb0 := Ops.len (H := H) t3 - stateSize n (2 * gN) d0 d0
  -- 2. the columns and the claims `A_g`
  let csB := Ops.len (H := H) t3
  let t4 := Ops.recv (H := H) t3 3 lb
  let vaB := Ops.len (H := H) t4
  let t5 := loop gN (fun (t' : T) g =>
    let o := grp H g
    let t'' := colFold (H := H) t' (leafPt sb0 n (2 * gN) d0 (2 * g) + n) (kbG H o) (csB + cOff H g) (lbG H o)
    Ops.push t'' (((Ops.get t'' (leafY sb0 n d0 (2 * g)) : H) ⊞ one) ⊞ top t'')) 0 t4
  -- 3. `γ`, `Q`, the Frobenius sum-check and its final check
  let gB := Ops.len (H := H) t5
  let t6 := loop kb (fun (t' : T) _ => Ops.draw (H := H) t') 0 t5
  let qB := Ops.len (H := H) t6
  let t7 := Ops.recv (H := H) t6 4 1
  let t8 := twistPublic (H := H) t7 gB kb csB
  let frB := Ops.len (H := H) t8
  let t9 := cubicRounds (H := H) t8 (top t8 ⊞ Ops.get t8 qB) n 6
  let r2B := Ops.len (H := H) t9
  let t10 := pointOf (H := H) t9 frB 5 n
  let fiB := Ops.len (H := H) t10
  let t11 := Ops.recv (H := H) t10 5 (2 * kN)
  let tb0 := Ops.len (H := H) t11
  let t12 := wAll (H := H) t11 sb0 n d0 gB kb r2B
  let wcB := twistPos (H := H) tb0 n gN
  let wSum : H := sum lb fun c => Ops.get t12 (wcB + c)
  let abSum : H := sum kN fun k =>
    Ops.get t12 (fiB + kN + k) ⊠ (Ops.get t12 (fiB + k) ⊞ one)
  let t13 := Ops.assertZero t12 ((Ops.get t12 (r2B - 1) : H) ⊟ (wSum ⊞ abSum))
  -- 4. the second batch, from `r2` and the sent `Âbar_k`
  let t14 := batch (H := H) t13 true r2B fiB 1
  let d1 := dMax H true
  let sb1 := Ops.len (H := H) t14 - stateSize n kN d1 d1
  -- 5. the bit batching
  let ng := 2 * kN + 2 * gN + 1
  let etaH := Ops.len (H := H) t14
  let t15 := Ops.draw (H := H) t14
  let epB := Ops.len (H := H) t15
  let t16 := pushAll (H := H) t15 ng fun t' q => if q == 0 then one else Ops.get t' etaH ⊠ Ops.get t' (epB + q - 1)
  let target : H := sum ng fun q =>
    Ops.get t16 (epB + q) ⊠
      (if q < kN then Ops.get t16 (leafY sb1 n d1 q) ⊞ one
       else if q < kN + gN then Ops.get t16 (leafY sb0 n d0 (2 * (q - kN) + 1)) ⊞ one
       else if q < 2 * kN + gN then Ops.get t16 (fiB + kN + (q - kN - gN))
       else if q < 2 * kN + 2 * gN then Ops.get t16 (vaB + 2 * (q - 2 * kN - gN) + 1)
       else Ops.get t16 qB)
  let bitB := Ops.len (H := H) t16
  let t17 := quadRounds (H := H) t16 target 6 16
  let thB := Ops.len (H := H) t17
  let t18 := pointOf (H := H) t17 bitB 4 6
  let fH := thB - 1
  -- 6. the split and the segment's gather
  let fmB := Ops.len (H := H) t18
  let t19 := Ops.recv (H := H) t18 19 1
  let grB := Ops.len (H := H) t19
  let t20 := quadRounds (H := H) t19 ((Ops.get t19 fH : H) ⊟ Ops.get t19 fmB) m 17
  let rwB := Ops.len (H := H) t20
  let t21 := pointOf (H := H) t20 grB 4 m
  let svB := Ops.len (H := H) t21
  let t22 := Ops.recv (H := H) t21 18 1
  let t23 := omegaAt (H := H) t22 sb0 sb1 r2B wcB thB epB rwB
  let t24 := Ops.assertZero t23 ((Ops.get t23 (rwB - 1) : H) ⊟ top t23 ⊠ Ops.get t23 svB)
  -- 7. the mask's gather
  let mrB := Ops.len (H := H) t24
  let t25 := quadRounds (H := H) t24 (Ops.get t24 fmB : H) mm 20
  let rmB := Ops.len (H := H) t25
  let t26 := pointOf (H := H) t25 mrB 4 mm
  let mvB := Ops.len (H := H) t26
  let t27 := Ops.recv (H := H) t26 21 1
  let t28 := omegaMask (H := H) t27 sb0 thB epB gB rmB
  let t29 := Ops.assertZero t28 ((Ops.get t28 (rmB - 1) : H) ⊟ top t28 ⊠ Ops.get t28 mvB)
  -- the result
  let t30 := Ops.push t29 (Ops.get t29 svB : H)
  let t31 := Ops.push t30 (Ops.get t30 mvB : H)
  let t32 := pushAll (H := H) t31 (6 + m) fun t' q => if q < 6 then Ops.get t' (thB + q) else Ops.get t' (rwB + (q - 6))
  pushAll (H := H) t32 (6 + mm) fun t' q => if q < 6 then Ops.get t' (thB + q) else Ops.get t' (rmB + (q - 6))

end dyn

/-! ## Exports -/

@[export im_eq_pts] def eqPtsC (cx t xb yb n : UInt64) : UInt64 :=
  eqPts (H := Hd cx) (T := Tk cx) t xb yb n

@[export im_col_fold] def colFoldC (cx t rb kv cb len : UInt64) : UInt64 :=
  colFold (H := Hd cx) (T := Tk cx) t rb kv cb len

@[export im_frob_sum] def frobSumC (cx t gb kb c0 cb lb : UInt64) : UInt64 :=
  frobSum (H := Hd cx) (T := Tk cx) t gb kb c0 cb lb

@[export im_twist_tab] def twistTabC (cx t r1b r2b n J : UInt64) : UInt64 :=
  twistTab (H := Hd cx) (T := Tk cx) t r1b r2b n J

@[export im_w_cols] def wColsC (cx t gb kb c0 lb tb n : UInt64) : UInt64 :=
  wCols (H := Hd cx) (T := Tk cx) t gb kb c0 lb tb n

@[export im_run_a] def runAC (cx t th eb rb ka wo la lb W : UInt64) : UInt64 :=
  runA (H := Hd cx) (T := Tk cx) t th eb rb ka wo la lb W

@[export im_run_b] def runBC (cx t th eb wb lb W : UInt64) : UInt64 :=
  runB (H := Hd cx) (T := Tk cx) t th eb wb lb W

@[export im_run_c] def runCC (cx t th eb rb kc wo leaf lc W : UInt64) : UInt64 :=
  runC (H := Hd cx) (T := Tk cx) t th eb rb kc wo leaf lc W

@[export im_basis_tab] def basisTabC (cx t th d J : UInt64) : UInt64 :=
  basisTab (H := Hd cx) (T := Tk cx) t th d J

@[export im_mask_cols] def maskColsC (cx t bt d eA eC rb kv i0 gb kb c0 lb : UInt64) : UInt64 :=
  maskCols (H := Hd cx) (T := Tk cx) t bt d eA eC rb kv i0 gb kb c0 lb

@[export im_gather_listed] def gatherListedC (cx t rw m xb nr count rat stride off W wb : UInt64) : UInt64 :=
  gatherListed (H := Hd cx) (T := Tk cx) t rw m xb nr count rat stride off W wb

@[export im_gather_strided] def gatherStridedC (cx t rw m s i hi xb nr P tat rowW off W wb : UInt64) : UInt64 :=
  gatherStrided (H := Hd cx) (T := Tk cx) t rw m s i hi xb nr P tat rowW off W wb

@[export im_mask_gather] def maskGatherC (cx t rm mm wm cnt : UInt64) : UInt64 :=
  maskGather (H := Hd cx) (T := Tk cx) t rm mm wm cnt

/-- The receiver for the evaluation `cx`: the token after it (`receive`). -/
@[export im_receive] def receiveC (cx t : UInt64) : UInt64 := receive (H := Hd cx) (T := Tk cx) t

/-- `planOk` of the statement of the evaluation `cx`. -/
@[export im_plan_ok] def planOkC (cx : UInt64) : Bool := planOk (Hd cx)

end Dsig.Verifier.IntMulC
