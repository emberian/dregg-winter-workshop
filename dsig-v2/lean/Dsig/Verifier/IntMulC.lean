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

* `mul`, `add`, `sub`, `zero`, `one`: the field `GF(2^320)`.
* `isZero h`: true only if `h` is zero (it may answer false for a zero, and does for a value
  the receiver does not see in the clear).
* `frob h j`: `h^(2^j)`, `j` squarings (`intmul::frobenius`). Only public values are squared.
* `gpow o`: `g^u` for the generator `g` of order `2^320 - 1` and the weight `u` whose five
  little-endian 64-bit limbs are the statement's words `o .. o + 4` (`intmul::pow_weight`).
* `basis t j`: `basis(t)^(2^j)`, `basis(t)` the field element with only bit `t` set
  (`intmul::basis_frobenius`), for `t, j < 320`.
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
* `basisTab t th J`: for `j < J` and `u < 5`, `Σ_{j' < 64} eq(θ, j') basis(64 u + j')^(2^j)`.
* `maskCols t bt eA eC rb kv i0 gb kb c0 lb`: the five mask word weights of each column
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

/-- The basis folds, pushed: for `j < J` and `u < 5`, entry `tb + 5 j + u` is
`Σ_{j' < 64} eq(θ, j') basis(64 u + j')^(2^j)`. -/
@[specialize] def basisTab (t : T) (th J : UInt64) : T :=
  loop J (fun (t' : T) j =>
    pushAll (H := H) t' 5 fun t'' u => sum 64 fun j' => Ops.eqIdx t'' th 6 j' ⊠ Ops.basis (64 * u + j') j) 0 t

/-- The mask word weights of the columns `c0 + i`, `i < lb`, of one product, pushed five per
column: word `u` of column `c0 + i` is `a_i bt(0, u) + c_i bt(lb - 1 - i, u)` with
`a_i = η_A eq(ρ_v, i0 + i)` and `c_i = η_C eq(γ, c0 + i)`, `bt` the basis folds at `bt`, `η_A`
and `η_C` the entries `eA` and `eC`. -/
@[specialize] def maskCols (t : T) (bt eA eC rb kv i0 gb kb c0 lb : UInt64) : T :=
  loop lb (fun (t' : T) i =>
    pushAll (H := H) t' 5 fun t'' u =>
      (Ops.get t'' eA ⊠ Ops.eqIdx t'' rb kv (i0 + i)) ⊠ Ops.get t'' (bt + u)
        ⊞ (Ops.get t'' eC ⊠ Ops.eqIdx t'' gb kb (c0 + i)) ⊠ Ops.get t'' (bt + 5 * (lb - 1 - i) + u)) 0 t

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

@[export im_basis_tab] def basisTabC (cx t th J : UInt64) : UInt64 :=
  basisTab (H := Hd cx) (T := Tk cx) t th J

@[export im_mask_cols] def maskColsC (cx t bt eA eC rb kv i0 gb kb c0 lb : UInt64) : UInt64 :=
  maskCols (H := Hd cx) (T := Tk cx) t bt eA eC rb kv i0 gb kb c0 lb

@[export im_gather_listed] def gatherListedC (cx t rw m xb nr count rat stride off W wb : UInt64) : UInt64 :=
  gatherListed (H := Hd cx) (T := Tk cx) t rw m xb nr count rat stride off W wb

@[export im_gather_strided] def gatherStridedC (cx t rw m s i hi xb nr P tat rowW off W wb : UInt64) : UInt64 :=
  gatherStrided (H := Hd cx) (T := Tk cx) t rw m s i hi xb nr P tat rowW off W wb

@[export im_mask_gather] def maskGatherC (cx t rm mm wm cnt : UInt64) : UInt64 :=
  maskGather (H := Hd cx) (T := Tk cx) t rm mm wm cnt

end Dsig.Verifier.IntMulC
