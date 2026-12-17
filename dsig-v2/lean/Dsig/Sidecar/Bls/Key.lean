import Dsig.Sidecar.Bits
import Dsig.Sidecar.Expr
import Dsig.Bls12381.SmulChain
import Dsig.Bls12381.Roots
import Dsig.Bls12381.Pairing

/-!
# `Dsig.Sidecar.Bls.Key` — one BLS12-381 public key, checked and added to a running sum

`circuit` is one copy of the key circuit of the BLS aggregate proof, over BLS12-381's own base
field `p` for the prime-field sidecar prover. A batch of `n` keys is `n` stacked copies
(`stack n circuit circuit.lgStride`), copy `c`'s running sum in equal to copy `c - 1`'s out. One
copy takes one 48-byte ZCash-compressed key and establishes:

* the key, read as the 384-bit big-endian integer `N` (public, bit `t` at slot `1 + t`), has the
  compression flag (bit 383) set and the infinity flag (bit 382) clear; its low 381 bits are
  `x < p`;
* a committed `y` with `y² = x³ + 4` whose ZCash sign is bit 381 (`s`): the prover commits the
  bits of `t ≤ (p - 1) / 2` and `y = t - 2 s t`, so `y = t` or `y = -t`, and `t ≠ 0` because
  `y ≠ 0` (the first doubling's inverse witness);
* `[r] P = O` for `P = (x, y)`, by double-and-add from the top bit of `r` (`smul_eq_foldl`): 254
  doublings and 132 chord additions with committed slopes and inverse witnesses
  (`tangent_eq`, `chord_eq`), and the last addition `[r - 1] P + P` with equal `x` and opposite
  `y` (`cancel_eq`);
* the running sum `(f, X, Y)`, read as `rep f X Y = (if f = 1 then O else (X, Y))`: the sum in
  plus `P` is computed in all four cases of `Pt.add` (the sum in is `O`; chord; tangent when the
  sum in is `P`; `O` when it is `-P`), chosen by committed one-hot case bits (`f_in`, chord,
  tangent, cancel); the sum out is that sum when the public inclusion bit `b` is one and the sum
  in when it is zero, each output equation multiplied by `b` or `1 - b`.

Every check is a zero check over the committed input (`Dsig.Sidecar.Expr`), of degree at most
two, so the compiled circuit has one layer.

`keyCopy_sound`: on every input on which `circuit` holds, the key bits decode (`decodeG1`) to a
point `P ≠ O` of `G1`, and the running sum out is the running sum in, plus `P` when the
inclusion bit is one (`gated`). `keyBatch_sound`: for `n ≥ 1` stacked copies with every copy's
one pinned, copy 0's sum in pinned to `(1, 0, 0)` and each copy's sum in equal to the previous
copy's sum out, every key decodes to a point of `G1` other than `O`, and the keys of the copies
whose inclusion bit is one decode, in order, to `pks` with `aggregate pks` the last copy's sum
out: the hypotheses `keys.mapM decodeG1 = some pks` and `∀ P ∈ pks, P ≠ O ∧ InG1 P` of
`Dsig.Bls12381.blsVerify_of_witness`, and `aggregate pks` in the last copy's `chainOuts` slots.

## Input slots (one key)

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 381` | `x`: bits `0 .. 380` of `N`, bit `t` at `1 + t` |
| `382`, `383`, `384` | bits 381 (sign `s`), 382 (infinity), 383 (compression) of `N` |
| `385` | the inclusion bit `b` |
| `386 .. 388` | the running sum in `(f, X, Y)` (`chainIns`) |
| `389 .. 391` | the running sum out (`chainOuts`) |
| `392 .. 395` | `x`, `x²`, `y`, `t` as field elements |
| `396 .. 406` | the sum step: chord, tangent and cancel bits, denominator, numerator, slope, inverse, `x3`, `y3`, the sum `(u_X, u_Y)` before gating |
| `407 .. 786` | the bits of `t` |
| `787 .. 1169` | `x < p`: the bits of `p - 1 - x`, two carries |
| `1170 .. 1551` | `t < (p + 1) / 2`: the bits of `(p - 1) / 2 - t`, two carries |
| `1552 + 8 j ..` | step `j < 254` of `[r] P`: slope, inverse, `x`, `y` of the doubling, then of the addition (`inSize = 3584`) |

`pubBits` are slots `1 .. 385` (`N`, then `b`); `linkRange` is empty (no binary-side link).
-/

namespace Dsig.Sidecar.Bls.Key

open Dsig.Bls12381 Dsig.Sidecar Lean.Grind
open Dsig.Sha256 (beBytes beNat)

set_option autoImplicit false
set_option exponentiation.threshold 512

abbrev G := Gadget p

/-! ## Layout -/

def slots (base n : Nat) : List Nat := (List.range n).map (base + ·)

/-- Bits `0 .. 380` of `N`: the coordinate `x`. -/
def xBits : List Nat := slots 1 381
def sgn : Nat := 382
def infF : Nat := 383
def cmpF : Nat := 384
/-- The key's bits: `N`, least significant first. -/
def keySlots : List Nat := xBits ++ [sgn, infF, cmpF]
/-- The inclusion bit: whether the key enters the running sum. -/
def incl : Nat := 385
/-- The public bits: `N`, then the inclusion bit. -/
def pubSlots : List Nat := keySlots ++ [incl]

def fIn : Nat := 386
def xIn : Nat := 387
def yIn : Nat := 388
def fOut : Nat := 389
def xOut : Nat := 390
def yOut : Nat := 391
/-- The running sum in, `(f, X, Y)`. -/
def chainIns : List Nat := [fIn, xIn, yIn]
/-- The running sum out, `(f, X, Y)`. -/
def chainOuts : List Nat := [fOut, xOut, yOut]

def xS : Nat := 392
def xxS : Nat := 393
def yS : Nat := 394
def tS : Nat := 395
def cCh : Nat := 396
def cTg : Nat := 397
def cCn : Nat := 398
def dS : Nat := 399
def nS : Nat := 400
def lS : Nat := 401
def iS : Nat := 402
def x3S : Nat := 403
def y3S : Nat := 404
def uX : Nat := 405
def uY : Nat := 406
def tBits : List Nat := slots 407 380
def ltX : LtWit := ⟨787, 381⟩
def ltT : LtWit := ⟨1170, 380⟩

/-- The steps of double-and-add below the top bit of `r` (`r.log2`). -/
def nSteps : Nat := 254
def stepBase (j : Nat) : Nat := 1552 + 8 * j
def inSize : Nat := 1552 + 8 * nSteps

/-- Bit `j` of `r` below its top bit, most significant first. -/
def rb (j : Nat) : Bool := r.testBit (nSteps - 1 - j)

/-- The slots of the point after `m` steps. -/
def ptX : Nat → Nat
  | 0 => xS
  | j + 1 => if rb j then stepBase j + 6 else stepBase j + 2
def ptY : Nat → Nat
  | 0 => yS
  | j + 1 => if rb j then stepBase j + 7 else stepBase j + 3

/-! ## Residuals -/

def v (s : Nat) : Ex := .var s

/-- Doubling at step `j`: slope `l`, inverse `i` of `2 y`, result `(x3, y3)`. -/
def dblRes (j : Nat) : List Ex :=
  let xq := v (ptX j)
  let yq := v (ptY j)
  let b := stepBase j
  [(yq + yq) * v (b + 1) - 1, v b * (yq + yq) - 3 * (xq * xq),
    v (b + 2) - (v b * v b - xq - xq), v (b + 3) - (v b * (xq - v (b + 2)) - yq)]

/-- Adding `P` to step `j`'s doubling: slope, inverse of `x - x_D`, result. -/
def addRes (j : Nat) : List Ex :=
  let xd := v (stepBase j + 2)
  let yd := v (stepBase j + 3)
  let b := stepBase j + 4
  [(v xS - xd) * v (b + 1) - 1, v b * (v xS - xd) - (v yS - yd),
    v (b + 2) - (v b * v b - xd - v xS), v (b + 3) - (v b * (xd - v (b + 2)) - yd)]

/-- The last step's doubling is `-P`. -/
def cancelRes : List Ex := [v (stepBase (nSteps - 1) + 2) - v xS, v (stepBase (nSteps - 1) + 3) + v yS]

/-- `x² `, the curve, and `y = t - 2 s t`. -/
def decodeRes : List Ex :=
  [v xxS - v xS * v xS, v yS * v yS - v xxS * v xS - 4, v yS - v tS + 2 * (v sgn * v tS)]

/-- The running sum: one-hot cases (`f_in`, chord, tangent, cancel), the shared slope, the sum
`U = (c_cancel, u_X, u_Y)` of the sum in and `P`, and the sum out: `U` when the key is included,
the sum in when not. -/
def sumRes : List Ex :=
  let x := v xS
  let y := v yS
  let X := v xIn
  let Y := v yIn
  let b := v incl
  [v fIn + v cCh + v cTg + v cCn - 1,
    v dS - v cCh * (x - X) - v cTg * (y + y),
    v nS - v cCh * (y - Y) - v cTg * (3 * v xxS),
    v lS * v dS - v nS,
    v dS * v iS - v cCh - v cTg,
    v x3S - (v lS * v lS - X - x),
    v y3S - (v lS * (X - v x3S) - Y),
    v cTg * (X - x), v cTg * (Y - y),
    v cCn * (X - x), v cCn * (Y + y),
    v uX - v fIn * x - v cCh * v x3S - v cTg * v x3S,
    v uY - v fIn * y - v cCh * v y3S - v cTg * v y3S,
    v fOut - b * v cCn - v fIn + b * v fIn,
    v xOut - b * v uX - X + b * X,
    v yOut - b * v uY - Y + b * Y]

/-! ## Gadgets -/

/-- Every committed bit. -/
def bitSlots : List Nat :=
  pubSlots ++ [fIn, fOut, cCh, cTg, cCn] ++ tBits ++ ltX.zs ++ ltX.carries ++ ltT.zs ++ ltT.carries

/-- Compression flag one, infinity flag zero. -/
def flagGs : List G := [.lin [(cmpF, 1), (0, -1)], .lin [(infF, 1)]]

def packGs : List G := [pack xBits xS, pack tBits tS]

def ltGs : List G := ltGadgets xBits ltX p ++ ltGadgets tBits ltT ((p + 1) / 2)

def stepGs : List G := (List.range nSteps).flatMap fun j =>
  zeroGadget (dblRes j) :: (if rb j && j + 1 < nSteps then [zeroGadget (addRes j)] else [])

def gadgets : List G :=
  bitSlots.map Gadget.bool ++ flagGs ++ packGs ++ ltGs ++ [zeroGadget decodeRes, zeroGadget sumRes] ++
    stepGs ++ [zeroGadget cancelRes]

/-- No selections. -/
def noBit (_ _ : Nat) : Nat := 0

/-- **The key copy circuit.** -/
def circuit : QCircuit p := compile noBit gadgets inSize (0, 0) pubSlots

/-! ## Reading a copy -/

/-- A running sum `(f, X, Y)`: the identity when `f = 1`. -/
def rep (f X Y : Fp) : Pt Fp := if f = 1 then .inf else .aff X Y

def chainIn (input : Nat → Fp) : Pt Fp := rep (input fIn) (input xIn) (input yIn)
def chainOut (input : Nat → Fp) : Pt Fp := rep (input fOut) (input xOut) (input yOut)

/-- The 48 key bytes the public bits hold. -/
def keyBytes (input : Nat → Fp) : List UInt8 := beBytes 48 (bitsVal input keySlots)

/-! ## Soundness -/

section Sound

variable {input : Nat → Fp}

theorem ev_v (s : Nat) : Ex.ev input (v s) = input s := rfl
theorem ev_two : Ex.ev input (2 : Ex) = 2 := rfl
theorem ev_three : Ex.ev input (3 : Ex) = 3 := rfl
theorem ev_four : Ex.ev input (4 : Ex) = 4 := rfl

/-- The residuals of a gadget vanish. -/
theorem res {es : List Ex} (hg : (zeroGadget es : G).Sem noBit input) {e : Ex} (he : e ∈ es) :
    Ex.ev input e = 0 :=
  zeroGadget_sound hg e he

theorem dbl_step {j : Nat} (hg : (zeroGadget (dblRes j) : G).Sem noBit input) :
    Pt.add (.aff (input (ptX j)) (input (ptY j))) (.aff (input (ptX j)) (input (ptY j))) =
      .aff (input (stepBase j + 2)) (input (stepBase j + 3)) := by
  have h1 := res hg (List.mem_cons_self ..)
  have h2 := res hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, Ex.ev_one, ev_v, ev_three] at h1 h2 h3 h4
  exact Pt.tangent_eq Fp.invLaw (i := input (stepBase j + 1)) (l := input (stepBase j))
    (by grind) (by grind) (by grind) (by grind)

theorem add_step {j : Nat} (hg : (zeroGadget (addRes j) : G).Sem noBit input) :
    Pt.add (.aff (input (stepBase j + 2)) (input (stepBase j + 3))) (.aff (input xS) (input yS)) =
      .aff (input (stepBase j + 6)) (input (stepBase j + 7)) := by
  have h1 := res hg (List.mem_cons_self ..)
  have h2 := res hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  simp only [Ex.ev_sub, Ex.ev_mul, Ex.ev_one, ev_v] at h1 h2 h3 h4
  exact Pt.chord_eq Fp.invLaw (i := input (stepBase j + 4 + 1)) (l := input (stepBase j + 4))
    (by grind) (by grind) (by grind) (by grind)

/-- The points after each step of the chain are the double-and-add prefixes. -/
theorem chain_prefix (hd : ∀ j, j < nSteps → (zeroGadget (dblRes j) : G).Sem noBit input)
    (ha : ∀ j, j + 1 < nSteps → rb j = true → (zeroGadget (addRes j) : G).Sem noBit input) :
    ∀ m, m < nSteps → ((List.range m).map rb).foldl (Pt.dblAdd (.aff (input xS) (input yS)))
      (.aff (input xS) (input yS)) = .aff (input (ptX m)) (input (ptY m))
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      chain_prefix hd ha m (by omega), List.foldl_cons, List.foldl_nil, Pt.dblAdd]
    dsimp only
    rw [dbl_step (hd m (by omega))]
    cases hb : rb m
    · simp [ptX, ptY, hb]
    · simp only [ite_true, ptX, ptY, hb]
      exact add_step (ha m hm hb)

theorem log2_r : r.log2 = nSteps :=
  (Nat.log2_eq_iff (by decide)).2 ⟨by decide, by decide⟩

theorem rb_last : rb (nSteps - 1) = true := by decide

/-- **`[r] P = O`** from the chain's checks. -/
theorem smul_r (hd : ∀ j, j < nSteps → (zeroGadget (dblRes j) : G).Sem noBit input)
    (ha : ∀ j, j + 1 < nSteps → rb j = true → (zeroGadget (addRes j) : G).Sem noBit input)
    (hc : (zeroGadget cancelRes : G).Sem noBit input) :
    Pt.smul r (.aff (input xS) (input yS)) = .inf := by
  rw [Pt.smul_eq_foldl _ (by decide), log2_r]
  have hm : (Pt.msbBits r nSteps) = (List.range (nSteps - 1)).map rb ++ [rb (nSteps - 1)] := by
    rw [show Pt.msbBits r nSteps = (List.range (253 + 1)).map rb from rfl, List.range_succ,
      List.map_append, List.map_singleton]
    rfl
  rw [hm, List.foldl_append, chain_prefix hd ha (nSteps - 1) (by decide), List.foldl_cons,
    List.foldl_nil, rb_last, Pt.dblAdd]
  dsimp only
  rw [dbl_step (hd (nSteps - 1) (by decide))]
  simp only [↓reduceIte]
  have h1 := res hc (List.mem_cons_self ..)
  have h2 := res hc (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Ex.ev_add, Ex.ev_sub, ev_v] at h1 h2
  exact Pt.cancel_eq (by grind) (by grind)

/-- The four cases of the running sum. -/
theorem onehot {a b c d : Fp} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (h : a + b + c + d - 1 = 0) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> revert h <;> decide

theorem rep_zero (X Y : Fp) : rep 0 X Y = .aff X Y := by
  unfold rep; simp only [show ¬ ((0 : Fp) = 1) by decide, ↓reduceIte]
theorem rep_one (X Y : Fp) : rep 1 X Y = .inf := by simp [rep]

/-! ### The four cases of the running sum -/

section Cases

variable {fI cC cT cN x y X Y xx d n l i x3 y3 ux uy : Fp}

theorem case_inf (hf : fI = 1) (hc : cC = 0) (ht : cT = 0) (hn : cN = 0)
    (e12 : ux - fI * x - cC * x3 - cT * x3 = 0) (e13 : uy - fI * y - cC * y3 - cT * y3 = 0) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hc ht hn
  rw [rep_one, rep_zero, Pt.inf_add]
  congr 1 <;> grind

theorem case_chord (hf : fI = 0) (hc : cC = 1) (ht : cT = 0) (hn : cN = 0)
    (e2 : d - cC * (x - X) - cT * (y + y) = 0) (e3 : n - cC * (y - Y) - cT * (3 * xx) = 0)
    (e4 : l * d - n = 0) (e5 : d * i - cC - cT = 0) (e6 : x3 - (l * l - X - x) = 0)
    (e7 : y3 - (l * (X - x3) - Y) = 0)
    (e12 : ux - fI * x - cC * x3 - cT * x3 = 0) (e13 : uy - fI * y - cC * y3 - cT * y3 = 0) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hc ht hn
  have hd : d = x - X := by grind
  have hn : n = y - Y := by grind
  have hx : ux = x3 := by grind
  have hy : uy = y3 := by grind
  subst hd hn hx hy
  rw [rep_zero, rep_zero, Pt.chord_eq Fp.invLaw (i := i) (l := l) (x3 := ux) (y3 := uy)
    (by grind) (by grind) (by grind) (by grind)]

theorem case_tangent (hf : fI = 0) (hc : cC = 0) (ht : cT = 1) (hn : cN = 0)
    (e2 : d - cC * (x - X) - cT * (y + y) = 0) (e3 : n - cC * (y - Y) - cT * (3 * xx) = 0)
    (e4 : l * d - n = 0) (e5 : d * i - cC - cT = 0) (e6 : x3 - (l * l - X - x) = 0)
    (e7 : y3 - (l * (X - x3) - Y) = 0) (e8 : cT * (X - x) = 0) (e9 : cT * (Y - y) = 0)
    (e12 : ux - fI * x - cC * x3 - cT * x3 = 0) (e13 : uy - fI * y - cC * y3 - cT * y3 = 0)
    (hxx : xx = x * x) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hc ht hn hxx
  have hX : X = x := by grind
  have hY : Y = y := by grind
  subst hX hY
  have hd : d = Y + Y := by grind
  have hn : n = 3 * (X * X) := by grind
  have hx : ux = x3 := by grind
  have hy : uy = y3 := by grind
  subst hd hn hx hy
  rw [rep_zero, rep_zero, Pt.tangent_eq Fp.invLaw (i := i) (l := l) (x3 := ux) (y3 := uy)
    (by grind) (by grind) (by grind) (by grind)]

theorem case_cancel (hf : fI = 0) (hn : cN = 1) (e10 : cN * (X - x) = 0) (e11 : cN * (Y + y) = 0) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hn
  rw [rep_one, rep_zero, Pt.cancel_eq (by grind) (by grind)]

end Cases

/-- The value of a running sum out: the sum in plus `P` when the inclusion bit is one, the sum in
when it is zero. -/
def gated (b : Fp) (A P : Pt Fp) : Pt Fp := if b = 1 then Pt.add A P else A

/-- **The running sum** goes out as it came in, plus `(x, y)` when the key is included. -/
theorem sum_step (hbits : ∀ s ∈ [incl, fIn, cCh, cTg, cCn], input s = 0 ∨ input s = 1)
    (hg : (zeroGadget sumRes : G).Sem noBit input) (hxx : input xxS = input xS * input xS) :
    chainOut input = gated (input incl) (chainIn input) (.aff (input xS) (input yS)) := by
  have z := zeroGadget_sound hg
  simp only [sumRes, List.forall_mem_cons] at z
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, o1, o2, o3⟩ := z
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, Ex.ev_one, ev_v, ev_three] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 o1 o2 o3
  -- `U = (c_cancel, u_X, u_Y)` is the sum in plus `P`
  have hU : rep (input cCn) (input uX) (input uY) =
      Pt.add (chainIn input) (.aff (input xS) (input yS)) := by
    rcases onehot (hbits fIn (by simp)) (hbits cCh (by simp)) (hbits cTg (by simp)) (hbits cCn (by simp))
      e1 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact case_inf a b c d e12 e13
    · exact case_chord a b c d e2 e3 e4 e5 e6 e7 e12 e13
    · exact case_tangent a b c d e2 e3 e4 e5 e6 e7 e8 e9 e12 e13 hxx
    · exact case_cancel a d e10 e11
  rcases hbits incl (by simp) with hb | hb <;> rw [hb] at o1 o2 o3
  · have f : input fOut = input fIn := by grind
    have x : input xOut = input xIn := by grind
    have y : input yOut = input yIn := by grind
    simp only [gated, hb, chainOut, chainIn, f, x, y]
    simp only [show ¬ ((0 : Fp) = 1) by decide, ↓reduceIte]
  · have f : input fOut = input cCn := by grind
    have x : input xOut = input uX := by grind
    have y : input yOut = input uY := by grind
    simp only [gated, hb, chainOut, f, x, y, ite_true]
    exact hU

/-! ### The circuit -/

theorem mem_bool {s : Nat} (h : s ∈ bitSlots) : Gadget.bool s ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (List.mem_map_of_mem h))))))
theorem mem_flag {g : G} (h : g ∈ flagGs) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem mem_pack {g : G} (h : g ∈ packGs) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem mem_lt {g : G} (h : g ∈ ltGs) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem mem_decode : (zeroGadget decodeRes : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inr (List.mem_cons_self ..)))
theorem mem_sum : (zeroGadget sumRes : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
theorem mem_dbl {j : Nat} (hj : j < nSteps) : (zeroGadget (dblRes j) : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_self ..⟩))
theorem mem_add {j : Nat} (hj : j + 1 < nSteps) (hb : rb j = true) : (zeroGadget (addRes j) : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]
  refine Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), List.mem_cons_of_mem _ ?_⟩))
  simp [hb, hj]
theorem mem_cancel : (zeroGadget cancelRes : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inr (List.mem_singleton_self _)

theorem one_val : (1 : Fp).val = 1 := by decide

theorem val_le_one {x : Fp} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with rfl | rfl
  · simp
  · simp [one_val]

theorem y_ne_zero {y i : Fp} (h : (y + y) * i - 1 = 0) : y ≠ 0 := by
  have h1 : (y + y) * i = 1 := by grind
  intro hy
  rw [hy, Fin.add_zero, Fin.zero_mul] at h1
  exact absurd h1 (by decide)

theorem xBits_length : xBits.length = 381 := by simp [xBits, slots]

/-- What one copy establishes, in the terms of `decodeG1`'s hypotheses: the key bits `N` read
as an integer have the compression flag set and the infinity flag clear, their low 381 bits are
`x`, `y² = x³ + 4` and `y`'s sign is bit 381; `[r] (x, y) = O`; the running sum out is the sum in,
plus `(x, y)` when the inclusion bit (a bit) is one. -/
theorem copy_facts (h : circuit.Holds input) :
    bitsVal input keySlots < 2 ^ 384 ∧ (bitsVal input keySlots).testBit 383 = true ∧
      (bitsVal input keySlots).testBit 382 = false ∧
      bitsVal input keySlots % 2 ^ 381 = (input xS).val ∧
      input yS * input yS = input xS * input xS * input xS + b1 ∧
      Fp.lexLarge (input yS) = (bitsVal input keySlots).testBit 381 ∧
      Pt.smul r (.aff (input xS) (input yS)) = .inf ∧
      (input incl = 0 ∨ input incl = 1) ∧
      chainOut input = gated (input incl) (chainIn input) (.aff (input xS) (input yS)) := by
  have mem : ∀ g, g ∈ gadgets → g.Sem noBit input := compile_sound noBit gadgets inSize _ _ input h
  have h0 : input 0 = 1 := h.1
  have hbF : ∀ s ∈ bitSlots, input s = 0 ∨ input s = 1 := fun s hm =>
    Dsig.Sidecar.Prime.fin_idem p_prime (mem (.bool s) (mem_bool hm))
  have hbits : Bits input bitSlots := fun s hm => val_le_one (hbF s hm)
  have hq : 2 ^ 130 < p := by decide
  -- the bit lists
  have bX : Bits input xBits := hbits.mono fun x hx => by simp [bitSlots, pubSlots, keySlots, hx]
  have bT : Bits input tBits := hbits.mono fun x hx => by simp [bitSlots, hx]
  have bK : Bits input keySlots := hbits.mono fun x hx => by simp [bitSlots, pubSlots, hx]
  have zXs : Bits input ltX.zs := hbits.mono fun x hx => by simp [bitSlots, hx]
  have zXc : Bits input ltX.carries := hbits.mono fun x hx => by simp [bitSlots, hx]
  have zTs : Bits input ltT.zs := hbits.mono fun x hx => by simp [bitSlots, hx]
  have zTc : Bits input ltT.carries := hbits.mono fun x hx => by simp [bitSlots, hx]
  -- `x < p`, `t < (p + 1) / 2`
  have lX := lt_sound (bits := xBits) (z := ltX) (c := p) hq h0 bX zXs zXc
    (by simp [xBits, slots, LtWit.nch, ltX]) (by decide) (by decide)
    (fun g hg => mem g (mem_lt (List.mem_append_left _ hg)))
  have lT := lt_sound (bits := tBits) (z := ltT) (c := (p + 1) / 2) hq h0 bT zTs zTc
    (by simp [tBits, slots, LtWit.nch, ltT]) (by decide) (by decide)
    (fun g hg => mem g (mem_lt (List.mem_append_right _ hg)))
  have pX := pack_sound (mem _ (mem_pack (List.mem_cons_self ..)) : (pack (q := p) xBits xS).Sem noBit input)
  have pT := pack_sound (mem _ (mem_pack (List.mem_cons_of_mem _ (List.mem_cons_self ..))) :
    (pack (q := p) tBits tS).Sem noBit input)
  have hp2 : (p + 1) / 2 < p := by decide
  have vX : (input xS).val = bitsVal input xBits := by rw [pX, Fin.val_ofNat, Nat.mod_eq_of_lt lX]
  have vT : (input tS).val = bitsVal input tBits := by
    rw [pT, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the flags
  have fC := mem _ (mem_flag (List.mem_cons_self ..))
  have fI := mem _ (mem_flag (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Gadget.Sem, linSum, h0] at fC fI
  have hC : input cmpF = 1 := by grind
  have hI : input infF = 0 := by grind
  -- `N = x + 2^381 (s + 4)`
  have hsb : input sgn = 0 ∨ input sgn = 1 := hbF sgn (by simp [bitSlots, pubSlots, keySlots])
  have hN : bitsVal input keySlots = bitsVal input xBits + 2 ^ 381 * ((input sgn).val + 4) := by
    rw [keySlots, bitsVal_append, xBits_length]
    simp only [bitsVal, hC, hI, one_val, Fin.val_zero]
  have hXlt : bitsVal input xBits < 2 ^ 381 := by have := bitsVal_lt bX; rwa [xBits_length] at this
  have hdiv : bitsVal input keySlots / 2 ^ 381 = (input sgn).val + 4 := by
    rw [hN, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hXlt, Nat.zero_add]
  have tb : ∀ j, (bitsVal input keySlots).testBit (j + 381) = ((input sgn).val + 4).testBit j := by
    intro j; rw [← Nat.testBit_div_two_pow, hdiv]
  have hsv : (input sgn).val ≤ 1 := val_le_one hsb
  -- the residuals
  have dz := zeroGadget_sound (mem _ mem_decode)
  simp only [decodeRes, List.forall_mem_cons] at dz
  obtain ⟨d1, d2, d3, -⟩ := dz
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, ev_v, ev_two, ev_four] at d1 d2 d3
  have hxx : input xxS = input xS * input xS := by grind
  have hd : ∀ j, j < nSteps → (zeroGadget (dblRes j) : G).Sem noBit input := fun j hj => mem _ (mem_dbl hj)
  have ha : ∀ j, j + 1 < nSteps → rb j = true → (zeroGadget (addRes j) : G).Sem noBit input :=
    fun j hj hb => mem _ (mem_add hj hb)
  -- `y ≠ 0`: the first doubling's inverse witness
  have hy0 : input yS ≠ 0 := by
    have e := res (hd 0 (by decide)) (List.mem_cons_self ..)
    simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, Ex.ev_one, ev_v] at e
    exact y_ne_zero e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, smul_r hd ha (mem _ mem_cancel), hbF incl (by simp [bitSlots, pubSlots]),
    sum_step (fun s hs => hbF s (by simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [bitSlots, pubSlots])) (mem _ mem_sum) hxx⟩
  · have := bitsVal_lt bK; rwa [show keySlots.length = 384 by simp [keySlots, xBits_length]] at this
  · rw [show 383 = 2 + 381 from rfl, tb]; rcases hsb with e | e <;> rw [e] <;> decide
  · rw [show 382 = 1 + 381 from rfl, tb]; rcases hsb with e | e <;> rw [e] <;> decide
  · rw [hN, vX, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hXlt]
  · simp only [b1]; grind
  · rw [show 381 = 0 + 381 from rfl, tb]
    have hT := vT
    rcases hsb with e | e <;> rw [e] at d3 ⊢
    · -- `y = t`, at most `(p - 1) / 2`
      have : input yS = input tS := by grind
      simp only [Fp.lexLarge, this, vT, Fin.val_zero]
      have : ¬ ((p - 1) / 2 < bitsVal input tBits) := by omega
      simp [this]
    · -- `y = -t`, and `t ≠ 0`
      have hy : input yS = -input tS := by grind
      have ht0 : input tS ≠ 0 := fun ht => hy0 (by rw [hy, ht]; decide)
      have htv : 0 < (input tS).val := by
        rcases Nat.eq_zero_or_pos (input tS).val with e | e
        · exact absurd (Fin.ext e) ht0
        · exact e
      simp only [Fp.lexLarge, hy, Fin.val_neg', one_val]
      rw [Nat.mod_eq_of_lt (by omega), show ((1 : Nat) + 4).testBit 0 = true by decide,
        decide_eq_true_eq]
      have := (input tS).isLt
      omega

/-- **The public slots are bits** whenever the circuit holds, so the sidecar's linear claim,
which pins each chunk of 128 public slots by its packed value, pins every public bit
(`bitsVal_of_packField`). -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits := by
  have mem : ∀ g, g ∈ gadgets → g.Sem noBit input := compile_sound noBit gadgets inSize _ _ input h
  rw [show circuit.pubBits = pubSlots from compile_pubBits ..]
  intro s hs
  exact val_le_one (Dsig.Sidecar.Prime.fin_idem p_prime (mem (.bool s) (mem_bool (by simp [bitSlots, hs]))))

/-! ### The key and the batch -/

theorem beBytes_length : ∀ k n : Nat, (beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [beBytes, beBytes_length k n]

/-- `k` big-endian bytes read back: `n mod 256^k`. -/
theorem beNat_beBytes : ∀ k n : Nat, beNat (beBytes k n) = n % 256 ^ k
  | 0, n => by simp [beBytes, beNat, Nat.mod_one]
  | k + 1, n => by
    rw [beBytes, beNat_cons, beBytes_length, beNat_beBytes k n, UInt8.toNat_ofNat',
      show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod, Nat.mod_pow_succ]
    grind

/-- **Soundness of one key copy.** On every input on which `circuit` holds, the public key
bytes (`keyBytes`, the 48 big-endian bytes of public slots `1 .. 384`) decode to a point
`P ≠ O` of `G1`, the inclusion bit (slot 385) is a bit, and the running sum out (slots
`389 .. 391`) is the running sum in (slots `386 .. 388`) plus `P` when the inclusion bit is one,
and the running sum in when it is zero. -/
theorem keyCopy_sound (h : circuit.Holds input) :
    ∃ P, decodeG1 (keyBytes input) = some P ∧ P ≠ .inf ∧ InG1 P ∧
      (input incl = 0 ∨ input incl = 1) ∧ chainOut input = gated (input incl) (chainIn input) P := by
  obtain ⟨hlt, hc, hi, hx, hy, hs, hr, hb, hsum⟩ := copy_facts h
  have hN : beNat (keyBytes input) = bitsVal input keySlots := by
    rw [keyBytes, beNat_beBytes, Nat.mod_eq_of_lt (by rw [p256_48]; exact hlt)]
  refine ⟨.aff (input xS) (input yS), ?_, by simp, ⟨hy, hr⟩, hb, hsum⟩
  exact decodeG1_eq (by simp [keyBytes, beBytes_length]) (hN ▸ hc) (hN ▸ hi) (hN ▸ hx) hy (hN ▸ hs)

/-- Copy `c`'s block of a stacked input. -/
abbrev blk (input : Nat → Fp) (c : Nat) : Nat → Fp := sblock circuit circuit.lgStride c input

theorem aggregate_snoc (pks : List (Pt Fp)) (P : Pt Fp) :
    aggregate (pks ++ [P]) = Pt.add (aggregate pks) P := by
  simp [aggregate, List.foldl_append]

/-- **Soundness of a batch of keys.** `n ≥ 1` copies stacked in power-of-two blocks
(`stack n circuit circuit.lgStride`), on an input on which the batch holds and

* every copy's slot `0` is one (`hones`: discharged by the sidecar's linear claim pinning slot `0`
  of every input block, `dsig-circle-p256/src/sidecar.rs`),
* copy 0's running sum in is `(1, 0, 0)`, the identity (`hstart`), and copy `c`'s sum in equals
  copy `c - 1`'s sum out for `1 ≤ c < n` (`hlink`): both discharged by the sidecar's chain pin
  (`Dsig.Sidecar.Succinct`, chained copies),

each up to that proof system's soundness error. Then every copy's key decodes to a point of
`G1` other than `O`, and the keys of the copies whose inclusion bit is one, in order, decode to
`pks` with `aggregate pks` the last copy's running sum out. -/
theorem keyBatch_sound (n : Nat) (hn : 0 < n) (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (hstart : chainIns.map (blk input 0) = [1, 0, 0])
    (hlink : ∀ c, 1 ≤ c → c < n → chainIns.map (blk input c) = chainOuts.map (blk input (c - 1))) :
    (∀ c, c < n → ∃ P, decodeG1 (keyBytes (blk input c)) = some P ∧ P ≠ .inf ∧ InG1 P) ∧
    ∃ pks, (((List.range n).filter fun c => decide (blk input c incl = 1)).map
        fun c => keyBytes (blk input c)).mapM decodeG1 = some pks ∧
      (∀ P ∈ pks, P ≠ .inf ∧ InG1 P) ∧ aggregate pks = chainOut (blk input (n - 1)) := by
  have hc : ∀ c, c < n → circuit.Holds (blk input c) := fun c hc =>
    (stack_holds n hn circuit circuit.lgStride (lgStride_spec circuit) input).1 ⟨h, hones⟩ c hc
  let T : Nat → Pt Fp := fun m => if m = 0 then .inf else chainOut (blk input (m - 1))
  have hin : ∀ m, m < n → chainIn (blk input m) = T m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [chainIns, List.map_cons, List.map_nil, List.cons.injEq] at hstart
      obtain ⟨a, b, c, -⟩ := hstart
      simp only [chainIn, T, a, b, c, rep_one, ite_true]
    · have e := hlink m hm0 hm
      simp only [chainIns, chainOuts, List.map_cons, List.map_nil, List.cons.injEq] at e
      obtain ⟨a, b, c, -⟩ := e
      simp only [chainIn, chainOut, T, a, b, c, show m ≠ 0 by omega, ite_false]
  have claim : ∀ m, m ≤ n → ∃ pks, (((List.range m).filter fun c => decide (blk input c incl = 1)).map
      fun c => keyBytes (blk input c)).mapM decodeG1 = some pks ∧
      (∀ P ∈ pks, P ≠ .inf ∧ InG1 P) ∧ aggregate pks = T m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, ⟨fun _ h => by simp at h, rfl⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨pks, e, hall, hagg⟩ := ih (by omega)
      obtain ⟨P, hP, hne, hg, hb, hsum⟩ := keyCopy_sound (hc m (by omega))
      have hT : T (m + 1) = gated (blk input m incl) (T m) P := by
        simp only [T, show m + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
        rw [hsum, hin m (by omega)]
      rw [List.range_succ, List.filter_append, List.map_append, List.mapM_append, e]
      rcases hb with hb | hb
      · have h01 : ¬ (blk input m incl = 1) := by rw [hb]; decide
        refine ⟨pks, ?_, hall, ?_⟩
        · simp [h01]
        · rw [hT, hagg]; simp [gated, h01]
      · refine ⟨pks ++ [P], ?_, ?_, ?_⟩
        · simp [hb, hP]
        · intro Q hQ
          rcases List.mem_append.1 hQ with hQ | hQ
          · exact hall Q hQ
          · rw [List.mem_singleton.1 hQ]; exact ⟨hne, hg⟩
        · rw [aggregate_snoc, hT, hagg]; simp [gated, hb]
  refine ⟨fun c hcn => ?_, ?_⟩
  · obtain ⟨P, hP, hne, hg, -⟩ := keyCopy_sound (hc c hcn)
    exact ⟨P, hP, hne, hg⟩
  · obtain ⟨pks, e, hall, hagg⟩ := claim n (Nat.le_refl _)
    refine ⟨pks, e, hall, ?_⟩
    rw [hagg]
    simp only [T, show n ≠ 0 by omega, ite_false]

end Sound

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-circle-p256/circuits/bls_key.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 1
#guard circuit.layers.map (fun l => (l.wires.length, l.checks.length)) == [(1, 3110)]
#guard circuit.stride 0 == inSize
#guard inSize == 3584
#guard circuit.lgStride 0 == 12
#guard circuit.pubBits == (List.range 385).map (· + 1)
#guard decide circuit.WF
#guard artifact.size == 628728
#guard fnv1a64 artifact == 12890535063424167702

end Dsig.Sidecar.Bls.Key
