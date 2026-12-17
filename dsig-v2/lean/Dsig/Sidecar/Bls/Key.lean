import Dsig.Sidecar.Bits
import Dsig.Sidecar.Expr
import Dsig.Bls12381.SmulChain
import Dsig.Bls12381.Endo
import Dsig.Bls12381.Roots
import Dsig.Bls12381.Pairing

/-!
# `Dsig.Sidecar.Bls.Key` — one BLS12-381 public key, decoded to a point of `G1`

`circuit` is one copy of the key circuit of the BLS aggregate proof's epoch, over BLS12-381's
own base field `p` for the prime-field sidecar prover. An epoch's key table (Alpenglow's voters
of an epoch, an Ethereum sync committee of a period) is `n` stacked copies
(`stack n circuit circuit.lgStride`), proved once for the table; every certificate signed by the
table is then proved over the decoded points (`Dsig.Sidecar.Bls.Cert`), which the two proofs hold
in common (`Dsig.Sidecar.Bls.TableLinked`, the sidecar's table pin). One copy takes one 48-byte
ZCash-compressed key and establishes:

* the key, read as the 384-bit big-endian integer `N` (public, bit `t` at slot `1 + t`), has the
  compression flag (bit 383) set and the infinity flag (bit 382) clear; its low 381 bits are
  `x < p`;
* a committed `y` with `y² = x³ + 4` whose ZCash sign is bit 381 (`s`): the prover commits the
  bits of `t ≤ (p - 1) / 2` and `y = t - 2 s t`, so `y = t` or `y = -t`, and `t ≠ 0` because
  `y ≠ 0` (on `E1`, the first doubling's slope `l (2 y) = 3 x²` rules out `y = 0`);
* the `G1` test `[xAbs] ([xAbs] P) = -endo P = (β x, -y)` for `P = (x, y)`
  (`Dsig.Bls12381.EndoTest`): two ladders by `xAbs` (`smul_of_steps`), each 63 doublings and 5
  chord additions from the top bit, the second from the first one's end. A doubling commits its
  slope and result (`tangent_eq_of_ne`; `y + y ≠ 0` because the point is on `E1`, which
  `tangent_onCurve` and `chord_onCurve` carry along the ladder), an addition also an inverse of
  `x_P - x_D` (`chord_eq`). `Dsig.Bls12381.EndoG1` (proved in `DsigReal.Bls12381Group`) turns the
  test into `[r] P = O`.

Every check is a zero check over the committed input (`Dsig.Sidecar.Expr`), of degree at most
two, so the compiled circuit has one layer.

`keyCopy_sound`: given `EndoG1`, on every input on which `circuit` holds, the key bits decode
(`decodeG1`) to the point `(x, y)` at `tableSlots`, which is in `G1`. `keyBatch_sound`: the same
for every copy of a batch whose blocks' ones are pinned.

## Input slots (one key)

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 381` | `x`: bits `0 .. 380` of `N`, bit `t` at `1 + t` |
| `382`, `383`, `384` | bits 381 (sign `s`), 382 (infinity), 383 (compression) of `N` |
| `385 .. 388` | `x`, `x²`, `y`, `t` as field elements (`x`, `y` are `tableSlots`) |
| `389 .. 768` | the bits of `t` |
| `769 .. 1151` | `x < p`: the bits of `p - 1 - x`, two carries |
| `1152 .. 1533` | `t < (p + 1) / 2`: the bits of `(p - 1) / 2 - t`, two carries |
| `stepBase j ..` | step `j < 126` of the two ladders: slope, `x`, `y` of the doubling, then, on a set bit of `xAbs`, slope, inverse, `x`, `y` of the addition (`stepBase 0 = 1534`, `inSize = stepBase 126 = 1952`) |

`pubBits` are slots `1 .. 384` (`N`); `linkRange` is empty (no binary-side link).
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
/-- The public bits: `N`. -/
def pubSlots : List Nat := keySlots

def xS : Nat := 385
def xxS : Nat := 386
def yS : Nat := 387
def tS : Nat := 388
/-- The decoded point, the table's columns (`Dsig.Sidecar.Bls.TableLinked`). -/
def tableSlots : List Nat := [xS, yS]
def tBits : List Nat := slots 389 380
def ltX : LtWit := ⟨769, 381⟩
def ltT : LtWit := ⟨1152, 380⟩

/-- The steps of one ladder by `xAbs`, below its top bit (`xAbs.log2`). -/
def ladder : Nat := 63

/-- The steps of both ladders. -/
def nSteps : Nat := ladder + ladder

/-- Whether step `j` adds: bit `j mod 63` of `xAbs` below its top bit, most significant first. -/
def zb (j : Nat) : Bool := xAbs.testBit (ladder - 1 - j % ladder)

/-- The first slot of step `j`: a doubling takes three slots, an addition four more. -/
def stepBase : Nat → Nat
  | 0 => 1534
  | j + 1 => stepBase j + if zb j then 7 else 3

def inSize : Nat := stepBase nSteps

/-- The slots of the point after `m` steps. -/
def ptX : Nat → Nat
  | 0 => xS
  | j + 1 => if zb j then stepBase j + 5 else stepBase j + 1
def ptY : Nat → Nat
  | 0 => yS
  | j + 1 => if zb j then stepBase j + 6 else stepBase j + 2

/-- The step at which step `j`'s ladder starts, whose point it adds: `P` for the first ladder,
`[xAbs] P` for the second. -/
def start (j : Nat) : Nat := if j < ladder then 0 else ladder

/-! ## Residuals -/

def v (s : Nat) : Ex := .var s

/-- Doubling at step `j`: slope `l` with `l (2 y) = 3 x²`, result `(x3, y3)`. -/
def dblRes (j : Nat) : List Ex :=
  let xq := v (ptX j)
  let yq := v (ptY j)
  let b := stepBase j
  [v b * (yq + yq) - 3 * (xq * xq), v (b + 1) - (v b * v b - xq - xq),
    v (b + 2) - (v b * (xq - v (b + 1)) - yq)]

/-- Adding the ladder's start to step `j`'s doubling: slope, inverse of `x_B - x_D`, result. -/
def addRes (j : Nat) : List Ex :=
  let xd := v (stepBase j + 1)
  let yd := v (stepBase j + 2)
  let xb := v (ptX (start j))
  let yb := v (ptY (start j))
  let b := stepBase j + 3
  [(xb - xd) * v (b + 1) - 1, v b * (xb - xd) - (yb - yd),
    v (b + 2) - (v b * v b - xd - xb), v (b + 3) - (v b * (xd - v (b + 2)) - yd)]

/-- The second ladder ends at `-endo P = (β x, -y)`. -/
def endoRes : List Ex := [v (ptX nSteps) - .const beta.val * v xS, v (ptY nSteps) + v yS]

/-- `x² `, the curve, and `y = t - 2 s t`. -/
def decodeRes : List Ex :=
  [v xxS - v xS * v xS, v yS * v yS - v xxS * v xS - 4, v yS - v tS + 2 * (v sgn * v tS)]

/-! ## Gadgets -/

/-- Every committed bit. -/
def bitSlots : List Nat :=
  pubSlots ++ tBits ++ ltX.zs ++ ltX.carries ++ ltT.zs ++ ltT.carries

/-- Compression flag one, infinity flag zero. -/
def flagGs : List G := [.lin [(cmpF, 1), (0, -1)], .lin [(infF, 1)]]

def packGs : List G := [pack xBits xS, pack tBits tS]

def ltGs : List G := ltGadgets xBits ltX p ++ ltGadgets tBits ltT ((p + 1) / 2)

def stepGs : List G := (List.range nSteps).flatMap fun j =>
  zeroGadget (dblRes j) :: (if zb j then [zeroGadget (addRes j)] else [])

def gadgets : List G :=
  bitSlots.map Gadget.bool ++ flagGs ++ packGs ++ ltGs ++ [zeroGadget decodeRes] ++
    stepGs ++ [zeroGadget endoRes]

/-- No selections. -/
def noBit (_ _ : Nat) : Nat := 0

/-- **The key copy circuit.** -/
def circuit : QCircuit p := compile noBit gadgets inSize (0, 0) pubSlots

/-! ## Reading a copy -/

/-- The decoded point. -/
def point (input : Nat → Fp) : Pt Fp := .aff (input xS) (input yS)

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

/-- The point after `m` steps. -/
def pt (input : Nat → Fp) (m : Nat) : Pt Fp := .aff (input (ptX m)) (input (ptY m))

/-- On `E1`, a slope with `l (y + y) = 3 x²` has `y + y ≠ 0`: else `y = 0`, `x = 0`, and `0 = 4`. -/
theorem y_add_ne {x y l : Fp} (hc : Pt.OnCurve b1 (.aff x y)) (hl : l * (y + y) = 3 * (x * x)) :
    y + y ≠ 0 := by
  intro h
  have hy : y = 0 := by
    rcases Fp.mul_eq_zero' (show 2 * y = 0 by grind) with h2 | h2
    · exact absurd h2 Fp.two_ne_zero
    · exact h2
  have hx : x = 0 := by
    rcases Fp.mul_eq_zero' (show 3 * (x * x) = 0 by rw [← hl, h]; grind) with h3 | h3
    · exact absurd h3 (by decide)
    · rcases Fp.mul_eq_zero' h3 with h4 | h4 <;> exact h4
  simp only [Pt.OnCurve, hx, hy, b1] at hc
  exact absurd hc (by decide)

theorem dbl_step {j : Nat} (hg : (zeroGadget (dblRes j) : G).Sem noBit input)
    (hc : Pt.OnCurve b1 (pt input j)) :
    Pt.add (pt input j) (pt input j) = .aff (input (stepBase j + 1)) (input (stepBase j + 2)) ∧
      Pt.OnCurve b1 (.aff (input (stepBase j + 1)) (input (stepBase j + 2))) := by
  have h1 := res hg (List.mem_cons_self ..)
  have h2 := res hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, ev_v, ev_three] at h1 h2 h3
  have hl : input (stepBase j) * (input (ptY j) + input (ptY j)) =
      3 * (input (ptX j) * input (ptX j)) := by grind
  exact ⟨Pt.tangent_eq_of_ne Fp.invLaw (y_add_ne hc hl) hl (by grind) (by grind),
    Pt.tangent_onCurve hc hl (by grind) (by grind)⟩

theorem add_step {j : Nat} (hg : (zeroGadget (addRes j) : G).Sem noBit input)
    (hd : Pt.OnCurve b1 (.aff (input (stepBase j + 1)) (input (stepBase j + 2))))
    (hb : Pt.OnCurve b1 (pt input (start j))) :
    Pt.add (.aff (input (stepBase j + 1)) (input (stepBase j + 2))) (pt input (start j)) =
      .aff (input (stepBase j + 5)) (input (stepBase j + 6)) ∧
      Pt.OnCurve b1 (.aff (input (stepBase j + 5)) (input (stepBase j + 6))) := by
  have h1 := res hg (List.mem_cons_self ..)
  have h2 := res hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := res hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  simp only [Ex.ev_sub, Ex.ev_mul, Ex.ev_one, ev_v] at h1 h2 h3 h4
  have hi : (input (ptX (start j)) - input (stepBase j + 1)) * input (stepBase j + 3 + 1) = 1 := by
    grind
  have hl : input (stepBase j + 3) * (input (ptX (start j)) - input (stepBase j + 1)) =
      input (ptY (start j)) - input (stepBase j + 2) := by grind
  exact ⟨Pt.chord_eq Fp.invLaw hi hl (by grind) (by grind),
    Pt.chord_onCurve hd hb hi hl (by grind) (by grind)⟩

/-- One step of the ladders: the point after step `j` is one double-and-add step from the point
before it, adding the ladder's start on a set bit, and it is on `E1`. -/
theorem step_ok {j : Nat} (hd : (zeroGadget (dblRes j) : G).Sem noBit input)
    (ha : zb j = true → (zeroGadget (addRes j) : G).Sem noBit input)
    (hc : Pt.OnCurve b1 (pt input j)) (hb : Pt.OnCurve b1 (pt input (start j))) :
    pt input (j + 1) = Pt.dblAdd (pt input (start j)) (pt input j) (zb j) ∧
      Pt.OnCurve b1 (pt input (j + 1)) := by
  obtain ⟨e1, c1⟩ := dbl_step hd hc
  unfold Pt.dblAdd
  dsimp only
  rw [e1]
  cases hz : zb j
  · simp only [pt, ptX, ptY, hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, c1⟩
  · obtain ⟨e2, c2⟩ := add_step (ha hz) c1 hb
    simp only [pt, ptX, ptY, hz, ↓reduceIte]
    exact ⟨e2.symm, c2⟩

theorem log2_xAbs : xAbs.log2 = ladder :=
  (Nat.log2_eq_iff (by decide)).2 ⟨by decide, by decide⟩

/-- **One ladder.** From a start `s` (`0` or `63`) on `E1`, the 63 steps after it compute
`[xAbs]` of the start's point, on `E1`. -/
theorem ladder_ok (hd : ∀ j, j < nSteps → (zeroGadget (dblRes j) : G).Sem noBit input)
    (ha : ∀ j, j < nSteps → zb j = true → (zeroGadget (addRes j) : G).Sem noBit input)
    {s : Nat} (hs : s = 0 ∨ s = ladder) (hc : Pt.OnCurve b1 (pt input s)) :
    Pt.smul xAbs (pt input s) = pt input (s + ladder) ∧ Pt.OnCurve b1 (pt input (s + ladder)) := by
  have hst : ∀ m, m < ladder → start (s + m) = s := by
    intro m hm
    rcases hs with rfl | rfl
    · simp only [start]; rw [ite_eq_left (by omega)]
    · simp only [start]; rw [ite_eq_right (by omega)]
  have hlt : ∀ m, m < ladder → s + m < nSteps := by
    intro m hm; rcases hs with rfl | rfl <;> simp only [nSteps, ladder] at hm ⊢ <;> omega
  have hz : ∀ m, m < ladder → zb (s + m) = xAbs.testBit (xAbs.log2 - 1 - m) := by
    intro m hm
    rw [log2_xAbs, zb]
    congr 2
    rcases hs with rfl | rfl
    · rw [Nat.zero_add, Nat.mod_eq_of_lt hm]
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  have step : ∀ m, m < ladder → Pt.OnCurve b1 (pt input (s + m)) →
      pt input (s + m + 1) = Pt.dblAdd (pt input s) (pt input (s + m)) (zb (s + m)) ∧
        Pt.OnCurve b1 (pt input (s + (m + 1))) := by
    intro m hm hcm
    have := step_ok (hd _ (hlt m hm)) (ha _ (hlt m hm)) hcm (by rw [hst m hm]; exact hc)
    rw [hst m hm] at this
    exact this
  have on : ∀ m, m ≤ ladder → Pt.OnCurve b1 (pt input (s + m)) := by
    intro m
    induction m with
    | zero => intro _; exact hc
    | succ m ih => intro hm; exact (step m (by omega) (ih (by omega))).2
  refine ⟨?_, on ladder (Nat.le_refl _)⟩
  have e := Pt.smul_of_steps (pt input s) (k := xAbs) (by decide) (fun m => pt input (s + m)) rfl
    (fun j hj => by
      rw [log2_xAbs] at hj
      rw [← hz j hj]
      exact (step j hj (on j (by omega))).1)
  rw [e, log2_xAbs]

/-- **The `G1` test** from the ladders' checks: `[xAbs] ([xAbs] P) = -endo P` for the key's
point `P = (x, y)` on `E1`. -/
theorem endo_test (hd : ∀ j, j < nSteps → (zeroGadget (dblRes j) : G).Sem noBit input)
    (ha : ∀ j, j < nSteps → zb j = true → (zeroGadget (addRes j) : G).Sem noBit input)
    (he : (zeroGadget endoRes : G).Sem noBit input)
    (hc : Pt.OnCurve b1 (.aff (input xS) (input yS))) :
    EndoTest (.aff (input xS) (input yS)) := by
  obtain ⟨e1, c1⟩ := ladder_ok hd ha (s := 0) (Or.inl rfl) hc
  obtain ⟨e2, -⟩ := ladder_ok hd ha (s := ladder) (Or.inr rfl) (by rw [Nat.zero_add] at c1; exact c1)
  have h1 := res he (List.mem_cons_self ..)
  have h2 := res he (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, Ex.ev_const, ev_v, nSteps] at h1 h2
  rw [Fin.ofNat_val_eq_self] at h1
  unfold EndoTest
  rw [show Pt.aff (input xS) (input yS) = pt input 0 from rfl, e1, Nat.zero_add, e2]
  simp only [pt, endo, Pt.neg]
  rw [show ptX 0 = xS from rfl, show ptY 0 = yS from rfl]
  congr 1 <;> grind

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
theorem mem_dbl {j : Nat} (hj : j < nSteps) : (zeroGadget (dblRes j) : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_self ..⟩))
theorem mem_add {j : Nat} (hj : j < nSteps) (hb : zb j = true) : (zeroGadget (addRes j) : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]
  refine Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _ ?_⟩))
  simp [hb]
theorem mem_endo : (zeroGadget endoRes : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inr (List.mem_singleton_self _)

theorem one_val : (1 : Fp).val = 1 := by decide

theorem val_le_one {x : Fp} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with rfl | rfl
  · simp
  · simp [one_val]

theorem xBits_length : xBits.length = 381 := by simp [xBits, slots]

/-- What one copy establishes, in the terms of `decodeG1`'s hypotheses: the key bits `N` read
as an integer have the compression flag set and the infinity flag clear, their low 381 bits are
`x`, `y² = x³ + 4` and `y`'s sign is bit 381; `(x, y)` passes the `G1` test `EndoTest`. -/
theorem copy_facts (h : circuit.Holds input) :
    bitsVal input keySlots < 2 ^ 384 ∧ (bitsVal input keySlots).testBit 383 = true ∧
      (bitsVal input keySlots).testBit 382 = false ∧
      bitsVal input keySlots % 2 ^ 381 = (input xS).val ∧
      input yS * input yS = input xS * input xS * input xS + b1 ∧
      Fp.lexLarge (input yS) = (bitsVal input keySlots).testBit 381 ∧
      EndoTest (.aff (input xS) (input yS)) := by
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
  have ha : ∀ j, j < nSteps → zb j = true → (zeroGadget (addRes j) : G).Sem noBit input :=
    fun j hj hb => mem _ (mem_add hj hb)
  have hcurve : Pt.OnCurve b1 (.aff (input xS) (input yS)) := by
    simp only [Pt.OnCurve, b1]; grind
  -- `y ≠ 0`: the first doubling's slope, on `E1`
  have hy0 : input yS ≠ 0 := by
    have e := res (hd 0 (by decide)) (List.mem_cons_self ..)
    simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, ev_v, ev_three] at e
    have h2 := y_add_ne (l := input (stepBase 0)) hcurve (by simp only [ptX, ptY] at e; grind)
    intro h; exact h2 (by rw [h]; grind)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, endo_test hd ha (mem _ mem_endo) hcurve⟩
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

/-- **Soundness of one key copy.** Given `EndoG1` (`DsigReal.Bls12381Group.endoG1` proves it),
on every input on which `circuit` holds, the public key bytes (`keyBytes`, the 48 big-endian
bytes of public slots `1 .. 384`) decode to the point `(x, y)` at `tableSlots` (slots `385`,
`387`), which is in `G1`. -/
theorem keyCopy_sound (hE : EndoG1) (h : circuit.Holds input) :
    decodeG1 (keyBytes input) = some (point input) ∧ InG1 (point input) := by
  obtain ⟨hlt, hc, hi, hx, hy, hs, hr⟩ := copy_facts h
  have hN : beNat (keyBytes input) = bitsVal input keySlots := by
    rw [keyBytes, beNat_beBytes, Nat.mod_eq_of_lt (by rw [p256_48]; exact hlt)]
  exact ⟨decodeG1_eq (by simp [keyBytes, beBytes_length]) (hN ▸ hc) (hN ▸ hi) (hN ▸ hx) hy (hN ▸ hs),
    hE _ hy hr⟩

/-- Copy `c`'s block of a stacked input. -/
abbrev blk (input : Nat → Fp) (c : Nat) : Nat → Fp := sblock circuit circuit.lgStride c input

/-- **Soundness of an epoch's key batch.** Given `EndoG1`, for `n ≥ 1` copies stacked in
power-of-two blocks (`stack n circuit circuit.lgStride`), on an input on which the batch holds
and every copy's slot `0` is one (`hones`: discharged by the sidecar's linear claim pinning slot
`0` of every input block, `dsig-sidecar/src/sidecar.rs`, up to that proof system's soundness
error), every copy's key decodes to the point at its `tableSlots`, which is in `G1`. -/
theorem keyBatch_sound (hE : EndoG1) (n : Nat) (hn : 0 < n) (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1) :
    ∀ c, c < n → decodeG1 (keyBytes (blk input c)) = some (point (blk input c)) ∧ InG1 (point (blk input c)) :=
  fun c hc => keyCopy_sound hE
    ((stack_holds n hn circuit circuit.lgStride (lgStride_spec circuit) input).1 ⟨h, hones⟩ c hc)

end Sound

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/bls_key.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 1
#guard circuit.layers.map (fun l => (l.wires.length, l.checks.length)) == [(1, 1962)]
#guard circuit.stride 0 == inSize
#guard inSize == 1952
#guard circuit.lgStride 0 == 11
#guard circuit.pubBits == (List.range 384).map (· + 1)
#guard decide circuit.WF
#guard artifact.size == 396380
#guard fnv1a64 artifact == 1236931553587878168

end Dsig.Sidecar.Bls.Key
