import Dsig.Sidecar.Bits
import Dsig.Sidecar.Eval
import Dsig.Sidecar.Bls.Miller
import Dsig.Bls12381.SmulChain
import Dsig.Bls12381.Roots
import Dsig.Bls12381.Vectors

/-!
# `Dsig.Sidecar.Bls.Sig` — a compressed `G2` signature, decoded and checked in `G2`, as residuals

The pairing circuit (`Dsig.Sidecar.Bls.PairingCircuit`) reads the signature point `S` from four
committed slots. This module adds the checks that make those slots the decoding of the public
signature bytes and a point of `G2`, over BLS12-381's base field, every check one gadget of the
prime-field sidecar of degree at most two in the committed slots:

* the 96 bytes read as one big-endian integer `N` (public bits, bit `t` at `sigBits[t]`) have the
  compression flag (bit 767) set and the infinity flag (bit 766) clear;
* `x.c0` is bits `0 .. 383` packed and `x.c1` bits `384 .. 764`, each below `p` (`ltGadgets`);
* `y² = x³ + b2` with `x²` committed (`curveRes`);
* `Fp2.lexLarge y` is bit 765 (`s`): a committed bit `z` with `z y1 = 0` and `z = 1 - y1 w` is
  one exactly when `y1 = 0`; `m = y1 + z (y0 - y1)` is the coordinate `Fp2.lexLarge` compares;
  the prover commits the bits of `t < (p + 1) / 2` and `m = t - 2 s t`, so `m = t` or `m = -t`,
  and `m ≠ 0` (`y ≠ 0` by the first doubling's inverse witness), as in `Dsig.Sidecar.Bls.Key`;
* `[r] S = O` by double-and-add from the top bit of `r` (`Pt.smul_of_steps`): 254 doublings with
  committed slope and inverse witness of `2 y`, 132 chord additions of `S` with committed slope
  and inverse witness of `x_S - x_D`, and the last doubling equal to `-S` (`cancelRes`).

`sig_facts`: whenever every gadget holds, the public bits are bits and the one is `1`, the
signature bytes `beBytes 96 N` meet every hypothesis of `decodeG2_eq` with the committed `S`, and
`[r] S = O`.

`fill` writes `S` and the private slots for a signature, and the `#guard`s run a test circuit of
these gadgets alone on the Sepolia aggregate signature (`Dsig.Bls12381.Vectors`).

## Slots

`L.sigBits` (768 slots) and `L.sOut` (`S`: `x.c0, x.c1, y.c0, y.c1`) belong to the caller's
layout. From `L.base`, `size` = 4622 private slots:

| offset | contents |
|---|---|
| `0, 1` | `x²` |
| `2 .. 5` | `z`, `w`, `m`, `t` |
| `6 .. 385` | the bits of `t` |
| `386 .. 768` | `x.c0 < p`: the bits of `p - 1 - x.c0`, two carries |
| `769 .. 1151` | `x.c1 < p`: the same |
| `1152 .. 1533` | `t < (p + 1) / 2`: the bits of `(p - 1) / 2 - t`, two carries |
| `1534 ..` | step `j < 254`: slope, inverse, `x`, `y` of the doubling (8 slots), then at a step with an addition the same 8 for the addition (`stepBase`) |
-/

namespace Dsig.Sidecar.Bls.Sig

open Dsig.Bls12381 Dsig.Sidecar Dsig.Sidecar.Bls Lean.Grind
open Dsig.Sha256 (beBytes beNat)

set_option autoImplicit false

abbrev G := Gadget p

/-! ## The schedule of `[r] S` -/

/-- The steps of double-and-add below the top bit of `r` (`r_log2`). -/
def nSteps : Nat := 254

/-- Bit `j` of `r` below its top bit, most significant first. -/
def rb (j : Nat) : Bool := r.testBit (nSteps - 1 - j)

/-- Whether step `j` adds `S` after doubling: at a set bit, except the last step, whose doubling
is `-S` (`cancelRes`). -/
def hasAdd (j : Nat) : Bool := rb j && decide (j + 1 < nSteps)

/-- The additions before step `j`. -/
def addsBefore (j : Nat) : Nat := ((List.range j).filter hasAdd).length

/-- The private slots. -/
def size : Nat := 1534 + 8 * nSteps + 8 * addsBefore nSteps

/-! ## Layout -/

/-- Where the checks read and write. -/
structure Layout where
  /-- The signature: bit `t` of `beNat sig` at `sigBits[t]`, 768 slots. -/
  sigBits : List Nat
  /-- `S`: `x.c0, x.c1, y.c0, y.c1` from here. -/
  sOut : Nat
  /-- The first of `size` private slots. -/
  base : Nat

namespace Layout

variable (L : Layout)

def sigAt (t : Nat) : Nat := L.sigBits.getD t 0
def sgnS : Nat := L.sigAt 765
def infS : Nat := L.sigAt 766
def cmpS : Nat := L.sigAt 767
/-- `x.c0`: bits `0 .. 383` of `N`. -/
def x0Bits : List Nat := L.sigBits.take 384
/-- `x.c1`: bits `384 .. 764` of `N`. -/
def x1Bits : List Nat := (L.sigBits.drop 384).take 381

def sPt : XPt := XPt.slot L.sOut
def xxX : X2 := X2.slot L.base
def zS : Nat := L.base + 2
def wS : Nat := L.base + 3
def mS : Nat := L.base + 4
def tS : Nat := L.base + 5
def tBits : List Nat := (List.range 380).map (L.base + 6 + ·)
def ltX0 : LtWit := ⟨L.base + 386, 381⟩
def ltX1 : LtWit := ⟨L.base + 769, 381⟩
def ltT : LtWit := ⟨L.base + 1152, 380⟩

/-- The first slot of step `j`. -/
def stepBase (j : Nat) : Nat := L.base + 1534 + 8 * j + 8 * addsBefore j

/-- Step `j`'s doubling: slope, inverse witness of `2 y`, the double. -/
def dL (j : Nat) : X2 := X2.slot (L.stepBase j)
def dI (j : Nat) : X2 := X2.slot (L.stepBase j + 2)
def dP (j : Nat) : XPt := XPt.slot (L.stepBase j + 4)
/-- Step `j`'s addition of `S`: slope, inverse witness of `x_S - x_D`, the sum. -/
def aL (j : Nat) : X2 := X2.slot (L.stepBase j + 8)
def aI (j : Nat) : X2 := X2.slot (L.stepBase j + 10)
def aP (j : Nat) : XPt := XPt.slot (L.stepBase j + 12)

/-- The point after `j` steps. -/
def ptAt : Nat → XPt
  | 0 => L.sPt
  | j + 1 => if hasAdd j then L.aP j else L.dP j

end Layout

/-! ## Residuals -/

/-- The tangent at `T` with slope `l` and inverse witness `i` of `2 y_T` gives `D`. -/
def tanRes (T : XPt) (l i : X2) (D : XPt) : List Ex :=
  eq2 ((T.y + T.y) * i) X2.one ++ eq2 (l * (T.y + T.y)) (T.x * T.x + T.x * T.x + T.x * T.x) ++
    eq2 D.x (l * l - T.x - T.x) ++ eq2 D.y (l * (T.x - D.x) - T.y)

/-- The chord through `T` and `Q` with slope `l` and inverse witness `i` of `x_Q - x_T` gives
`R`. -/
def chordRes (T Q : XPt) (l i : X2) (R : XPt) : List Ex :=
  eq2 ((Q.x - T.x) * i) X2.one ++ eq2 (l * (Q.x - T.x)) (Q.y - T.y) ++
    eq2 R.x (l * l - T.x - Q.x) ++ eq2 R.y (l * (T.x - R.x) - T.y)

namespace Layout

variable (L : Layout)

/-- Step `j` of `[r] S`. -/
def stepRes (j : Nat) : List Ex :=
  tanRes (L.ptAt j) (L.dL j) (L.dI j) (L.dP j) ++
    (if hasAdd j then chordRes (L.dP j) L.sPt (L.aL j) (L.aI j) (L.aP j) else [])

/-- The last doubling is `-S`. -/
def cancelRes : List Ex :=
  eq2 (L.dP (nSteps - 1)).x L.sPt.x ++ eq2 ((L.dP (nSteps - 1)).y + L.sPt.y) X2.zero

/-- `x²`, and `y² = x³ + b2`. -/
def curveRes : List Ex :=
  eq2 L.xxX (L.sPt.x * L.sPt.x) ++ eq2 (L.sPt.y * L.sPt.y) (L.xxX * L.sPt.x + X2.lit b2)

/-- `z` is one exactly when `y1 = 0`, `m` is `y0` or `y1` by `z`, and `m = t - 2 s t`. -/
def signRes : List Ex :=
  let y0 : Ex := .var (L.sOut + 2)
  let y1 : Ex := .var (L.sOut + 2 + 1)
  let z : Ex := .var L.zS
  let t : Ex := .var L.tS
  let m : Ex := .var L.mS
  [z * y1, z - 1 + y1 * .var L.wS, m - y1 - z * (y0 - y1), m - t + 2 * (.var L.sgnS * t)]

def residuals : List Ex :=
  L.curveRes ++ L.signRes ++ (List.range nSteps).flatMap L.stepRes ++ L.cancelRes

/-! ## Gadgets -/

/-- Every committed bit. -/
def boolSlots : List Nat :=
  L.tBits ++ L.ltX0.zs ++ L.ltX0.carries ++ L.ltX1.zs ++ L.ltX1.carries ++ L.ltT.zs ++ L.ltT.carries

/-- Compression flag one, infinity flag zero. -/
def flagGs : List G := [.lin [(L.cmpS, 1), (0, -1)], .lin [(L.infS, 1)]]

def packGs : List G := [pack L.x0Bits L.sOut, pack L.x1Bits (L.sOut + 1), pack L.tBits L.tS]

def ltGs : List G :=
  ltGadgets L.x0Bits L.ltX0 p ++ ltGadgets L.x1Bits L.ltX1 p ++ ltGadgets L.tBits L.ltT ((p + 1) / 2)

/-- **The signature's gadgets**: bits, flags, packs, less-than checks, one zero check per
residual. -/
def gadgets : List G :=
  L.boolSlots.map Gadget.bool ++ L.flagGs ++ L.packGs ++ L.ltGs ++ L.residuals.map (fun e => zeroGadget [e])

end Layout

/-! ## Soundness -/

/-- `Fp2` has the inverse law (`Fp2.mul_inv`). -/
theorem fp2InvLaw : InvLaw Fp2 :=
  ⟨fun h => absurd (congrArg Quad.c0 h) (by decide), fun _ h => Fp2.mul_inv h⟩

/-- `S` as the circuit holds it. -/
def sOf (L : Layout) (input : Nat → Fp) : Pt Fp2 := L.sPt.ev input

section Sound

variable {input : Nat → Fp}

theorem tanRes_sound {T D : XPt} {l i : X2} (h : Vanish input (tanRes T l i D)) :
    Pt.add (T.ev input) (T.ev input) = D.ev input ∧ X2.ev input T.y ≠ 0 := by
  simp only [tanRes, vanish_append] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := eq2_sound h1; have e2 := eq2_sound h2
  have e3 := eq2_sound h3; have e4 := eq2_sound h4
  simp only [X2.ev_mul, X2.ev_add, X2.ev_sub, X2.ev_one] at e1 e2 e3 e4
  refine ⟨Pt.tangent_eq fp2InvLaw e1 (by rw [e2]; grind) e3 e4, fun hy => ?_⟩
  exact Pt.ne_zero_of_mul_eq_one fp2InvLaw e1 (by rw [hy]; grind)

theorem chordRes_sound {T Q R : XPt} {l i : X2} (h : Vanish input (chordRes T Q l i R)) :
    Pt.add (T.ev input) (Q.ev input) = R.ev input := by
  simp only [chordRes, vanish_append] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := eq2_sound h1; have e2 := eq2_sound h2
  have e3 := eq2_sound h3; have e4 := eq2_sound h4
  simp only [X2.ev_mul, X2.ev_sub, X2.ev_one] at e1 e2 e3 e4
  exact Pt.chord_eq fp2InvLaw e1 e2 e3 e4

variable {L : Layout}

theorem step_sound {j : Nat} (h : Vanish input (L.stepRes j)) :
    (Pt.add ((L.ptAt j).ev input) ((L.ptAt j).ev input) = (L.dP j).ev input ∧
      X2.ev input (L.ptAt j).y ≠ 0) ∧
    (hasAdd j = true → Pt.add ((L.dP j).ev input) (sOf L input) = (L.aP j).ev input) := by
  simp only [Layout.stepRes, vanish_append] at h
  refine ⟨tanRes_sound h.1, fun hb => ?_⟩
  have h2 := h.2
  rw [if_pos hb] at h2
  exact chordRes_sound h2

theorem cancel_sound (h : Vanish input L.cancelRes) :
    Pt.add ((L.dP (nSteps - 1)).ev input) (sOf L input) = .inf := by
  simp only [Layout.cancelRes, vanish_append] at h
  have e1 := eq2_sound h.1; have e2 := eq2_sound h.2
  simp only [X2.ev_add, X2.ev_zero] at e2
  exact Pt.cancel_eq e1 e2

/-- **`[r] S = O`** from the steps' residuals. -/
theorem smul_sound (hst : ∀ j, j < nSteps → Vanish input (L.stepRes j))
    (hc : Vanish input L.cancelRes) : Pt.smul r (sOf L input) = .inf := by
  have key := Pt.smul_of_steps (sOf L input) (k := r) (by decide)
    (fun j => if j < nSteps then (L.ptAt j).ev input else .inf) (by rw [if_pos (by decide)]; rfl)
    (fun j hj => by
      rw [r_log2] at hj
      have hjn : j < nSteps := hj
      have hS := step_sound (hst j hjn)
      rw [if_pos hjn, r_log2]
      have hrb : r.testBit (254 - 1 - j) = rb j := rfl
      rw [hrb]
      by_cases hl : j + 1 < nSteps
      · rw [if_pos hl]
        have hb' : hasAdd j = rb j := by simp [hasAdd, hl]
        show (if hasAdd j then L.aP j else L.dP j).ev input = _
        rw [hb']
        unfold Pt.dblAdd
        dsimp only
        rw [hS.1.1]
        cases h : rb j
        · rfl
        · simp only [ite_true]
          exact (hS.2 (by rw [hb', h])).symm
      · rw [if_neg hl]
        have hj : j = nSteps - 1 := by simp only [nSteps] at hl hjn ⊢; omega
        subst hj
        rw [show rb (nSteps - 1) = true by decide]
        unfold Pt.dblAdd
        dsimp only
        rw [hS.1.1, if_pos rfl]
        exact (cancel_sound hc).symm)
  rw [key, r_log2]
  exact if_neg (by decide)

/-- `Fp2.lexLarge y` from the sign residuals: `z` selects `y0` (when `y1 = 0`) or `y1` as `m`,
and `m = t - 2 s t` with `t < (p + 1) / 2`. -/
theorem sign_eq {y0 y1 z w m t s : Fp} (hy : (⟨y0, y1⟩ : Fp2) ≠ 0) (hs : s = 0 ∨ s = 1)
    (ht : t.val < (p + 1) / 2) (r1 : z * y1 = 0) (r2 : z - 1 + y1 * w = 0)
    (r3 : m - y1 - z * (y0 - y1) = 0) (r4 : m - t + 2 * (s * t) = 0) :
    Fp2.lexLarge ⟨y0, y1⟩ = decide (s.val = 1) := by
  have hm : Fp2.lexLarge ⟨y0, y1⟩ = Fp.lexLarge m ∧ m ≠ 0 := by
    unfold Fp2.lexLarge
    dsimp only
    by_cases h1 : y1 = 0
    · rw [h1] at r2 r3
      have hz : z = 1 := by grind
      rw [hz] at r3
      have hmy : m = y0 := by grind
      rw [if_pos h1, hmy]
      refine ⟨rfl, fun h0 => hy ?_⟩
      rw [h0, h1]
      rfl
    · have hz : z = 0 := by
        rcases Fp.mul_eq_zero' r1 with h | h
        · exact h
        · exact absurd h h1
      have hmy : m = y1 := by subst hz; grind
      rw [if_neg h1, hmy]
      exact ⟨rfl, h1⟩
  have hp : p % 2 = 1 := by decide
  have htl : Fp.lexLarge t = false := by
    unfold Fp.lexLarge
    simp only [decide_eq_false_iff_not]
    omega
  rw [hm.1]
  rcases hs with rfl | rfl
  · have : m = t := by grind
    rw [this, htl]
    decide
  · have hmt : m = -t := by grind
    have ht0 : t ≠ 0 := fun h0 => hm.2 (by rw [hmt, h0]; decide)
    rw [hmt, Fp.lexLarge_neg ht0, htl]
    decide

theorem beBytes_length : ∀ k n : Nat, (beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [Dsig.Sha256.beBytes, beBytes_length k n]

theorem beNat_beBytes : ∀ k n : Nat, beNat (beBytes k n) = n % 256 ^ k
  | 0, n => by simp [Dsig.Sha256.beBytes, Dsig.Sha256.beNat, Nat.mod_one]
  | k + 1, n => by
    rw [Dsig.Sha256.beBytes, beNat_cons, beBytes_length, beNat_beBytes k n, UInt8.toNat_ofNat',
      show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod, Nat.mod_pow_succ (x := n) (b := 256) (k := k),
      Nat.add_comm, Nat.mul_comm]

theorem getD_mem {l : List Nat} {t : Nat} (h : t < l.length) : l.getD t 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem val_le_one {x : Fp} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with rfl | rfl <;> decide

theorem bit_of_val {x : Fp} (h : x.val ≤ 1) : x = 0 ∨ x = 1 := by
  rcases (by omega : x.val = 0 ∨ x.val = 1) with e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Fin.ext (by rw [e]; rfl))

theorem ev_two : Ex.ev input (2 : Ex) = 2 := rfl

theorem mem_bool {s : Nat} (h : s ∈ L.boolSlots) : Gadget.bool s ∈ L.gadgets :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem h))))
theorem mem_flag {g : G} (h : g ∈ L.flagGs) : g ∈ L.gadgets :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem mem_pack {g : G} (h : g ∈ L.packGs) : g ∈ L.gadgets :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem mem_lt {g : G} (h : g ∈ L.ltGs) : g ∈ L.gadgets :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem mem_res {e : Ex} (h : e ∈ L.residuals) : (zeroGadget [e] : G) ∈ L.gadgets :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun e => (zeroGadget [e] : G)) h)

theorem pow_768 : (256 : Nat) ^ 96 = 2 ^ 768 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

/-- **What the gadgets give**, in the terms of `decodeG2_eq`'s hypotheses. On every input on which
the gadgets hold, with the one at slot `0` and the public signature slots holding bits, the 96
bytes `bs` those bits spell (`N` big-endian) have the compression flag set and the infinity flag
clear, their coordinate bits are the committed `x = (x.c0, x.c1)`, the committed `y` has
`y² = x³ + b2` and sign bit 765, and `[r] S = O`. Hypotheses: `hl` is the caller's layout (768
signature slots); `hg` is `compile_sound` of a circuit containing `L.gadgets`; `h0` is the
circuit's one; `hb` is the caller's bit gadgets on the public signature slots. -/
theorem sig_facts {bit : Nat → Nat → Nat} (hl : L.sigBits.length = 768)
    (hg : ∀ g ∈ L.gadgets, g.Sem bit input) (h0 : input 0 = 1) (hb : Bits input L.sigBits) :
    (beBytes 96 (bitsVal input L.sigBits)).length = 96 ∧
      (beNat (beBytes 96 (bitsVal input L.sigBits))).testBit 767 = true ∧
      (beNat (beBytes 96 (bitsVal input L.sigBits))).testBit 766 = false ∧
      beNat (beBytes 96 (bitsVal input L.sigBits)) / 2 ^ 384 % 2 ^ 381 = (X2.ev input L.sPt.x).c1.val ∧
      beNat (beBytes 96 (bitsVal input L.sigBits)) % 2 ^ 384 = (X2.ev input L.sPt.x).c0.val ∧
      X2.ev input L.sPt.y * X2.ev input L.sPt.y =
        X2.ev input L.sPt.x * X2.ev input L.sPt.x * X2.ev input L.sPt.x + b2 ∧
      Fp2.lexLarge (X2.ev input L.sPt.y) = (beNat (beBytes 96 (bitsVal input L.sigBits))).testBit 765 ∧
      Pt.smul r (sOf L input) = .inf := by
  have hq : 2 ^ 130 < p := by decide
  -- the residuals
  have hv : Vanish input L.residuals := fun e he =>
    zeroGadget_sound (hg _ (mem_res he)) e (List.mem_singleton_self _)
  simp only [Layout.residuals, vanish_append] at hv
  obtain ⟨⟨⟨hcv, hsg⟩, hch⟩, hcn⟩ := hv
  have hst : ∀ j, j < nSteps → Vanish input (L.stepRes j) := fun j hj e he =>
    hch e (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, he⟩)
  -- the committed bits
  have hbF : ∀ s ∈ L.boolSlots, input s = 0 ∨ input s = 1 := fun s hs =>
    Dsig.Sidecar.Prime.fin_idem p_prime (hg (.bool s) (mem_bool hs))
  have hbits : Bits input L.boolSlots := fun s hs => val_le_one (hbF s hs)
  have bT : Bits input L.tBits := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have z0 : Bits input L.ltX0.zs := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have c0 : Bits input L.ltX0.carries := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have z1 : Bits input L.ltX1.zs := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have c1 : Bits input L.ltX1.carries := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have zT : Bits input L.ltT.zs := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have cT : Bits input L.ltT.carries := hbits.mono fun x hx => by simp [Layout.boolSlots, hx]
  have bX0 : Bits input (L.sigBits.take 384) := hb.mono fun x hx => List.mem_of_mem_take hx
  have bX1 : Bits input ((L.sigBits.drop 384).take 381) :=
    hb.mono fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hl0 : (L.sigBits.take 384).length = 384 := by simp [hl]
  have hl1 : ((L.sigBits.drop 384).take 381).length = 381 := by simp [hl]
  have hlT : L.tBits.length = 380 := by simp [Layout.tBits]
  -- `x.c0 < p`, `x.c1 < p`, `t < (p + 1) / 2`
  have lX0 := lt_sound (bits := L.x0Bits) (z := L.ltX0) (c := p) hq h0 bX0 z0 c0
    (by show (L.sigBits.take 384).length ≤ 128 * ((381 + 127) / 128); rw [hl0]; decide)
    (by decide) (by show p ≤ 2 ^ (128 * ((381 + 127) / 128)); decide)
    (fun g hg' => hg g (mem_lt (List.mem_append_left _ (List.mem_append_left _ hg'))))
  have lX1 := lt_sound (bits := L.x1Bits) (z := L.ltX1) (c := p) hq h0 bX1 z1 c1
    (by show ((L.sigBits.drop 384).take 381).length ≤ 128 * ((381 + 127) / 128); rw [hl1]; decide)
    (by decide) (by show p ≤ 2 ^ (128 * ((381 + 127) / 128)); decide)
    (fun g hg' => hg g (mem_lt (List.mem_append_left _ (List.mem_append_right _ hg'))))
  have lT := lt_sound (bits := L.tBits) (z := L.ltT) (c := (p + 1) / 2) hq h0 bT zT cT
    (by show L.tBits.length ≤ 128 * ((380 + 127) / 128); rw [hlT]; decide) (by decide)
    (by show (p + 1) / 2 ≤ 2 ^ (128 * ((380 + 127) / 128)); decide)
    (fun g hg' => hg g (mem_lt (List.mem_append_right _ hg')))
  -- the packs
  have pX0 := pack_sound (hg _ (mem_pack (List.mem_cons_self ..)) : (pack (q := p) L.x0Bits L.sOut).Sem bit input)
  have pX1 := pack_sound (hg _ (mem_pack (List.mem_cons_of_mem _ (List.mem_cons_self ..))) :
    (pack (q := p) L.x1Bits (L.sOut + 1)).Sem bit input)
  have pT := pack_sound (hg _ (mem_pack (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..)))) : (pack (q := p) L.tBits L.tS).Sem bit input)
  have hp2 : (p + 1) / 2 < p := by decide
  have vX0 : (input L.sOut).val = bitsVal input L.x0Bits := by
    rw [pX0, Fin.val_ofNat, Nat.mod_eq_of_lt lX0]
  have vX1 : (input (L.sOut + 1)).val = bitsVal input L.x1Bits := by
    rw [pX1, Fin.val_ofNat, Nat.mod_eq_of_lt lX1]
  have vT : (input L.tS).val = bitsVal input L.tBits := by
    rw [pT, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the flags
  have fC := hg _ (mem_flag (List.mem_cons_self ..))
  have fI := hg _ (mem_flag (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Gadget.Sem, linSum, h0] at fC fI
  have hC : input L.cmpS = 1 := by grind
  have hI : input L.infS = 0 := by grind
  -- `N` and its parts
  have hA := bitsVal_take_drop input L.sigBits 384
  have hB := bitsVal_take_drop input (L.sigBits.drop 384) 381
  have hAlt : bitsVal input (L.sigBits.take 384) < 2 ^ 384 := by
    have := bitsVal_lt bX0; rwa [hl0] at this
  have hClt : bitsVal input ((L.sigBits.drop 384).take 381) < 2 ^ 381 := by
    have := bitsVal_lt bX1; rwa [hl1] at this
  have hmod0 : bitsVal input L.sigBits % 2 ^ 384 = (input L.sOut).val := by
    rw [vX0, hA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAlt]; rfl
  have hdiv : bitsVal input L.sigBits / 2 ^ 384 = bitsVal input (L.sigBits.drop 384) := by
    rw [hA, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hAlt, Nat.zero_add]
  have hmod1 : bitsVal input L.sigBits / 2 ^ 384 % 2 ^ 381 = (input (L.sOut + 1)).val := by
    rw [vX1, hdiv, hB, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hClt]; rfl
  have tb : ∀ t, t < 768 → (bitsVal input L.sigBits).testBit t = decide ((input (L.sigAt t)).val = 1) :=
    fun t ht => bitsVal_testBit hb t (by rw [hl]; exact ht)
  have hNlt : bitsVal input L.sigBits < 2 ^ 768 := by have := bitsVal_lt hb; rwa [hl] at this
  have hbytes : beNat (beBytes 96 (bitsVal input L.sigBits)) = bitsVal input L.sigBits := by
    rw [beNat_beBytes, pow_768, Nat.mod_eq_of_lt hNlt]
  -- the curve
  simp only [Layout.curveRes, vanish_append] at hcv
  have e1 := eq2_sound hcv.1
  have e2 := eq2_sound hcv.2
  simp only [X2.ev_mul, X2.ev_add, X2.ev_lit] at e1 e2
  have hcurve : X2.ev input L.sPt.y * X2.ev input L.sPt.y =
      X2.ev input L.sPt.x * X2.ev input L.sPt.x * X2.ev input L.sPt.x + b2 := by
    rw [e2, e1]
  -- the sign
  simp only [Layout.signRes, Vanish, List.forall_mem_cons] at hsg
  obtain ⟨r1, r2, r3, r4, -⟩ := hsg
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, Ex.ev_var, Ex.ev_one, ev_two] at r1 r2 r3 r4
  have hy0 := (step_sound (hst 0 (by decide))).1.2
  have hsb : input L.sgnS = 0 ∨ input L.sgnS = 1 :=
    bit_of_val (hb _ (getD_mem (by rw [hl]; decide)))
  have hsign := sign_eq hy0 hsb (by rw [vT]; exact lT) r1 r2 r3 r4
  exact ⟨beBytes_length 96 _,
    by rw [hbytes, tb 767 (by decide)]; show decide ((input L.cmpS).val = 1) = true; rw [hC]; decide,
    by rw [hbytes, tb 766 (by decide)]; show decide ((input L.infS).val = 1) = false; rw [hI]; decide,
    by rw [hbytes]; exact hmod1,
    by rw [hbytes]; exact hmod0,
    hcurve,
    by rw [hbytes, tb 765 (by decide)]; exact hsign,
    smul_sound hst hcn⟩

end Sound

/-! ## The witness -/

/-- An `Fp2` element into slots `s, s + 1`. -/
def put2 (a : Array Fp) (s : Nat) (v : Fp2) : Array Fp := (a.set! s v.c0).set! (s + 1) v.c1

/-- The steps of `[r] S`: per step `j`, the doubling's slope, inverse, `x`, `y`, and at a step
with an addition the addition's. -/
def putSteps (L : Layout) (a : Array Fp) (x y : Fp2) : Array Fp :=
  ((List.range nSteps).foldl (fun (st : Array Fp × Fp2 × Fp2) j =>
    let (a, xq, yq) := st
    let b := L.stepBase j
    let i := Fp2.inv (yq + yq)
    let xx := xq * xq
    let l := (xx + xx + xx) * i
    let xd := l * l - xq - xq
    let yd := l * (xq - xd) - yq
    let a := put2 (put2 (put2 (put2 a b l) (b + 2) i) (b + 4) xd) (b + 6) yd
    if hasAdd j then
      let i := Fp2.inv (x - xd)
      let l := (y - yd) * i
      let x3 := l * l - xd - x
      let y3 := l * (xd - x3) - yd
      (put2 (put2 (put2 (put2 a (b + 8) l) (b + 10) i) (b + 12) x3) (b + 14) y3, x3, y3)
    else (a, xd, yd)) (a, x, y)).1

/-- **The witness**: `S` and the private slots for the 96-byte signature `sig`, written into `a`
(which holds the public bits); `none` when `sig` does not decode to an affine point. -/
def fill (L : Layout) (sig : List UInt8) (a : Array Fp) : Option (Array Fp) :=
  match decodeG2 sig with
  | some (.aff x y) =>
    let z : Fp := if y.c1 = 0 then 1 else 0
    let w : Fp := if y.c1 = 0 then 0 else Fp.inv y.c1
    let m : Fp := if y.c1 = 0 then y.c0 else y.c1
    let t : Fp := if Fp.lexLarge m then -m else m
    let a := put2 (put2 a L.sOut x) (L.sOut + 2) y
    let a := put2 a L.base (x * x)
    let a := (((a.set! L.zS z).set! L.wS w).set! L.mS m).set! L.tS t
    let a := (List.range 380).foldl
      (fun a k => a.set! (L.base + 6 + k) (if t.val.testBit k then 1 else 0)) a
    let a := putLt a L.ltX0 x.c0.val p
    let a := putLt a L.ltX1 x.c1.val p
    let a := putLt a L.ltT t.val ((p + 1) / 2)
    some (putSteps L a x y)
  | _ => none

/-! ## Known answers -/

#guard size == 4622

/-- A layout for the test: the one, the 768 signature bits at `1 .. 768`, `S` at `769 .. 772`. -/
def testLayout : Layout := ⟨(List.range 768).map (1 + ·), 769, 773⟩

def testSize : Nat := 773 + size

/-- The signature's gadgets alone, with bit checks on the signature slots. -/
def testCircuit : QCircuit p :=
  compile (fun _ _ => 0) (testLayout.sigBits.map Gadget.bool ++ testLayout.gadgets) testSize (0, 0)
    testLayout.sigBits

def testInput (sig : List UInt8) : Option (Array Fp) :=
  let N := beNat sig
  let a := (Array.replicate testSize (0 : Fp)).set! 0 1
  let a := (List.range 768).foldl (fun a t => a.set! (1 + t) (if N.testBit t then 1 else 0)) a
  fill testLayout sig a

def sepoliaSig : List UInt8 := Vectors.unhex Vectors.sepoliaSignature

def sepoliaInput : Option (Array Fp) := testInput sepoliaSig

#guard sepoliaInput.map (checksVanish testCircuit) == some true
-- the committed `S` is the specification's decoding
#guard (sepoliaInput.map fun a => (XPt.slot 769).ev (fun s => a.getD s 0)) == decodeG2 sepoliaSig
-- one signature bit changed: bit 0 (the low bit of `x.c0`), bit 765 (the sign)
#guard sepoliaInput.map (fun a => checksVanish testCircuit (a.set! 1 ((1 : Fp) - a[1]!))) == some false
#guard sepoliaInput.map (fun a => checksVanish testCircuit (a.set! 766 ((1 : Fp) - a[766]!))) == some false

end Dsig.Sidecar.Bls.Sig
