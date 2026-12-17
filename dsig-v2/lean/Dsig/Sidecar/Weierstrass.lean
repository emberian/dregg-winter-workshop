import Dsig.Sidecar.Bits
import Dsig.Sidecar.Prime
import Dsig.Sidecar.WeierstrassProg
import Dsig.Sidecar.LtTree

/-!
# `Dsig.Sidecar.Weierstrass` — ECDSA on a short Weierstrass curve as a layered circuit over `F_p`

`circuit I` is one signature for the prime-field sidecar prover, over the curve's own base field
`p`, compiled (`Sidecar.compile`) from the programs of `Dsig.Sidecar.WeierstrassProg` (the
curve's complete formulas `I.F`), booleanity, packing and less-than checks on committed bits. It
checks `e G + r Q - s R = O` with `R = (r, y_R)` on the curve. The instances are secp256k1
(`Dsig.Sidecar.Secp256k1`) and P-256 (`Dsig.Sidecar.P256`); an instance `I : Inst p` brings the
affine curve, its formulas, the program of its curve equation, the primality of `p`, and where
the bits of `r`, `s` and `y_R` and the public bits sit.

`sound`: on every input on which `circuit I` holds, every committed bit slot holds `0` or `1`,
and `RelY` (`Dsig.Curves.Weierstrass`) holds of the committed `Q = (Q_x, Q_y)`, `e`, `r`, `s` and
`y_R`. `pubBits_bits`: the public slots are bits. `batch_sound`: the same for `n` signatures in
power-of-two blocks (`stack n (circuit I) (circuit I).lgStride`), each copy with its own one.

## Input slots (one signature)

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 256` | bits of `Q_x`, `t`-th at `1 + t` (least significant first) |
| `257 .. 512` | bits of `Q_y` |
| `513 .. 768` | bits of `e` |
| `769 .. 1536` | bits of `r` (from `I.rBase`), `s` (from `I.sBase`) and `y_R` (`I.yLow ++ I.yHigh`) |
| `1537 .. 1543` | `Q_x, Q_y, r, s, y_R, r⁻¹, s⁻¹` as field elements |
| `1544 .. 1555` | `G + Q`, `G - R`, `Q - R`, `G + Q - R` (projective, three slots each) |
| `1556 .. 1942` | the accumulator `A_c` after `2 c` bit positions, `c = 0 .. 128`, three slots each |
| `1943 .. 3227` | less-than witnesses for `Q_x, Q_y, y_R < p` and `r, s < n`: the bits of `c - 1 - x`, a carry |

`linkRange = (1, 768)`: `Q_x | Q_y | e`. `pubBits` are slots `1 .. I.pubLen`.

## Checks

* every committed bit `b` satisfies `b * b = b`;
* `Q_x, Q_y, r, s, y_R` are the integers of their bits, below `p` (and `r, s` below `n`);
* `Q` and `R = (r, y_R)` on the curve (`I.curveProg`); `r r⁻¹` and `s s⁻¹` equal slot `0`, the one;
* the four table sums by complete addition; `A_0 = O`;
* `A_{c + 1}` is two ladder steps from `A_c` (selections read the bits of `e`, `r`, `s` at
  positions `255 - 2 c` and `254 - 2 c`); the `Z` of `A_128` is zero.
-/

namespace Dsig.Sidecar.Weierstrass

open Dsig.Curves.FieldProg Dsig.Curves.Weierstrass Dsig.Emit.P256

set_option autoImplicit false

/-! ## Layout -/

def slots (base n : Nat) : List Nat := (List.range n).map (base + ·)

def qxSlots : List Nat := slots 1 256
def qySlots : List Nat := slots 257 256
def eSlots : List Nat := slots 513 256

/-- **A curve instance.** Who discharges each field: the instance's module proves `prime` (a
Pocklington certificate, `Dsig.Sidecar.Prime`), `curve_sound` (the program's zero is the curve
equation of `C`) and the bounds by evaluation; the layout fields are its choice. -/
structure Inst (p : Nat) [NeZero p] where
  /-- The affine curve of the specification (`Curve.ecdsaVerify`). -/
  C : Curve
  /-- Its complete projective formulas. -/
  F : Formulas p
  prime : Dsig.Sidecar.Prime.IsPrime p
  n_pos : 1 ≤ C.n
  n_lt : C.n < p
  big : 2 ^ 130 < p
  small : p < 2 ^ 256
  /-- Reads `x, y` (registers `0, 1`) and leaves zero in `curveOut` exactly on the curve. -/
  curveProg : List FOp
  curveOut : Nat
  curve_sound : ∀ (w : Nat → BitVec 64) (x y : Fin p),
    (evalProg w [x, y] curveProg).getD curveOut 0 = 0 → C.onCurve x.val y.val = true
  rBase : Nat
  sBase : Nat
  /-- The first of the field-element slots `x_Q, y_Q, r, s, y_R, r⁻¹, s⁻¹`, then the table and
  the accumulators. -/
  fb : Nat
  /-- Compact: `y_R` is one field-element slot with no bits, and the four comparisons are
  computed in the circuit's layers (`LtTree.cmpGadget`) with no committed witness. Otherwise
  `y_R` has 256 committed bits, compared with `p` like `Q_x, Q_y, r, s`, each by committed
  less-than witnesses (`Bits.ltGadgets`) after the accumulators. -/
  compact : Bool
  /-- The bits of `y_R`, least significant first, are `yLow ++ yHigh`; `yLow` sits between the
  bits of `e` and `r` in the order of the booleanity checks. -/
  yLow : List Nat
  yHigh : List Nat
  y_len : compact = false → yLow.length + yHigh.length = 256
  /-- The public bits are slots `1 .. pubLen`, all committed bits. -/
  pubLen : Nat
  pub_mem : ∀ t, t < pubLen →
    t + 1 ∈ qxSlots ++ qySlots ++ eSlots ++ yLow ++ slots rBase 256 ++ slots sBase 256 ++ yHigh

section Circuit

variable {p : Nat} [NeZero p] (I : Inst p)

def xQ : Nat := I.fb
def yQ : Nat := I.fb + 1
def rF : Nat := I.fb + 2
def sF : Nat := I.fb + 3
def yR : Nat := I.fb + 4
def rInv : Nat := I.fb + 5
def sInv : Nat := I.fb + 6
def t3s : List Nat := [I.fb + 7, I.fb + 8, I.fb + 9]
def t5s : List Nat := [I.fb + 10, I.fb + 11, I.fb + 12]
def t6s : List Nat := [I.fb + 13, I.fb + 14, I.fb + 15]
def t7s : List Nat := [I.fb + 16, I.fb + 17, I.fb + 18]
/-- `G + Q`, `G - R`, `Q - R`, `G + Q - R`. -/
def tSlots : List Nat := t3s I ++ t5s I ++ t6s I ++ t7s I
/-- The accumulator after `2 c` bit positions. -/
def acc (c : Nat) : List Nat := [I.fb + 19 + 3 * c, I.fb + 20 + 3 * c, I.fb + 21 + 3 * c]

def ltQx : LtWit := ⟨I.fb + 406, 256⟩
def ltQy : LtWit := ⟨I.fb + 663, 256⟩
def ltY : LtWit := ⟨I.fb + 920, 256⟩
def ltR : LtWit := ⟨I.fb + 1177, 256⟩
def ltS : LtWit := ⟨I.fb + 1434, 256⟩

def lws : List LtWit := [ltQx I, ltQy I, ltY I, ltR I, ltS I]

/-- The slots: the accumulators end at `fb + 405`; the less-than witnesses take `1285` more. -/
def inSize : Nat := if I.compact then I.fb + 406 else I.fb + 1691

def rSlots : List Nat := slots I.rBase 256
def sSlots : List Nat := slots I.sBase 256
def yBits : List Nat := I.yLow ++ I.yHigh

/-- Selections read bit `k` of word `w`: words `0 .. 3` are `e`, `4 .. 7` are `r`, `8 .. 11` are
`s` (other words fold onto `s`, so every selection reads a committed bit). -/
def bit (w k : Nat) : Nat :=
  if w < 4 then 513 + 64 * w + k else if w < 8 then I.rBase + 64 * (w - 4) + k
  else I.sBase + 64 * ((w - 8) % 4) + k

/-- The bits of `Q`, `e`, `r`, `s` and `y_R`. -/
def coreBits : List Nat := qxSlots ++ qySlots ++ eSlots ++ I.yLow ++ rSlots I ++ sSlots I ++ I.yHigh

/-- Every committed bit. -/
def bitSlots : List Nat := coreBits I ++ if I.compact then [] else (lws I).flatMap fun z => z.zs ++ z.carries

def onCurveG (x y : Nat) : Gadget p := .prog [x, y] I.curveProg [] [I.curveOut]

/-- `x i` in register 2. -/
def invProg : List FOp := [.mul 0 1]

/-- `x i = 1`: register 2 equals slot `0`, the one. -/
def inv (x i : Nat) : Gadget p := .prog [x, i] invProg [(2, 0)] []

def tableG : Gadget p :=
  .prog [xQ I, yQ I, rF I, yR I] (tableProg I.F I.C.gx I.C.gy) ((tabOut I.F).zip (tSlots I)) []

/-- `A_0 = O`. -/
def acc0 : List (Gadget p) := [.lin [(I.fb + 19, 1)], .lin [(I.fb + 20, 1), (0, -1)], .lin [(I.fb + 21, 1)]]

/-- Segment inputs: `x_Q, y_Q, r, y_R`, the four table sums, `A_c` (registers `0 .. 18`). -/
def segIns (c : Nat) : List Nat := [xQ I, yQ I, rF I, yR I] ++ tSlots I ++ acc I c

/-- Registers `19 .. 23`: `0, 1, g_x, g_y, -y_R`. -/
def prefixOps : List FOp := [.const 0, .const 1, .const I.C.gx, .const I.C.gy, .sub 19 3]

/-- The table's registers: `O = (19, 20, 19)`, `G = (21, 22, 20)`, `Q = (0, 1, 20)`, `G + Q`,
`-R = (2, 23, 20)`, `G - R`, `Q - R`, `G + Q - R`. -/
def segTbl : List Nat :=
  [19, 20, 19, 21, 22, 20, 0, 1, 20, 4, 5, 6, 2, 23, 20, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The bit positions of segment `c`: `255 - 2 c` and `254 - 2 c`. -/
def segPos (c : Nat) : List Nat := (positions.drop (2 * c)).take 2

def segOps (c : Nat) : List FOp × List Nat :=
  let l := ladderOps I.F segTbl [16, 17, 18] (segPos c) 24
  (prefixOps I ++ l.1, l.2)

/-- Segment `c`: `A_{c + 1}` is two ladder steps from `A_c`. -/
def seg (c : Nat) : Gadget p := .prog (segIns I c) (segOps I c).1 ((segOps I c).2.zip (acc I (c + 1))) []

/-- The `Z` of `A_128` is zero. -/
def final : Gadget p := .lin [(I.fb + 21 + 3 * 128, 1)]

def packs : List (Gadget p) :=
  [pack qxSlots (xQ I), pack qySlots (yQ I), pack (rSlots I) (rF I), pack (sSlots I) (sF I)] ++
    if I.compact then [] else [pack (yBits I) (yR I)]

/-- The four comparisons computed in the layers (compact). -/
def cmps : List (Gadget p) :=
  [LtTree.cmpGadget qxSlots 8 p, LtTree.cmpGadget qySlots 8 p, LtTree.cmpGadget (rSlots I) 8 I.C.n,
    LtTree.cmpGadget (sSlots I) 8 I.C.n]

/-- The five comparisons by committed witnesses. -/
def ltWits : List (Gadget p) :=
  ltGadgets qxSlots (ltQx I) p ++ ltGadgets qySlots (ltQy I) p ++ ltGadgets (yBits I) (ltY I) p ++
    ltGadgets (rSlots I) (ltR I) I.C.n ++ ltGadgets (sSlots I) (ltS I) I.C.n

def lts : List (Gadget p) := if I.compact then cmps I else ltWits I

def points : List (Gadget p) :=
  [onCurveG I (xQ I) (yQ I), onCurveG I (rF I) (yR I), inv (rF I) (rInv I), inv (sF I) (sInv I), tableG I]

def gadgets : List (Gadget p) :=
  (bitSlots I).map Gadget.bool ++ packs I ++ lts I ++ points I ++ acc0 I ++ (List.range 128).map (seg I) ++
    [final I]

/-- **The per-signature circuit.** -/
def circuit : QCircuit p :=
  compile (bit I) (gadgets I) (inSize I) (1, 768) ((List.range I.pubLen).map (· + 1))

end Circuit

/-! ## Soundness -/

section Sound

variable {p : Nat} [NeZero p] (I : Inst p) {input : Nat → Fin p}

def slotPt (input : Nat → Fin p) (l : List Nat) : P3 p :=
  ⟨input (l.getD 0 0), input (l.getD 1 0), input (l.getD 2 0)⟩

/-- The table the segments read. -/
def circTbl (input : Nat → Fin p) : Tbl p :=
  ⟨⟨Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p 0⟩, gRaw I.C.gx I.C.gy, ⟨input (xQ I), input (yQ I), Fin.ofNat p 1⟩,
   slotPt input (t3s I), ⟨input (rF I), Fin.ofNat p 0 - input (yR I), Fin.ofNat p 1⟩, slotPt input (t5s I),
   slotPt input (t6s I), slotPt input (t7s I)⟩

theorem slots_getD (base n i : Nat) (hi : i < n) : (slots base n).getD i 0 = base + i := by
  simp [slots, List.getD_eq_getElem?_getD, hi]

theorem mem_slots {base n x : Nat} (h1 : base ≤ x) (h2 : x < base + n) : x ∈ slots base n :=
  List.mem_map.2 ⟨x - base, List.mem_range.2 (by omega), by omega⟩

omit [NeZero p] in
theorem mem_slots_iff {base n x : Nat} : x ∈ slots base n ↔ base ≤ x ∧ x < base + n := by
  simp only [slots, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨x - base, by omega, by omega⟩

omit [NeZero p] in
theorem slots_length (base n : Nat) : (slots base n).length = n := by simp [slots]

theorem one_val (h : 2 ≤ p) : (1 : Fin p).val = 1 := by
  rw [show (1 : Fin p) = Fin.ofNat p 1 from rfl, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem val_le_one (h : 2 ≤ p) {x : Fin p} (hx : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases hx with rfl | rfl
  · simp
  · simp [one_val h]

theorem val_eq_one_iff (h : 2 ≤ p) (x : Fin p) : x.val = 1 ↔ x = 1 := by
  constructor
  · intro hx; apply Fin.ext; rw [hx, one_val h]
  · rintro rfl; exact one_val h

theorem lin_zero {x : Fin p} (h : 1 * x + 0 = 0) : x = 0 := by grind
theorem lin_one {x : Fin p} (h : 1 * x + (-1 * 1 + 0) = 0) : x = 1 := by grind

theorem ne_zero_of_mul_one (h2 : 2 ≤ p) {x i : Fin p} (h : x * i = 1) : x ≠ 0 := by
  intro hx; subst hx
  have := congrArg Fin.val h
  simp only [Fin.val_mul, Fin.val_zero, Nat.zero_mul, Nat.zero_mod, one_val h2] at this
  exact absurd this (by omega)

/-- The selection bit of every word lands on a committed bit of `e`, `r` or `s`. -/
theorem bit_mem (w k : Nat) (hk : k < 64) :
    bit I w k ∈ eSlots ∨ bit I w k ∈ rSlots I ∨ bit I w k ∈ sSlots I := by
  unfold bit
  split
  · left; exact mem_slots (by omega) (by omega)
  · split
    · right; left; exact mem_slots (by omega) (by omega)
    · right; right; have := Nat.mod_lt (w - 8) (show 0 < 4 by decide); exact mem_slots (by omega) (by omega)

theorem selBool_of {bit' : Nat → Nat → Nat}
    (h : ∀ s k, k < 64 → input (bit' s k) = 0 ∨ input (bit' s k) = 1) (ops : List FOp) :
    SelBool bit' input ops :=
  fun _ _ s k _ _ _ hk => h s k hk

theorem invProg_eval (w : Nat → BitVec 64) (x i : Fin p) :
    (evalProg w [x, i] invProg).getD 2 0 = x * i := by
  simp [evalProg, evalOp, invProg, List.getD_eq_getElem?_getD]

/-- The final accumulator registers of a segment. -/
def outAcc : List Nat := stepOutAt I.F (24 + stepLen I.F)

/-- The segment's table registers hold `circTbl`, its accumulator registers `A_c`. -/
theorem seg_eval (w : Nat → BitVec 64) (c : Nat) :
    pt3 (evalProg w ((segIns I c).map input) (segOps I c).1) (segOps I c).2 =
      ladder I.F (circTbl I input) (slotPt input (acc I c)) (bitsAt w (segPos c)) := by
  generalize hV : evalProg w ((segIns I c).map input) (prefixOps I) = V
  have hV' : V = (segIns I c).map input ++ [Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p I.C.gx, Fin.ofNat p I.C.gy,
      Fin.ofNat p 0 - input (yR I)] := by
    rw [← hV]
    simp [evalProg, evalOp, prefixOps, segIns, tSlots, t3s, t5s, t6s, t7s, acc, List.getD_eq_getElem?_getD, yR]
  have lV : V.length = 24 := by rw [hV']; simp [segIns, tSlots, t3s, t5s, t6s, t7s, acc]
  have e := ladderOps_eval I.F w (tbl := segTbl) rfl (segPos c) V [16, 17, 18]
    (by intro r hr; rw [lV]; simp [segTbl] at hr; omega) (by intro r hr; rw [lV]; simp at hr; omega) rfl
  rw [lV] at e
  have ht : tblAt V segTbl = circTbl I input := by
    rw [hV']
    simp [tblAt, pt3, segTbl, circTbl, segIns, tSlots, acc, slotPt, t3s, t5s, t6s, t7s, gRaw,
      List.getD_eq_getElem?_getD]
  have ha : pt3 V [16, 17, 18] = slotPt input (acc I c) := by
    rw [hV']; simp [pt3, segIns, tSlots, t3s, t5s, t6s, t7s, acc, slotPt, List.getD_eq_getElem?_getD]
  rw [ht, ha] at e
  rw [← e, segOps]
  dsimp only
  rw [evalProg_append, hV]

theorem segPos_eq (c : Nat) (hc : c < 128) : ∃ i j, segPos c = [i, j] := by
  have hl : (segPos c).length = 2 := by simp [segPos, positions]; omega
  match h : segPos c, hl with
  | [i, j], _ => exact ⟨i, j, rfl⟩

theorem segOps_out (c : Nat) (hc : c < 128) : (segOps I c).2 = outAcc I := by
  obtain ⟨i, j, h⟩ := segPos_eq c hc
  simp only [segOps, h, ladderOps, outAcc]

theorem take_segPos (c : Nat) : positions.take (2 * c) ++ segPos c = positions.take (2 * (c + 1)) := by
  rw [segPos, show 2 * (c + 1) = 2 * c + 2 by omega, List.take_add]

theorem chain (T : Tbl p) (A : Nat → P3 p) (w : Nat → BitVec 64)
    (hstep : ∀ c, c < 128 → A (c + 1) = ladder I.F T (A c) (bitsAt w (segPos c))) :
    ∀ c, c ≤ 128 → A c = ladder I.F T (A 0) (bitsAt w (positions.take (2 * c)))
  | 0, _ => rfl
  | c + 1, hc => by
    rw [hstep c (by omega), chain T A w hstep c (by omega), ← ladder_append, bitsAt, bitsAt, bitsAt,
      ← List.map_append, take_segPos]

theorem mem_positions {i : Nat} (h : i ∈ positions) : i < 256 := by
  simpa [positions] using h

/-- The selections read the bits of the committed scalars. -/
theorem bitsAt_eq (h2 : 2 ≤ p) (hb : Bits input (eSlots ++ rSlots I ++ sSlots I)) :
    bitsAt (wOf (bit I) input) positions =
      msbBits (bitsVal input eSlots) (bitsVal input (rSlots I)) (bitsVal input (sSlots I)) := by
  simp only [bitsAt, msbBits]
  apply List.map_congr_left
  intro i hi
  have hi : i < 256 := mem_positions hi
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : i / 64 < 4 := by omega
  rw [bitOf_wOf (bit I) input _ _ h64, bitOf_wOf (bit I) input _ _ h64, bitOf_wOf (bit I) input _ _ h64]
  have be : bit I (i / 64) (i % 64) = 513 + i := by simp only [bit, hd, ite_true]; omega
  have br : bit I (4 + i / 64) (i % 64) = I.rBase + i := by
    simp only [bit, show ¬ (4 + i / 64 < 4) by omega, show 4 + i / 64 < 8 by omega, ite_false, ite_true]; omega
  have bs : bit I (8 + i / 64) (i % 64) = I.sBase + i := by
    simp only [bit, show ¬ (8 + i / 64 < 4) by omega, show ¬ (8 + i / 64 < 8) by omega, ite_false,
      show 8 + i / 64 - 8 = i / 64 by omega, Nat.mod_eq_of_lt hd]; omega
  have hE : Bits input eSlots := hb.mono fun x hx => by simp [hx]
  have hR : Bits input (rSlots I) := hb.mono fun x hx => by simp [hx]
  have hS : Bits input (sSlots I) := hb.mono fun x hx => by simp [hx]
  rw [be, br, bs, bitsVal_testBit hE i (by simp [eSlots, slots, hi]),
    bitsVal_testBit hR i (by simp [rSlots, slots, hi]), bitsVal_testBit hS i (by simp [sSlots, slots, hi]),
    eSlots, rSlots, sSlots, slots_getD _ _ _ hi, slots_getD _ _ _ hi, slots_getD _ _ _ hi]
  simp only [val_eq_one_iff h2]

end Sound

/-! ### The circuit -/

section Main

variable {p : Nat} [NeZero p] (I : Inst p) {input : Nat → Fin p}

theorem mem_bool {s : Nat} (h : s ∈ bitSlots I) : Gadget.bool s ∈ gadgets I := by
  simp only [gadgets, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨s, h, rfl⟩)))))
theorem mem_packs {g : Gadget p} (h : g ∈ packs I) : g ∈ gadgets I := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem mem_lts {g : Gadget p} (h : g ∈ lts I) : g ∈ gadgets I := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem mem_points {g : Gadget p} (h : g ∈ points I) : g ∈ gadgets I := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem mem_acc0 {g : Gadget p} (h : g ∈ acc0 I) : g ∈ gadgets I := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inr h))
theorem mem_seg {c : Nat} (h : c < 128) : seg I c ∈ gadgets I := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inr (List.mem_map_of_mem (List.mem_range.2 h)))
theorem mem_final : final I ∈ gadgets I := by
  simp only [gadgets, List.mem_append]; exact Or.inr (List.mem_singleton_self _)

theorem mem_core {s : Nat} (h : s ∈ coreBits I) : s ∈ bitSlots I := by
  simp only [bitSlots, List.mem_append]; exact Or.inl h

/-- **Soundness of the per-signature circuit.** On every input on which `circuit I` holds, every
committed bit slot holds `0` or `1`, and the committed key `Q` (slots `1 .. 512`), digest `e`
(`513 .. 768`), `r` and `s`, read as little-endian integers, and some `y_R` satisfy `RelY`: `Q`
and `R = (r, y_R)` are on the curve with canonical coordinates, `r, s ∈ [1, n)`, `e < 2^256`,
and `e G + r Q - s R`, by the complete formulas, is the identity. `y_R` is the value of slot
`yR I`, and outside the compact mode also the integer of the bits `yBits I`. -/
theorem sound (h : (circuit I).Holds input) :
    Bits input (bitSlots I) ∧ ∃ y, (input (yR I)).val = y ∧ (I.compact = false → y = bitsVal input (yBits I)) ∧
      RelY I.C I.F (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots)
        (bitsVal input (rSlots I)) (bitsVal input (sSlots I)) y := by
  have h2 : 2 ≤ p := I.prime.two_le
  have mem : ∀ g, g ∈ gadgets I → g.Sem (bit I) input :=
    compile_sound (bit I) (gadgets I) (inSize I) _ _ input h
  have h0 : input 0 = 1 := h.1
  have hbF : ∀ s ∈ bitSlots I, input s = 0 ∨ input s = 1 := fun s hm =>
    Dsig.Sidecar.Prime.fin_idem I.prime (mem (.bool s) (mem_bool I hm))
  have hbits : Bits input (bitSlots I) := fun s hm => val_le_one h2 (hbF s hm)
  have hsel : ∀ s k, k < 64 → input (bit I s k) = 0 ∨ input (bit I s k) = 1 := fun s k hk =>
    hbF _ (mem_core I (by rcases bit_mem I s k hk with m | m | m <;> simp [coreBits, m]))
  have hselb : ∀ ops, SelBool (bit I) input ops := selBool_of hsel
  have hcore : ∀ l : List Nat, (∀ x ∈ l, x ∈ coreBits I) → Bits input l := fun l hl =>
    hbits.mono fun x hx => mem_core I (hl x hx)
  have hq : 2 ^ 130 < p := I.big
  have hp256 : p ≤ 2 ^ (128 * 2) := Nat.le_of_lt I.small
  have hn256 : I.C.n ≤ 2 ^ (128 * 2) := Nat.le_of_lt (Nat.lt_trans I.n_lt I.small)
  have hltm : ∀ g, g ∈ lts I → g.Sem (bit I) input := fun g hg => mem g (mem_lts I hg)
  have bQx : Bits input qxSlots := hcore _ fun x hx => by simp [coreBits, hx]
  have bQy : Bits input qySlots := hcore _ fun x hx => by simp [coreBits, hx]
  have bE : Bits input eSlots := hcore _ fun x hx => by simp [coreBits, hx]
  have bR : Bits input (rSlots I) := hcore _ fun x hx => by simp [coreBits, hx]
  have bS : Bits input (sSlots I) := hcore _ fun x hx => by simp [coreBits, hx]
  have hpk : ∀ g, g ∈ packs I → g.Sem (bit I) input := fun g hg => mem g (mem_packs I hg)
  -- the integers below `p` and `n`, and `y_R`
  obtain ⟨lQx, lQy, lR, lS, y, vY, lY, hyB⟩ : bitsVal input qxSlots < p ∧ bitsVal input qySlots < p ∧
      bitsVal input (rSlots I) < I.C.n ∧ bitsVal input (sSlots I) < I.C.n ∧
      ∃ y, (input (yR I)).val = y ∧ y < p ∧ (I.compact = false → y = bitsVal input (yBits I)) := by
    cases hc : I.compact
    · -- committed less-than witnesses
      have hl : lts I = ltWits I := by simp [lts, hc]
      have hz : ∀ z ∈ lws I, Bits input z.zs ∧ Bits input z.carries := by
        intro z hz
        refine ⟨hbits.mono fun x hx => ?_, hbits.mono fun x hx => ?_⟩
        · simp only [bitSlots, hc, List.mem_append, List.mem_flatMap, Bool.false_eq_true, ite_false]
          exact Or.inr ⟨z, hz, Or.inl hx⟩
        · simp only [bitSlots, hc, List.mem_append, List.mem_flatMap, Bool.false_eq_true, ite_false]
          exact Or.inr ⟨z, hz, Or.inr hx⟩
      have bY : Bits input (yBits I) := hcore _ fun x hx => by
        rcases List.mem_append.1 hx with m | m <;> simp [coreBits, m]
      have hw : ∀ g, g ∈ ltWits I → g.Sem (bit I) input := fun g hg => hltm g (hl ▸ hg)
      have zQx := hz (ltQx I) (by simp [lws])
      have zQy := hz (ltQy I) (by simp [lws])
      have zY := hz (ltY I) (by simp [lws])
      have zR := hz (ltR I) (by simp [lws])
      have zS := hz (ltS I) (by simp [lws])
      have lQx := lt_sound (bits := qxSlots) (z := ltQx I) (c := p) hq h0 bQx zQx.1 zQx.2
        (by simp [qxSlots, slots, LtWit.nch, ltQx]) (by omega) (by simpa [LtWit.nch, ltQx] using hp256)
        (fun g hg => hw g (by unfold ltWits; simp only [List.mem_append, hg, true_or]))
      have lQy := lt_sound (bits := qySlots) (z := ltQy I) (c := p) hq h0 bQy zQy.1 zQy.2
        (by simp [qySlots, slots, LtWit.nch, ltQy]) (by omega) (by simpa [LtWit.nch, ltQy] using hp256)
        (fun g hg => hw g (by unfold ltWits; simp only [List.mem_append, hg, true_or, or_true]))
      have lY := lt_sound (bits := yBits I) (z := ltY I) (c := p) hq h0 bY zY.1 zY.2
        (by simp only [yBits, List.length_append, I.y_len hc]; simp [LtWit.nch, ltY]) (by omega)
        (by simpa [LtWit.nch, ltY] using hp256)
        (fun g hg => hw g (by unfold ltWits; simp only [List.mem_append, hg, true_or, or_true]))
      have lR := lt_sound (bits := rSlots I) (z := ltR I) (c := I.C.n) hq h0 bR zR.1 zR.2
        (by simp [rSlots, slots, LtWit.nch, ltR]) I.n_pos (by simpa [LtWit.nch, ltR] using hn256)
        (fun g hg => hw g (by unfold ltWits; simp only [List.mem_append, hg, true_or, or_true]))
      have lS := lt_sound (bits := sSlots I) (z := ltS I) (c := I.C.n) hq h0 bS zS.1 zS.2
        (by simp [sSlots, slots, LtWit.nch, ltS]) I.n_pos (by simpa [LtWit.nch, ltS] using hn256)
        (fun g hg => hw g (by unfold ltWits; simp only [List.mem_append, hg, or_true]))
      have pY := pack_sound (hpk _ (by simp [packs, hc]) : (pack (q := p) (yBits I) (yR I)).Sem (bit I) input)
      refine ⟨lQx, lQy, lR, lS, _, rfl, ?_, fun _ => ?_⟩
      · exact (input (yR I)).isLt
      · rw [pY, Fin.val_ofNat, Nat.mod_eq_of_lt lY]
    · -- comparisons in the layers
      have hl : lts I = cmps I := by simp [lts, hc]
      have hw : ∀ g, g ∈ cmps I → g.Sem (bit I) input := fun g hg => hltm g (hl ▸ hg)
      have hpb : p < 2 ^ qxSlots.length := by simpa [qxSlots, slots] using I.small
      have hnb : I.C.n < 2 ^ (rSlots I).length := by simpa [rSlots, slots] using Nat.lt_trans I.n_lt I.small
      have lQx := LtTree.cmp_sound (k := 8) h2 (by simp [qxSlots, slots]) hpb h0 bQx (hselb _)
        (hw _ (by simp [cmps]))
      have lQy := LtTree.cmp_sound (k := 8) h2 (by simp [qySlots, slots])
        (by simpa [qySlots, slots] using I.small) h0 bQy (hselb _) (hw _ (by simp [cmps]))
      have lR := LtTree.cmp_sound (k := 8) h2 (by simp [rSlots, slots]) hnb h0 bR (hselb _)
        (hw _ (by simp [cmps]))
      have lS := LtTree.cmp_sound (k := 8) h2 (by simp [sSlots, slots])
        (by simpa [sSlots, slots] using Nat.lt_trans I.n_lt I.small) h0 bS (hselb _) (hw _ (by simp [cmps]))
      exact ⟨lQx, lQy, lR, lS, _, rfl, (input (yR I)).isLt, fun h => absurd h (by simp)⟩
  -- the packed field elements
  have pQx := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) qxSlots (xQ I)).Sem (bit I) input)
  have pQy := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) qySlots (yQ I)).Sem (bit I) input)
  have pR := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) (rSlots I) (rF I)).Sem (bit I) input)
  have pS := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) (sSlots I) (sF I)).Sem (bit I) input)
  refine ⟨hbits, y, vY, hyB, ?_⟩
  have pY : input (yR I) = Fin.ofNat p y := Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt lY, vY])
  generalize hQx : bitsVal input qxSlots = Qx at lQx pQx
  generalize hQy : bitsVal input qySlots = Qy at lQy pQy
  generalize hr : bitsVal input (rSlots I) = r at lR pR
  generalize hs : bitsVal input (sSlots I) = s at lS pS
  have rp : r < p := Nat.lt_trans lR I.n_lt
  have sp : s < p := Nat.lt_trans lS I.n_lt
  have vQx : (input (xQ I)).val = Qx := by rw [pQx, Fin.val_ofNat, Nat.mod_eq_of_lt lQx]
  have vQy : (input (yQ I)).val = Qy := by rw [pQy, Fin.val_ofNat, Nat.mod_eq_of_lt lQy]
  have vR : (input (rF I)).val = r := by rw [pR, Fin.val_ofNat, Nat.mod_eq_of_lt rp]
  have vS : (input (sF I)).val = s := by rw [pS, Fin.val_ofNat, Nat.mod_eq_of_lt sp]
  -- the points
  have hpt : ∀ g, g ∈ points I → g.Sem (bit I) input := fun g hg => mem g (mem_points I hg)
  have onQ : I.C.onCurve Qx Qy = true := by
    have z := ((hpt (onCurveG I (xQ I) (yQ I)) (by simp [points])) (hselb _)).2 I.curveOut
      (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    have := I.curve_sound _ _ _ z
    rwa [vQx, vQy] at this
  have onR : I.C.onCurve r y = true := by
    have z := ((hpt (onCurveG I (rF I) (yR I)) (by simp [points])) (hselb _)).2 I.curveOut
      (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    have := I.curve_sound _ _ _ z
    rwa [vR, vY] at this
  have r1 : 1 ≤ r := by
    have z := ((hpt (inv (rF I) (rInv I)) (by simp [points])) (hselb _)).1 (2, 0) (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [invProg_eval, h0] at z
    have hne := ne_zero_of_mul_one h2 z
    rw [← vR]
    rcases Nat.eq_zero_or_pos (input (rF I)).val with e | e
    · exact absurd (Fin.ext e) hne
    · exact e
  have s1 : 1 ≤ s := by
    have z := ((hpt (inv (sF I) (sInv I)) (by simp [points])) (hselb _)).1 (2, 0) (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [invProg_eval, h0] at z
    have hne := ne_zero_of_mul_one h2 z
    rw [← vS]
    rcases Nat.eq_zero_or_pos (input (sF I)).val with e | e
    · exact absurd (Fin.ext e) hne
    · exact e
  -- the table
  have hG : gRaw (q := p) I.C.gx I.C.gy = aff (I.C.gx, I.C.gy) := rfl
  have hQ : (⟨input (xQ I), input (yQ I), Fin.ofNat p 1⟩ : P3 p) = aff (Qx, Qy) := by simp [aff, pQx, pQy]; rfl
  have hN : (⟨input (rF I), Fin.ofNat p 0 - input (yR I), Fin.ofNat p 1⟩ : P3 p) = neg (aff (r, y)) := by
    simp [neg, aff, pR, pY]; rfl
  have htab : circTbl I input = tableOf I.F (aff (I.C.gx, I.C.gy)) (aff (Qx, Qy)) (neg (aff (r, y))) := by
    have tb := ((hpt (tableG I) (by simp [points])) (hselb _)).1
    obtain ⟨e3, e5, e6, e7⟩ := tableProg_eval I.F (wOf (bit I) input) I.C.gx I.C.gy (input (xQ I)) (input (yQ I))
      (input (rF I)) (input (yR I))
    simp only [hG, hQ, hN, blk] at e3 e5 e6 e7
    have rd : ∀ (a b c : Nat) (sa sb sc : Nat), (a, sa) ∈ (tabOut I.F).zip (tSlots I) →
        (b, sb) ∈ (tabOut I.F).zip (tSlots I) → (c, sc) ∈ (tabOut I.F).zip (tSlots I) →
        pt3 (evalProg (wOf (bit I) input) [input (xQ I), input (yQ I), input (rF I), input (yR I)]
          (tableProg I.F I.C.gx I.C.gy)) [a, b, c] = slotPt input [sa, sb, sc] := by
      intro a b c sa sb sc ha hb hc
      have ea := tb (a, sa) ha
      have eb := tb (b, sb) hb
      have ec := tb (c, sc) hc
      simp only [List.map_cons, List.map_nil] at ea eb ec
      simp only [pt3, slotPt, List.getD_cons_zero, List.getD_cons_succ, ea, eb, ec]
    have hz : tabOut I.F = blk I.F 9 ++ blk I.F (9 + I.F.addProg.length) ++
        blk I.F (9 + 2 * I.F.addProg.length) ++ blk I.F (9 + 3 * I.F.addProg.length) := rfl
    simp only [hz, blk, tSlots, t3s, t5s, t6s, t7s, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right] at rd
    have s3 := rd (9 + I.F.aX - 6) (9 + I.F.aY - 6) (9 + I.F.aZ - 6) (I.fb + 7) (I.fb + 8) (I.fb + 9)
      (by simp) (by simp) (by simp)
    have s5 := rd (9 + I.F.addProg.length + I.F.aX - 6) (9 + I.F.addProg.length + I.F.aY - 6)
      (9 + I.F.addProg.length + I.F.aZ - 6) (I.fb + 10) (I.fb + 11) (I.fb + 12) (by simp) (by simp) (by simp)
    have s6 := rd (9 + 2 * I.F.addProg.length + I.F.aX - 6) (9 + 2 * I.F.addProg.length + I.F.aY - 6)
      (9 + 2 * I.F.addProg.length + I.F.aZ - 6) (I.fb + 13) (I.fb + 14) (I.fb + 15) (by simp) (by simp) (by simp)
    have s7 := rd (9 + 3 * I.F.addProg.length + I.F.aX - 6) (9 + 3 * I.F.addProg.length + I.F.aY - 6)
      (9 + 3 * I.F.addProg.length + I.F.aZ - 6) (I.fb + 16) (I.fb + 17) (I.fb + 18) (by simp) (by simp) (by simp)
    rw [e3] at s3; rw [e5] at s5; rw [e6] at s6; rw [e7] at s7
    simp only [circTbl, tableOf, t3s, t5s, t6s, t7s, ← s3, ← s5, ← s6, ← s7, hG, O, hQ, hN]
    rfl
  -- the accumulators
  have hA0 : slotPt input (acc I 0) = O := by
    have a := mem (.lin [(I.fb + 19, 1)]) (mem_acc0 I (by simp [acc0]))
    have b := mem (.lin [(I.fb + 20, 1), (0, -1)]) (mem_acc0 I (by simp [acc0]))
    have c := mem (.lin [(I.fb + 21, 1)]) (mem_acc0 I (by simp [acc0]))
    simp only [Gadget.Sem, linSum, h0] at a b c
    simp only [slotPt, acc, O, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero]
    rw [lin_zero a, lin_one b, lin_zero c]
  have hstep : ∀ c, c < 128 → slotPt input (acc I (c + 1)) =
      ladder I.F (circTbl I input) (slotPt input (acc I c)) (bitsAt (wOf (bit I) input) (segPos c)) := by
    intro c hc
    have hn := (mem (seg I c) (mem_seg I hc) (hselb _)).1
    simp only [segOps_out I c hc, outAcc, stepOutAt, acc, List.zip_cons_cons, List.zip_nil_right] at hn
    have a := hn _ (List.mem_cons_self ..)
    have b := hn _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have d := hn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have e := seg_eval I (input := input) (wOf (bit I) input) c
    rw [segOps_out I c hc] at e
    simp only [outAcc, stepOutAt, pt3, List.getD_cons_zero, List.getD_cons_succ, a, b, d] at e
    simp only [slotPt, acc, List.getD_cons_zero, List.getD_cons_succ]
    exact e
  have hlad := chain I (circTbl I input) (fun c => slotPt input (acc I c)) (wOf (bit I) input) hstep 128
    (Nat.le_refl _)
  have hpos : positions.take (2 * 128) = positions := List.take_of_length_le (by simp [positions])
  rw [hA0, hpos, bitsAt_eq I h2 (hcore _ fun x hx => by
      rcases List.mem_append.1 hx with m | m
      · rcases List.mem_append.1 m with m | m <;> simp [coreBits, m]
      · simp [coreBits, m]), htab] at hlad
  have hfin := mem (final I) (mem_final I)
  simp only [final, Gadget.Sem, linSum] at hfin
  have hZ : (slotPt input (acc I 128)).Z = 0 := by
    simp only [slotPt, acc, List.getD_cons_zero, List.getD_cons_succ]; exact lin_zero hfin
  rw [hlad] at hZ
  have he : bitsVal input eSlots < 2 ^ 256 := by
    have hl : eSlots.length = 256 := by simp [eSlots, slots]
    have := bitsVal_lt bE; rwa [hl] at this
  rw [hr, hs] at hZ
  exact ⟨he, onQ, onR, r1, lR, s1, lS, hZ⟩

/-- **The public slots are bits** whenever the circuit holds, so the prover's linear claim,
which pins each chunk of 128 public slots by its packed value, pins every public bit
(`bitsVal_of_packField`). -/
theorem pubBits_bits (h : (circuit I).Holds input) : Bits input (circuit I).pubBits := by
  intro s hs
  have hp : (circuit I).pubBits = (List.range I.pubLen).map (· + 1) := by unfold circuit; exact compile_pubBits ..
  rw [hp, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hm := I.pub_mem t (List.mem_range.1 ht)
  exact (sound I h).1 _ (mem_core I (by simpa [coreBits, rSlots, sSlots, List.append_assoc] using hm))

/-- **Batches.** `n ≥ 1` signatures in power-of-two blocks (`stack n (circuit I) (circuit I).lgStride`):
on every input on which the batch holds and every copy's slot `0` is one, each copy's block
satisfies the conclusion of `sound`. `h` is discharged by a sidecar proof of the batch, `hones`
by the sidecar's linear claim pinning slot `0` of every input block to `1`
(`dsig-sidecar/src/sidecar.rs`), each up to that proof system's soundness error. -/
theorem batch_sound (n : Nat) (hn : 0 < n)
    (h : (stack n (circuit I) (circuit I).lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx ((circuit I).lgStride 0) i 0) = 1) :
    ∀ i, i < n → (circuit I).Holds (sblock (circuit I) (circuit I).lgStride i input) := fun i hi =>
  (stack_holds n hn (circuit I) (circuit I).lgStride (lgStride_spec (circuit I)) input).1 ⟨h, hones⟩ i hi

end Main

end Dsig.Sidecar.Weierstrass
