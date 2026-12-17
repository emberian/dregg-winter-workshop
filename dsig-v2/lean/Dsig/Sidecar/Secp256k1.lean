import Dsig.Sidecar.Bits
import Dsig.Sidecar.Secp256k1Prog

/-!
# `Dsig.Sidecar.Secp256k1` — secp256k1 ECDSA and key recovery as a layered circuit over `F_p`

`circuit` is one signature for the prime-field sidecar prover, over secp256k1's own base field
`p = 2^256 - 2^32 - 977`, compiled (`Sidecar.compile`) from the programs of
`Dsig.Sidecar.Secp256k1Prog` (Renes–Costello–Batina complete formulas, `a = 0`), booleanity,
packing and less-than checks on committed bits. It checks `e G + r Q - s R = O` with
`R = (r, y_R)` on the curve and `y_R`'s parity a committed bit.

`secp256k1Sidecar_sound`: on every input on which `circuit` holds, `Rel` (`Dsig.Curves.Secp256k1`)
holds of the committed `Q = (Q_x, Q_y)`, `e`, `r`, `s` and parity `v`; with the group-law step
(`Secp256k1.GroupLaw`) that is `ecdsaVerify Q e r s` and `ecrecover e r s v = some Q`
(`secp256k1Sidecar_ecrecover`). `secp256k1Sidecar_batch_sound` is the same for `n` signatures in
power-of-two blocks (`stack n circuit circuit.lgStride`), each copy with its own one.

## Input slots (one signature)

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 256` | bits of `Q_x`, `t`-th at `1 + t` (least significant first) |
| `257 .. 512` | bits of `Q_y` |
| `513 .. 768` | bits of `e` |
| `769` | `v`, the parity of `y_R` (bit `0` of `y_R`) |
| `770 .. 1025` | bits of `r` |
| `1026 .. 1281` | bits of `s` |
| `1282 .. 1536` | bits `1 .. 255` of `y_R` |
| `1537 .. 1543` | `Q_x, Q_y, r, s, y_R, r⁻¹, s⁻¹` as field elements |
| `1544 .. 1555` | `G + Q`, `G - R`, `Q - R`, `G + Q - R` (projective, three slots each) |
| `1556 .. 1942` | the accumulator `A_c` after `2 c` bit positions, `c = 0 .. 128`, three slots each |
| `1943 .. 3227` | less-than witnesses for `Q_x, Q_y, y_R < p` and `r, s < n`: the bits of `c - 1 - x`, a carry |

`linkRange = (1, 768)`: `Q_x | Q_y | e`, the 768-bit shape of the P-256 circuit's MAC link (the
binary side hashes `Q` to the sender address and computes `e` from the transaction). `pubBits`
are slots `1 .. 1281`: proved on its own, the verifier pins `Q`, `e`, `v`, `r` and `s`.

## Checks

* every committed bit `b` satisfies `b * b = b`;
* `Q_x, Q_y, r, s, y_R` are the integers of their bits, below `p` (and `r, s` below `n`);
* `Q` and `R = (r, y_R)` on the curve; `r r⁻¹` and `s s⁻¹` equal slot `0`, the one;
* the four table sums by complete addition; `A_0 = O`;
* `A_{c + 1}` is two ladder steps from `A_c` (selections read the bits of `e`, `r`, `s` at
  positions `255 - 2 c` and `254 - 2 c`); the `Z` of `A_128` is zero.
-/

namespace Dsig.Sidecar.Secp256k1

open Dsig.Curves.FieldProg Dsig.Curves.Secp256k1 Dsig.Emit.P256

set_option autoImplicit false

/-! ## Layout -/

def slots (base n : Nat) : List Nat := (List.range n).map (base + ·)

def qxSlots : List Nat := slots 1 256
def qySlots : List Nat := slots 257 256
def eSlots : List Nat := slots 513 256
def vSlot : Nat := 769
def rSlots : List Nat := slots 770 256
def sSlots : List Nat := slots 1026 256
def yExtra : List Nat := slots 1282 255
/-- The 256 bits of `y_R`, least significant first: `v`, then the rest. -/
def yBits : List Nat := vSlot :: yExtra

def xQ : Nat := 1537
def yQ : Nat := 1538
def rF : Nat := 1539
def sF : Nat := 1540
def yR : Nat := 1541
def rInv : Nat := 1542
def sInv : Nat := 1543
/-- `G + Q`, `G - R`, `Q - R`, `G + Q - R`. -/
def tSlots : List Nat := slots 1544 12
def t3s : List Nat := [1544, 1545, 1546]
def t5s : List Nat := [1547, 1548, 1549]
def t6s : List Nat := [1550, 1551, 1552]
def t7s : List Nat := [1553, 1554, 1555]
/-- The accumulator after `2 c` bit positions. -/
def acc (c : Nat) : List Nat := [1556 + 3 * c, 1557 + 3 * c, 1558 + 3 * c]

def ltQx : LtWit := ⟨1943, 256⟩
def ltQy : LtWit := ⟨2200, 256⟩
def ltY : LtWit := ⟨2457, 256⟩
def ltR : LtWit := ⟨2714, 256⟩
def ltS : LtWit := ⟨2971, 256⟩

def inSize : Nat := 3228

/-- Selections read bit `k` of word `w`: words `0 .. 3` are `e`, `4 .. 7` are `r`, `8 .. 11` are
`s` (other words fold onto `s`, so every selection reads a committed bit). -/
def bit (w k : Nat) : Nat :=
  if w < 4 then 513 + 64 * w + k else if w < 8 then 770 + 64 * (w - 4) + k else 1026 + 64 * ((w - 8) % 4) + k

/-! ## Gadgets -/

abbrev G := Gadget p

def lws : List LtWit := [ltQx, ltQy, ltY, ltR, ltS]

/-- Every committed bit. -/
def bitSlots : List Nat :=
  qxSlots ++ qySlots ++ eSlots ++ [vSlot] ++ rSlots ++ sSlots ++ yExtra ++ lws.flatMap fun z => z.zs ++ [z.carry]

/-- `(x, y)` on the curve: register 7 is `(y² - x³) - 7`. -/
def onCurveProg : List FOp := [.mul 1 1, .mul 0 0, .mul 3 0, .const 7, .sub 2 4, .sub 6 5]

def onCurve (x y : Nat) : G := .prog [x, y] onCurveProg [] [7]

/-- `x i` in register 2. -/
def invProg : List FOp := [.mul 0 1]

/-- `x i = 1`: register 2 equals slot `0`, the one. -/
def inv (x i : Nat) : G := .prog [x, i] invProg [(2, 0)] []

def tableG : G :=
  .prog [xQ, yQ, rF, yR] tableProg ([36, 39, 42, 70, 73, 76, 104, 107, 110, 138, 141, 144].zip tSlots) []

/-- `A_0 = O`. -/
def acc0 : List G := [.lin [(1556, 1)], .lin [(1557, 1), (0, -1)], .lin [(1558, 1)]]

/-- Segment inputs: `x_Q, y_Q, r, y_R`, the four table sums, `A_c` (registers `0 .. 18`). -/
def segIns (c : Nat) : List Nat := [xQ, yQ, rF, yR] ++ tSlots ++ acc c

/-- Registers `19 .. 23`: `0, 1, g_x, g_y, -y_R`. -/
def prefixOps : List FOp := [.const 0, .const 1, .const gx, .const gy, .sub 19 3]

/-- The table's registers: `O = (19, 20, 19)`, `G = (21, 22, 20)`, `Q = (0, 1, 20)`, `G + Q`,
`-R = (2, 23, 20)`, `G - R`, `Q - R`, `G + Q - R`. -/
def segTbl : List Nat :=
  [19, 20, 19, 21, 22, 20, 0, 1, 20, 4, 5, 6, 2, 23, 20, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The bit positions of segment `c`: `255 - 2 c` and `254 - 2 c`. -/
def segPos (c : Nat) : List Nat := (positions.drop (2 * c)).take 2

def segOps (c : Nat) : List FOp × List Nat :=
  let l := ladderOps segTbl [16, 17, 18] (segPos c) 24
  (prefixOps ++ l.1, l.2)

/-- Segment `c`: `A_{c + 1}` is two ladder steps from `A_c`. -/
def seg (c : Nat) : G := .prog (segIns c) (segOps c).1 ((segOps c).2.zip (acc (c + 1))) []

/-- The `Z` of `A_128` is zero. -/
def final : G := .lin [(1558 + 3 * 128, 1)]

def packs : List G := [pack qxSlots xQ, pack qySlots yQ, pack rSlots rF, pack sSlots sF, pack yBits yR]

def lts : List G :=
  ltGadgets qxSlots ltQx p ++ ltGadgets qySlots ltQy p ++ ltGadgets yBits ltY p ++
    ltGadgets rSlots ltR n ++ ltGadgets sSlots ltS n

def points : List G := [onCurve xQ yQ, onCurve rF yR, inv rF rInv, inv sF sInv, tableG]

def gadgets : List G :=
  bitSlots.map Gadget.bool ++ packs ++ lts ++ points ++ acc0 ++ (List.range 128).map seg ++ [final]

/-- **The per-signature secp256k1 circuit.** -/
def circuit : QCircuit p := compile bit gadgets inSize (1, 768) ((List.range 1281).map (· + 1))

/-! ## Soundness -/

section Sound

variable {input : Nat → K}

def slotPt (input : Nat → K) (l : List Nat) : P3 :=
  ⟨input (l.getD 0 0), input (l.getD 1 0), input (l.getD 2 0)⟩

/-- The table the segments read. -/
def circTbl (input : Nat → K) : Tbl :=
  ⟨⟨Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p 0⟩, gRaw, ⟨input xQ, input yQ, Fin.ofNat p 1⟩, slotPt input t3s,
   ⟨input rF, Fin.ofNat p 0 - input yR, Fin.ofNat p 1⟩, slotPt input t5s, slotPt input t6s, slotPt input t7s⟩

theorem slots_getD (base n i : Nat) (hi : i < n) : (slots base n).getD i 0 = base + i := by
  simp [slots, List.getD_eq_getElem?_getD, hi]

theorem mem_slots {base n x : Nat} (h1 : base ≤ x) (h2 : x < base + n) : x ∈ slots base n :=
  List.mem_map.2 ⟨x - base, List.mem_range.2 (by omega), by omega⟩

theorem one_val : (1 : K).val = 1 := by decide

theorem val_le_one {x : K} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with rfl | rfl
  · simp
  · simp [one_val]

theorem val_eq_one_iff (x : K) : x.val = 1 ↔ x = 1 := by
  constructor
  · intro h; apply Fin.ext; rw [h, one_val]
  · rintro rfl; exact one_val

theorem lin_zero {x : K} (h : 1 * x + 0 = 0) : x = 0 := by grind
theorem lin_one {x : K} (h : 1 * x + (-1 * 1 + 0) = 0) : x = 1 := by grind

/-- The selection bit of every word lands on a committed bit of `e`, `r` or `s`. -/
theorem bit_mem (w k : Nat) (hk : k < 64) : bit w k ∈ eSlots ∨ bit w k ∈ rSlots ∨ bit w k ∈ sSlots := by
  unfold bit
  split
  · left; exact mem_slots (by omega) (by omega)
  · split
    · right; left; exact mem_slots (by omega) (by omega)
    · right; right; have := Nat.mod_lt (w - 8) (show 0 < 4 by decide); exact mem_slots (by omega) (by omega)

theorem selBool_of {bit' : Nat → Nat → Nat} (h : ∀ s k, k < 64 → input (bit' s k) = 0 ∨ input (bit' s k) = 1)
    (ops : List FOp) : SelBool bit' input ops :=
  fun _ _ s k _ _ _ hk => h s k hk

/-! ### Programs -/

theorem onCurveProg_eval (w : Nat → BitVec 64) (x y : K) :
    (evalProg w [x, y] onCurveProg).getD 7 0 = (y * y - x * x * x) - Fin.ofNat p 7 := by
  simp [evalProg, evalOp, onCurveProg, List.getD_eq_getElem?_getD]

theorem invProg_eval (w : Nat → BitVec 64) (x i : K) :
    (evalProg w [x, i] invProg).getD 2 0 = x * i := by
  simp [evalProg, evalOp, invProg, List.getD_eq_getElem?_getD]

/-- The curve equation from the program's zero: `y² = x³ + 7` with canonical coordinates. -/
theorem onCurve_of_zero {x y : K} (h : (y * y - x * x * x) - Fin.ofNat p 7 = 0) :
    curve.onCurve x.val y.val = true := by
  have e : y * y = x * x * x + Fin.ofNat p 7 := by grind
  have hv := congrArg Fin.val e
  have h7 : (7 : Nat) % p = 7 := by decide
  simp only [Fin.val_mul, Fin.val_add, Fin.val_ofNat, h7] at hv
  simp only [Curve.onCurve, decide_eq_true_eq]
  refine ⟨x.isLt, y.isLt, ?_⟩
  have hcp : curve.p = p := rfl
  have hca : curve.a = 0 := rfl
  have hcb : curve.b = 7 := rfl
  simp only [Curve.mulP, hcp, hca, hcb, Nat.zero_mul, Nat.add_zero]
  rw [hv]

theorem ne_zero_of_mul_one {x i : K} (h : x * i = 1) : x ≠ 0 := by
  intro hx; subst hx
  have := congrArg Fin.val h
  simp only [Fin.val_mul, Fin.val_zero, Nat.zero_mul, Nat.zero_mod, one_val] at this
  exact absurd this (by omega)

/-- The segment's table registers hold `circTbl`, its accumulator registers `A_c`. -/
theorem seg_eval (w : Nat → BitVec 64) (c : Nat) :
    pt3 (evalProg w ((segIns c).map input) (segOps c).1) (segOps c).2 =
      ladder (circTbl input) (slotPt input (acc c)) (bitsAt w (segPos c)) := by
  generalize hV : evalProg w ((segIns c).map input) prefixOps = V
  have hV' : V = (segIns c).map input ++ [Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p gx, Fin.ofNat p gy,
      Fin.ofNat p 0 - input yR] := by
    rw [← hV]; simp [evalProg, evalOp, prefixOps, segIns, tSlots, slots, acc, List.getD_eq_getElem?_getD, yR]
  have lV : V.length = 24 := by rw [hV']; simp [segIns, tSlots, slots, acc]
  have e := ladderOps_eval w (tbl := segTbl) rfl (segPos c) V [16, 17, 18]
    (by intro r hr; rw [lV]; simp [segTbl] at hr; omega) (by intro r hr; rw [lV]; simp at hr; omega) rfl
  rw [lV] at e
  have ht : tblAt V segTbl = circTbl input := by
    rw [hV']
    simp [tblAt, pt3, segTbl, circTbl, segIns, tSlots, slots, acc, slotPt, t3s, t5s, t6s, t7s, gRaw,
      List.getD_eq_getElem?_getD]
  have ha : pt3 V [16, 17, 18] = slotPt input (acc c) := by
    rw [hV']; simp [pt3, segIns, tSlots, slots, acc, slotPt, List.getD_eq_getElem?_getD]
  rw [ht, ha] at e
  rw [← e, segOps]
  dsimp only
  rw [evalProg_append, hV]

theorem segPos_eq (c : Nat) (hc : c < 128) : ∃ i j, segPos c = [i, j] := by
  have hl : (segPos c).length = 2 := by simp [segPos, positions]; omega
  match h : segPos c, hl with
  | [i, j], _ => exact ⟨i, j, rfl⟩

theorem segOps_out (c : Nat) (hc : c < 128) : (segOps c).2 = [165, 168, 171] := by
  obtain ⟨i, j, h⟩ := segPos_eq c hc
  simp [segOps, h, ladderOps]

theorem take_segPos (c : Nat) : positions.take (2 * c) ++ segPos c = positions.take (2 * (c + 1)) := by
  rw [segPos, show 2 * (c + 1) = 2 * c + 2 by omega, List.take_add]

theorem chain (T : Tbl) (A : Nat → P3) (w : Nat → BitVec 64)
    (hstep : ∀ c, c < 128 → A (c + 1) = ladder T (A c) (bitsAt w (segPos c))) :
    ∀ c, c ≤ 128 → A c = ladder T (A 0) (bitsAt w (positions.take (2 * c)))
  | 0, _ => rfl
  | c + 1, hc => by
    rw [hstep c (by omega), chain T A w hstep c (by omega), ← ladder_append, bitsAt, bitsAt, bitsAt,
      ← List.map_append, take_segPos]

theorem mem_positions {i : Nat} (h : i ∈ positions) : i < 256 := by
  simpa [positions] using h

/-- The selections read the bits of the committed scalars. -/
theorem bitsAt_eq (hb : Bits input (eSlots ++ rSlots ++ sSlots)) :
    bitsAt (wOf bit input) positions =
      msbBits (bitsVal input eSlots) (bitsVal input rSlots) (bitsVal input sSlots) := by
  simp only [bitsAt, msbBits]
  apply List.map_congr_left
  intro i hi
  have hi : i < 256 := mem_positions hi
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : i / 64 < 4 := by omega
  rw [bitOf_wOf bit input _ _ h64, bitOf_wOf bit input _ _ h64, bitOf_wOf bit input _ _ h64]
  have be : bit (i / 64) (i % 64) = 513 + i := by simp only [bit, hd, ite_true]; omega
  have br : bit (4 + i / 64) (i % 64) = 770 + i := by
    simp only [bit, show ¬ (4 + i / 64 < 4) by omega, show 4 + i / 64 < 8 by omega, ite_false, ite_true]; omega
  have bs : bit (8 + i / 64) (i % 64) = 1026 + i := by
    simp only [bit, show ¬ (8 + i / 64 < 4) by omega, show ¬ (8 + i / 64 < 8) by omega, ite_false,
      show 8 + i / 64 - 8 = i / 64 by omega, Nat.mod_eq_of_lt hd]; omega
  have hE : Bits input eSlots := hb.mono fun x hx => by simp [hx]
  have hR : Bits input rSlots := hb.mono fun x hx => by simp [hx]
  have hS : Bits input sSlots := hb.mono fun x hx => by simp [hx]
  rw [be, br, bs, bitsVal_testBit hE i (by simp [eSlots, slots, hi]), bitsVal_testBit hR i (by simp [rSlots, slots, hi]),
    bitsVal_testBit hS i (by simp [sSlots, slots, hi]), eSlots, rSlots, sSlots, slots_getD _ _ _ hi,
    slots_getD _ _ _ hi, slots_getD _ _ _ hi]
  simp only [val_eq_one_iff]

end Sound

/-! ### The circuit -/

section Main

variable {input : Nat → K}

theorem mem_bool {s : Nat} (h : s ∈ bitSlots) : Gadget.bool s ∈ gadgets := by
  simp only [gadgets, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨s, h, rfl⟩)))))
theorem mem_packs {g : G} (h : g ∈ packs) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem mem_lts {g : G} (h : g ∈ lts) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem mem_points {g : G} (h : g ∈ points) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem mem_acc0 {g : G} (h : g ∈ acc0) : g ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inr h))
theorem mem_seg {c : Nat} (h : c < 128) : seg c ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (Or.inr (List.mem_map_of_mem (List.mem_range.2 h)))
theorem mem_final : final ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inr (List.mem_singleton_self _)

/-- The circuit's conclusion from its checks, given that `x * x = x` forces `x ∈ {0, 1}` in
`F_p` (`secp256k1Sidecar_sound` discharges that from the primality of `p`). -/
theorem sound_of_idem (hidem : ∀ b : K, b * b = b → b = 0 ∨ b = 1) (h : circuit.Holds input) :
    Rel (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
      (bitsVal input sSlots) (input vSlot).val := by
  have mem : ∀ g, g ∈ gadgets → g.Sem bit input := compile_sound bit gadgets inSize _ _ input h
  have h0 : input 0 = 1 := h.1
  have hbF : ∀ s ∈ bitSlots, input s = 0 ∨ input s = 1 := fun s hm =>
    hidem _ (mem (.bool s) (mem_bool hm))
  have hbits : Bits input bitSlots := fun s hm => val_le_one (hbF s hm)
  have hsel : ∀ s k, k < 64 → input (bit s k) = 0 ∨ input (bit s k) = 1 := fun s k hk =>
    hbF _ (by rcases bit_mem s k hk with m | m | m <;> simp [bitSlots, m])
  have hselb : ∀ ops, SelBool bit input ops := selBool_of hsel
  have hsub : ∀ l : List Nat, (∀ x ∈ l, x ∈ bitSlots) → Bits input l := fun l hl => hbits.mono hl
  have hz : ∀ z ∈ lws, Bits input z.zs ∧ (input z.carry).val ≤ 1 := by
    intro z hz
    refine ⟨hbits.mono fun x hx => ?_, hbits _ ?_⟩
    · simp only [bitSlots, List.mem_append, List.mem_flatMap, List.mem_singleton]
      exact Or.inr ⟨z, hz, Or.inl hx⟩
    · simp only [bitSlots, List.mem_append, List.mem_flatMap, List.mem_singleton]
      exact Or.inr ⟨z, hz, Or.inr rfl⟩
  have hq : 2 ^ 130 < p := by decide
  have hpn : p ≤ 2 ^ 256 := by decide
  have hnn : n ≤ 2 ^ 256 := by decide
  have hltm : ∀ g, g ∈ lts → g.Sem bit input := fun g hg => mem g (mem_lts hg)
  -- the integers below `p` and `n`
  have bQx : Bits input qxSlots := hsub _ fun x hx => by simp [bitSlots, hx]
  have bQy : Bits input qySlots := hsub _ fun x hx => by simp [bitSlots, hx]
  have bE : Bits input eSlots := hsub _ fun x hx => by simp [bitSlots, hx]
  have bR : Bits input rSlots := hsub _ fun x hx => by simp [bitSlots, hx]
  have bS : Bits input sSlots := hsub _ fun x hx => by simp [bitSlots, hx]
  have bY : Bits input yBits := hsub _ fun x hx => by
    simp only [yBits, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [bitSlots, vSlot]
    · simp [bitSlots, hx]
  have zQx := hz ltQx (by simp [lws])
  have zQy := hz ltQy (by simp [lws])
  have zY := hz ltY (by simp [lws])
  have zR := hz ltR (by simp [lws])
  have zS := hz ltS (by simp [lws])
  have lQx := lt_sound (bits := qxSlots) (z := ltQx) (c := p) hq h0 bQx zQx.1 zQx.2
    (by simp [qxSlots, slots]) (by simp [qxSlots, slots]) (by decide) (by decide) (by decide) hpn
    (fun g hg => hltm g (by unfold lts; simp only [List.mem_append, hg, true_or, or_true]))
  have lQy := lt_sound (bits := qySlots) (z := ltQy) (c := p) hq h0 bQy zQy.1 zQy.2
    (by simp [qySlots, slots]) (by simp [qySlots, slots]) (by decide) (by decide) (by decide) hpn
    (fun g hg => hltm g (by unfold lts; simp only [List.mem_append, hg, true_or, or_true]))
  have lY := lt_sound (bits := yBits) (z := ltY) (c := p) hq h0 bY zY.1 zY.2
    (by simp [yBits, yExtra, slots]) (by simp [yBits, yExtra, slots]) (by decide) (by decide) (by decide) hpn
    (fun g hg => hltm g (by unfold lts; simp only [List.mem_append, hg, true_or, or_true]))
  have lR := lt_sound (bits := rSlots) (z := ltR) (c := n) hq h0 bR zR.1 zR.2
    (by simp [rSlots, slots]) (by simp [rSlots, slots]) (by decide) (by decide) (by decide) hnn
    (fun g hg => hltm g (by unfold lts; simp only [List.mem_append, hg, true_or, or_true]))
  have lS := lt_sound (bits := sSlots) (z := ltS) (c := n) hq h0 bS zS.1 zS.2
    (by simp [sSlots, slots]) (by simp [sSlots, slots]) (by decide) (by decide) (by decide) hnn
    (fun g hg => hltm g (by unfold lts; simp only [List.mem_append, hg, true_or, or_true]))
  -- the packed field elements
  have hpk : ∀ g, g ∈ packs → g.Sem bit input := fun g hg => mem g (mem_packs hg)
  have pQx := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) qxSlots xQ).Sem bit input)
  have pQy := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) qySlots yQ).Sem bit input)
  have pR := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) rSlots rF).Sem bit input)
  have pS := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) sSlots sF).Sem bit input)
  have pY := pack_sound (hpk _ (by simp [packs]) : (pack (q := p) yBits yR).Sem bit input)
  generalize hQx : bitsVal input qxSlots = Qx at lQx pQx
  generalize hQy : bitsVal input qySlots = Qy at lQy pQy
  generalize hr : bitsVal input rSlots = r at lR pR
  generalize hs : bitsVal input sSlots = s at lS pS
  generalize hy : bitsVal input yBits = y at lY pY
  have rp : r < p := Nat.lt_trans lR n_lt_p
  have sp : s < p := Nat.lt_trans lS n_lt_p
  have vQx : (input xQ).val = Qx := by rw [pQx, Fin.val_ofNat, Nat.mod_eq_of_lt lQx]
  have vQy : (input yQ).val = Qy := by rw [pQy, Fin.val_ofNat, Nat.mod_eq_of_lt lQy]
  have vR : (input rF).val = r := by rw [pR, Fin.val_ofNat, Nat.mod_eq_of_lt rp]
  have vS : (input sF).val = s := by rw [pS, Fin.val_ofNat, Nat.mod_eq_of_lt sp]
  have vY : (input yR).val = y := by rw [pY, Fin.val_ofNat, Nat.mod_eq_of_lt lY]
  -- the parity
  have hv : y % 2 = (input vSlot).val := by
    have hb1 : (input vSlot).val ≤ 1 := bY vSlot (by simp [yBits])
    rw [← hy, yBits, bitsVal]; omega
  -- the points
  have hpt : ∀ g, g ∈ points → g.Sem bit input := fun g hg => mem g (mem_points hg)
  have onQ : curve.onCurve Qx Qy = true := by
    have z := ((hpt (onCurve xQ yQ) (by simp [points])) (hselb _)).2 7 (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [onCurveProg_eval] at z
    have := onCurve_of_zero z
    rwa [vQx, vQy] at this
  have onR : curve.onCurve r y = true := by
    have z := ((hpt (onCurve rF yR) (by simp [points])) (hselb _)).2 7 (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [onCurveProg_eval] at z
    have := onCurve_of_zero z
    rwa [vR, vY] at this
  have r1 : 1 ≤ r := by
    have z := ((hpt (inv rF rInv) (by simp [points])) (hselb _)).1 (2, 0) (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [invProg_eval, h0] at z
    have hne := ne_zero_of_mul_one z
    rw [← vR]
    rcases Nat.eq_zero_or_pos (input rF).val with e | e
    · exact absurd (Fin.ext e) hne
    · exact e
  have s1 : 1 ≤ s := by
    have z := ((hpt (inv sF sInv) (by simp [points])) (hselb _)).1 (2, 0) (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [invProg_eval, h0] at z
    have hne := ne_zero_of_mul_one z
    rw [← vS]
    rcases Nat.eq_zero_or_pos (input sF).val with e | e
    · exact absurd (Fin.ext e) hne
    · exact e
  -- the table
  have hG : gRaw = aff (gx, gy) := by simp [gRaw, aff, ofNat_one]
  have hQ : (⟨input xQ, input yQ, Fin.ofNat p 1⟩ : P3) = aff (Qx, Qy) := by simp [aff, pQx, pQy, ofNat_one]
  have hN : (⟨input rF, Fin.ofNat p 0 - input yR, Fin.ofNat p 1⟩ : P3) = neg (aff (r, y)) := by
    simp [neg, aff, pR, pY, ofNat_one, ofNat_zero]
  have htab : circTbl input = tableOf (aff (gx, gy)) (aff (Qx, Qy)) (neg (aff (r, y))) := by
    have tb := ((hpt tableG (by simp [points])) (hselb _)).1
    obtain ⟨e3, e5, e6, e7⟩ := tableProg_eval (wOf bit input) (input xQ) (input yQ) (input rF) (input yR)
    simp only [hG, hQ, hN] at e3 e5 e6 e7
    have rd : ∀ (a b c : Nat) (sa sb sc : Nat), (a, sa) ∈ ([36, 39, 42, 70, 73, 76, 104, 107, 110, 138, 141, 144].zip tSlots) →
        (b, sb) ∈ ([36, 39, 42, 70, 73, 76, 104, 107, 110, 138, 141, 144].zip tSlots) →
        (c, sc) ∈ ([36, 39, 42, 70, 73, 76, 104, 107, 110, 138, 141, 144].zip tSlots) →
        pt3 (evalProg (wOf bit input) [input xQ, input yQ, input rF, input yR] tableProg) [a, b, c] =
          slotPt input [sa, sb, sc] := by
      intro a b c sa sb sc ha hb hc
      have ea := tb (a, sa) ha
      have eb := tb (b, sb) hb
      have ec := tb (c, sc) hc
      simp only [List.map_cons, List.map_nil] at ea eb ec
      simp only [pt3, slotPt, List.getD_cons_zero, List.getD_cons_succ, ea, eb, ec]
    have s3 := rd 36 39 42 1544 1545 1546 (by decide) (by decide) (by decide)
    have s5 := rd 70 73 76 1547 1548 1549 (by decide) (by decide) (by decide)
    have s6 := rd 104 107 110 1550 1551 1552 (by decide) (by decide) (by decide)
    have s7 := rd 138 141 144 1553 1554 1555 (by decide) (by decide) (by decide)
    rw [e3] at s3; rw [e5] at s5; rw [e6] at s6; rw [e7] at s7
    have hQ' : (⟨input xQ, input yQ, 1⟩ : P3) = aff (Qx, Qy) := by rw [← hQ, ofNat_one]
    have hN' : (⟨input rF, 0 - input yR, 1⟩ : P3) = neg (aff (r, y)) := by rw [← hN, ofNat_one, ofNat_zero]
    simp only [circTbl, tableOf, t3s, t5s, t6s, t7s, ← s3, ← s5, ← s6, ← s7, hG, O, ofNat_zero, ofNat_one, hQ', hN']
  -- the accumulators
  have hA0 : slotPt input (acc 0) = O := by
    have a := mem (.lin [(1556, 1)]) (mem_acc0 (by simp [acc0]))
    have b := mem (.lin [(1557, 1), (0, -1)]) (mem_acc0 (by simp [acc0]))
    have c := mem (.lin [(1558, 1)]) (mem_acc0 (by simp [acc0]))
    simp only [Gadget.Sem, linSum, h0] at a b c
    simp only [slotPt, acc, O, List.getD_cons_zero, List.getD_cons_succ]
    rw [lin_zero a, lin_one b, lin_zero c]
  have hstep : ∀ c, c < 128 → slotPt input (acc (c + 1)) =
      ladder (circTbl input) (slotPt input (acc c)) (bitsAt (wOf bit input) (segPos c)) := by
    intro c hc
    have hn := (mem (seg c) (mem_seg hc) (hselb _)).1
    simp only [seg, segOps_out c hc] at hn
    have a := hn (165, 1556 + 3 * (c + 1)) (by simp [acc])
    have b := hn (168, 1557 + 3 * (c + 1)) (by simp [acc])
    have d := hn (171, 1558 + 3 * (c + 1)) (by simp [acc])
    have e := seg_eval (input := input) (wOf bit input) c
    rw [segOps_out c hc] at e
    simp only [pt3, List.getD_cons_zero, List.getD_cons_succ, a, b, d] at e
    simp only [slotPt, acc, List.getD_cons_zero, List.getD_cons_succ]
    exact e
  have hlad := chain (circTbl input) (fun c => slotPt input (acc c)) (wOf bit input) hstep 128 (Nat.le_refl _)
  have hpos : positions.take (2 * 128) = positions := List.take_of_length_le (by simp [positions])
  rw [hA0, hpos, bitsAt_eq (hbits.mono fun x hx => by
      rcases List.mem_append.1 hx with m | m
      · rcases List.mem_append.1 m with m | m <;> simp [bitSlots, m]
      · simp [bitSlots, m]), htab] at hlad
  have hfin := mem final mem_final
  simp only [final, Gadget.Sem, linSum] at hfin
  have hZ : (slotPt input (acc 128)).Z = 0 := by
    simp only [slotPt, acc, List.getD_cons_zero, List.getD_cons_succ]; exact lin_zero hfin
  rw [hlad] at hZ
  have he : bitsVal input eSlots < 2 ^ 256 := by
    have hl : eSlots.length = 256 := by simp [eSlots, slots]
    have := bitsVal_lt bE; rwa [hl] at this
  rw [hr, hs] at hZ
  refine ⟨y, hv, he, onQ, onR, r1, lR, s1, lS, ?_⟩
  simp only [msm3]
  exact hZ

/-- **Soundness of the per-signature secp256k1 circuit.** On every input on which `circuit`
holds, the committed key `Q` (slots `1 .. 512`), digest `e` (`513 .. 768`), parity `v` (`769`),
`r` (`770 .. 1025`) and `s` (`1026 .. 1281`), read as little-endian integers, satisfy `Rel`:
`Q` and `R = (r, y_R)` are on the curve with canonical coordinates, `y_R` has parity `v`,
`r, s ∈ [1, n)`, and `e G + r Q - s R`, by the complete formulas, is the identity. -/
theorem secp256k1Sidecar_sound (h : circuit.Holds input) :
    Rel (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
      (bitsVal input sSlots) (input vSlot).val :=
  sound_of_idem (fun _ hb => Dsig.Sidecar.Prime.fin_idem p_prime hb) h

/-- **The public slots are bits** whenever the circuit holds, so the prover's linear claim,
which pins each chunk of 128 public slots by its packed value, pins every public bit
(`bitsVal_of_packField`). -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits := by
  have mem : ∀ g, g ∈ gadgets → g.Sem bit input := compile_sound bit gadgets inSize _ _ input h
  intro s hs
  have hs' : s ∈ bitSlots := by
    have hp : circuit.pubBits = (List.range 1281).map (· + 1) := by unfold circuit; exact compile_pubBits ..
    rw [hp, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [List.mem_range] at ht
    have hx : t + 1 ∈ qxSlots ∨ t + 1 ∈ qySlots ∨ t + 1 ∈ eSlots ∨ t + 1 = vSlot ∨ t + 1 ∈ rSlots ∨
        t + 1 ∈ sSlots := by
      simp only [qxSlots, qySlots, eSlots, vSlot, rSlots, sSlots, slots, List.mem_map, List.mem_range]
      by_cases h1 : t < 256
      · exact Or.inl ⟨t, h1, by omega⟩
      · by_cases h2 : t < 512
        · exact Or.inr (Or.inl ⟨t - 256, by omega, by omega⟩)
        · by_cases h3 : t < 768
          · exact Or.inr (Or.inr (Or.inl ⟨t - 512, by omega, by omega⟩))
          · by_cases h4 : t = 768
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
            · by_cases h5 : t < 1025
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t - 769, by omega, by omega⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t - 1025, by omega, by omega⟩))))
    unfold bitSlots
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  exact val_le_one (Dsig.Sidecar.Prime.fin_idem p_prime (mem (.bool _) (mem_bool hs')))

/-- **The circuit gives `ecrecover` and ECDSA verification**, under the group-law step `hG`
(`Secp256k1.GroupLaw`: the complete formulas compute the group law of `E(F_p)`, a group of prime
order `n` generated by `G`; discharged by a formalization of the Weierstrass group law, which
this repository does not yet have). -/
theorem secp256k1Sidecar_ecrecover (hG : GroupLaw) (h : circuit.Holds input) :
    ecrecover (bitsVal input eSlots) (bitsVal input rSlots) (bitsVal input sSlots) (input vSlot).val =
        some (bitsVal input qxSlots, bitsVal input qySlots) ∧
      ecdsaVerify (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
        (bitsVal input sSlots) = true :=
  ⟨ecrecover_of_rel hG (secp256k1Sidecar_sound h), ecdsaVerify_of_rel hG (secp256k1Sidecar_sound h)⟩

/-- **Batches.** `n ≥ 1` signatures in power-of-two blocks (`stack n circuit circuit.lgStride`):
on every input on which the batch holds and every copy's slot `0` is one, each copy's block
satisfies `Rel`. `h` is discharged by a sidecar proof of the batch, `hones` by the sidecar's
linear claim pinning slot `0` of every input block to `1` (`dsig-circle-p256/src/sidecar.rs`),
each up to that proof system's soundness error. -/
theorem secp256k1Sidecar_batch_sound (n : Nat) (hn : 0 < n)
    (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1) :
    ∀ i, i < n →
      Rel (bitsVal (sblock circuit circuit.lgStride i input) qxSlots,
          bitsVal (sblock circuit circuit.lgStride i input) qySlots)
        (bitsVal (sblock circuit circuit.lgStride i input) eSlots)
        (bitsVal (sblock circuit circuit.lgStride i input) rSlots)
        (bitsVal (sblock circuit circuit.lgStride i input) sSlots)
        (sblock circuit circuit.lgStride i input vSlot).val := fun i hi =>
  secp256k1Sidecar_sound
    ((stack_holds n hn circuit circuit.lgStride (lgStride_spec circuit) input).1 ⟨h, hones⟩ i hi)

end Main

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-circle-p256/circuits/secp256k1_ecdsa.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 9
#guard circuit.layers.map (fun l => l.wires.length) == [4766, 2954, 2689, 1921, 1537, 1921, 1921, 1153, 1]
#guard circuit.stride 0 == inSize
#guard circuit.lgStride 0 == 12
#guard decide circuit.WF
#guard artifact.size == 2368600
#guard fnv1a64 artifact == 5318099407062752957

end Dsig.Sidecar.Secp256k1
