import Dsig.Sidecar.Bits
import Dsig.Sidecar.LtTree
import Dsig.Sidecar.Prime
import Dsig.Curves.Core

/-!
# `Dsig.Sidecar.Ed25519` — Ed25519 verification as a layered circuit over `GF(2^255 - 19)`

`circuit` is one signature's verification for the prime-field sidecar prover, compiled
(`Sidecar.compile`) from the programs the binary circuit uses (`Edwards.addProg`,
`Ladder.ladderOps`, `Strict.eightProg`, `Strict.invProg`), plus booleanity and bit packing of
committed bits and comparisons with constants computed in the circuit's layers from the bits
(`Dsig.Sidecar.LtTree`), with no committed witness. The 1,936 slots fit a 2,048-slot block.
`circuit_sound`: on every input on which it holds,
`Core.Core` holds of the committed encodings of `A` and `R`, the challenge `k` and `S`, the
proposition `Core.core_of_circuit` derives from the binary circuit. `batch_sound` is the same for
`n` signatures in power-of-two blocks (`stack n circuit circuit.lgStride`), each copy with its own
one.

## Input slots (one signature)

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 256` | bits of `A_enc`, `t`-th at `1 + t` (bit `t % 8` of byte `t / 8`) |
| `257 .. 512` | bits of `R_enc` |
| `513 .. 768` | bits of `k` |
| `769 .. 1024` | bits of `S` |
| `1025 .. 1278` | bits `1 .. 254` of `x_A` (bit `0` is bit `255` of `A_enc`, the sign) |
| `1279 .. 1532` | bits `1 .. 254` of `x_R` |
| `1533 .. 1536` | `x_A, y_A, x_R, y_R` |
| `1537 .. 1544` | `-A` and `B - A` in extended coordinates (`X, Y, Z, T`) |
| `1545 .. 1931` | the ladder accumulator `Q_c` after `2 c` bit pairs, `c = 0 .. 128`, its `X, Y, Z` |
| `1932 .. 1935` | `X([8] A)`, `X([8] R)` and their inverses |

`inSize = 1936`. Every ladder step starts by doubling, which reads only `X, Y, Z`
(`Edwards.edDbl`), and the final check reads only `X, Y, Z`, so an accumulator's `T` is never
committed: a program reads `Q_c` as `X, Y, Z, Z` (`qs`), with `Z` in the unread `T` register.

`linkRange = (1, 768)`: the bits of `A_enc`, `R_enc` and `k`, which a MAC ties to the binary
prover (which proves `k = SHA-512(R || A || M) mod L`). `pubBits` are slots `1 .. 1024`: proved
on its own, the verifier pins `A`, `R`, `k` and `S`, the whole signature, so the conclusion is
`verify_strict` of the exact signature bytes (`Link.public_verifyStrict`).

## Checks

* every committed bit `b` satisfies `b * b = b`;
* `y = Σ_{t < 255} 2^t enc_t` and `x = Σ_{t < 255} 2^t xbit_t` with `xbit_0 = enc_255`;
* `v < c` for `(v, c) = (y_A, p), (y_R, p), (x_A, p), (x_R, p), (S, L)`, each from the bits of
  `v` by a comparison tree in the layers (`LtTree.cmpGadget`);
* `(x, y)` on the curve for `A` and `R`; `-A` and `B - A` from `x_A, y_A`; `Q_0 = O`;
* `Q_{c + 1}` is two steps of the ladder from `Q_c` in `X, Y, Z` (selections read the bits of `S`
  and `k`);
* `Q_128 = R` projectively; `X([8] A) * inv = 1`, `X([8] R) * inv = 1`.
-/

namespace Dsig.Sidecar.Ed25519

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg Dsig.Curves.Edwards
open Dsig.Curves.Ladder Dsig.Curves.Verify Dsig.Curves.Core

set_option autoImplicit false

/-! ## Layout -/

def slots (base n : Nat) : List Nat := (List.range n).map (base + ·)

def aSlots : List Nat := slots 1 256
def rSlots : List Nat := slots 257 256
def kSlots : List Nat := slots 513 256
def sSlots : List Nat := slots 769 256
def xaExtra : List Nat := slots 1025 254
def xrExtra : List Nat := slots 1279 254
/-- The 255 bits of `x_A`, least significant first: the sign bit of `A_enc`, then the rest. -/
def xaBits : List Nat := 256 :: xaExtra
def xrBits : List Nat := 512 :: xrExtra

def xA : Nat := 1533
def yA : Nat := 1534
def xR : Nat := 1535
def yR : Nat := 1536
def e2s : List Nat := [1537, 1538, 1539, 1540]
def e3s : List Nat := [1541, 1542, 1543, 1544]
/-- The committed `X, Y, Z` of the accumulator after `2 c` bit pairs. -/
def acc (c : Nat) : List Nat := [1545 + 3 * c, 1546 + 3 * c, 1547 + 3 * c]
/-- The four registers a program reads for the accumulator: `X, Y, Z`, and `Z` again in place of
`T`, which neither a doubling nor the final check reads. -/
def qs (c : Nat) : List Nat := acc c ++ [1547 + 3 * c]
def x8A : Nat := 1932
def x8R : Nat := 1933
def invA : Nat := 1934
def invR : Nat := 1935

def inSize : Nat := 1936

/-- Selections read bit `b` of word `w`: words `0 .. 3` are `S`, `4 .. 7` are `k`, as in
`Verify.scalarBits` (other words fold onto `k`, so every selection reads a committed bit). -/
def bit (w b : Nat) : Nat := if w < 4 then 769 + 64 * w + b else 513 + 64 * ((w - 4) % 4) + b

/-! ## Gadgets -/

abbrev G := Gadget p

/-- Every committed bit. -/
def bitSlots : List Nat := aSlots ++ rSlots ++ kSlots ++ sSlots ++ xaExtra ++ xrExtra

/-- `(x, y)` on the curve: register 10 is `(y² - x²) - (1 + x² y² d)`. -/
def onCurveProg : List FOp :=
  [.mul 0 0, .mul 1 1, .sub 3 2, .const dNat, .mul 2 3, .mul 6 5, .const 1, .add 8 7, .sub 4 9]

def onCurve (x y : Nat) : G := .prog [x, y] onCurveProg [] [10]

/-- `-A = (0 - x, y, 1, (0 - x) y)` from `x, y` (registers 3, 1, 4, 5). -/
def negProg : List FOp := [.const 0, .sub 2 0, .const 1, .mul 3 1]

def negA : G := .prog [xA, yA] negProg [(3, 1537), (1, 1538), (4, 1539), (5, 1540)] []

/-- The constants of `O` and `B`: registers `n .. n + 4` are `0, 1, B.x, B.y, B.x B.y`. -/
def constOps : List FOp := [.const 0, .const 1, .const bxNat, .const byNat, .const btNat]

/-- `B - A = B + (-A)` from the four slots of `-A` (registers 0..3); `B` is registers 4..7. -/
def subProg : List FOp :=
  [.const bxNat, .const byNat, .const 1, .const btNat] ++ relocate [4, 5, 6, 7, 0, 1, 2, 3] 8 addProg

def subB : G := .prog e2s subProg [(23, 1541), (24, 1542), (26, 1543), (25, 1544)] []

/-- `Q_0 = O` in `X, Y, Z`. -/
def q0 : List G := [.lin [(1545, 1)], .lin [(1546, 1), (0, -1)], .lin [(1547, 1), (0, -1)]]

/-- The bit positions of segment `c`: bits `255 - 2 c` and `254 - 2 c`. -/
def segBits (c : Nat) : List (Nat × Nat × Nat) := (scalarBits.drop (2 * c)).take 2

/-- Registers: `0..3` `-A`, `4..7` `B - A`, `8..11` `Q_c`, `12..16` the constants. -/
def segOps (c : Nat) : List FOp × List Nat :=
  let l := ladderOps [12, 13, 13, 12] [14, 15, 13, 16] [0, 1, 2, 3] [4, 5, 6, 7] [8, 9, 10, 11] (segBits c) 17
  (constOps ++ l.1, l.2)

/-- Segment `c`: `Q_{c+1}` is two ladder steps from `Q_c`, in `X, Y, Z` (the program's outputs
are `X, Y, Z, T`; the zip with the three slots of `acc (c + 1)` drops `T`). -/
def seg (c : Nat) : G :=
  .prog (e2s ++ e3s ++ qs c) (segOps c).1 ((segOps c).2.zip (acc (c + 1))) []

/-- `Q_128 = R` projectively, over registers `0..3` `Q`, `4` `x_R`, `5` `y_R`: registers 7 and 9
are `Q.X - x_R Q.Z` and `Q.Y - y_R Q.Z`. -/
def finalProg : List FOp := [.mul 4 2, .sub 0 6, .mul 5 2, .sub 1 8]

def final : G := .prog (qs 128 ++ [xR, yR]) finalProg [] [7, 9]

/-- `X([8] P)` into a slot. -/
def eight (x y x8 : Nat) : G := .prog [x, y] Strict.eightProg [(42, x8)] []

/-- `X * inv - 1 = 0`. -/
def inv (x i : Nat) : G := .prog [x, i] Strict.invProg [] [4]

def packs : List G := [pack (aSlots.take 255) yA, pack xaBits xA, pack (rSlots.take 255) yR, pack xrBits xR]

/-- `y_A, y_R, x_A, x_R < p` and `S < L`, computed in the layers. -/
def cmps : List G :=
  [LtTree.cmpGadget (aSlots.take 255) 8 p, LtTree.cmpGadget (rSlots.take 255) 8 p,
    LtTree.cmpGadget xaBits 8 p, LtTree.cmpGadget xrBits 8 p, LtTree.cmpGadget sSlots 8 ellNat]

def points : List G := [onCurve xA yA, onCurve xR yR, negA, subB]

def tail : List G := [final, eight xA yA x8A, eight xR yR x8R, inv x8A invA, inv x8R invR]

def gadgets : List G :=
  bitSlots.map Gadget.bool ++ packs ++ cmps ++ points ++ q0 ++ (List.range 128).map seg ++ tail

/-- **The per-signature Ed25519 circuit.** -/
def circuit : QCircuit p := compile bit gadgets inSize (1, 768) ((List.range 1024).map (· + 1))


/-! ## Soundness -/

section Sound

variable {input : Nat → Fin p}

/-- `(x, y, z, t)` from four slots. -/
def slotPt (input : Nat → Fin p) (l : List Nat) : Pt :=
  ⟨input (l.getD 0 0), input (l.getD 1 0), input (l.getD 2 0), input (l.getD 3 0)⟩

theorem slots_getD (base n i : Nat) (hi : i < n) : (slots base n).getD i 0 = base + i := by
  simp [slots, List.getD_eq_getElem?_getD, hi]

theorem mem_slots {base n x : Nat} (h1 : base ≤ x) (h2 : x < base + n) : x ∈ slots base n :=
  List.mem_map.2 ⟨x - base, List.mem_range.2 (by omega), by omega⟩

theorem one_val : (1 : Fin p).val = 1 := by decide

theorem val_le_one {x : Fin p} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with rfl | rfl
  · simp
  · simp [one_val]

theorem val_eq_one_iff (x : Fin p) : x.val = 1 ↔ x = 1 := by
  constructor
  · intro h; apply Fin.ext; rw [h, one_val]
  · rintro rfl; exact one_val

/-- The sel bit of every word lands on a committed bit of `S` or `k`. -/
theorem bit_mem (s k : Nat) (hk : k < 64) : bit s k ∈ sSlots ∨ bit s k ∈ kSlots := by
  unfold bit
  split
  · left; exact mem_slots (by omega) (by omega)
  · right; have := Nat.mod_lt (s - 4) (show 0 < 4 by decide); exact mem_slots (by omega) (by omega)

theorem selBool_of {bit' : Nat → Nat → Nat} (h : ∀ s k, k < 64 → input (bit' s k) = 0 ∨ input (bit' s k) = 1)
    (ops : List FOp) : SelBool bit' input ops :=
  fun _ _ s k _ _ _ hk => h s k hk

theorem lin_zero {q : Nat} [NeZero q] {x : Fin q} (h : 1 * x + 0 = 0) : x = 0 := by grind
theorem lin_one {q : Nat} [NeZero q] {x : Fin q} (h : 1 * x + (-1 * 1 + 0) = 0) : x = 1 := by grind

theorem ladder_append (E0 E1 E2 E3 : Pt) : ∀ (l1 l2 : List (Bool × Bool)) (Q : Pt),
    ladder E0 E1 E2 E3 Q (l1 ++ l2) = ladder E0 E1 E2 E3 (ladder E0 E1 E2 E3 Q l1) l2
  | [], _, _ => rfl
  | x :: l1, l2, Q => ladder_append E0 E1 E2 E3 l1 l2 _

/-- Two points with the same projective `X, Y, Z` (their `T` may differ). -/
def SameXYZ (P Q : Pt) : Prop := P.X = Q.X ∧ P.Y = Q.Y ∧ P.Z = Q.Z

/-- A ladder of at least one step does not read the starting point's `T`: each step starts with
`edDbl`, which reads only `X, Y, Z`. -/
theorem ladder_sameXYZ (E0 E1 E2 E3 : Pt) {Q Q' : Pt} (h : SameXYZ Q Q') :
    ∀ l : List (Bool × Bool), l ≠ [] → ladder E0 E1 E2 E3 Q l = ladder E0 E1 E2 E3 Q' l
  | [], hl => absurd rfl hl
  | (sb, kb) :: l, _ => by
    obtain ⟨X, Y, Z, T⟩ := Q
    obtain ⟨X', Y', Z', T'⟩ := Q'
    obtain ⟨hx, hy, hz⟩ := h
    simp only at hx hy hz
    subst hx hy hz
    rfl

/-! ### The programs -/

theorem onCurveProg_eval (w : Nat → BitVec 64) (x y : F) :
    (evalProg w [x, y] onCurveProg).getD 10 0 = (y * y - x * x) - (1 + x * x * (y * y) * Fin.ofNat p dNat) := by
  simp [evalProg, evalOp, onCurveProg, List.getD_eq_getElem?_getD, ofNat_one']

theorem negProg_eval (w : Nat → BitVec 64) (x y : F) :
    (evalProg w [x, y] negProg).getD 3 0 = 0 - x ∧ (evalProg w [x, y] negProg).getD 1 0 = y ∧
      (evalProg w [x, y] negProg).getD 4 0 = 1 ∧ (evalProg w [x, y] negProg).getD 5 0 = (0 - x) * y := by
  simp [evalProg, evalOp, negProg, List.getD_eq_getElem?_getD, ofNat_one', ofNat_zero']

theorem finalProg_eval (w : Nat → BitVec 64) (a b c d x y : F) :
    (evalProg w [a, b, c, d, x, y] finalProg).getD 7 0 = a - x * c ∧
      (evalProg w [a, b, c, d, x, y] finalProg).getD 9 0 = b - y * c := by
  simp [evalProg, evalOp, finalProg, List.getD_eq_getElem?_getD]

theorem subProg_eval (w : Nat → BitVec 64) (a b c d : F) :
    (⟨(evalProg w [a, b, c, d] subProg).getD 23 0, (evalProg w [a, b, c, d] subProg).getD 24 0,
      (evalProg w [a, b, c, d] subProg).getD 26 0, (evalProg w [a, b, c, d] subProg).getD 25 0⟩ : Pt) =
      edAdd Bpt ⟨a, b, c, d⟩ := by
  generalize hvs : evalProg w [a, b, c, d] subProg = vs
  let v8 : List F := [a, b, c, d, Fin.ofNat p bxNat, Fin.ofNat p byNat, Fin.ofNat p 1, Fin.ofNat p btNat]
  have h0 : evalProg w [a, b, c, d] [.const bxNat, .const byNat, .const 1, .const btNat] = v8 := by
    simp [evalProg, evalOp, v8]
  obtain ⟨t, ht, _, hp⟩ := addBlock_eval w (vs := v8) (pq := [4, 5, 6, 7, 0, 1, 2, 3])
    (by intro r hr; simp at hr; simp [v8]; omega) rfl
  have hv : vs = v8 ++ t := by
    have hs : subProg = [.const bxNat, .const byNat, .const 1, .const btNat] ++
        relocate [4, 5, 6, 7, 0, 1, 2, 3] 8 addProg := rfl
    rw [← hvs, hs, evalProg_append, h0]; exact ht
  rw [hv]
  have : v8.length = 8 := rfl
  rw [this] at hp
  simp only [List.take, List.drop] at hp
  have hB : ptAt v8 [4, 5, 6, 7] = Bpt := by simp [ptAt, v8, Bpt, ofNat_one']
  have hA : ptAt v8 [0, 1, 2, 3] = ⟨a, b, c, d⟩ := by simp [ptAt, v8]
  rw [hB, hA] at hp
  rw [← hp]; rfl

theorem segBits_length (c : Nat) (hc : c < 128) : (segBits c).length = 2 := by
  simp [segBits, scalarBits_length]; omega

theorem segOps_out (c : Nat) (hc : c < 128) : (segOps c).2 = [103, 104, 106, 105] := by
  simp only [segOps]
  rw [ladderOps_snd _ _ _ (by intro h; have := segBits_length c hc; rw [h] at this; simp at this),
    segBits_length c hc]
  rfl

theorem take_segBits (c : Nat) : scalarBits.take (2 * c) ++ segBits c = scalarBits.take (2 * (c + 1)) := by
  rw [segBits, show 2 * (c + 1) = 2 * c + 2 by omega, List.take_add]

/-- Two ladder steps, as segment `c` computes them. -/
theorem seg_eval (w : Nat → BitVec 64) (c : Nat) (hc : c < 128) (E2 E3 Q : Pt) :
    (⟨(evalProg w (E2.toList ++ E3.toList ++ Q.toList) (segOps c).1).getD 103 0,
      (evalProg w (E2.toList ++ E3.toList ++ Q.toList) (segOps c).1).getD 104 0,
      (evalProg w (E2.toList ++ E3.toList ++ Q.toList) (segOps c).1).getD 106 0,
      (evalProg w (E2.toList ++ E3.toList ++ Q.toList) (segOps c).1).getD 105 0⟩ : Pt) =
      ladder identity Bpt E2 E3 Q (bitPairs w (segBits c)) := by
  generalize hvs : evalProg w (E2.toList ++ E3.toList ++ Q.toList) (segOps c).1 = vs
  let v17 : List F := E2.toList ++ E3.toList ++ Q.toList ++
    [Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p bxNat, Fin.ofNat p byNat, Fin.ofNat p btNat]
  have h0 : evalProg w (E2.toList ++ E3.toList ++ Q.toList) constOps = v17 := by
    simp [evalProg, evalOp, constOps, v17]
  have hl : v17.length = 17 := by simp [v17, Pt.toList]
  have hb : ∀ x ∈ segBits c, x.2.2 < 64 := fun x hx => scalarBits_lt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have lt17 : ∀ (r : List Nat), (∀ x ∈ r, x < 17) → ∀ x ∈ r, x < v17.length := by
    intro r h x hx; rw [hl]; exact h x hx
  have e := ladderOps_eval w (e0 := [12, 13, 13, 12]) (e1 := [14, 15, 13, 16]) (e2 := [0, 1, 2, 3])
    (e3 := [4, 5, 6, 7]) rfl rfl rfl rfl (segBits c) v17 [8, 9, 10, 11] hb (lt17 _ (by decide))
    (lt17 _ (by decide)) (lt17 _ (by decide)) (lt17 _ (by decide)) (lt17 _ (by decide)) rfl
  rw [hl] at e
  have hvs : vs = evalProg w v17 (ladderOps [12, 13, 13, 12] [14, 15, 13, 16] [0, 1, 2, 3] [4, 5, 6, 7]
      [8, 9, 10, 11] (segBits c) 17).1 := by
    have hs : (segOps c).1 = constOps ++ (ladderOps [12, 13, 13, 12] [14, 15, 13, 16] [0, 1, 2, 3] [4, 5, 6, 7]
      [8, 9, 10, 11] (segBits c) 17).1 := rfl
    rw [← hvs, hs, evalProg_append, h0]
  have hout := segOps_out c hc
  simp only [segOps] at hout
  rw [hout] at e
  rw [hvs]
  refine Eq.trans (rfl : _ = ptAt _ [103, 104, 106, 105]) (e.trans ?_)
  obtain ⟨a0, a1, a2, a3⟩ := E2
  obtain ⟨b0, b1, b2, b3⟩ := E3
  obtain ⟨q0, q1, q2, q3⟩ := Q
  congr 1 <;> simp [ptAt, v17, Pt.toList, identity, Bpt, ofNat_zero', ofNat_one']

/-! ### The bits of `S` and `k` -/

theorem bitPairs_eq (hb : Bits input (sSlots ++ kSlots)) :
    bitPairs (wOf bit input) scalarBits = scalarPairs (bitsVal input sSlots) (bitsVal input kSlots) := by
  simp only [bitPairs, scalarBits, scalarPairs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi : i < 256 := by simpa using hi
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : i / 64 < 4 := by omega
  simp only [Function.comp, bitOf_wOf bit input _ _ h64]
  have bs : bit (i / 64) (i % 64) = 769 + i := by simp only [bit, hd, ite_true]; omega
  have bk : bit (4 + i / 64) (i % 64) = 513 + i := by
    simp only [bit, show ¬ (4 + i / 64 < 4) by omega, ite_false, show 4 + i / 64 - 4 = i / 64 by omega,
      Nat.mod_eq_of_lt hd]; omega
  rw [bs, bk, bitsVal_testBit (hb.mono fun x hx => List.mem_append_left _ hx) i (by simp [sSlots, slots, hi]),
    bitsVal_testBit (hb.mono fun x hx => List.mem_append_right _ hx) i (by simp [kSlots, slots, hi]),
    sSlots, kSlots, slots_getD _ _ _ hi, slots_getD _ _ _ hi]
  simp only [val_eq_one_iff]

end Sound

/-! ### The circuit -/

section Main

theorem mem_bool {s : Nat} (h : s ∈ bitSlots) : Gadget.bool s ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (List.mem_map_of_mem h))))))
theorem mem_packs {g : G} (h : g ∈ packs) : g ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem mem_cmps {g : G} (h : g ∈ cmps) : g ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem mem_points {g : G} (h : g ∈ points) : g ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem mem_q0 {g : G} (h : g ∈ q0) : g ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h))
theorem mem_seg {c : Nat} (h : c < 128) : seg c ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_map_of_mem (List.mem_range.2 h)))
theorem mem_tail {g : G} (h : g ∈ tail) : g ∈ gadgets := by
  unfold gadgets; simp only [List.mem_append]; exact Or.inr h

variable {input : Nat → Fin p}

theorem bits_sub {l : List Nat} (hb : Bits input bitSlots) (h : ∀ x ∈ l, x ∈ bitSlots) : Bits input l :=
  hb.mono h

theorem slots_succ (b n : Nat) : slots b (n + 1) = slots b n ++ [b + n] := by
  simp [slots, List.range_succ]

theorem slots_split (b n : Nat) : slots b (n + 1) = (slots b (n + 1)).take n ++ [b + n] := by
  rw [slots_succ, List.take_left' (by simp [slots])]

theorem aSlots_split : aSlots = aSlots.take 255 ++ [256] := slots_split 1 255
theorem rSlots_split : rSlots = rSlots.take 255 ++ [512] := slots_split 257 255

/-- What the committed encoding of a point establishes: the encoding decodes to the committed
coordinates, which are on the curve. -/
theorem decode_sound {bit' : Nat → Nat → Nat}
    (hsel : ∀ s k, k < 64 → input (bit' s k) = 0 ∨ input (bit' s k) = 1)
    (encS : List Nat) (sign : Nat) (extra : List Nat) (xs ys : Nat)
    (hsplit : encS = encS.take 255 ++ [sign]) (hlen : encS.length = 256) (hext : extra.length = 254)
    (h0 : input 0 = 1) (hb : Bits input (encS ++ extra))
    (hpy : (pack (q := p) (encS.take 255) ys).Sem bit' input)
    (hpx : (pack (q := p) (sign :: extra) xs).Sem bit' input)
    (hly : (LtTree.cmpGadget (q := p) (encS.take 255) 8 p).Sem bit' input)
    (hlx : (LtTree.cmpGadget (q := p) (sign :: extra) 8 p).Sem bit' input)
    (hon : (onCurve xs ys).Sem bit' input) :
    DecodesTo (bitsVal input encS) (input xs).val (input ys).val := by
  have hq : 2 ≤ p := by decide
  have hbe : Bits input encS := hb.mono fun x hx => List.mem_append_left _ hx
  have hbt : Bits input (encS.take 255) := hbe.mono fun x hx => List.mem_of_mem_take hx
  have hsg : (input sign).val ≤ 1 := hbe sign (by rw [hsplit]; simp)
  have hbx : Bits input (sign :: extra) := by
    intro x hx
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact hsg
    · exact hb x (List.mem_append_right _ e)
  have ltake : (encS.take 255).length = 255 := by simp [hlen]
  have lsx : (sign :: extra).length = 255 := by simp [hext]
  have ly := LtTree.cmp_sound (k := 8) hq (by rw [ltake]; decide) (by rw [ltake]; decide)
    (by rw [ltake]; decide) h0 hbt (selBool_of hsel _) hly
  have lx := LtTree.cmp_sound (k := 8) hq (by rw [lsx]; decide) (by rw [lsx]; decide)
    (by rw [lsx]; decide) h0 hbx (selBool_of hsel _) hlx
  have py := pack_sound hpy
  have px := pack_sound hpx
  have vy : (input ys).val = bitsVal input (encS.take 255) := by
    rw [py, Fin.val_ofNat, Nat.mod_eq_of_lt ly]
  have vx : (input xs).val = bitsVal input (sign :: extra) := by
    rw [px, Fin.val_ofNat, Nat.mod_eq_of_lt lx]
  have he : bitsVal input encS = bitsVal input (encS.take 255) + 2 ^ 255 * (input sign).val := by
    conv => lhs; rw [hsplit]
    rw [bitsVal_append, ltake]; simp [bitsVal]
  have hp255 : p < 2 ^ 255 := by decide
  generalize bitsVal input (encS.take 255) = Y at ly vy he
  generalize hsv : (input sign).val = e at hsg he
  have hxv : bitsVal input (sign :: extra) = e + 2 * bitsVal input extra := by simp [bitsVal, hsv]
  refine ⟨?_, by rw [vy]; omega, (input xs).isLt, ?_, ?_⟩
  · rw [vy, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [vx, hxv, he]
    have : (Y + 2 ^ 255 * e) / 2 ^ 255 = e := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega)]; omega
    rw [this]; omega
  · have hz := (hon (selBool_of hsel _)).2 10 (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at hz
    rw [onCurveProg_eval] at hz
    unfold OnCurve
    rw [ofNat_val', ofNat_val']; exact hz

theorem chain (E2 E3 : Pt) (Q : Nat → Pt) (w : Nat → BitVec 64) (h0 : SameXYZ (Q 0) identity)
    (hstep : ∀ c, c < 128 → SameXYZ (Q (c + 1)) (ladder identity Bpt E2 E3 (Q c) (bitPairs w (segBits c)))) :
    ∀ c, c ≤ 128 → SameXYZ (Q c) (ladder identity Bpt E2 E3 identity (bitPairs w (scalarBits.take (2 * c))))
  | 0, _ => h0
  | c + 1, hc => by
    have hne : bitPairs w (segBits c) ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [bitPairs, List.length_map, segBits_length c (by omega)] at this; simp at this
    rw [← take_segBits, bitPairs, List.map_append, ladder_append, ← bitPairs, ← bitPairs,
      ← ladder_sameXYZ _ _ _ _ (chain E2 E3 Q w h0 hstep c (by omega)) _ hne]
    exact hstep c (by omega)

theorem strict_sound {bit' : Nat → Nat → Nat} {x y x8 i : Nat} (hsel : ∀ ops, SelBool bit' input ops)
    (he : (eight x y x8).Sem bit' input) (hi : (inv x8 i).Sem bit' input) :
    (Strict.times8 (Strict.aff (input x) (input y))).X ≠ 0 := by
  have e8 := (he (hsel _)).1 (42, x8) (List.mem_singleton_self _)
  have i8 := (hi (hsel _)).2 4 (List.mem_singleton_self _)
  simp only [List.map_cons, List.map_nil] at e8 i8
  rw [Strict.eightProg_eval] at e8
  rw [Strict.invProg_eval] at i8
  rw [e8]
  intro hz
  rw [hz] at i8
  have hne : ((0 : F) - 1) ≠ 0 := by decide
  have : (0 : F) * input i = 0 := by apply Fin.ext; simp [Fin.val_mul]
  rw [this] at i8
  exact hne i8

/-- The circuit's conclusion from its checks, given that `x * x = x` forces `x ∈ {0, 1}` in
`GF(p)` (`ed25519Sidecar_sound` discharges that from the primality of `p`). -/
theorem sound_of_idem (hidem : ∀ b : Fin p, b * b = b → b = 0 ∨ b = 1) (h : circuit.Holds input) :
    Core (bitsVal input aSlots) (bitsVal input rSlots) (bitsVal input kSlots) (bitsVal input sSlots) := by
  have mem : ∀ g, g ∈ gadgets → g.Sem bit input := compile_sound bit gadgets inSize _ _ input h
  have h0 : input 0 = 1 := h.1
  have hbF : ∀ s ∈ bitSlots, input s = 0 ∨ input s = 1 := fun s hm =>
    hidem _ (mem (.bool s) (mem_bool hm))
  have hbits : Bits input bitSlots := fun s hm => val_le_one (hbF s hm)
  have hsel : ∀ s k, k < 64 → input (bit s k) = 0 ∨ input (bit s k) = 1 := fun s k hk =>
    hbF _ (by rcases bit_mem s k hk with m | m <;> simp [bitSlots, m])
  have hselb : ∀ ops, SelBool bit input ops := selBool_of hsel
  -- decoding
  have dA := decode_sound hsel aSlots 256 xaExtra xA yA aSlots_split (by simp [aSlots, slots])
    (by simp [xaExtra, slots]) h0 (hbits.mono fun x hx => by
      rcases List.mem_append.1 hx with m | m <;> simp [bitSlots, m])
    (mem _ (mem_packs (by simp [packs]))) (mem _ (mem_packs (by simp [packs, xaBits])))
    (mem _ (mem_cmps (by simp [cmps]))) (mem _ (mem_cmps (by simp [cmps, xaBits])))
    (mem _ (mem_points (by simp [points])))
  have dR := decode_sound hsel rSlots 512 xrExtra xR yR rSlots_split (by simp [rSlots, slots])
    (by simp [xrExtra, slots]) h0 (hbits.mono fun x hx => by
      rcases List.mem_append.1 hx with m | m <;> simp [bitSlots, m])
    (mem _ (mem_packs (by simp [packs]))) (mem _ (mem_packs (by simp [packs, xrBits])))
    (mem _ (mem_cmps (by simp [cmps]))) (mem _ (mem_cmps (by simp [cmps, xrBits])))
    (mem _ (mem_points (by simp [points])))
  -- S < L
  have lS : sSlots.length = 256 := by simp [sSlots, slots]
  have hS := LtTree.cmp_sound (k := 8) (c := ellNat) (by decide) (by rw [lS]; decide) (by rw [lS]; decide)
    (by rw [lS]; decide) h0 (hbits.mono fun x hx => by simp [bitSlots, hx]) (hselb _)
    (mem _ (mem_cmps (by simp [cmps])))
  -- the table points
  have hE2 : slotPt input e2s = negAff (input xA) (input yA) := by
    have hn := (mem negA (mem_points (by simp [points])) (hselb _)).1
    obtain ⟨n3, n1, n4, n5⟩ := negProg_eval (wOf bit input) (input xA) (input yA)
    have a := hn (3, 1537) (by simp [negA])
    have b := hn (1, 1538) (by simp [negA])
    have c := hn (4, 1539) (by simp [negA])
    have d := hn (5, 1540) (by simp [negA])
    simp only [List.map_cons, List.map_nil] at a b c d
    rw [n3] at a; rw [n1] at b; rw [n4] at c; rw [n5] at d
    simp only [slotPt, e2s, negAff, List.getD_cons_zero, List.getD_cons_succ, ← a, ← b, ← c, ← d]
  have hE3 : slotPt input e3s = edAdd Bpt (slotPt input e2s) := by
    have hn := (mem subB (mem_points (by simp [points])) (hselb _)).1
    have a := hn (23, 1541) (by simp [subB])
    have b := hn (24, 1542) (by simp [subB])
    have c := hn (26, 1543) (by simp [subB])
    have d := hn (25, 1544) (by simp [subB])
    simp only [e2s, List.map_cons, List.map_nil] at a b c d
    have e := subProg_eval (wOf bit input) (input 1537) (input 1538) (input 1539) (input 1540)
    simp only [a, b, c, d] at e
    simp only [slotPt, e2s, e3s, List.getD_cons_zero, List.getD_cons_succ]
    exact e
  have hQ0 : SameXYZ (slotPt input (qs 0)) identity := by
    have a := mem (.lin [(1545, 1)]) (mem_q0 (by simp [q0]))
    have b := mem (.lin [(1546, 1), (0, -1)]) (mem_q0 (by simp [q0]))
    have c := mem (.lin [(1547, 1), (0, -1)]) (mem_q0 (by simp [q0]))
    simp only [Gadget.Sem, linSum, h0] at a b c
    simp only [SameXYZ, slotPt, qs, acc, identity, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ]
    exact ⟨lin_zero a, lin_one b, lin_one c⟩
  -- the ladder
  have hstep : ∀ c, c < 128 → SameXYZ (slotPt input (qs (c + 1)))
      (ladder identity Bpt (slotPt input e2s) (slotPt input e3s) (slotPt input (qs c)) (bitPairs (wOf bit input) (segBits c))) := by
    intro c hc
    have hn := (mem (seg c) (mem_seg hc) (hselb _)).1
    simp only [seg, segOps_out c hc] at hn
    have a := hn (103, 1545 + 3 * (c + 1)) (by simp [acc])
    have b := hn (104, 1546 + 3 * (c + 1)) (by simp [acc])
    have cc := hn (106, 1547 + 3 * (c + 1)) (by simp [acc])
    have e := seg_eval (wOf bit input) c hc (slotPt input e2s) (slotPt input e3s) (slotPt input (qs c))
    have hins : (e2s ++ e3s ++ qs c).map input =
        (slotPt input e2s).toList ++ (slotPt input e3s).toList ++ (slotPt input (qs c)).toList := by
      simp [slotPt, e2s, e3s, qs, acc, Pt.toList]
    simp only [hins] at a b cc
    simp only [a, b, cc] at e
    rw [← e]
    simp only [SameXYZ, slotPt, qs, acc, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ]
    exact ⟨trivial, trivial, trivial⟩
  have hlad := chain _ _ (fun c => slotPt input (qs c)) (wOf bit input) hQ0 hstep 128 (Nat.le_refl _)
  rw [show 2 * 128 = scalarBits.length by rw [scalarBits_length], List.take_length,
    bitPairs_eq (hbits.mono fun x hx => by
      rcases List.mem_append.1 hx with m | m <;> simp [bitSlots, m]), hE3, hE2] at hlad
  -- Q_128 = R
  have hfin := (mem final (mem_tail (by simp [tail])) (hselb _)).2
  have f7 := hfin 7 (by simp [final])
  have f9 := hfin 9 (by simp [final])
  simp only [qs, acc, List.map_cons, List.map_append, List.map_nil, List.cons_append, List.nil_append] at f7 f9
  obtain ⟨g7, g9⟩ := finalProg_eval (wOf bit input) (input (1545 + 3 * 128)) (input (1546 + 3 * 128))
    (input (1547 + 3 * 128)) (input (1547 + 3 * 128)) (input xR) (input yR)
  rw [g7] at f7; rw [g9] at f9
  have hQ : slotPt input (qs 128) = ⟨input (1545 + 3 * 128), input (1546 + 3 * 128),
      input (1547 + 3 * 128), input (1547 + 3 * 128)⟩ := rfl
  rw [hQ] at hlad
  obtain ⟨lX, lY, lZ⟩ := hlad
  -- assemble
  refine ⟨(input xA).val, (input yA).val, (input xR).val, (input yR).val, dA, dR, hS, ?_, ?_, ?_, ?_⟩
  · simp only [ofNat_val', ladderOf]; rw [← lX, ← lZ]; exact f7
  · simp only [ofNat_val', ladderOf]; rw [← lY, ← lZ]; exact f9
  · simp only [ofNat_val']
    exact strict_sound hselb (mem (eight xA yA x8A) (mem_tail (by simp [tail])))
      (mem (inv x8A invA) (mem_tail (by simp [tail])))
  · simp only [ofNat_val']
    exact strict_sound hselb (mem (eight xR yR x8R) (mem_tail (by simp [tail])))
      (mem (inv x8R invR) (mem_tail (by simp [tail])))

/-- **Soundness of the per-signature Ed25519 circuit.** On every input on which `circuit` holds,
the committed encodings of `A` (slots `1 .. 256`) and `R` (`257 .. 512`), the challenge `k`
(`513 .. 768`) and `S` (`769 .. 1024`), read as little-endian integers, satisfy `Core`: the
encodings decode to points of small order neither, `S < L`, and the ladder of `[S] B + [k] (-A)`
ends at `R`. -/
theorem ed25519Sidecar_sound (h : circuit.Holds input) :
    Core (bitsVal input aSlots) (bitsVal input rSlots) (bitsVal input kSlots) (bitsVal input sSlots) :=
  sound_of_idem (fun _ hb => Prime.fin_idem Prime.p25519_prime hb) h

theorem pubBits_eq : circuit.pubBits = (List.range 1024).map (· + 1) := by
  unfold circuit; exact compile_pubBits ..

/-- **The public slots are bits** whenever the circuit holds, so the prover's linear claim,
which pins each chunk of 128 public slots by its packed value, pins every public bit
(`bitsVal_of_packField`). -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits := by
  have mem : ∀ g, g ∈ gadgets → g.Sem bit input := compile_sound bit gadgets inSize _ _ input h
  intro s hs
  have hs' : s ∈ bitSlots := by
    rw [pubBits_eq, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [List.mem_range] at ht
    have hx : t + 1 ∈ aSlots ∨ t + 1 ∈ rSlots ∨ t + 1 ∈ kSlots ∨ t + 1 ∈ sSlots := by
      simp only [aSlots, rSlots, kSlots, sSlots, slots, List.mem_map, List.mem_range]
      by_cases h1 : t < 256
      · exact Or.inl ⟨t, h1, by omega⟩
      · by_cases h2 : t < 512
        · exact Or.inr (Or.inl ⟨t - 256, by omega, by omega⟩)
        · by_cases h3 : t < 768
          · exact Or.inr (Or.inr (Or.inl ⟨t - 512, by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨t - 768, by omega, by omega⟩))
    unfold bitSlots
    simp only [List.mem_append]
    grind
  exact val_le_one (Prime.fin_idem Prime.p25519_prime (mem (.bool _) (mem_bool hs')))

/-- **Batches.** `n ≥ 1` signatures in power-of-two blocks (`stack n circuit circuit.lgStride`,
which the prover loads as one copy): on every input on which the batch holds and every copy's
slot `0` is one, each copy's block satisfies `Core`. `h` is discharged by a sidecar proof of the
batch, `hones` by the sidecar's linear claim pinning slot `0` of every input block to `1`
(`dsig-sidecar/src/sidecar.rs`), each up to that proof system's soundness error. -/
theorem ed25519Sidecar_batch_sound (n : Nat) (hn : 0 < n) (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1) :
    ∀ i, i < n → Core (bitsVal (sblock circuit circuit.lgStride i input) aSlots)
      (bitsVal (sblock circuit circuit.lgStride i input) rSlots)
      (bitsVal (sblock circuit circuit.lgStride i input) kSlots)
      (bitsVal (sblock circuit circuit.lgStride i input) sSlots) := fun i hi =>
  ed25519Sidecar_sound
    ((stack_holds n hn circuit circuit.lgStride (lgStride_spec circuit) input).1 ⟨h, hones⟩ i hi)

end Main

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/ed25519.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 8
#guard circuit.layers.map (fun l => l.wires.length) == [4502, 2576, 1744, 1584, 1504, 1454, 922, 1]
#guard circuit.stride 0 == inSize
#guard inSize == 1936
#guard circuit.lgStride 0 == 11
#guard decide circuit.WF
#guard artifact.size == 1468664
#guard fnv1a64 artifact == 7442926522887037539


end Dsig.Sidecar.Ed25519
