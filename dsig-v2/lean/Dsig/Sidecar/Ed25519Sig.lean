import Dsig.Sidecar.Ed25519
import Dsig.Sidecar.Ed25519Batch

/-!
# `Dsig.Sidecar.Ed25519Sig` — two signatures' share of the batch equation, one copy

`circuit lam` is one copy of the signature proof of the Ed25519 batch (`Dsig.Sidecar.Ed25519Batch`):
two signatures `a, b` with their nonce encodings `R_enc`, challenges `k` and `lam`-bit batch
coefficients `z`, over `GF(2^255 - 19)`. For each signature it decodes `R` (RFC 8032 5.1.3, as the
per-signature circuit does), checks `R = [8] R'` for a committed curve point `R'` (so `R` lies in
the subgroup `ℓ` kills) and `X([8] R) ≠ 0`; then the joint ladder over the table
`O, R_a, R_b, R_a + R_b` and the bits of `z_a, z_b` computes `[z_a] R_a + [z_b] R_b`, and the copy
adds it to a running point: `out = in + [z_a] R_a + [z_b] R_b`, affine. Copies chain `out` to the
next copy's `in` from `O`; the chain's end is the point the key proof continues from.

## Input slots (one copy, rows `r = 0, 1`)

| slots | contents |
|---|---|
| `0` | the one |
| `1 + 256 r .. 256 + 256 r` | bits of row `r`'s `R_enc` |
| `513 + 256 r .. 768 + 256 r` | bits of row `r`'s `k` |
| `1025 + lam r ..` | the `lam` bits of row `r`'s `z` |
| `zb .. zb + 507` | bits `1 .. 254` of `x_R`, `254` per row (`zb = 1025 + 2 lam`) |
| `fb + 10 r ..` | `x_R, y_R, x', y'`, `[8] R'` as `X, Y, Z`, `X([8] R)` and its inverse, `x_R y_R` |
| `fb + 20 ..` | `R_a + R_b` (`X, Y, Z, T`) |
| `ab + 3 c ..` | the ladder accumulator after `2 c` bit pairs, its `X, Y, Z`, `c < lam / 2` |
| `ab + 3 (lam / 2) ..` | the ladder's end, `X, Y, Z, T` |
| then | `x_in, y_in, x_out, y_out` |

`linkRange = (1, 1024)`: both rows' `R_enc` and `k`. `pubBits` are the `z` bits.
-/

namespace Dsig.Sidecar.Ed25519Sig

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg Dsig.Curves.Edwards
open Dsig.Curves.Ladder Dsig.Curves.Verify
open Dsig.Sidecar.Ed25519 (slots onCurve eight inv)

set_option autoImplicit false

abbrev G := Gadget p

variable (lam : Nat)

/-! ## Layout -/

def rEnc (r : Nat) : List Nat := slots (1 + 256 * r) 256
def kS (r : Nat) : List Nat := slots (513 + 256 * r) 256
def zS (r : Nat) : List Nat := slots (1025 + lam * r) lam
def zb : Nat := 1025 + 2 * lam
def xExtra (r : Nat) : List Nat := slots (zb lam + 254 * r) 254
/-- The 255 bits of `x_R`: the sign bit of `R_enc`, then the rest. -/
def xBits (r : Nat) : List Nat := (256 + 256 * r) :: xExtra lam r
def fb : Nat := zb lam + 508
def xR (r : Nat) : Nat := fb lam + 10 * r
def yR (r : Nat) : Nat := fb lam + 10 * r + 1
def xP (r : Nat) : Nat := fb lam + 10 * r + 2
def yP (r : Nat) : Nat := fb lam + 10 * r + 3
def x8 (r : Nat) : Nat := fb lam + 10 * r + 4
def y8 (r : Nat) : Nat := fb lam + 10 * r + 5
def z8 (r : Nat) : Nat := fb lam + 10 * r + 6
def s8 (r : Nat) : Nat := fb lam + 10 * r + 7
def sinv (r : Nat) : Nat := fb lam + 10 * r + 8
def tR (r : Nat) : Nat := fb lam + 10 * r + 9
/-- Row `r`'s `R` in extended coordinates: `x_R, y_R, 1, x_R y_R` (slot `0` is the one). -/
def rPt (r : Nat) : List Nat := [xR lam r, yR lam r, 0, tR lam r]
def e3 : List Nat := slots (fb lam + 20) 4
def ab : Nat := fb lam + 24
def half : Nat := lam / 2
/-- The committed `X, Y, Z` of the accumulator after `2 c` bit pairs, `c < lam / 2`. -/
def acc (c : Nat) : List Nat := [ab lam + 3 * c, ab lam + 3 * c + 1, ab lam + 3 * c + 2]
/-- The registers a program reads for it: `X, Y, Z` and `Z` again in place of `T`. -/
def qs (c : Nat) : List Nat := acc lam c ++ [ab lam + 3 * c + 2]
/-- The ladder's end, all four coordinates. -/
def fin : List Nat := slots (ab lam + 3 * half lam) 4
def cb : Nat := ab lam + 3 * half lam + 4
def xin : Nat := cb lam
def yin : Nat := cb lam + 1
def xout : Nat := cb lam + 2
def yout : Nat := cb lam + 3
def inSize : Nat := cb lam + 4

/-- Selections read bit `b` of word `w`: words `2 j` and `2 j + 1` hold bits `64 j .. 64 j + 63` of
`z_a` and `z_b`; positions past `lam` read slot `0`. -/
def bit (w b : Nat) : Nat :=
  if 64 * (w / 2) + b < lam then 1025 + lam * (w % 2) + 64 * (w / 2) + b else 0

/-- The bit positions of the joint ladder, most significant first. -/
def zBits : List (Nat × Nat × Nat) :=
  (List.range lam).reverse.map fun i => (2 * (i / 64), 2 * (i / 64) + 1, i % 64)

def segBits (c : Nat) : List (Nat × Nat × Nat) := ((zBits lam).drop (2 * c)).take 2

/-! ## Gadgets -/

def bitSlots : List Nat :=
  rEnc 0 ++ kS 0 ++ zS lam 0 ++ rEnc 1 ++ kS 1 ++ zS lam 1 ++ xExtra lam 0 ++ xExtra lam 1

/-- `t = x y`. -/
def tmul (x y t : Nat) : G := .prog [x, y] [.mul 0 1] [(2, t)] []

/-- `[8] (x', y')` into three slots. -/
def eightPt (r : Nat) : G :=
  .prog [xP lam r, yP lam r] Strict.eightProg [(42, x8 lam r), (43, y8 lam r), (45, z8 lam r)] []

/-- `[8] R'` represents `R`: `X - x_R Z = 0` and `Y - y_R Z = 0`. -/
def relProg : List FOp := [.mul 2 1, .sub 0 5, .mul 4 1, .sub 3 7]

def rel (r : Nat) : G := .prog [x8 lam r, z8 lam r, xR lam r, y8 lam r, yR lam r] relProg [] [6, 8]

def row (r : Nat) : List G :=
  [pack ((rEnc r).take 255) (yR lam r), pack (xBits lam r) (xR lam r),
    LtTree.cmpGadget ((rEnc r).take 255) 8 p, LtTree.cmpGadget (xBits lam r) 8 p,
    onCurve (xR lam r) (yR lam r), onCurve (xP lam r) (yP lam r), tmul (xR lam r) (yR lam r) (tR lam r),
    eightPt lam r, rel lam r, eight (xR lam r) (yR lam r) (s8 lam r), inv (s8 lam r) (sinv lam r)]

/-- `R_a + R_b`. -/
def sumG : G :=
  .prog (rPt lam 0 ++ rPt lam 1) addProg
    [(23, fb lam + 20), (24, fb lam + 21), (26, fb lam + 22), (25, fb lam + 23)] []

/-- `Q_0 = O` in `X, Y, Z`. -/
def q0 : List G :=
  [.lin [(ab lam, 1)], .lin [(ab lam + 1, 1), (0, -1)], .lin [(ab lam + 2, 1), (0, -1)]]

/-- Registers: `0..3` `R_a`, `4..7` `R_b`, `8..11` `R_a + R_b`, `12..15` `Q_c`, `16, 17` the
constants `0, 1`. -/
def segOps (c : Nat) : List FOp × List Nat :=
  let l := ladderOps [16, 17, 17, 16] [0, 1, 2, 3] [4, 5, 6, 7] [8, 9, 10, 11] [12, 13, 14, 15] (segBits lam c) 18
  ([.const 0, .const 1] ++ l.1, l.2)

/-- Where segment `c` writes: the next accumulator's `X, Y, Z`, or the ladder's end. -/
def target (c : Nat) : List Nat := if c + 1 < half lam then acc lam (c + 1) else fin lam

def seg (c : Nat) : G :=
  .prog (rPt lam 0 ++ rPt lam 1 ++ e3 lam ++ qs lam c) (segOps lam c).1 ((segOps lam c).2.zip (target lam c)) []

/-- Registers: `0..3` the ladder's end `Q`, `4, 5` `x_in, y_in`, `6, 7` `x_out, y_out`; `8, 9` are
`1` and `x_in y_in`, so `4, 5, 8, 9` is `in` extended; `Q + in` at `25, 26, 28, 27`; `30` and `32`
are `X - x_out Z` and `Y - y_out Z`. -/
def chainProg : List FOp :=
  [.const 1, .mul 4 5] ++ relocate [0, 1, 2, 3, 4, 5, 8, 9] 10 addProg ++
    [.mul 6 28, .sub 25 29, .mul 7 28, .sub 26 31]

def chainG : G := .prog (fin lam ++ [xin lam, yin lam, xout lam, yout lam]) chainProg [] [30, 32]

def gadgets : List G :=
  (bitSlots lam).map Gadget.bool ++ row lam 0 ++ row lam 1 ++ [sumG lam] ++ q0 lam ++
    (List.range (half lam)).map (seg lam) ++ [chainG lam]

/-- **A pair copy** with link range `link`, public bits `pub`, and `extra` gadgets over `n` more
slots after the chain's four: the key proof's copy (`Dsig.Sidecar.Ed25519Key`) is this with its
scalar's limb check. -/
def pairCircuit (link : Nat × Nat) (pub : List Nat) (extra : List G) (n : Nat) : QCircuit p :=
  compile (bit lam) (gadgets lam ++ extra) (inSize lam + n) link pub

/-- **One copy of the signature proof**: both rows' `R_enc` and `k` linked, the `z` bits public. -/
def circuit : QCircuit p := pairCircuit lam (1, 1024) (zS lam 0 ++ zS lam 1) [] 0

/-! ## Point lemmas -/

section Points

open Dsig.Curves.EdGroup Dsig.Sidecar.Ed25519Batch

/-- `eightProg` computes all of `[8] (x, y)`: registers `42, 43, 45, 44`. -/
theorem eightProg_pt (w : Nat → BitVec 64) (x y : F) :
    ptAt (evalProg w [x, y] Strict.eightProg) [42, 43, 45, 44] = Strict.times8 (Strict.aff x y) := by
  let L : List F := [x, y, Fin.ofNat p 1, x * y]
  have h0 : evalProg w [x, y] [.const 1, .mul 0 1] = L := by simp [evalProg, evalOp, L]
  obtain ⟨t1, e1, l1, p1⟩ := dblBlock_eval w (vs := L) (q := [0, 1, 2, 3])
    (by intro r hr; simp at hr; simp [L]; omega) rfl
  have hL : L.length = 4 := rfl
  rw [hL] at e1 p1
  have hP : ptAt L [0, 1, 2, 3] = Strict.aff x y := by simp [ptAt, L, Strict.aff, ofNat_one']
  rw [hP] at p1
  have hl1 : (L ++ t1).length = 18 := by simp [l1, L]
  obtain ⟨t2, e2, l2, p2⟩ := dblBlock_eval w (vs := L ++ t1) (q := [4 + 10, 4 + 11, 4 + 13, 4 + 12])
    (by intro r hr; simp at hr; rw [hl1]; omega) rfl
  rw [hl1] at e2 p2
  rw [p1] at p2
  have hl2 : (L ++ t1 ++ t2).length = 32 := by simp [l1, l2, L]
  obtain ⟨t3, e3, l3, p3⟩ := dblBlock_eval w (vs := L ++ t1 ++ t2) (q := [18 + 10, 18 + 11, 18 + 13, 18 + 12])
    (by intro r hr; simp at hr; rw [hl2]; omega) rfl
  rw [hl2] at e3 p3
  rw [p2] at p3
  have hev : evalProg w [x, y] Strict.eightProg = L ++ t1 ++ t2 ++ t3 := by
    rw [Strict.eightProg, evalProg_append, evalProg_append, evalProg_append, h0]
    rw [show relocate [0, 1, 2, 3] 4 dblProg = relocate [0, 1, 2, 3] 4 dblProg from rfl, e1]
    rw [show relocate [14, 15, 17, 16] 18 dblProg = relocate [4 + 10, 4 + 11, 4 + 13, 4 + 12] 18 dblProg from rfl, e2]
    rw [show relocate [28, 29, 31, 30] 32 dblProg = relocate [18 + 10, 18 + 11, 18 + 13, 18 + 12] 32 dblProg from rfl, e3]
  rw [hev]
  exact p3

theorem aff_repr (x y : F) : EdGroup.Repr (Strict.aff x y) (x, y) := by
  unfold EdGroup.Repr Strict.aff
  refine ⟨show (1 : F) ≠ 0 by decide, ?_, ?_, ?_⟩ <;> simp only <;> grind

/-- **`[8] (x, y)` by three doublings represents `8 (x, y)`.** -/
theorem times8_repr (hG : GroupLaw) {a : Aff} (h : onC a) :
    EdGroup.Repr (Strict.times8 (Strict.aff a.1 a.2)) (nsmul 8 a) := by
  have h2 : add a a = nsmul 2 a := by rw [← nsmul_one hG h, ← nsmul_add hG h, nsmul_one hG h]
  have h4 : add (nsmul 2 a) (nsmul 2 a) = nsmul 4 a := (nsmul_add hG h 2 2).symm
  have h8 : add (nsmul 4 a) (nsmul 4 a) = nsmul 8 a := (nsmul_add hG h 4 4).symm
  have r1 := hG.dbl_repr _ _ h (aff_repr a.1 a.2)
  rw [h2] at r1
  have r2 := hG.dbl_repr _ _ (nsmul_on hG 2 h) r1
  rw [h4] at r2
  have r3 := hG.dbl_repr _ _ (nsmul_on hG 4 h) r2
  rw [h8] at r3
  exact r3

/-- Over the prime field, `(u - v) Z = 0` with `Z ≠ 0` gives `u = v`. -/
theorem cancel_z {u v z : F} (hz : z ≠ 0) (h : u * z - v * z = 0) : u = v := by
  have e : (u - v) * z = 0 := by grind
  rcases Dsig.Sidecar.Prime.fin_mul_eq_zero Dsig.Sidecar.Prime.p25519_prime e with e | e
  · grind
  · exact absurd e hz

/-- A point represented with `X - u Z = 0` and `Y - v Z = 0` is `(u, v)`. -/
theorem eq_of_repr {P : Pt} {a : Aff} (r : EdGroup.Repr P a) {u v : F} (hx : P.X - u * P.Z = 0)
    (hy : P.Y - v * P.Z = 0) : a = (u, v) := by
  obtain ⟨hz, rx, ry, _⟩ := r
  rw [rx] at hx; rw [ry] at hy
  exact Prod.ext (cancel_z hz hx) (cancel_z hz hy)

end Points

/-! ## The programs -/

section Programs

open Dsig.Sidecar.Ed25519 (SameXYZ ladder_sameXYZ ladder_append)

theorem relProg_eval (w : Nat → BitVec 64) (a b c d e : F) :
    (evalProg w [a, b, c, d, e] relProg).getD 6 0 = a - c * b ∧
      (evalProg w [a, b, c, d, e] relProg).getD 8 0 = d - e * b := by
  simp [evalProg, evalOp, relProg, List.getD_eq_getElem?_getD]

theorem segOps_snd (c : Nat) (hc : (segBits lam c).length = 2) : (segOps lam c).2 = [104, 105, 107, 106] := by
  simp only [segOps]
  rw [ladderOps_snd _ _ _ (by intro h; rw [h] at hc; simp at hc), hc]
  rfl

/-- **Two ladder steps**, as segment `c` computes them, over the table `O, E1, E2, E3`. -/
theorem seg_eval (w : Nat → BitVec 64) (c : Nat) (hb : ∀ x ∈ segBits lam c, x.2.2 < 64) (E1 E2 E3 Q : Pt) :
    ptAt (evalProg w (E1.toList ++ E2.toList ++ E3.toList ++ Q.toList) (segOps lam c).1) (segOps lam c).2 =
      ladder identity E1 E2 E3 Q (bitPairs w (segBits lam c)) := by
  let v18 : List F := E1.toList ++ E2.toList ++ E3.toList ++ Q.toList ++ [Fin.ofNat p 0, Fin.ofNat p 1]
  have h0 : evalProg w (E1.toList ++ E2.toList ++ E3.toList ++ Q.toList) [.const 0, .const 1] = v18 := by
    simp [evalProg, evalOp, v18]
  have hl : v18.length = 18 := by simp [v18, Pt.toList]
  have lt18 : ∀ (r : List Nat), (∀ x ∈ r, x < 18) → ∀ x ∈ r, x < v18.length := by
    intro r h x hx; rw [hl]; exact h x hx
  have e := ladderOps_eval w (e0 := [16, 17, 17, 16]) (e1 := [0, 1, 2, 3]) (e2 := [4, 5, 6, 7])
    (e3 := [8, 9, 10, 11]) rfl rfl rfl rfl (segBits lam c) v18 [12, 13, 14, 15] hb (lt18 _ (by decide))
    (lt18 _ (by decide)) (lt18 _ (by decide)) (lt18 _ (by decide)) (lt18 _ (by decide)) rfl
  rw [hl] at e
  have hev : evalProg w (E1.toList ++ E2.toList ++ E3.toList ++ Q.toList) (segOps lam c).1 =
      evalProg w v18 (ladderOps [16, 17, 17, 16] [0, 1, 2, 3] [4, 5, 6, 7] [8, 9, 10, 11] [12, 13, 14, 15]
        (segBits lam c) 18).1 := by
    simp only [segOps]; rw [evalProg_append, h0]
  rw [hev, show (segOps lam c).2 = (ladderOps [16, 17, 17, 16] [0, 1, 2, 3] [4, 5, 6, 7] [8, 9, 10, 11]
      [12, 13, 14, 15] (segBits lam c) 18).2 from rfl, e]
  obtain ⟨a0, a1, a2, a3⟩ := E1
  obtain ⟨b0, b1, b2, b3⟩ := E2
  obtain ⟨c0, c1, c2, c3⟩ := E3
  obtain ⟨q0, q1, q2, q3⟩ := Q
  congr 1 <;> simp [ptAt, v18, Pt.toList, identity, ofNat_zero', ofNat_one']

/-- The chain of segments: committed `X, Y, Z` after `c` segments agree with the ladder from `O`
over the first `2 c` bit pairs. -/
theorem chain_take (E1 E2 E3 : Pt) (L : List (Bool × Bool)) (Q : Nat → Pt) (m : Nat) (hm : 2 * m ≤ L.length)
    (h0 : SameXYZ (Q 0) identity)
    (hstep : ∀ c, c < m → SameXYZ (Q (c + 1)) (ladder identity E1 E2 E3 (Q c) ((L.drop (2 * c)).take 2))) :
    ∀ c, c ≤ m → SameXYZ (Q c) (ladder identity E1 E2 E3 identity (L.take (2 * c)))
  | 0, _ => by simpa [ladder] using h0
  | c + 1, hc => by
    have hne : (L.drop (2 * c)).take 2 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have ih := chain_take E1 E2 E3 L Q m hm h0 hstep c (by omega)
    rw [show 2 * (c + 1) = 2 * c + 2 by omega, List.take_add, ladder_append,
      ← ladder_sameXYZ _ _ _ _ ih _ hne]
    exact hstep c (by omega)

/-- `chainProg`: with `S = Q + in` (extended), registers `30, 32` are `X - x_out Z`, `Y - y_out Z`. -/
theorem chainProg_eval (w : Nat → BitVec 64) (Q : Pt) (x y u v : F) :
    (evalProg w (Q.toList ++ [x, y, u, v]) chainProg).getD 30 0 =
        (edAdd Q (Strict.aff x y)).X - u * (edAdd Q (Strict.aff x y)).Z ∧
      (evalProg w (Q.toList ++ [x, y, u, v]) chainProg).getD 32 0 =
        (edAdd Q (Strict.aff x y)).Y - v * (edAdd Q (Strict.aff x y)).Z := by
  let v10 : List F := Q.toList ++ [x, y, u, v] ++ [Fin.ofNat p 1, x * y]
  have h0 : evalProg w (Q.toList ++ [x, y, u, v]) [.const 1, .mul 4 5] = v10 := by
    simp [evalProg, evalOp, v10, Pt.toList, List.getD_eq_getElem?_getD]
  have hl : v10.length = 10 := by simp [v10, Pt.toList]
  obtain ⟨t, ht, htl, hp⟩ := addBlock_eval w (vs := v10) (pq := [0, 1, 2, 3, 4, 5, 8, 9])
    (by intro r hr; simp at hr; rw [hl]; omega) rfl
  rw [hl] at ht hp
  simp only [List.take, List.drop] at hp
  have hQ : ptAt v10 [0, 1, 2, 3] = Q := by obtain ⟨a, b, c, d⟩ := Q; simp [ptAt, v10, Pt.toList]
  have hA : ptAt v10 [4, 5, 8, 9] = Strict.aff x y := by simp [ptAt, v10, Pt.toList, Strict.aff, ofNat_one']
  rw [hQ, hA] at hp
  generalize hS : edAdd Q (Strict.aff x y) = S at hp
  have hev : evalProg w (Q.toList ++ [x, y, u, v]) chainProg =
      evalProg w (v10 ++ t) [.mul 6 28, .sub 25 29, .mul 7 28, .sub 26 31] := by
    rw [chainProg, evalProg_append, evalProg_append, h0, ht]
  have hlt : (v10 ++ t).length = 29 := by simp [hl, htl]
  have g : ∀ i, i < 29 → ∀ (z : List F), ((v10 ++ t) ++ z).getD i 0 = (v10 ++ t).getD i 0 := by
    intro i hi z; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < (v10 ++ t).length by omega)]
  have g6 : (v10 ++ t).getD 6 0 = u := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 6 < v10.length by omega)]; simp [v10, Pt.toList]
  have g7 : (v10 ++ t).getD 7 0 = v := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 7 < v10.length by omega)]; simp [v10, Pt.toList]
  have gX : (v10 ++ t).getD 25 0 = S.X := by rw [← hp]; rfl
  have gY : (v10 ++ t).getD 26 0 = S.Y := by rw [← hp]; rfl
  have gZ : (v10 ++ t).getD 28 0 = S.Z := by rw [← hp]; rfl
  rw [hev]
  generalize hV : v10 ++ t = V at hlt g g6 g7 gX gY gZ
  have el : ∀ i (h : i < V.length), V[i] = V.getD i 0 := fun i h => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [evalProg, evalOp]
  constructor
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hlt]
    rw [el 25 (by omega), el 6 (by omega), el 28 (by omega), gX, g6, gZ]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hlt]
    rw [el 26 (by omega), el 7 (by omega), el 28 (by omega), gY, g7, gZ]

end Programs

/-! ## Soundness -/

theorem slots4 (b : Nat) : slots b 4 = [b, b + 1, b + 2, b + 3] := by
  simp [slots, List.range_succ]

section Sound

open Dsig.Curves.EdGroup Dsig.Sidecar.Ed25519Batch
open Dsig.Sidecar.Ed25519 (SameXYZ ladder_sameXYZ slotPt slots_getD mem_slots selBool_of val_le_one
  val_eq_one_iff lin_zero lin_one slots_split onCurveProg_eval ladder_append)

variable {lam} {input : Nat → Fin p}

/-- What a copy establishes of row `r`: `R_enc` decodes to `(x_R, y_R)`, `R = [8] R'` for a curve
point `R'`, `X([8] R) ≠ 0`, and the bits of `k` and `z` are bits. -/
structure RowOk (lam : Nat) (input : Nat → Fin p) (r : Nat) : Prop where
  dec : DecodesTo (bitsVal input (rEnc r)) (input (xR lam r)).val (input (yR lam r)).val
  wit : ∃ a : Aff, onC a ∧ nsmul 8 a = (input (xR lam r), input (yR lam r))
  small : (Strict.times8 (Strict.aff (input (xR lam r)) (input (yR lam r)))).X ≠ 0
  kBits : Bits input (kS r)
  zBits : Bits input (zS lam r)

theorem mem_bool {s : Nat} (h : s ∈ bitSlots lam) : Gadget.bool s ∈ gadgets lam := by
  unfold gadgets; simp only [List.mem_append, List.mem_map]; left; left; left; left; left; left; exact ⟨s, h, rfl⟩

/-- **The bit slots hold bits** on every input on which a pair copy holds: both rows' `R_enc`, `k`,
`z` and the bits of `x_R`. -/
theorem pair_bits {link : Nat × Nat} {pub : List Nat} {extra : List G} {n : Nat}
    (h : (pairCircuit lam link pub extra n).Holds input) : Bits input (bitSlots lam) := fun s hm =>
  val_le_one (Dsig.Sidecar.Prime.fin_idem Dsig.Sidecar.Prime.p25519_prime
    (compile_sound _ _ _ _ _ input h (.bool s) (List.mem_append_left _ (mem_bool hm))))

theorem mem_row {g : G} {r : Nat} (hr : r < 2) (h : g ∈ row lam r) : g ∈ gadgets lam := by
  unfold gadgets; simp only [List.mem_append]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · left; left; left; left; left; right; exact h
  · left; left; left; left; right; exact h

theorem mem_sum : sumG lam ∈ gadgets lam := by
  unfold gadgets; simp

theorem mem_q0 {g : G} (h : g ∈ q0 lam) : g ∈ gadgets lam := by
  unfold gadgets; simp only [List.mem_append]; left; left; right; exact h

theorem mem_seg {c : Nat} (h : c < half lam) : seg lam c ∈ gadgets lam := by
  unfold gadgets; simp only [List.mem_append, List.mem_map, List.mem_range]; left; right; exact ⟨c, h, rfl⟩

theorem mem_chain : chainG lam ∈ gadgets lam := by
  unfold gadgets; simp

theorem zBits_length : (zBits lam).length = lam := by simp [zBits]

theorem bitPairs_z (hb : Bits input (zS lam 0 ++ zS lam 1)) :
    bitPairs (wOf (bit lam) input) (zBits lam) = (List.range lam).reverse.map
      fun i => ((bitsVal input (zS lam 0)).testBit i, (bitsVal input (zS lam 1)).testBit i) := by
  simp only [bitPairs, zBits, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi : i < lam := by simpa using hi
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [Function.comp, bitOf_wOf (bit lam) input _ _ h64]
  have d0 : 2 * (i / 64) / 2 = i / 64 := by omega
  have m0 : 2 * (i / 64) % 2 = 0 := by omega
  have d1 : (2 * (i / 64) + 1) / 2 = i / 64 := by omega
  have m1 : (2 * (i / 64) + 1) % 2 = 1 := by omega
  have hd : 64 * (i / 64) + i % 64 = i := by omega
  have e0 : bit lam (2 * (i / 64)) (i % 64) = 1025 + lam * 0 + i := by
    unfold bit; rw [d0, m0, hd, if_pos hi]; omega
  have e1 : bit lam (2 * (i / 64) + 1) (i % 64) = 1025 + lam * 1 + i := by
    unfold bit; rw [d1, m1, hd, if_pos hi]; omega
  rw [e0, e1, bitsVal_testBit (hb.mono fun x hx => List.mem_append_left _ hx) i (by simp [zS, slots, hi]),
    bitsVal_testBit (hb.mono fun x hx => List.mem_append_right _ hx) i (by simp [zS, slots, hi]),
    zS, zS, slots_getD _ _ _ hi, slots_getD _ _ _ hi]
  simp only [val_eq_one_iff]

theorem segBits_bits (c : Nat) : bitPairs (wOf (bit lam) input) (segBits lam c) =
    ((bitPairs (wOf (bit lam) input) (zBits lam)).drop (2 * c)).take 2 := by
  simp [bitPairs, segBits, List.map_drop, List.map_take]

theorem segBits_lt (c : Nat) : ∀ x ∈ segBits lam c, x.2.2 < 64 := by
  intro x hx
  have hx := List.mem_of_mem_drop (List.mem_of_mem_take hx)
  simp only [zBits, List.mem_map, List.mem_reverse, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx; exact Nat.mod_lt _ (by decide)

theorem segBits_length (c : Nat) (hc : c < half lam) (hev : lam % 2 = 0) : (segBits lam c).length = 2 := by
  simp only [segBits, List.length_take, List.length_drop, zBits_length, half] at *; omega

/-- **One pair copy.** On every input on which `pairCircuit lam link pub extra n` holds (`lam` even
and at least `2`): both rows satisfy `RowOk`, and when `(x_in, y_in)` is on the curve,
`(x_out, y_out) = (x_in, y_in) + [z_a] R_a + [z_b] R_b` in the group, with `z_r` the integer of
row `r`'s `z` bits. `hG` is discharged by `DsigReal.EdGroup.groupLaw`; the curve premise by the
chain from `O` (`Ed25519Slot.chain_pairs`). -/
theorem pair_sound (hG : GroupLaw) (hl2 : 2 ≤ lam) (hev : lam % 2 = 0) {link : Nat × Nat} {pub : List Nat}
    {extra : List G} {n : Nat} (h : (pairCircuit lam link pub extra n).Holds input) :
    RowOk lam input 0 ∧ RowOk lam input 1 ∧
      (onC (input (xin lam), input (yin lam)) →
      (input (xout lam), input (yout lam)) = add (input (xin lam), input (yin lam))
        (add (nsmul (bitsVal input (zS lam 0)) (input (xR lam 0), input (yR lam 0)))
          (nsmul (bitsVal input (zS lam 1)) (input (xR lam 1), input (yR lam 1))))) := by
  have mem : ∀ g, g ∈ gadgets lam → g.Sem (bit lam) input := fun g hg =>
    compile_sound _ _ _ _ _ input h g (List.mem_append_left _ hg)
  have h0 : input 0 = 1 := h.1
  have hbF : ∀ s ∈ bitSlots lam, input s = 0 ∨ input s = 1 := fun s hm =>
    Dsig.Sidecar.Prime.fin_idem Dsig.Sidecar.Prime.p25519_prime (mem (.bool s) (mem_bool hm))
  have hbits : Bits input (bitSlots lam) := fun s hm => val_le_one (hbF s hm)
  have hsel : ∀ w k, k < 64 → input (bit lam w k) = 0 ∨ input (bit lam w k) = 1 := by
    intro w k hk
    unfold bit
    split
    · rename_i hlt
      apply hbF
      rcases Nat.mod_two_eq_zero_or_one w with e | e
      · have : 1025 + lam * (w % 2) + 64 * (w / 2) + k ∈ zS lam 0 := by
          rw [e]; exact mem_slots (by omega) (by omega)
        simp [bitSlots, this]
      · have : 1025 + lam * (w % 2) + 64 * (w / 2) + k ∈ zS lam 1 := by
          rw [e]; exact mem_slots (by omega) (by omega)
        simp [bitSlots, this]
    · exact Or.inr h0
  have hselb : ∀ ops, SelBool (bit lam) input ops := selBool_of hsel
  have hsub : ∀ l : List Nat, (∀ x ∈ l, x ∈ bitSlots lam) → Bits input l := fun l hl => hbits.mono hl
  -- the rows
  have rowOk : ∀ r, r < 2 → RowOk lam input r := by
    intro r hr
    have mr := fun g (hg : g ∈ row lam r) => mem g (mem_row hr hg)
    have hRb : ∀ x ∈ rEnc r, x ∈ bitSlots lam := fun x hx => by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [bitSlots, hx]
    have hXb : ∀ x ∈ xExtra lam r, x ∈ bitSlots lam := fun x hx => by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [bitSlots, hx]
    have dec := Dsig.Sidecar.Ed25519.decode_sound hsel (rEnc r) (256 + 256 * r) (xExtra lam r) (xR lam r) (yR lam r)
      (by have := slots_split (1 + 256 * r) 255; rw [show 1 + 256 * r + 255 = 256 + 256 * r by omega] at this
          exact this)
      (by simp [rEnc, slots]) (by simp [xExtra, slots]) h0
      (hsub _ fun x hx => by rcases List.mem_append.1 hx with m | m; exact hRb x m; exact hXb x m)
      (mr _ (by simp [row])) (mr _ (by simp [row, xBits])) (mr _ (by simp [row])) (mr _ (by simp [row, xBits]))
      (mr _ (by simp [row]))
    -- `R'` on the curve and `[8] R' = R`
    have onP : onC (input (xP lam r), input (yP lam r)) := by
      have hz := (mr _ (by simp [row]) : (onCurve (xP lam r) (yP lam r)).Sem (bit lam) input) (hselb _)
      have hz := hz.2 10 (List.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil] at hz
      rw [onCurveProg_eval] at hz
      exact hz
    have e8 := ((mr _ (by simp [row]) : (eightPt lam r).Sem (bit lam) input) (hselb _)).1
    have ex := e8 (42, x8 lam r) (by simp [eightPt])
    have ey := e8 (43, y8 lam r) (by simp [eightPt])
    have ez := e8 (45, z8 lam r) (by simp [eightPt])
    simp only [List.map_cons, List.map_nil] at ex ey ez
    have hpt := eightProg_pt (wOf (bit lam) input) (input (xP lam r)) (input (yP lam r))
    have rl := ((mr _ (by simp [row]) : (rel lam r).Sem (bit lam) input) (hselb _)).2
    have r6 := rl 6 (by simp)
    have r8 := rl 8 (by simp)
    simp only [List.map_cons, List.map_nil] at r6 r8
    obtain ⟨g6, g8⟩ := relProg_eval (wOf (bit lam) input) (input (x8 lam r)) (input (z8 lam r)) (input (xR lam r))
      (input (y8 lam r)) (input (yR lam r))
    rw [g6] at r6; rw [g8] at r8
    have rep := times8_repr hG onP
    rw [← hpt] at rep
    simp only [ptAt, List.getD_cons_zero, List.getD_cons_succ, ex, ey, ez] at rep
    have hw := eq_of_repr rep (u := input (xR lam r)) (v := input (yR lam r)) (by simpa using r6) (by simpa using r8)
    refine ⟨dec, ⟨_, onP, hw⟩, ?_, hsub _ fun x hx => ?_, hsub _ fun x hx => ?_⟩
    · exact Dsig.Sidecar.Ed25519.strict_sound (x8 := s8 lam r) (i := sinv lam r) hselb (mr _ (by simp [row]))
        (mr _ (by simp [row]))
    · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [bitSlots, hx]
    · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [bitSlots, hx]
  have R0 := rowOk 0 (by decide)
  have R1 := rowOk 1 (by decide)
  refine ⟨R0, R1, fun hin => ?_⟩
  -- the table: `R_a`, `R_b` and their sum
  have onR : ∀ r, r < 2 → onC (input (xR lam r), input (yR lam r)) := fun r hr => by
    have := (rowOk r hr).dec.2.2.2.2
    rwa [Dsig.Sidecar.ofNat_val', Dsig.Sidecar.ofNat_val'] at this
  have hw := wOf (bit lam) input
  -- `t = x y`, so each row's slots represent `R`
  have repR : ∀ r, r < 2 → EdGroup.Repr (slotPt input (rPt lam r)) (input (xR lam r), input (yR lam r)) := by
    intro r hr
    have ht := ((mem _ (mem_row hr (by simp [row])) : (tmul (xR lam r) (yR lam r) (tR lam r)).Sem (bit lam) input)
      (hselb _)).1 (2, tR lam r) (by simp [tmul])
    simp [evalProg, evalOp, List.getD_eq_getElem?_getD] at ht
    simp only [slotPt, rPt, List.getD_cons_zero, List.getD_cons_succ, h0, EdGroup.Repr]
    refine ⟨show (1 : F) ≠ 0 by decide, by grind, by grind, ?_⟩
    rw [← ht]; grind
  -- `R_a + R_b`
  have hE3 : slotPt input (e3 lam) = edAdd (slotPt input (rPt lam 0)) (slotPt input (rPt lam 1)) := by
    have hs := ((mem _ mem_sum : (sumG lam).Sem (bit lam) input) (hselb _)).1
    have a := hs (23, fb lam + 20) (by simp [sumG])
    have b := hs (24, fb lam + 21) (by simp [sumG])
    have c := hs (26, fb lam + 22) (by simp [sumG])
    have d := hs (25, fb lam + 23) (by simp [sumG])
    have hins : (rPt lam 0 ++ rPt lam 1).map input =
        (slotPt input (rPt lam 0)).toList ++ (slotPt input (rPt lam 1)).toList := by
      simp [slotPt, rPt, Pt.toList]
    simp only [hins] at a b c d
    have e := addProg_eval (wOf (bit lam) input) (slotPt input (rPt lam 0)) (slotPt input (rPt lam 1))
    simp only at e
    rw [a, b, c, d] at e
    rw [← e]
    simp [slotPt, e3, slots4]
  have o0 := onR 0 (by decide)
  have o1 := onR 1 (by decide)
  have o3 : onC (add (input (xR lam 0), input (yR lam 0)) (input (xR lam 1), input (yR lam 1))) :=
    hG.add_on _ _ o0 o1
  have r3 : EdGroup.Repr (slotPt input (e3 lam))
      (add (input (xR lam 0), input (yR lam 0)) (input (xR lam 1), input (yR lam 1))) := by
    rw [hE3]; exact hG.add_repr _ _ _ _ o0 o1 (repR 0 (by decide)) (repR 1 (by decide))
  -- the segments
  generalize hE1 : slotPt input (rPt lam 0) = E1 at hE3 r3
  generalize hE2 : slotPt input (rPt lam 1) = E2 at hE3 r3
  generalize hE3' : slotPt input (e3 lam) = E3 at hE3 r3
  have hins : ∀ c, (rPt lam 0 ++ rPt lam 1 ++ e3 lam ++ qs lam c).map input =
      E1.toList ++ E2.toList ++ E3.toList ++ (slotPt input (qs lam c)).toList := by
    intro c; rw [← hE1, ← hE2, ← hE3']; simp [slotPt, rPt, e3, qs, acc, slots4, Pt.toList]
  let L := bitPairs (wOf (bit lam) input) (zBits lam)
  have hL : L.length = lam := by simp [L, bitPairs, zBits_length]
  have hhalf : 2 * half lam = lam := by simp only [half]; omega
  have hpos : 0 < half lam := by simp only [half]; omega
  have segOut : ∀ c, c < half lam →
      ptAt (evalProg (wOf (bit lam) input) ((rPt lam 0 ++ rPt lam 1 ++ e3 lam ++ qs lam c).map input) (segOps lam c).1)
        [104, 105, 107, 106] = ladder identity E1 E2 E3 (slotPt input (qs lam c)) ((L.drop (2 * c)).take 2) := by
    intro c hc
    rw [hins, ← segOps_snd lam c (segBits_length c hc hev), seg_eval lam _ c (segBits_lt c), segBits_bits]
  have hQ0 : SameXYZ (slotPt input (qs lam 0)) identity := by
    have a := mem _ (mem_q0 (g := .lin [(ab lam, 1)]) (by simp [q0]))
    have b := mem _ (mem_q0 (g := .lin [(ab lam + 1, 1), (0, -1)]) (by simp [q0]))
    have c := mem _ (mem_q0 (g := .lin [(ab lam + 2, 1), (0, -1)]) (by simp [q0]))
    simp only [Gadget.Sem, linSum, h0] at a b c
    simp only [SameXYZ, slotPt, qs, acc, identity, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, Nat.mul_zero, Nat.add_zero]
    exact ⟨lin_zero a, lin_one b, lin_one c⟩
  have hstep : ∀ c, c < half lam - 1 → SameXYZ (slotPt input (qs lam (c + 1)))
      (ladder identity E1 E2 E3 (slotPt input (qs lam c)) ((L.drop (2 * c)).take 2)) := by
    intro c hc
    have hn := ((mem _ (mem_seg (show c < half lam by omega)) : (seg lam c).Sem (bit lam) input) (hselb _)).1
    simp only [seg, segOps_snd lam c (segBits_length c (by omega) hev), target, show c + 1 < half lam by omega,
      ite_true] at hn
    have a := hn (104, ab lam + 3 * (c + 1)) (by simp [acc])
    have b := hn (105, ab lam + 3 * (c + 1) + 1) (by simp [acc])
    have d := hn (107, ab lam + 3 * (c + 1) + 2) (by simp [acc])
    have e := segOut c (by omega)
    rw [← e]
    simp only [SameXYZ, slotPt, ptAt, qs, acc, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ]
    exact ⟨a.symm, b.symm, d.symm⟩
  have hch := chain_take E1 E2 E3 L (fun c => slotPt input (qs lam c)) (half lam - 1) (by omega) hQ0 hstep
    (half lam - 1) (Nat.le_refl _)
  -- the last segment writes all of the ladder's end
  have hfin : slotPt input (fin lam) = ladder identity E1 E2 E3 identity L := by
    have c := half lam - 1
    have hn := ((mem _ (mem_seg (show half lam - 1 < half lam by omega)) : (seg lam (half lam - 1)).Sem (bit lam) input)
      (hselb _)).1
    simp only [seg, segOps_snd lam (half lam - 1) (segBits_length (half lam - 1) (by omega) hev), target, show ¬ (half lam - 1 + 1 < half lam) by omega,
      ite_false] at hn
    have f0 := hn (104, ab lam + 3 * half lam) (by simp [fin, slots4])
    have f1 := hn (105, ab lam + 3 * half lam + 1) (by simp [fin, slots4])
    have f2 := hn (107, ab lam + 3 * half lam + 2) (by simp [fin, slots4])
    have f3 := hn (106, ab lam + 3 * half lam + 3) (by simp [fin, slots4])
    have e := segOut (half lam - 1) (by omega)
    have hne : (L.drop (2 * (half lam - 1))).take 2 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [ladder_sameXYZ _ _ _ _ hch _ hne, ← ladder_append, ← List.take_add,
      show 2 * (half lam - 1) + 2 = L.length by omega, List.take_length] at e
    rw [← e]
    simp only [slotPt, ptAt, fin, slots4, List.getD_cons_zero, List.getD_cons_succ]
    rw [f0, f1, f2, f3]
  -- what the ladder's end represents
  have hz0 : bitsVal input (zS lam 0) < 2 ^ lam := by
    have := bitsVal_lt R0.zBits; simpa [zS, slots] using this
  have hz1 : bitsVal input (zS lam 1) < 2 ^ lam := by
    have := bitsVal_lt R1.zBits; simpa [zS, slots] using this
  have hLz : L = (List.range lam).reverse.map
      fun i => ((bitsVal input (zS lam 0)).testBit i, (bitsVal input (zS lam 1)).testBit i) :=
    bitPairs_z (fun x hx => by rcases List.mem_append.1 hx with m | m; exact R0.zBits x m; exact R1.zBits x m)
  have rq := (ladder_repr hG zero_on o0 o1 o3 identity_repr (hE1 ▸ repR 0 (by decide)) (hE2 ▸ repR 1 (by decide))
    r3 L identity zero zero_on identity_repr).1
  rw [ladA_lc hG o0 o1 L zero zero_on, hLz, sv_scalarPairs, kv_scalarPairs, Nat.mod_eq_of_lt hz0,
    Nat.mod_eq_of_lt hz1] at rq
  unfold lc at rq
  rw [nsmul_zero_pt hG, hG.zero_add _ (hG.add_on _ _ (nsmul_on hG _ o0) (nsmul_on hG _ o1))] at rq
  rw [← hLz, ← hfin] at rq
  generalize hV : add (nsmul (bitsVal input (zS lam 0)) (input (xR lam 0), input (yR lam 0)))
    (nsmul (bitsVal input (zS lam 1)) (input (xR lam 1), input (yR lam 1))) = V at rq
  have oV : onC V := by rw [← hV]; exact hG.add_on _ _ (nsmul_on hG _ o0) (nsmul_on hG _ o1)
  -- the chain step
  have hc := ((mem _ mem_chain : (chainG lam).Sem (bit lam) input) (hselb _)).2
  have c30 := hc 30 (by simp [chainG])
  have c32 := hc 32 (by simp [chainG])
  have hins2 : (fin lam ++ [xin lam, yin lam, xout lam, yout lam]).map input =
      (slotPt input (fin lam)).toList ++ [input (xin lam), input (yin lam), input (xout lam), input (yout lam)] := by
    simp [slotPt, fin, slots4, Pt.toList]
  simp only [hins2] at c30 c32
  obtain ⟨g30, g32⟩ := chainProg_eval (wOf (bit lam) input) (slotPt input (fin lam)) (input (xin lam))
    (input (yin lam)) (input (xout lam)) (input (yout lam))
  rw [g30] at c30; rw [g32] at c32
  have rs := hG.add_repr _ _ _ _ oV hin rq (aff_repr (input (xin lam)) (input (yin lam)))
  have := eq_of_repr rs c30 c32
  rw [← this, hG.add_comm _ _ oV hin]

end Sound

/-! ## The artifacts -/

#guard (circuit 128).layers.map (fun l => l.wires.length) == [2680, 1508, 995, 862, 798, 742, 470, 1]
#guard inSize 128 == 2013
#guard (circuit 128).lgStride 0 == 11
#guard decide (circuit 128).WF
#guard (circuit 80).layers.map (fun l => l.wires.length) == [2080, 1148, 731, 598, 534, 478, 302, 1]
#guard inSize 80 == 1845
#guard (circuit 80).lgStride 0 == 11
#guard decide (circuit 80).WF

end Dsig.Sidecar.Ed25519Sig
