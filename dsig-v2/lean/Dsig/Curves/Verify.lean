import Dsig.Curves.Ladder
import Dsig.Curves.Circuits

/-!
# `Dsig.Curves.Verify` — the Ed25519 verification equation as one circuit

`verifyCircuit` takes the scalars `S` (words 0..3) and `k` (4..7) and the 32-byte encodings of
`A` (words 8..11) and `R` (12..15), and constrains

* the private square roots to decode `A` and `R` (RFC 8032 section 5.1.3: `y` the low 255 bits
  and below `p`, `x < p` with the top bit as parity, `(x, y)` on edwards25519),
* `S < L`, and
* `[S] B + [k] (-A) = R` as computed by the Straus–Shamir ladder `Ladder.ladder` over the 256
  bits of `S` and `k`, with the complete extended-coordinates formulas of `Edwards`.

`verifyCircuit_sound` states this about every satisfying trace. `k = SHA-512(R || A || M) mod L`
is an input here, not yet computed in the circuit. A residue is asserted zero by
`zeroPiece`: the four words are `0`, `p` or `2 p`, selected by two mask words.
-/

namespace Dsig.Curves.Verify

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg Dsig.Curves.Edwards Dsig.Curves.Ladder

set_option autoImplicit false

/-! ## Asserting a residue is zero -/

/-- `p` and `2 p` as limbs. -/
def pLimbs : List (BitVec 64) :=
  [0xFFFFFFFFFFFFFFED#64, BitVec.allOnes 64, BitVec.allOnes 64, 0x7FFFFFFFFFFFFFFF#64]
def p2Limbs : List (BitVec 64) :=
  [0xFFFFFFFFFFFFFFDA#64, BitVec.allOnes 64, BitVec.allOnes 64, BitVec.allOnes 64]

/-- Hint 1: the zero-check masks of `v` (`k = 0`: all ones iff `v = p`; `k = 1`: iff `v = 2 p`). -/
def zeroHint : Nat := 1

/-- `v ∈ {0, p, 2 p}`: masks `m0 = base`, `m1 = base + 1`, `u_i = m0 ∧ p_i` at `base + 2 + i`,
and `v_i = (m1 ∧ (2p)_i) ⊕ u_i`. -/
def zeroPiece (v : List Nat) (base : Nat) : Piece :=
  let vl := v.map SlabLin.word
  ⟨[boolRow base, boolRow (base + 1), ⟨SlabLin.word base, SlabLin.word (base + 1), SlabLin.zero⟩] ++
      (List.range 4).map (fun i =>
        (⟨SlabLin.word base, SlabLin.const (pLimbs.getD i 0), SlabLin.word (base + 2 + i)⟩ : SlabAndRow)) ++
      (List.range 4).map (fun i =>
        (⟨SlabLin.word (base + 1), SlabLin.const (p2Limbs.getD i 0),
          (SlabLin.word (v.getD i 0)).xor (SlabLin.word (base + 2 + i))⟩ : SlabAndRow)),
    [],
    [(base, .hint zeroHint vl 0), (base + 1, .hint zeroHint vl 1)] ++
      (List.range 4).map (fun i => (base + 2 + i,
        .andXor (SlabLin.word base) (SlabLin.const (pLimbs.getD i 0)) SlabLin.zero))⟩

theorem and_allOnes (x : BitVec 64) : BitVec.allOnes 64 &&& x = x := BitVec.allOnes_and
theorem and_zero' (x : BitVec 64) : 0#64 &&& x = 0#64 := BitVec.zero_and

theorem zeroPiece_sound {w : Nat → BitVec 64} {v : List Nat} {base : Nat} (hv : v.length = 4)
    (h : (zeroPiece v base).Sat w) : limbVal w (wordsLin v) % p = 0 := by
  obtain ⟨ha, _⟩ := h
  have r0 := boolRow_sound base w (ha _ (by simp [zeroPiece]))
  have r1 := boolRow_sound (base + 1) w (ha _ (by simp [zeroPiece]))
  have rx : (w base &&& w (base + 1)) ^^^ 0#64 = 0#64 := by
    have := ha ⟨SlabLin.word base, SlabLin.word (base + 1), SlabLin.zero⟩ (by simp [zeroPiece])
    simpa [SlabAndRow.Sat, eval_word, eval_zero] using this
  have ru : ∀ i, i < 4 → w (base + 2 + i) = w base &&& pLimbs.getD i 0 := by
    intro i hi
    have := ha ⟨SlabLin.word base, SlabLin.const (pLimbs.getD i 0), SlabLin.word (base + 2 + i)⟩
      (by simp only [zeroPiece, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩))
    simp only [SlabAndRow.Sat, eval_word, eval_const] at this
    exact (BitVec.xor_eq_zero_iff.1 this).symm
  have rv : ∀ i, i < 4 → w (v.getD i 0) = (w (base + 1) &&& p2Limbs.getD i 0) ^^^ w (base + 2 + i) := by
    intro i hi
    have := ha ⟨SlabLin.word (base + 1), SlabLin.const (p2Limbs.getD i 0),
        (SlabLin.word (v.getD i 0)).xor (SlabLin.word (base + 2 + i))⟩
      (by simp only [zeroPiece, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨i, hi, rfl⟩)
    simp only [SlabAndRow.Sat, eval_word, eval_const, eval_xor] at this
    have h2 := BitVec.xor_eq_zero_iff.1 this
    generalize w (v.getD i 0) = a at h2 ⊢
    generalize w (base + 2 + i) = b at h2 ⊢
    generalize (w (base + 1) &&& p2Limbs.getD i 0) = c at h2 ⊢
    rw [h2, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  match v, hv with
  | [v0, v1, v2, v3], _ =>
    have e0 := rv 0 (by decide); have e1 := rv 1 (by decide)
    have e2 := rv 2 (by decide); have e3 := rv 3 (by decide)
    have u0 := ru 0 (by decide); have u1 := ru 1 (by decide)
    have u2 := ru 2 (by decide); have u3 := ru 3 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at e0 e1 e2 e3 u0 u1 u2 u3
    rw [u0] at e0; rw [u1] at e1; rw [u2] at e2; rw [u3] at e3
    simp only [wordsLin, List.map_cons, List.map_nil, limbVal_cons, limbVal_nil, eval_word,
      e0, e1, e2, e3]
    rcases r0 with h0 | h0 <;> rcases r1 with h1 | h1 <;>
      simp only [h0, h1, and_allOnes, and_zero', BitVec.zero_xor, BitVec.xor_zero, pLimbs, p2Limbs,
        List.getD_cons_zero, List.getD_cons_succ] at rx ⊢ <;> first | decide | (exfalso; revert rx; decide)

/-! ## The program -/

/-- Base point `B` (RFC 8032), and `x y` of it. -/
def bxNat : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202
def byNat : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960
def btNat : Nat := bxNat * byNat % p

/-- Bit positions most significant first: bit `i` of `S` (words 0..3) and of `k` (words 4..7). -/
def scalarBits : List (Nat × Nat × Nat) :=
  (List.range 256).reverse.map fun i => (i / 64, 4 + i / 64, i % 64)

/-- Registers: `0 = xA, 1 = yA, 2 = xR, 3 = yR`; the table points; the ladder; the checks. -/
def prefixOps : List FOp :=
  [ .const 0, .const 1, .const bxNat, .const byNat, .const btNat,   -- 4..8
    .sub 4 0, .mul 9 1 ]                                              -- 9 = -xA, 10 = -xA yA
  ++ relocate [6, 7, 5, 8, 9, 1, 5, 10] 11 addProg                    -- 11..29, E3 = [26, 27, 29, 28]

def e0 : List Nat := [4, 5, 5, 4]
def e1 : List Nat := [6, 7, 5, 8]
def e2 : List Nat := [9, 1, 5, 10]
def e3 : List Nat := [26, 27, 29, 28]

def ladderPart : List FOp × List Nat := ladderOps e0 e1 e2 e3 e0 scalarBits 30

def ladderEnd : Nat := 30 + 45 * 256

/-- The residues asserted zero, over inputs `0 xA, 1 yA, 2 xR, 3 yR, 4 QX, 5 QY, 6 QZ, 7 one`:
register 10 `QX - xR QZ`, 11 `QY - yR QZ`, 19 and 26 the on-curve residues of `A` and `R`. -/
def checkProg : List FOp :=
  [ .mul 2 6, .mul 3 6, .sub 4 8, .sub 5 9, .const dNat,
    .mul 0 0, .mul 1 1, .sub 14 13, .mul 13 14, .mul 16 12, .add 7 17, .sub 15 18,
    .mul 2 2, .mul 3 3, .sub 21 20, .mul 20 21, .mul 23 12, .add 7 24, .sub 22 25 ]

theorem checkProg_wf : ProgWF 8 checkProg := by decide

def checkOps : List FOp :=
  let q := ladderPart.2
  relocate [0, 1, 2, 3, q.getD 0 0, q.getD 1 0, q.getD 2 0, 5] ladderEnd checkProg

def eqnProg : List FOp := prefixOps ++ ladderPart.1 ++ checkOps

/-- Registers asserted zero. -/
def zeroRegs : List Nat := [ladderEnd + 2, ladderEnd + 3, ladderEnd + 11, ladderEnd + 18]

theorem checkProg_eval (w : Nat → BitVec 64) (xA yA xR yR QX QY QZ one : F) :
    let vs := evalProg w [xA, yA, xR, yR, QX, QY, QZ, one] checkProg
    vs.getD 10 0 = QX - xR * QZ ∧ vs.getD 11 0 = QY - yR * QZ ∧
      vs.getD 19 0 = (yA * yA - xA * xA) - (one + xA * xA * (yA * yA) * Fin.ofNat p dNat) ∧
      vs.getD 26 0 = (yR * yR - xR * xR) - (one + xR * xR * (yR * yR) * Fin.ofNat p dNat) := by
  simp only [evalProg, evalOp, checkProg, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp

/-! ## Word layout

`0..3` `S` (private), `4..7` `k`, `8..11` the encoding of `A`, `12..15` the encoding of `R`
(public), `16..19` `xA`, `20..23` `xR` (private, the prover's square roots), `24` and `25` the top
words of `yA` and `yR` (the encodings' top words with bit 63 cleared). -/
def xAw : List Nat := [16, 17, 18, 19]
def yAw : List Nat := [8, 9, 10, 24]
def xRw : List Nat := [20, 21, 22, 23]
def yRw : List Nat := [12, 13, 14, 25]

def inputRegs : List (List Nat) := [xAw, yAw, xRw, yRw]

def compiled : Piece × List (List Nat) × Nat := compile inputRegs 26 eqnProg

def zeroPieces : Piece :=
  (List.range 4).foldr (fun i acc =>
    zeroPiece (compiled.2.1.getD (zeroRegs.getD i 0) []) (compiled.2.2 + 6 * i) ++ acc) Piece.empty

/-! ## Decoding and range checks -/

/-- `val x + (2^256 - c) < 2^256`, i.e. `val x < c` (`c ≤ 2^256`): a carry chain with no carry out. -/
def ltPiece (x : List Nat) (c base : Nat) : Piece × List SlabLin :=
  addChain (wordsLin x) ((constLimbs (2 ^ 256 - c)).map SlabLin.const) base

/-- The group order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def ellNat : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- Hint 2: the square root `x` of a point encoding (output word `k` of `x`, given the four words
of the encoding). -/
def sqrtHint : Nat := 2

/-- Word `top` is word `enc3` with bit 63 cleared; bit 0 of `x0` is bit 63 of `enc3`. -/
def decodeRows (enc3 top x0 : Nat) : List SlabAndRow :=
  [⟨SlabLin.word enc3, SlabLin.const 0x7FFFFFFFFFFFFFFF#64, SlabLin.word top⟩,
   ⟨SlabLin.word x0, SlabLin.const 1#64, sr63 enc3⟩]

def decodePiece : Piece :=
  let encA := (List.range 4).map (fun i => SlabLin.word (8 + i))
  let encR := (List.range 4).map (fun i => SlabLin.word (12 + i))
  ⟨decodeRows 11 24 16 ++ decodeRows 15 25 20, [],
    (List.range 4).map (fun k => (16 + k, WitOp.hint sqrtHint encA k)) ++
    (List.range 4).map (fun k => (20 + k, WitOp.hint sqrtHint encR k)) ++
    [(24, .andXor (SlabLin.word 11) (SlabLin.const 0x7FFFFFFFFFFFFFFF#64) SlabLin.zero),
     (25, .andXor (SlabLin.word 15) (SlabLin.const 0x7FFFFFFFFFFFFFFF#64) SlabLin.zero)]⟩

def rangeBase : Nat := compiled.2.2 + 24

/-- `xA, yA, xR, yR < p` and `S < L`. -/
def rangePieces : Piece :=
  (ltPiece xAw p rangeBase).1 ++ (ltPiece yAw p (rangeBase + 4)).1 ++ (ltPiece xRw p (rangeBase + 8)).1 ++
    (ltPiece yRw p (rangeBase + 12)).1 ++ (ltPiece [0, 1, 2, 3] ellNat (rangeBase + 16)).1

def verifyWords : Nat := rangeBase + 20

/-- The circuit. Public: `k` and the encodings of `A` and `R` (words 4..15). `S` (words 0..3) is
private, as are the square roots. -/
def verifyCircuit : SlabCircuit :=
  Circuits.ofPiece verifyWords ((List.range 12).map (· + 4))
    (decodePiece ++ compiled.1 ++ zeroPieces ++ rangePieces)


/-! ## Soundness -/

def Bpt : Pt := ⟨Fin.ofNat p bxNat, Fin.ofNat p byNat, 1, Fin.ofNat p btNat⟩

/-- `-A` in extended coordinates, from affine `(x, y)`. -/
def negAff (x y : F) : Pt := ⟨0 - x, y, 1, (0 - x) * y⟩

def OnCurve (x y : F) : Prop := (y * y - x * x) - (1 + x * x * (y * y) * Fin.ofNat p dNat) = 0

theorem ladderOps_length {e0 e1 e2 e3 : List Nat} : ∀ (bits : List (Nat × Nat × Nat)) (q : List Nat) (n : Nat),
    (ladderOps e0 e1 e2 e3 q bits n).1.length = 45 * bits.length
  | [], _, _ => rfl
  | (sw, kw, b) :: rest, q, n => by
    have ih := ladderOps_length (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3) rest (stepOut n) (n + 45)
    simp only [ladderOps, List.length_append, ih, List.length_cons]
    have : (stepOps e0 e1 e2 e3 q sw kw b n).length = 45 := by
      simp [stepOps, relocate, selBlock, dblProg, addProg]
    rw [this]; omega


theorem scalarBits_length : scalarBits.length = 256 := by simp [scalarBits]

theorem scalarBits_lt : ∀ x ∈ scalarBits, x.2.2 < 64 := by
  intro x hx; simp only [scalarBits, List.mem_map, List.mem_reverse, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx; exact Nat.mod_lt _ (by decide)

theorem ofNat_zero' : (Fin.ofNat p 0 : F) = 0 := by apply Fin.ext; simp [Fin.ofNat]
theorem ofNat_one' : (Fin.ofNat p 1 : F) = 1 := by apply Fin.ext; simp [Fin.ofNat]; decide

/-- Values after the prefix: the table points. -/
theorem prefix_eval (w : Nat → BitVec 64) (xA yA xR yR : F) :
    ∃ t, evalProg w [xA, yA, xR, yR] prefixOps = [xA, yA, xR, yR] ++ t ∧ t.length = 26 ∧
      ptAt ([xA, yA, xR, yR] ++ t) e0 = identity ∧ ptAt ([xA, yA, xR, yR] ++ t) e1 = Bpt ∧
      ptAt ([xA, yA, xR, yR] ++ t) e2 = negAff xA yA ∧
      ptAt ([xA, yA, xR, yR] ++ t) e3 = edAdd Bpt (negAff xA yA) ∧
      ([xA, yA, xR, yR] ++ t).getD 5 0 = 1 := by
  let L : List F := [xA, yA, xR, yR, Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p bxNat, Fin.ofNat p byNat,
    Fin.ofNat p btNat, Fin.ofNat p 0 - xA, (Fin.ofNat p 0 - xA) * yA]
  have h1 : evalProg w [xA, yA, xR, yR] (prefixOps.take 7) = L := by
    simp [prefixOps, evalProg, evalOp, L]
  have hsplit : prefixOps = prefixOps.take 7 ++ relocate [6, 7, 5, 8, 9, 1, 5, 10] 11 addProg := by
    simp [prefixOps]
  obtain ⟨t5, h5, hl5, hp5⟩ := addBlock_eval w (vs := L) (pq := [6, 7, 5, 8, 9, 1, 5, 10])
    (by intro r hr; simp at hr; simp [L]; omega) rfl
  have hL : L.length = 11 := rfl
  rw [hL] at h5 hp5
  refine ⟨L.drop 4 ++ t5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit, evalProg_append, h1, h5]; rfl
  · simp [hl5, L]
  all_goals have hLt : [xA, yA, xR, yR] ++ (L.drop 4 ++ t5) = L ++ t5 := rfl
  all_goals rw [hLt]
  · rw [ptAt_append (by intro r hr; simp [e0] at hr; simp [L]; omega) rfl]
    simp [ptAt, e0, L, identity, ofNat_zero', ofNat_one']
  · rw [ptAt_append (by intro r hr; simp [e1] at hr; simp [L]; omega) rfl]
    simp [ptAt, e1, L, Bpt, ofNat_one']
  · rw [ptAt_append (by intro r hr; simp [e2] at hr; simp [L]; omega) rfl]
    simp [ptAt, e2, L, negAff, ofNat_zero', ofNat_one']
  · rw [show e3 = [11 + 15, 11 + 16, 11 + 18, 11 + 17] from rfl, hp5]
    simp only [List.take, List.drop]
    congr 1 <;> simp [ptAt, L, Bpt, negAff, ofNat_zero', ofNat_one']
  · rw [getD_append_lt (by simp [L])]; simp [L, ofNat_one']

theorem ladderOps_snd {e0 e1 e2 e3 : List Nat} : ∀ (bits : List (Nat × Nat × Nat)) (q : List Nat) (n : Nat),
    bits ≠ [] → (ladderOps e0 e1 e2 e3 q bits n).2 = stepOut (n + 45 * (bits.length - 1))
  | [], _, _, h => absurd rfl h
  | [_], q, n, _ => by simp [ladderOps]
  | x :: y :: rest, q, n, _ => by
    have ih := ladderOps_snd (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3) (y :: rest) (stepOut n) (n + 45)
      (by simp)
    obtain ⟨sw, kw, b⟩ := x
    simp only [ladderOps] at ih ⊢
    rw [ih]; congr 1; simp; omega

theorem ladderPart_snd : ladderPart.2 = [11546, 11547, 11549, 11548] := by
  rw [ladderPart, ladderOps_snd _ _ _ (by simp [scalarBits]), scalarBits_length]; rfl

theorem ladderPart_length : ladderPart.1.length = 11520 := by
  rw [ladderPart, ladderOps_length, scalarBits_length]

/-- The value the program leaves in each register asserted zero. -/
theorem eqnProg_eval (w : Nat → BitVec 64) (xA yA xR yR : F) :
    let vs := evalProg w [xA, yA, xR, yR] eqnProg
    let Q := ladder identity Bpt (negAff xA yA) (edAdd Bpt (negAff xA yA)) identity (bitPairs w scalarBits)
    vs.getD (ladderEnd + 2) 0 = Q.X - xR * Q.Z ∧ vs.getD (ladderEnd + 3) 0 = Q.Y - yR * Q.Z ∧
      vs.getD (ladderEnd + 11) 0 = (yA * yA - xA * xA) - (1 + xA * xA * (yA * yA) * Fin.ofNat p dNat) ∧
      vs.getD (ladderEnd + 18) 0 = (yR * yR - xR * xR) - (1 + xR * xR * (yR * yR) * Fin.ofNat p dNat) := by
  intro vs Q
  obtain ⟨t, ht, hl, hE0, hE1, hE2, hE3, h5⟩ := prefix_eval w xA yA xR yR
  have hV1 : ([xA, yA, xR, yR] ++ t).length = 30 := by simp [hl]
  have lt30 : ∀ {r : List Nat}, (∀ x ∈ r, x < 30) → ∀ x ∈ r, x < ([xA, yA, xR, yR] ++ t).length := by
    intro r h x hx; rw [hV1]; exact h x hx
  have hlad := ladderOps_eval w (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3) rfl rfl rfl rfl scalarBits
    ([xA, yA, xR, yR] ++ t) e0 scalarBits_lt (lt30 (by decide)) (lt30 (by decide)) (lt30 (by decide))
    (lt30 (by decide)) (lt30 (by decide)) rfl
  rw [hV1, hE0, hE1, hE2, hE3] at hlad
  change ptAt (evalProg w ([xA, yA, xR, yR] ++ t) ladderPart.1) ladderPart.2 = Q at hlad
  obtain ⟨t2, ht2, hl2⟩ := evalProg_prefix w ladderPart.1 ([xA, yA, xR, yR] ++ t)
  rw [ht2, ladderPart_snd] at hlad
  have hV2 : ([xA, yA, xR, yR] ++ t ++ t2).length = ladderEnd := by
    simp [hl, hl2, ladderPart_length, ladderEnd]
  have hins : ∀ i ∈ [0, 1, 2, 3, 11546, 11547, 11549, 5], i < ([xA, yA, xR, yR] ++ t ++ t2).length := by
    intro i hi; rw [hV2]; simp [ladderEnd] at hi ⊢; omega
  have hrel := evalProg_relocate w hins checkProg [] (by simpa using checkProg_wf)
  rw [List.append_nil, hV2] at hrel
  have hvs : vs = [xA, yA, xR, yR] ++ t ++ t2 ++
      (evalProg w ([0, 1, 2, 3, 11546, 11547, 11549, 5].map
        fun i => ([xA, yA, xR, yR] ++ t ++ t2).getD i 0) checkProg).drop 8 := by
    show evalProg w [xA, yA, xR, yR] (prefixOps ++ ladderPart.1 ++ checkOps) = _
    rw [evalProg_append, evalProg_append, ht, ht2, checkOps, ladderPart_snd]
    exact hrel
  have hmap : [0, 1, 2, 3, 11546, 11547, 11549, 5].map (fun i => ([xA, yA, xR, yR] ++ t ++ t2).getD i 0) =
      [xA, yA, xR, yR, Q.X, Q.Y, Q.Z, 1] := by
    have e5 : ([xA, yA, xR, yR] ++ t ++ t2).getD 5 0 = 1 := by
      rw [getD_append_lt (by rw [hV1]; decide)]; exact h5
    rw [← hlad]
    simp only [List.map_cons, List.map_nil, ptAt, List.getD_cons_zero, List.getD_cons_succ, e5]
    simp [List.getD_eq_getElem?_getD]
  rw [hmap] at hvs
  obtain ⟨c1, c2, c3, c4⟩ := checkProg_eval w xA yA xR yR Q.X Q.Y Q.Z 1
  have hend : ∀ k, vs.getD (ladderEnd + k) 0 =
      (evalProg w [xA, yA, xR, yR, Q.X, Q.Y, Q.Z, 1] checkProg).getD (8 + k) 0 := by
    intro k; rw [hvs, ← hV2, getD_append_len, getD_drop]
  rw [hend 2, hend 3, hend 11, hend 18]
  exact ⟨c1, c2, c3, c4⟩

theorem eqnProg_wf : ProgWF 4 eqnProg := by
  have hp : ProgWF 4 prefixOps := by decide
  have hpl : prefixOps.length = 26 := by decide
  have hl : ProgWF 30 ladderPart.1 :=
    ladderOps_wf rfl rfl rfl rfl scalarBits 30 e0 scalarBits_lt (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl
  have hc : ProgWF ladderEnd checkOps := by
    rw [checkOps, ladderPart_snd]
    simpa using relocate_wf (n := ladderEnd) (ins := [0, 1, 2, 3, 11546, 11547, 11549, 5])
      (by intro i hi; simp [ladderEnd] at hi ⊢; omega) checkProg 0 (by simpa using checkProg_wf)
  refine ProgWF.append (ProgWF.append hp (by rw [hpl]; exact hl)) ?_
  rw [List.length_append, hpl, ladderPart_length]
  exact hc

theorem inputs_hold (w : Nat → BitVec 64) :
    Holds w inputRegs [fe w xAw, fe w yAw, fe w xRw, fe w yRw] := by
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [inputRegs, List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

theorem zero_of_mod {w : Nat → BitVec 64} {xs : List Nat} (h : limbVal w (wordsLin xs) % p = 0) :
    fe w xs = 0 := by
  apply Fin.ext; simp [fe, Fin.ofNat, h]

theorem ltPiece_sound {w : Nat → BitVec 64} {x : List Nat} {c base : Nat} (hx : x.length = 4)
    (hc0 : 0 < c) (hc : c ≤ 2 ^ 256) (h : (ltPiece x c base).1.Sat w) : limbVal w (wordsLin x) < c := by
  have e := addChain_sound (by simp [constLimbs, wordsLin, hx]) h
  have hlen : (ltPiece x c base).2.length = 4 := by simp [ltPiece, addChain_len, wordsLin, hx]
  have hb := limbVal_lt w (ltPiece x c base).2
  rw [hlen] at hb
  have hk : limbVal w ((constLimbs (2 ^ 256 - c)).map SlabLin.const) = 2 ^ 256 - c := by
    simp only [constLimbs, List.map_cons, List.map_nil, limbVal_cons, limbVal_nil, eval_const,
      BitVec.toNat_ofNat]
    omega
  simp only [ltPiece] at hb
  omega

/-- What a decoded point satisfies (RFC 8032 section 5.1.3): `y` is the encoding's low 255 bits
and below `p`, `x < p` has the encoding's top bit as parity, and `(x, y)` is on the curve. These
determine `x` from the encoding when they hold. -/
def DecodesTo (e x y : Nat) : Prop :=
  y = e % 2 ^ 255 ∧ y < p ∧ x < p ∧ x % 2 = e / 2 ^ 255 ∧ OnCurve (Fin.ofNat p x) (Fin.ofNat p y)

theorem and_mask63 (x : BitVec 64) : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and]
  have : (0x7FFFFFFFFFFFFFFF#64).toNat = 2 ^ 63 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem and_one (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]
  have : (1#64).toNat = 2 ^ 1 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem decodeRows_sound {w : Nat → BitVec 64} {e0 e1 e2 e3 top x0 x1 x2 x3 : Nat}
    (h : ∀ r ∈ decodeRows e3 top x0, r.Sat w) :
    limbVal w (wordsLin [e0, e1, e2, top]) = limbVal w (wordsLin [e0, e1, e2, e3]) % 2 ^ 255 ∧
      limbVal w (wordsLin [x0, x1, x2, x3]) % 2 = limbVal w (wordsLin [e0, e1, e2, e3]) / 2 ^ 255 := by
  have r1 := h ⟨SlabLin.word e3, SlabLin.const 0x7FFFFFFFFFFFFFFF#64, SlabLin.word top⟩ (by simp [decodeRows])
  have r2 := h ⟨SlabLin.word x0, SlabLin.const 1#64, sr63 e3⟩ (by simp [decodeRows])
  simp only [SlabAndRow.Sat, eval_word, eval_const, eval_sr63] at r1 r2
  have t1 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 r1)
  have t2 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 r2)
  rw [and_mask63] at t1
  rw [and_one, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at t2
  simp only [wordsLin, List.map_cons, List.map_nil, limbVal_cons, limbVal_nil, eval_word]
  have := (w e0).isLt; have := (w e1).isLt; have := (w e2).isLt; have := (w e3).isLt
  have := (w x1).isLt; have := (w x2).isLt; have := (w x3).isLt
  constructor <;> omega

/-- **Soundness of the Ed25519 verification circuit (without the hash).** On every trace
satisfying `verifyCircuit`, with `encA`, `encR` the values of words 8..11 and 12..15, `S` of words
0..3 and `bitPairs w scalarBits` the bits of `S` and `k` (words 4..7) from bit 255 down: the
private words decode `encA` to `A = (xA, yA)` and `encR` to `R = (xR, yR)`, `S < L`, and the
Straus–Shamir ladder of `[S] B + [k] (-A)` ends at a projective representative of `R`. -/
theorem verifyCircuit_sound {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (h : verifyCircuit.Sat pubIo w) :
    let enc := fun i => limbVal w (wordsLin [i, i + 1, i + 2, i + 3])
    let Q := ladder identity Bpt (negAff (fe w xAw) (fe w yAw)) (edAdd Bpt (negAff (fe w xAw) (fe w yAw)))
      identity (bitPairs w scalarBits)
    DecodesTo (enc 8) (limbVal w (wordsLin xAw)) (limbVal w (wordsLin yAw)) ∧
      DecodesTo (enc 12) (limbVal w (wordsLin xRw)) (limbVal w (wordsLin yRw)) ∧
      enc 0 < ellNat ∧ Q.X - fe w xRw * Q.Z = 0 ∧ Q.Y - fe w yRw * Q.Z = 0 := by
  intro enc Q
  obtain ⟨⟨⟨hd, hc⟩, hz⟩, hrng⟩ := by
    have := Circuits.ofPiece_sat h
    simp only [Piece.sat_append] at this
    exact this
  have hh := compile_sound w eqnProg inputRegs [fe w xAw, fe w yAw, fe w xRw, fe w yRw] 26
    (inputs_hold w) eqnProg_wf hc
  obtain ⟨e1, e2, e3, e4⟩ := eqnProg_eval w (fe w xAw) (fe w yAw) (fe w xRw) (fe w yRw)
  have zr : ∀ i, i < 4 → (evalProg w [fe w xAw, fe w yAw, fe w xRw, fe w yRw] eqnProg).getD
      (zeroRegs.getD i 0) 0 = 0 := by
    intro i hi
    have hpl : prefixOps.length = 26 := by decide
    have hcl : checkOps.length = 19 := by simp [checkOps, relocate, checkProg]
    have hr : zeroRegs.getD i 0 < compiled.2.1.length := by
      rw [compiled, compile_regs_length, eqnProg, List.length_append, List.length_append, hpl,
        ladderPart_length, hcl]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [zeroRegs, ladderEnd, inputRegs]
    obtain ⟨hl4, hfe⟩ := hh.2 _ hr
    have hzi := foldr_sat _ w _ hz i (List.mem_range.2 hi)
    rw [← hfe]
    exact zero_of_mod (zeroPiece_sound hl4 hzi)
  have z0 := zr 0 (by decide); have z1 := zr 1 (by decide)
  have z2 := zr 2 (by decide); have z3 := zr 3 (by decide)
  simp only [zeroRegs, List.getD_cons_zero, List.getD_cons_succ] at z0 z1 z2 z3
  -- decoding rows
  have hdA : ∀ r ∈ decodeRows 11 24 16, r.Sat w := fun r hr => hd.1 r (by simp [decodePiece, hr])
  have hdR : ∀ r ∈ decodeRows 15 25 20, r.Sat w := fun r hr => hd.1 r (by simp [decodePiece, hr])
  obtain ⟨dyA, dxA⟩ := decodeRows_sound (e0 := 8) (e1 := 9) (e2 := 10) (x1 := 17) (x2 := 18) (x3 := 19) hdA
  obtain ⟨dyR, dxR⟩ := decodeRows_sound (e0 := 12) (e1 := 13) (e2 := 14) (x1 := 21) (x2 := 22) (x3 := 23) hdR
  -- ranges
  simp only [rangePieces, Piece.sat_append] at hrng
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := hrng
  have l1 := ltPiece_sound rfl (by decide) (by decide) r1
  have l2 := ltPiece_sound rfl (by decide) (by decide) r2
  have l3 := ltPiece_sound rfl (by decide) (by decide) r3
  have l4 := ltPiece_sound rfl (by decide) (by decide) r4
  have l5 := ltPiece_sound rfl (by decide) (by decide) r5
  have fx : ∀ xs, fe w xs = Fin.ofNat p (limbVal w (wordsLin xs)) := fun _ => rfl
  refine ⟨⟨dyA, l2, l1, dxA, ?_⟩, ⟨dyR, l4, l3, dxR, ?_⟩, l5, ?_, ?_⟩
  · unfold OnCurve; rw [← fx, ← fx, ← e3]; exact z2
  · unfold OnCurve; rw [← fx, ← fx, ← e4]; exact z3
  · rw [← e1]; exact z0
  · rw [← e2]; exact z1

end Dsig.Curves.Verify
