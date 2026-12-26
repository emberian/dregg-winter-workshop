import Dsig.Verifier.BinPcsC
import Dsig.Spine.BinPcsVerify

/-! # The model instance of the compiled `BinPcs` verifier

`Dsig.Verifier.BinPcsC` is written over the operations `BinPcsC.Ops`; this module gives them the
meaning the theorems are about, in terms of `Dsig.Spine.BinPcsVerify`:

* `V words pf`: `GF(2^320)` (`BinPcsVerify.E`) at the statement `words` and the proof `pf`, the
  handle type of the instance (indexed by the statement and the proof so that instance search finds
  the one instance for them).
* `Tok`: the transcript (`BinPcsVerify.Transcript`, over any `Permutation`), the two scratch lists,
  the last drawn word, whether every check so far held, and the digest list (Merkle digests as
  byte strings; a digest handle is an index into it).
* `instModel words pf`: `word i` is `words`'s entry `i` (zero past them); `pext`/`pword` read `pf`
  as the compiled instance reads `BinPcsProof` (`pextM`, `pwordM`: `getD` with the zero default
  past what the proof holds); the transcript operations are `BinPcsVerify.Transcript`'s
  `align`, `absorbWord`, `absorbExt`, `challengeExt`, `drawWord`; `assertZero` clears `ok` unless
  the value is zero; the field operations are `E`'s (`mulG`, `mulY` and `ofLimb0` of the model,
  `sq a` the product `mul a a`, `foldPair` the model's `foldPair` (its words read as
  `GF2_64.ofNat`), `xorBits` the sum of selected words `xorBitsM`, `pack`, `prod`, `sqRun`, `dot` the loops
  `packM`, `prodM`, `sqRunM`, `dotM` over the token's lists, `halve`, `fcLayer`, `sqW`, `bfly`
  the loops `halveM`, `fcLayerM`, `sqWM`, `bflyM`,
  a word read as `GF2_64.ofNat`), `bit a k` is `extBit a k`, `gmul` and `ginv` are `GF2_64`'s
  product and inverse, and
  `cpt i j`, `cval i` are claim `i`'s coordinate `j` and value (zero past them); the digest
  kernels push `BinPcsVerify.hashLeafGf`, `hashLeafExt`, `hashNode` (in the suite the statement's
  word 7 names, `suiteW`), an inner root or a sibling the proof sends (the empty string past
  them) on the digest list, `assertDigEq` clears `ok` unless two digests are equal, and
  `digWord t h i` is word `i` of digest `h` as `BinPcsVerify.absorbDigest` reads it.

The statement the opening's verifier runs on starts with `BinPcsVerify.descriptorWords ms r`; the
words after it (`Xw`) are the binding word and the word claim's section, and nothing that reads the
descriptor reads them. `rowOk r` is the condition on the row under which the code's own check
`BinPcsC.wordsOk` takes it (`wordsOk_model`) and its `UInt64` reads are the row's numbers
(`bitVars_model`, ...), for every `Xw`.
`descriptorRows_rowOk`: every row a descriptor may name has it.

What the instance assumes of the Rust (`dsig-binfield/src/lean_arena.rs`) is that its operations
are these on the values it holds. The proof `pf` is `BinPcsVerify.decodeProof` of the bytes the
evaluation reads: `Dsig.Verifier.BinPcsBytesC`, compiled beside the verifier, refuses bytes that do
not decode and gives the places `pextM`, `pwordM` and the digests are read at
(`BinPcsBytesCSound.parse_iff`, `parse_reads`). -/

namespace Dsig.Verifier.BinPcsCModel

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- `GF(2^320)` as the handles of the evaluation of `words`, `pf` and the claims. -/
def V (_ : List Nat) (_ : Proof) (_ : List (List E × E)) : Type := E

/-- The model's token. -/
structure Tok where
  tr : Transcript
  s : List E
  ws : List UInt64
  last : UInt64
  ok : Bool
  ds : List Bytes := []

/-- `pext k i` at the proof `pf` (`BinPcsC`'s table of kinds). -/
def pextM (pf : Proof) (k i : UInt64) : E :=
  if k = 0 then (pf.lanes.getD (i.toNat / 64) []).getD (i.toNat % 64) zero
  else if k = 1 then
    let p := pf.sumcheck.getD (i.toNat / 2) (zero, zero)
    if i.toNat % 2 = 0 then p.1 else p.2
  else if k = 2 then
    let p := pf.terms.getD (i.toNat / 2) (zero, zero)
    if i.toNat % 2 = 0 then p.1 else p.2
  else if k = 3 then pf.final.getD i.toNat zero
  else if k = 4 then Dsig.Crypto.RingSwitchSubfield.ofLimb0 ((pf.openings.getD 0 default).base.getD i.toNat (zero : GF2_64))
  else (pf.openings.getD (k.toNat - 4) default).ext.getD i.toNat zero

/-- The proof's lengths by index (`pword 0 i`). -/
def lengthM (pf : Proof) : Nat → Nat
  | 0 => pf.lanes.length
  | 1 => pf.sumcheck.length
  | 2 => pf.terms.length
  | 3 => pf.roots.length
  | 4 => pf.final.length
  | 5 => pf.openings.length
  | 6 => pf.canopies.length
  | _ => 0

/-- `pword k i` at the proof `pf`. -/
def pwordM (pf : Proof) (k i : UInt64) : UInt64 :=
  if k = 0 then UInt64.ofNat (lengthM pf i.toNat)
  else if k = 1 then UInt64.ofNat pf.nonce
  else if k = 2 then UInt64.ofNat (leNat (((pf.roots.getD (i.toNat / 8) []).drop (8 * (i.toNat % 8))).take 8))
  else if k = 3 then UInt64.ofNat (pf.openings.getD i.toNat default).sibs.length
  else if k = 4 then UInt64.ofNat (pf.openings.getD i.toNat default).base.length
  else if k = 5 then UInt64.ofNat (pf.openings.getD i.toNat default).ext.length
  else 0

/-- `claim k i` at the claims `claims`. -/
def claimM (claims : List (List E × E)) (k i : UInt64) : UInt64 :=
  if k = 0 then UInt64.ofNat claims.length
  else if k = 1 then UInt64.ofNat (claims.getD i.toNat ([], zero)).1.length
  else 0

/-- The Merkle suite the statement's word 7 names: the Keccak bit `2`, the width's code times
`4` (`BinPcsVerify.suiteOf` on words; `suiteW_descriptorWords`). -/
def suiteW (words : List Nat) : MerkleSuite :=
  let w := words.getD 7 0
  let db := (widthOfCode (w / 4)).getD 48
  if (w / 2) % 2 = 1 then .keccak db else .turboShake db

/-- `acc` xor the words `base + i` of `ws` (zero past them) for the set bits `i` of `j` from bit `i`
(`n` bits): the model of `xorBits`. -/
def xorBitsM (ws : List UInt64) (base j i n acc : UInt64) : UInt64 :=
  if _h : 0 < n then
    xorBitsM ws base j (i + 1) (n - 1) (if (j >>> i) &&& 1 == 1 then acc ^^^ ws.getD (base + i).toNat 0 else acc)
  else acc
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- Bit `k` of the entries `b + u, …, b + u + n - 1` of `t0.s`, packed from the lowest: the model of
`pack` (`packBits`, `BinPcsCSigma.packM_model`). -/
def packM (t0 : Tok) (b k u n : UInt64) : UInt64 :=
  if _h : 0 < n then
    (if Dsig.Spine.extBit (t0.s.getD (b + u).toNat zero) k.toNat then 1 else 0) + 2 * packM t0 b k (u + 1) (n - 1)
  else 0
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- `p · Π_j (o_j + z_j)` over `j` from `j` (`n` factors) from the left, `o` at `ob`, `z` at `zb` of
`t0.s`: the model of `prod`. -/
def prodM (t0 : Tok) (ob zb j n : UInt64) (p : E) : E :=
  if _h : 0 < n then
    prodM t0 ob zb (j + 1) (n - 1) (mul p (add (t0.s.getD (ob + j).toNat zero) (t0.s.getD (zb + j).toNat zero)))
  else p
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- The squares of the entries `zb + j, …` (`n` of them) of `t0.s` pushed on `t`: the model of
`sqRun`. -/
def sqRunM (t0 : Tok) (zb j n : UInt64) (t : Tok) : Tok :=
  if _h : 0 < n then
    sqRunM t0 zb (j + 1) (n - 1)
      { t with s := t.s ++ [mul (t0.s.getD (zb + j).toNat zero) (t0.s.getD (zb + j).toNat zero)] }
  else t
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- `acc + Σ_u e_u w_u` over `u` from `u` (`n` terms) from the left, the entries `e` at `bP` of
`t0.s`, the words `w` at `wb` of `t0.ws`: the model of `dot`. -/
def dotM (t0 : Tok) (bP wb u n : UInt64) (acc : E) : E :=
  if _h : 0 < n then
    dotM t0 bP wb (u + 1) (n - 1)
      (add acc (Spine.BinPcsVerify.mulG (t0.s.getD (bP + u).toNat zero) (GF2_64.ofNat (t0.ws.getD (wb + u).toNat 0).toNat)))
  else acc
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- Entries `i, …, i + n - 1` of `butterfly half` of the block at `b` of `t0.s` pushed on `t`: entry
`i` itself in the low half of its pair of halves, else plus the entry `half` before it. The model
of `bfly`. -/
def bflyM (t0 : Tok) (b half i n : UInt64) (t : Tok) : Tok :=
  if _h : 0 < n then
    bflyM t0 b half (i + 1) (n - 1) { t with s := t.s ++ [if i % (2 * half) < half then t0.s.getD (b + i).toNat zero
      else add (t0.s.getD (b + i).toNat zero) (t0.s.getD (b + i - half).toNat zero)] }
  else t
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- The squares in `GF(2^64)` of the words `wb + u, …` (`n` of them) of `t0.ws` pushed on `t`: the
model of `sqW`. -/
def sqWM (t0 : Tok) (wb u n : UInt64) (t : Tok) : Tok :=
  if _h : 0 < n then
    let x := t0.ws.getD (wb + u).toNat 0
    sqWM t0 wb (u + 1) (n - 1) { t with ws := t.ws ++ [UInt64.ofNat (mul (GF2_64.ofNat x.toNat) (GF2_64.ofNat x.toNat)).val] }
  else t
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- Entries `i, …, i + n - 1` of a step of `final_codeword_at` pushed on `t`: entry `i` is
`s[src + 2i] + s[src + 2i + 1] x` of `t0.s`. The model of `halve`. -/
def halveM (t0 : Tok) (src x i n : UInt64) (t : Tok) : Tok :=
  if _h : 0 < n then
    halveM t0 src x (i + 1) (n - 1) { t with s := t.s ++ [add (t0.s.getD (src + 2 * i).toNat zero)
      (Spine.BinPcsVerify.mulG (t0.s.getD (src + 2 * i + 1).toNat zero) (GF2_64.ofNat x.toNat))] }
  else t
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- Pairs `u, …` (`n` of them) of a layer of `final_codeword` at half `2^hb` pushed on `t`, the
layer before at `src` of `t0.s`, the step's twiddles from word `twb` of `t0.ws`: pair `u` of block
`u >>> hb` at `j = u mod 2^hb` pushes `lo = c[base + j] + c[base + 2^hb + j] tw_j` and
`lo + c[base + 2^hb + j]`. The model of `fcLayer`. -/
def fcLayerM (t0 : Tok) (src twb hb u n : UInt64) (t : Tok) : Tok :=
  if _h : 0 < n then
    let half := (1 : UInt64) <<< hb
    let j := u &&& (half - 1)
    let base := src + ((u >>> hb) <<< (hb + 1))
    let o := t0.s.getD (base + half + j).toNat zero
    let lo := add (t0.s.getD (base + j).toNat zero)
      (Spine.BinPcsVerify.mulG o (GF2_64.ofNat (t0.ws.getD (twb + j).toNat 0).toNat))
    fcLayerM t0 src twb hb (u + 1) (n - 1) { t with s := t.s ++ [lo, add lo o] }
  else t
termination_by n.toNat
decreasing_by exact BinPcsC.pred_lt _h

/-- **The model instance.** -/
instance instModel [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E)) :
    Ops (V words pf claims) Tok where
  zero := (zero : E)
  one := (one : E)
  word i := UInt64.ofNat (words.getD i.toNat 0)
  pext := pextM pf
  pword := pwordM pf
  push t h := { t with s := t.s ++ [show E from h] }
  get t i := t.s.getD i.toNat zero
  len t := UInt64.ofNat t.s.length
  pushW t w := { t with ws := t.ws ++ [w] }
  getW t i := t.ws.getD i.toNat 0
  lenW t := UInt64.ofNat t.ws.length
  align t := { t with tr := t.tr.align }
  absorbWord t w := { t with tr := t.tr.absorbWord w.toNat }
  absorbExt t h := { t with tr := t.tr.absorbExt h }
  drawExt t := { t with tr := t.tr.challengeExt.2, s := t.s ++ [t.tr.challengeExt.1] }
  drawWord t := { t with tr := t.tr.drawWord.2, last := UInt64.ofNat t.tr.drawWord.1 }
  drawn t := t.last
  assertZero t h := { t with ok := t.ok && decide ((show E from h) = zero) }
  claim := claimM claims
  mul a b := (mul (show E from a) (show E from b) : E)
  add a b := (add (show E from a) (show E from b) : E)
  mulG a g := Spine.BinPcsVerify.mulG (show E from a) (GF2_64.ofNat g.toNat)
  ofG g := Dsig.Crypto.RingSwitchSubfield.ofLimb0 (GF2_64.ofNat g.toNat)
  mulY a := Spine.BinPcsVerify.mulY (show E from a)
  sq a := (mul (show E from a) (show E from a) : E)
  foldPair lo hi x y a b := Spine.BinPcsVerify.foldPair (show E from lo) (show E from hi)
    (GF2_64.ofNat x.toNat) (GF2_64.ofNat y.toNat) (show E from a) (show E from b)
  xorBits t base j n acc := xorBitsM t.ws base j 0 n acc
  pack t b k := packM t b k 0 64
  prod t ob zb n p := prodM t ob zb 0 n (show E from p)
  sqRun t zb n := sqRunM t zb 0 n t
  dot t bP wb n acc := dotM t bP wb 0 n (show E from acc)
  halve t src x n := halveM t src x 0 n t
  fcLayer t src twb hb n := fcLayerM t src twb hb 0 n t
  sqW t wb n := sqWM t wb 0 n t
  bfly t b half n := bflyM t b half 0 n t
  bit a k := if Dsig.Spine.extBit (show E from a) k.toNat then 1 else 0
  gmul a b := UInt64.ofNat (mul (GF2_64.ofNat a.toNat) (GF2_64.ofNat b.toNat)).val
  cpt i j := ((claims.getD i.toNat ([], zero)).1.getD j.toNat zero : E)
  cval i := ((claims.getD i.toNat ([], zero)).2 : E)
  ginv a := UInt64.ofNat (GF2_64.inv (GF2_64.ofNat a.toNat)).val
  leafGf t tree idx i n := { t with ds := t.ds ++ [hashLeafGf (suiteW words) tree.toNat idx.toNat
    (((pf.openings.getD tree.toNat default).base.drop i.toNat).take n.toNat)] }
  leafExt t tree idx b n := { t with ds := t.ds ++ [hashLeafExt (suiteW words) tree.toNat idx.toNat
    ((t.s.drop b.toNat).take n.toNat)] }
  node t tree lvl idx a b := { t with ds := t.ds ++ [hashNode (suiteW words) tree.toNat lvl.toNat idx.toNat
    (t.ds.getD a.toNat []) (t.ds.getD b.toNat [])] }
  iroot t i := { t with ds := t.ds ++ [pf.roots.getD i.toNat []] }
  sib t s j := { t with ds := t.ds ++ [(pf.openings.getD s.toNat default).sibs.getD j.toNat []] }
  lenD t := UInt64.ofNat t.ds.length
  assertDigEq t a b := { t with ok := t.ok && decide (t.ds.getD a.toNat [] = t.ds.getD b.toNat []) }
  digWord t h i := UInt64.ofNat (leNat (((t.ds.getD h.toNat []).drop (8 * i.toNat)).take 8))

/-! ## The row the statement names -/

/-- A row whose descriptor the code computes on exactly (`wordsOk_model`). -/
def rowOk (r : Row) : Bool :=
  decide (6 ≤ r.bitVars) && decide (r.bitVars ≤ 70) && decide (r.logInvRate ≤ 63)
    && decide (r.finalVars ≤ r.bitVars - 6) && decide (r.folds.length ≤ 64) && r.folds.all (· ≤ 16)
    && decide (r.folds.headD 0 ≤ r.bitVars - 6 + r.logInvRate)
    && decide (r.bitVars - 6 + r.logInvRate < 64) && decide (r.queries < 2 ^ 24)
    && decide (r.finalVars ≤ 16) && decide (r.powBits ≤ 63) && decide (1 ≤ r.folds.length)
    && decide (r.folds.sum = r.bitVars - 6 - r.finalVars) && decide (1 ≤ r.logInvRate)

structure RowOk (r : Row) : Prop where
  bv6 : 6 ≤ r.bitVars
  bv70 : r.bitVars ≤ 70
  lir : r.logInvRate ≤ 63
  fv : r.finalVars ≤ r.bitVars - 6
  nst : r.folds.length ≤ 64
  folds : ∀ k ∈ r.folds, k ≤ 16
  f0 : r.folds.headD 0 ≤ r.bitVars - 6 + r.logInvRate
  bits : r.bitVars - 6 + r.logInvRate - r.folds.headD 0 < 64
  q : r.queries < 2 ^ 24
  fv16 : r.finalVars ≤ 16
  pow : r.powBits ≤ 63
  nst1 : 1 ≤ r.folds.length
  sum : r.folds.sum = r.bitVars - 6 - r.finalVars
  d0 : r.bitVars - 6 + r.logInvRate < 64
  /-- At least one coset: the final codeword is longer than the final polynomial. -/
  lir1 : 1 ≤ r.logInvRate

theorem RowOk.of {r : Row} (h : rowOk r = true) : RowOk r := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun k hk => by simpa using h6 k hk, h7, by omega, h9, h10, h11, h12, h13, h8, h14⟩

/-- Every row a descriptor may name has `rowOk`. -/
theorem descriptorRows_rowOk : descriptorRows.all rowOk = true := by decide +kernel

section words

variable (ms : MerkleSuite) (r : Row) (Xw : List Nat)

/-! The descriptor's words, read in a statement that starts with them (`Xw` the words after the
descriptor: none, or a claim on the committed words). -/

theorem descriptorWords_length : (descriptorWords ms r).length = 10 + r.folds.length := by
  simp [descriptorWords]; omega

theorem dw_1 : (descriptorWords ms r ++ Xw).getD 1 0 = r.bitVars := rfl
theorem dw_2 : (descriptorWords ms r ++ Xw).getD 2 0 = r.logInvRate := rfl
theorem dw_3 : (descriptorWords ms r ++ Xw).getD 3 0 = r.queries := rfl
theorem dw_5 : (descriptorWords ms r ++ Xw).getD 5 0 = r.powBits := rfl
theorem dw_6 : (descriptorWords ms r ++ Xw).getD 6 0 = r.finalVars := rfl
theorem dw_7 : (descriptorWords ms r ++ Xw).getD 7 0 = 2 * ms.keccakBit + 4 * widthCode ms.db := rfl
theorem dw_9 : (descriptorWords ms r ++ Xw).getD 9 0 = r.folds.length := rfl

theorem dw_fold (j : Nat) (hj : j < r.folds.length) : (descriptorWords ms r ++ Xw).getD (10 + j) 0 = r.folds.getD j 0 := by
  rw [show 10 + j = j + 10 by omega]
  show (r.folds ++ Xw).getD j 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- Word `10 + nStages + k` is the `k`-th word after the descriptor. -/
theorem dw_after (k : Nat) : (descriptorWords ms r ++ Xw).getD (10 + r.folds.length + k) 0 = Xw.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [descriptorWords_length]; omega), descriptorWords_length]
  congr 2; omega

end words

variable [Permutation]

/-- The statement's word `i` at the model, as a `UInt64`. -/
theorem rd_model (words : List Nat) (pf : Proof) (claims : List (List E × E)) (i : UInt64) :
    rd (V words pf claims) i = UInt64.ofNat (words.getD i.toNat 0) := rfl

omit [Permutation] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

section row

variable (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat} (hr : RowOk r)
include hr

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

theorem bitVars_model : (bitVars W).toNat = r.bitVars := by
  show (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 1 0)).toNat = _
  rw [dw_1]; exact toNat_ofNat_lt (by have := hr.bv70; omega)

theorem logInvRate_model : (logInvRate W).toNat = r.logInvRate := by
  show (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 2 0)).toNat = _
  rw [dw_2]; exact toNat_ofNat_lt (by have := hr.lir; omega)

theorem queries_model : (queries W).toNat = r.queries := by
  show (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 3 0)).toNat = _
  rw [dw_3]; exact toNat_ofNat_lt (by have := hr.q; omega)

theorem finalVars_model : (finalVars W).toNat = r.finalVars := by
  show (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 6 0)).toNat = _
  rw [dw_6]; exact toNat_ofNat_lt (by have := hr.fv; have := hr.bv70; omega)

theorem powBits_model : (powBits W).toNat = r.powBits := by
  show (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 5 0)).toNat = _
  rw [dw_5]; exact toNat_ofNat_lt (by have := hr.pow; omega)

theorem nStages_model : (nStages W).toNat = r.folds.length := by
  show (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 9 0)).toNat = _
  rw [dw_9]; exact toNat_ofNat_lt (by have := hr.nst; omega)

theorem fold_model (j : UInt64) (hj : j.toNat < r.folds.length) : (fold W j).toNat = r.folds.getD j.toNat 0 := by
  have h10 : (10 + j).toNat = 10 + j.toNat := by rw [UInt64.toNat_add]; simp; have := hr.nst; omega
  rw [fold, rd_model, h10, dw_fold _ _ _ _ hj]
  apply toNat_ofNat_lt
  have : r.folds.getD j.toNat 0 ≤ 16 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : r.folds[j.toNat]? with
    | none => simp
    | some k => simpa using hr.folds k (List.mem_of_getElem? h)
  omega

theorem wordVars_model : (BinPcsC.wordVars W).toNat = r.bitVars - 6 := by
  have h := bitVars_model (Xw := Xw) ms r pf claims hr
  rw [BinPcsC.wordVars, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h]; simpa using hr.bv6)), h]
  rfl

theorem totalFolds_model : (BinPcsC.totalFolds W).toNat = r.wordVars - r.finalVars := by
  have h := wordVars_model (Xw := Xw) ms r pf claims hr
  have h' := finalVars_model (Xw := Xw) ms r pf claims hr
  rw [BinPcsC.totalFolds, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h, h']; exact hr.fv)), h, h']
  rfl

theorem d0_model : (BinPcsC.d0 W).toNat = r.bitVars - 6 + r.logInvRate := by
  rw [BinPcsC.d0, UInt64.toNat_add, wordVars_model ms r pf claims hr, logInvRate_model ms r pf claims hr]
  have := hr.bv70; have := hr.lir
  exact Nat.mod_eq_of_lt (by omega)

theorem queryBits_model : (queryBits W).toNat = d0 r - r.folds.headD 0 := by
  have h0 := fold_model (Xw := Xw) ms r pf claims hr 0 (by have := hr.nst1; simp; omega)
  have hd := d0_model (Xw := Xw) ms r pf claims hr
  have hf : r.folds.getD (0 : UInt64).toNat 0 = r.folds.headD 0 := by cases r.folds <;> rfl
  rw [hf] at h0
  rw [queryBits, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h0, hd]; exact hr.f0)), h0, hd]
  rfl

end row

omit [Permutation] in
/-- The suite the statement's word 7 names is the suite. -/
theorem suiteW_descriptorWords (ms : MerkleSuite) (r : Row) (Xw : List Nat) (hdb : ms.db ∈ digestWidths) :
    suiteW (descriptorWords ms r ++ Xw) = ms := by
  simp only [digestWidths, List.mem_cons, List.not_mem_nil, or_false] at hdb
  unfold suiteW
  rw [dw_7]
  cases ms with
  | turboShake db => rcases hdb with h | h | h <;> simp only [MerkleSuite.db] at h <;> subst h <;> decide
  | keccak db => rcases hdb with h | h | h <;> simp only [MerkleSuite.db] at h <;> subst h <;> decide

/-- The digest width the suite word names is the suite's. -/
theorem widthOf_model (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) (Xw : List Nat)
    (hdb : ms.db ∈ digestWidths) : (digestBytes (V (descriptorWords ms r ++ Xw) pf claims)).toNat = ms.db := by
  unfold digestBytes widthOf
  rw [rd_model]
  show (if (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 7 0) >>> 2 == 1) = true then (32 : UInt64) else
    if (UInt64.ofNat ((descriptorWords ms r ++ Xw).getD 7 0) >>> 2 == 2) = true then 40 else 48).toNat = ms.db
  rw [dw_7]
  simp only [digestWidths, List.mem_cons, List.not_mem_nil, or_false] at hdb
  cases ms with
  | turboShake db => rcases hdb with h | h | h <;> simp only [MerkleSuite.db] at h <;> subst h <;> decide
  | keccak db => rcases hdb with h | h | h <;> simp only [MerkleSuite.db] at h <;> subst h <;> decide

end Dsig.Verifier.BinPcsCModel
