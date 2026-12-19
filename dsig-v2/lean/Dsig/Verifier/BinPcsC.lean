/-! # The `BinPcs` opening's verifier, as scalar code

`Dsig.Spine.BinPcsVerify` (the binary-field polynomial commitment's verifier, `verify_inner` of
`crates/dsig-binfield/src/pcs.rs`) written so that `lean -c` turns it into C that needs no Lean
runtime, in the form of `Dsig.Verifier.WiringC`: every value is a `UInt64`, every loop a direct
recursion, `GF(2^320)` elements are handles that the operations of `Ops` combine, and every effect
(the scratch lists, the transcript, the checks) goes through a token each operation takes and
returns. `dsig-binfield` compiles this module with `lean-c-link` (its `build.rs`) and supplies the
operations (`bp_*`, `src/lean_arena.rs`); `Dsig.Verifier.BinPcsCModel` is the instance whose
operations are the model's own (`BinPcsVerify.Transcript` over any `Permutation`, the proof a
`BinPcsVerify.Proof`), and `Dsig.Verifier.BinPcsCCoins` proves what the code computes there.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own).

## What is compiled so far

* The statement's binding (`bind_statement`): a bare opening's statement absorbed (`bindBare`),
  or the transcript aligned for an opening inside a proof (`bindC`, by the binding word).
* The transcript's replay after the binding (`BinPcsVerify.coinsFrom`): `coinsAfter`.
* The checks before the query phase: the claims and the proof's lengths (`claimsOk`, `shapeOk`),
  the ring-switching column checks (`colsC`, `colsOk`), the sum-check's last claim (`sumcheckC`,
  `sumcheckOk`: `claimGo` from `sigmaOf`, against `finalEvalOf` times `wEvalOf`, with
  `RingFrobCoeffs` built from `powersAlpha`, the trace-dual basis `dualW` and `dualYw` written
  here as Lean literals), and the grinding checks (`powOk`): `algebra`, exported as
  `bp_algebra`.
* The query phase, in this module over the same operations, so far: the twiddle table of
  `Subspaces::coset(d0, wordVars + 1)` (`twTable`, on the word list, `BinPcsVerify.twBases`),
  `Subspaces::twiddle` and `point` read from it (`twiddleC`, `pointC`), the drawn stage-`0`
  fiber indices sorted without repeats (`msortGo`, `dedupGo`: `dedupSorted` of `mergeSort`), the Merkle
  check of a stage's opening (`merkleStage`: `climbGo`, `climbAllC`, `rootCheck`), and every
  stage's opened fibers rebuilt, checked and folded (`queryStages`: stage `0`'s base symbols,
  then per later stage its fiber indices `nextQGo`, its symbols `fillGo`, its Merkle check
  against its inner root, the folds `foldsGo` / `foldFiberC`), and the final codeword at the
  last stage's positions: with many positions the codeword whole (`final_codeword`: `fcFill`,
  `fcLayers`) read at them, else the point form of `final_codeword_at` at each (`finalGo`), the
  choice `final_evaluator`'s (`fcWhole`).
* All of it in order: `verifyBoundC`; with a claim on the committed words after the descriptor,
  `verifyBoundWC` (`wcOk`, `sumcheckWC`); the one entry `verifyBoundAll` chooses between them by
  the statement, exported as `bp_verify_bound`.

Values the code computes and reads back later are pushed on the scratch list; a computation
that pushes returns the token, its value pushed last.

## The operations

* `zero`, `one`: handles of the field's constants.
* `word i`: word `i` of the statement, zero past it. The statement is the parameters' descriptor,
  `BinPcsVerify.descriptorWords ms r` (`BinPcsParams::descriptor_words`):

  | word | |
  |---|---|
  | 0 | the descriptor's version |
  | 1, 2, 3 | `bitVars`, `logInvRate`, `queries` |
  | 4, 5, 6 | the target's tag, `powBits`, `finalVars` |
  | 7 | the Merkle suite: `2` for Keccak trees, plus `4` times the width's code (`0` at 48 bytes, `1` at 32, `2` at 40) |
  | 8, 9 | `2^d0`, the number of stages |
  | `10 + j` | stage `j`'s number of folds |
  | `10 + nStages` | the binding (`bindW`): `0` an opening inside a proof, `1` a bare opening |
  | `11 + nStages` on | `0`, or a claim on the committed words (`wcBase`) |

* `pext k i`: a `GF(2^320)` value the proof sends, as a handle: `k = 0` the lanes (claim `i / 64`,
  lane `i % 64`), `k = 1` the sum-check's rounds (round `i / 2`, `c0` at even `i`, `c2` at odd),
  `k = 2` the fold terms (`e0`, `e1` likewise), `k = 3` the final polynomial's coefficient `i`,
  `k = 4` opening `0`'s base symbol `i` as an element (`from_gf64`), `k = 4 + s` (`s ≥ 1`) opening
  `s`'s extension symbol `i`; zero past what the proof sends.
* `pword k i`: a word the proof sends: `k = 0` its lengths (`i` = `0` lanes, `1` sum-check rounds,
  `2` fold terms, `3` inner roots, `4` final coefficients, `5` openings, `6` canopies), `k = 1` the
  grinding nonce, `k = 2` word `i % 8` (little-endian) of inner root `i / 8`; zero past them.
* `push`, `get`, `len`: the scratch list of handles (only grows; `get t i` is entry `i` for
  `i < len t`). `pushW`, `getW`, `lenW`: the scratch list of words, the same way; `xorBits t b j n
  acc` is `acc` xor the words `b + i` for the set bits `i < n` of `j` (`Subspaces::twiddle`'s sum).
* `align`, `absorbWord t w`, `absorbExt t h` (its five limbs, `c₀` first), `drawExt t` (five drawn
  words as an element, pushed on the scratch list), `drawWord t` (one drawn word, read back with
  `drawn`): `BinTranscript`'s `align`, `absorb_word`, `absorb_ext`, `challenge_ext`, `draw_word`.
* `digWord t h i`: word `i` (little-endian) of the digest `h` of the digest list, zero past it
  (the commitment root's words, which a bare opening absorbs).
* `assertZero t h`: the evaluation is refused unless `h` is zero; the token unchanged.
* `claim k i`: the claims the opening is checked against: `k = 0` their number, `k = 1` the
  number of coordinates of claim `i`'s point; zero past them. `cpt i j`, `cval i`: claim `i`'s
  coordinate `j` and value as handles, zero past them.
* `mul`, `add`: the field `GF(2^320)`; `mulG h g` its product with the `GF(2^64)` word `g`
  (`BinExt::mul_gf64`), `ofG g` the word as an element (`from_gf64`), `mulY h` the product with
  `Y` (`mul_y`), `sq h` the square (`square`, the product `mul h h`), `foldPair lo hi x y a b`
  the fold of a pair `lo + (x + a + b y)(lo + hi)` at the words `x`, `y` (`pcs::fold_pair`); over
  scratch entries, `pack t b k` the word whose bit `u` is bit `k` of entry `b + u` (`u < 64`),
  `prod t o z n p` the product `p (o_0 + z_0) ⋯ (o_(n-1) + z_(n-1))` of entries `o + j`, `z + j`,
  `sqRun t z n` the squares of entries `z, …, z + n - 1` pushed, `dot t p w n acc` the sum
  `acc + Σ_(u < n) e_(p + u) w_(w + u)` of entries times words (`mul_g`), `halve t s x n` the
  entries `e_(s + 2i) + e_(s + 2i + 1) x` (`i < n`) pushed, `fcLayer t s w hb n` the `n` pairs of a
  layer of `final_codeword` (`fcLayerM`) pushed, `bfly t b h n` the `n` entries of `butterfly h` of
  the block at `b` pushed; over words, `sqW t w n` the squares of words `w, …, w + n - 1` in
  `GF(2^64)` pushed; `bit h k` bit `k` of `h` (`BinExt::bit`, zero from `k = 320`); `gmul a b` the
  product of two words in `GF(2^64)`, `ginv a` the inverse of `a` (`GF2_64::inverse`, zero at
  zero).

The token is `len t + 2^32 lenW t` in the compiled instance, so the two lengths are read off it.
-/

namespace Dsig.Verifier.BinPcsC

set_option autoImplicit false

@[extern "bp_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "bp_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "bp_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "bp_pext", never_extract] opaque cPext : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_pword", never_extract] opaque cPword : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_push_w", never_extract] opaque cPushW : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_get_w", never_extract] opaque cGetW : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_align", never_extract] opaque cAlign : UInt64 → UInt64 → UInt64
@[extern "bp_absorb_word", never_extract] opaque cAbsorbWord : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_absorb_ext", never_extract] opaque cAbsorbExt : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_draw_ext", never_extract] opaque cDrawExt : UInt64 → UInt64 → UInt64
@[extern "bp_draw_word", never_extract] opaque cDrawWord : UInt64 → UInt64 → UInt64
@[extern "bp_drawn", never_extract] opaque cDrawn : UInt64 → UInt64 → UInt64
@[extern "bp_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_claim", never_extract] opaque cClaim : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_mul_g", never_extract] opaque cMulG : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_of_g", never_extract] opaque cOfG : UInt64 → UInt64 → UInt64
@[extern "bp_mul_y", never_extract] opaque cMulY : UInt64 → UInt64 → UInt64
@[extern "bp_sq", never_extract] opaque cSq : UInt64 → UInt64 → UInt64
@[extern "bp_fold_pair", never_extract] opaque cFoldPair : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_xor_bits", never_extract] opaque cXorBits : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_pack", never_extract] opaque cPack : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_prod", never_extract] opaque cProd : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_sq_run", never_extract] opaque cSqRun : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_dot", never_extract] opaque cDot : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_halve", never_extract] opaque cHalve : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_fc_layer", never_extract] opaque cFcLayer : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_sq_w", never_extract] opaque cSqW : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_bfly", never_extract] opaque cBfly : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_bit", never_extract] opaque cBit : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_gmul", never_extract] opaque cGmul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_cpt", never_extract] opaque cCpt : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_cval", never_extract] opaque cCval : UInt64 → UInt64 → UInt64
@[extern "bp_ginv", never_extract] opaque cGinv : UInt64 → UInt64 → UInt64
@[extern "bp_leaf_gf", never_extract] opaque cLeafGf : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_leaf_ext", never_extract] opaque cLeafExt : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_node", never_extract] opaque cNode : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_iroot", never_extract] opaque cIroot : UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_sib", never_extract] opaque cSib : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_len_d", never_extract] opaque cLenD : UInt64 → UInt64 → UInt64
@[extern "bp_assert_dig_eq", never_extract] opaque cAssertDigEq : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bp_dig_word", never_extract] opaque cDigWord : UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the code is written over: handles `H`, tokens `T`. -/
class Ops (H : Type) (T : outParam Type) where
  zero : H
  one : H
  word : UInt64 → UInt64
  pext : UInt64 → UInt64 → H
  pword : UInt64 → UInt64 → UInt64
  push : T → H → T
  get : T → UInt64 → H
  len : T → UInt64
  pushW : T → UInt64 → T
  getW : T → UInt64 → UInt64
  lenW : T → UInt64
  align : T → T
  absorbWord : T → UInt64 → T
  absorbExt : T → H → T
  drawExt : T → T
  drawWord : T → T
  drawn : T → UInt64
  assertZero : T → H → T
  claim : UInt64 → UInt64 → UInt64
  mul : H → H → H
  add : H → H → H
  mulG : H → UInt64 → H
  ofG : UInt64 → H
  mulY : H → H
  sq : H → H
  foldPair : H → H → UInt64 → UInt64 → H → H → H
  xorBits : T → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  pack : T → UInt64 → UInt64 → UInt64
  prod : T → UInt64 → UInt64 → UInt64 → H → H
  sqRun : T → UInt64 → UInt64 → T
  dot : T → UInt64 → UInt64 → UInt64 → H → H
  halve : T → UInt64 → UInt64 → UInt64 → T
  fcLayer : T → UInt64 → UInt64 → UInt64 → UInt64 → T
  sqW : T → UInt64 → UInt64 → T
  bfly : T → UInt64 → UInt64 → UInt64 → T
  bit : H → UInt64 → UInt64
  gmul : UInt64 → UInt64 → UInt64
  cpt : UInt64 → UInt64 → H
  cval : UInt64 → H
  ginv : UInt64 → UInt64
  leafGf : T → UInt64 → UInt64 → UInt64 → UInt64 → T
  leafExt : T → UInt64 → UInt64 → UInt64 → UInt64 → T
  node : T → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → T
  iroot : T → UInt64 → T
  sib : T → UInt64 → UInt64 → T
  lenD : T → UInt64
  assertDigEq : T → UInt64 → UInt64 → T
  digWord : T → UInt64 → UInt64 → UInt64

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A token of that evaluation: the two scratch lists' lengths. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) where
  zero := cZero cx
  one := cOne cx
  word := cWord cx
  pext := cPext cx
  pword := cPword cx
  push := cPush cx
  get := cGet cx
  len := fun (t : UInt64) => t &&& 0xffffffff
  pushW := cPushW cx
  getW := cGetW cx
  lenW := fun (t : UInt64) => t >>> 32
  align := cAlign cx
  absorbWord := cAbsorbWord cx
  absorbExt := cAbsorbExt cx
  drawExt := cDrawExt cx
  drawWord := cDrawWord cx
  drawn := cDrawn cx
  assertZero := cAssertZero cx
  claim := cClaim cx
  mul := cMul cx
  add := cAdd cx
  mulG := cMulG cx
  ofG := cOfG cx
  mulY := cMulY cx
  sq := cSq cx
  foldPair := cFoldPair cx
  xorBits := cXorBits cx
  pack := cPack cx
  prod := cProd cx
  sqRun := cSqRun cx
  dot := cDot cx
  halve := cHalve cx
  fcLayer := cFcLayer cx
  sqW := cSqW cx
  bfly := cBfly cx
  bit := cBit cx
  gmul := cGmul cx
  cpt := cCpt cx
  cval := cCval cx
  ginv := cGinv cx
  leafGf := cLeafGf cx
  leafExt := cLeafExt cx
  node := cNode cx
  iroot := cIroot cx
  sib := cSib cx
  lenD := cLenD cx
  assertDigEq := cAssertDigEq cx
  digWord := cDigWord cx

theorem pred_lt {j : UInt64} (h : 0 < j) : (j - 1).toNat < j.toNat := by
  have h' : 0 < j.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

theorem sub_two_lt {n : UInt64} (h : 1 < n) : (n - 2).toNat < n.toNat := by
  have h' : 1 < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- Every `i` from `i` below `n` has `p i`. -/
@[specialize] def allFrom (n : UInt64) (p : UInt64 → Bool) (i : UInt64) : Bool :=
  if h : i < n then (if p i then allFrom n p (i + 1) else false) else true
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-! ## The parameters -/

/-- Word `i` of the statement. -/
@[inline] def rd (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := Ops.word H i

@[inline] def bitVars (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 1
@[inline] def logInvRate (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 2
@[inline] def queries (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 3
@[inline] def powBits (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 5
@[inline] def finalVars (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 6
@[inline] def nStages (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 9
/-- Stage `j`'s number of folds. -/
@[inline] def fold (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 := rd H (10 + j)
@[inline] def wordVars (H : Type) {T : Type} [Ops H T] : UInt64 := bitVars H - 6
@[inline] def totalFolds (H : Type) {T : Type} [Ops H T] : UInt64 := wordVars H - finalVars H
@[inline] def d0 (H : Type) {T : Type} [Ops H T] : UInt64 := wordVars H + logInvRate H

/-- The digest width in bytes the suite word `w` names (`DigestWidth::code`'s inverse). -/
@[inline] def widthOf (w : UInt64) : UInt64 :=
  let c := w >>> 2
  if c == 1 then 32 else if c == 2 then 40 else 48

@[inline] def digestBytes (H : Type) {T : Type} [Ops H T] : UInt64 := widthOf (rd H 7)

/-- The bits of a stage-`0` fiber index: `d0 - folds[0]`. -/
@[inline] def queryBits (H : Type) {T : Type} [Ops H T] : UInt64 := d0 H - fold H 0

/-- `acc` plus the folds of stages `j, …, j + n - 1`. -/
def sumFolds (H : Type) {T : Type} [Ops H T] (j n acc : UInt64) : UInt64 :=
  if h : 0 < n then sumFolds H (j + 1) (n - 1) (acc + fold H j) else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- The statement is a parameter set the code computes on exactly: `6 ≤ bitVars ≤ 70`, the rate
and every count small, `finalVars ≤ wordVars` and `finalVars ≤ 16`, `powBits ≤ 63`, one to 64
stages of at most 16 folds each that together fold `wordVars - finalVars` variables, a
stage-`0` domain of fewer than `2^64` points (`d0 < 64`, so every position and fiber index is a
word), fewer than `2^24` queries. -/
def wordsOk (H : Type) {T : Type} [Ops H T] : Bool :=
  6 ≤ bitVars H && bitVars H ≤ 70 && logInvRate H ≤ 63 && finalVars H ≤ wordVars H
    && finalVars H ≤ 16 && powBits H ≤ 63 && 1 ≤ nStages H
    && nStages H ≤ 64 && allFrom (nStages H) (fun j => fold H j ≤ 16) 0
    && sumFolds H 0 (nStages H) 0 == totalFolds H
    && fold H 0 ≤ d0 H && d0 H < 64 && queries H < 0x1000000

section ops

variable {H T : Type} [Ops H T]

/-! ## The transcript's coins (`BinPcsVerify.coinsFrom`) -/

/-- Absorb the proof's values `pext k i, …, pext k (i + n - 1)`. -/
def absorbExts (k : UInt64) (i n : UInt64) (t : T) : T :=
  if h : 0 < n then absorbExts k (i + 1) (n - 1) (Ops.absorbExt t (Ops.pext (H := H) k i)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Absorb the lanes of claims `i, …, i + n - 1`, 64 each. -/
def absorbLanes (i n : UInt64) (t : T) : T :=
  if h : 0 < n then absorbLanes (i + 1) (n - 1) (absorbExts (H := H) 0 (64 * i) 64 t) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Absorb inner root `s` as its `db / 8` words (`absorb_digest_at`), from word `w`. -/
def absorbRoot (s : UInt64) (w n : UInt64) (t : T) : T :=
  if h : 0 < n then absorbRoot s (w + 1) (n - 1) (Ops.absorbWord (H := H) t (Ops.pword (H := H) 2 (8 * s + w)))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `n` fold rounds from round `i` (`fold_challenge`): absorb `c0, c2, e0, e1`, draw `alpha` and
`beta`, both pushed. -/
def foldRounds (i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let t := Ops.absorbExt t (Ops.pext (H := H) 1 (2 * i))
    let t := Ops.absorbExt t (Ops.pext (H := H) 1 (2 * i + 1))
    let t := Ops.absorbExt t (Ops.pext (H := H) 2 (2 * i))
    let t := Ops.absorbExt t (Ops.pext (H := H) 2 (2 * i + 1))
    foldRounds (i + 1) (n - 1) (Ops.drawExt (H := H) (Ops.drawExt (H := H) t))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `n` tail rounds from round `i` (`sumcheck_challenge`): absorb `c0, c2`, draw `r`; pushed as
the pair `(r, 0)`. -/
def tailRounds (i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let t := Ops.absorbExt t (Ops.pext (H := H) 1 (2 * i))
    let t := Ops.absorbExt t (Ops.pext (H := H) 1 (2 * i + 1))
    tailRounds (i + 1) (n - 1) (Ops.push (Ops.drawExt (H := H) t) (Ops.zero : H))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- The stages from `j` on, their rounds from round `i`: each stage's fold rounds, then its inner
root unless it is the last. -/
def stages (j i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let k := fold H j
    let t := foldRounds (H := H) i k t
    let t := if 1 < n then absorbRoot (H := H) j 0 (digestBytes H >>> 3) t else t
    stages (j + 1) (i + k) (n - 1) t
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `n` stage-`0` fiber indices of `bits` bits (`challenge_index`), pushed on the word list. -/
def sampleQueries (bits n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let t := Ops.drawWord (H := H) t
    let q : UInt64 := if bits == 0 then 0 else Ops.drawn (H := H) t % (1 <<< bits)
    sampleQueries bits (n - 1) (Ops.pushW (H := H) t q)
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The coins of an opening, from a transcript that has bound its statement**
(`BinPcsVerify.coinsFrom`): absorb the lanes, draw `eta` and `alpha`, the fold rounds stage by
stage with the inner roots between them, absorb the final polynomial, the tail rounds, absorb the
grinding nonce and draw the grinding word, then the query indices. Pushed: `eta`, `alpha`, every
round's pair (a tail round's as `(r, 0)`); on the word list the grinding word, then the indices in
the order drawn. -/
def coinsAfter (t : T) : T :=
  let t := absorbLanes (H := H) 0 (Ops.pword (H := H) 0 0) t
  let t := Ops.drawExt (H := H) (Ops.drawExt (H := H) t)
  let t := stages (H := H) 0 0 (nStages H) t
  let t := absorbExts (H := H) 3 0 (Ops.pword (H := H) 0 4) t
  let t := tailRounds (H := H) (totalFolds H) (finalVars H) t
  let t := Ops.drawWord (H := H) (Ops.absorbWord (H := H) t (Ops.pword (H := H) 1 0))
  let t := Ops.pushW (H := H) t (Ops.drawn (H := H) t)
  sampleQueries (H := H) (queryBits H) (queries H) t

/-- Both scratch lists are shorter than `2^30`: with the statement's counts bounded (`wordsOk`)
no phase pushes either past `2^31`, so the compiled token `len t + 2^32 lenW t` never carries. -/
@[inline] def room (t : T) : Bool := Ops.len (H := H) t < 0x40000000 && Ops.lenW (H := H) t < 0x40000000

/-! ## The statement's binding (`bind_statement`) -/

/-- Word `10 + nStages`: the binding, `0` for an opening inside a proof, `1` for a bare one. -/
@[inline] def bindW (H : Type) {T : Type} [Ops H T] : UInt64 := rd H (10 + nStages H)

/-- Word `wcBase`: `0`, or one more than the word claim's number of terms. -/
@[inline] def wcBase (H : Type) {T : Type} [Ops H T] : UInt64 := 11 + nStages H

/-- Whether the statement carries a word claim. -/
@[inline] def wcPresent (H : Type) {T : Type} [Ops H T] : Bool := rd H (wcBase H) != 0

/-- The word claim's number of terms. -/
@[inline] def wcTerms (H : Type) {T : Type} [Ops H T] : UInt64 := rd H (wcBase H) - 1

/-- Absorb the statement's words `i, …, i + n - 1`. -/
def absorbStmt (i n : UInt64) (t : T) : T :=
  if h : 0 < n then absorbStmt (i + 1) (n - 1) (Ops.absorbWord (H := H) t (Ops.word H i)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Absorb coordinates `j, …, j + n - 1` of claim `i`'s point. -/
def absorbPt (i j n : UInt64) (t : T) : T :=
  if h : 0 < n then absorbPt i (j + 1) (n - 1) (Ops.absorbExt t (Ops.cpt (H := H) i j)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Absorb claims `i, …, i + n - 1`: each one's point, then its value. -/
def absorbClaims (i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    absorbClaims (i + 1) (n - 1) (Ops.absorbExt (absorbPt (H := H) i 0 (Ops.claim H 1 i) t) (Ops.cval (H := H) i))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Absorb words `i, …, i + n - 1` of the digest `rh`. -/
def absorbDig (rh i n : UInt64) (t : T) : T :=
  if h : 0 < n then absorbDig rh (i + 1) (n - 1) (Ops.absorbWord (H := H) t (Ops.digWord (H := H) t rh i)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **A bare opening's statement** (`bind_pcs_statement`, `BinPcsVerify.bindStatementWith`): the
descriptor's words, the number of claims, each claim's point and value, with a word claim its
number of terms then its terms' and value's words (`6 n + 5` statement words), then the commitment
root, the digest `rh`, as its `digestBytes / 8` words. -/
def bindBare (rh : UInt64) (t : T) : T :=
  let t := absorbStmt (H := H) 0 (10 + nStages H) t
  let K := Ops.claim H 0 0
  let t := absorbClaims (H := H) 0 K (Ops.absorbWord (H := H) t K)
  let t := if wcPresent H then
      absorbStmt (H := H) (wcBase H + 1) (6 * wcTerms H + 5) (Ops.absorbWord (H := H) t (wcTerms H))
    else t
  absorbDig (H := H) rh 0 (digestBytes H >>> 3) t

/-- **The statement's binding** (`bind_statement`): with binding word `1` the bare opening's
statement absorbed (`bindBare`), else the transcript aligned (`BinPcsVerify.bindBound`, an opening
inside a proof). Nothing is pushed. -/
def bindC (rh : UInt64) (t : T) : T :=
  if bindW H == 1 then bindBare (H := H) rh t else Ops.align (H := H) t

/-- The binding and the coins (`bindC`, `coinsAfter`) on a statement the code takes (`wordsOk`)
and a token with `room`; else the evaluation is refused. -/
def coinsChecked (rh : UInt64) (t : T) : T :=
  if wordsOk H && room (H := H) t then coinsAfter (H := H) (bindC (H := H) rh t) else Ops.assertZero t (Ops.one : H)

/-! ## The checks before and after the coins -/

/-- `BinPcsVerify.claimsBad` negated: one to 1,024 claims, each at a point of `bitVars`
coordinates. -/
def claimsOk (H : Type) {T : Type} [Ops H T] : Bool :=
  let K := Ops.claim H 0 0
  1 ≤ K && K ≤ 1024 && allFrom K (fun i => Ops.claim H 1 i == bitVars H) 0

/-- `BinPcsVerify.shapeBad` negated: the proof's lengths are the row's (a lane list per claim, a
sum-check round per word variable, a fold term per fold, an inner root per stage but the last,
`2^finalVars + 1` final coefficients, an opening per stage). -/
def shapeOk (H : Type) {T : Type} [Ops H T] : Bool :=
  Ops.pword H 0 0 == Ops.claim H 0 0 && Ops.pword H 0 1 == wordVars H
    && Ops.pword H 0 3 == nStages H - 1 && Ops.pword H 0 2 == totalFolds H
    && Ops.pword H 0 4 == (1 <<< finalVars H) + 1 && Ops.pword H 0 5 == nStages H

/-- The grinding checks on the grinding word `w`: no nonce without grinding, `w`'s low `powBits`
bits zero, and no canopies (the merged encoding). -/
def powOk (H : Type) {T : Type} [Ops H T] (w : UInt64) : Bool :=
  (powBits H != 0 || Ops.pword H 1 0 == 0) && w % (1 <<< powBits H) == 0 && Ops.pword H 0 6 == 0

/-! ## The column checks (`BinPcsVerify.colsOk`) -/

/-- `mle [z_lvl, …, z_5] (bs ↦ lane (off + stride · bitsNat bs))` for claim `i`'s point `z` and
its lanes: the first coordinate left selects the lane index's lowest bit left
(`laneDot (z.take 6) (laneEvalsOf pf i)` at `lvl = off = 0`, `stride = 1`). -/
def laneMle (i lvl off stride : UInt64) : H :=
  if h : lvl < 6 then
    let m0 := laneMle i (lvl + 1) off (2 * stride)
    let m1 := laneMle i (lvl + 1) (off + stride) (2 * stride)
    Ops.add m0 (Ops.mul (Ops.cpt (H := H) i lvl) (Ops.add m1 m0))
  else Ops.pext (H := H) 0 (64 * i + off)
termination_by (6 - lvl).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- The column checks of claims `i, …, i + n - 1`: claim `i`'s lanes against its value. -/
def colsGo (i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    colsGo (i + 1) (n - 1) (Ops.assertZero t (Ops.add (laneMle (H := H) i 0 0 1) (Ops.cval (H := H) i)))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The ring-switching column checks** (`BinPcsVerify.colsOk`): for every claim,
`sum_u eq(z_lo, u) s_u` is its value. -/
def colsC (t : T) : T := colsGo (H := H) 0 (Ops.claim H 0 0) t

/-! ## The sum-check's last claim (`BinPcsVerify.sumcheckOk`) -/

/-- `rlc eta` of lane `u` of claims `i, …, i + n - 1`: `lane(i, u) + eta (…)`. -/
def combGo (eta : H) (u i n : UInt64) : H :=
  if h : 0 < n then Ops.add (Ops.pext (H := H) 0 (64 * i + u)) (Ops.mul eta (combGo eta u (i + 1) (n - 1)))
  else Ops.zero
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push the combined lanes `u, …, u + n - 1` of the `K` claims. -/
def pushComb (eta : H) (K u n : UInt64) (t : T) : T :=
  if h : 0 < n then pushComb eta K (u + 1) (n - 1) (Ops.push t (combGo (H := H) eta u 0 K)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `sum_j alpha^j c_(k + j)` over `j < n`, `c_k` the `GF(2^64)` word of bit `k` of the 64
combined lanes at `b` (`ring_sigma`, as `sigma`'s Horner form). -/
def sigGo (t0 : T) (b : UInt64) (alpha : H) (k n : UInt64) : H :=
  if h : 0 < n then
    Ops.add (Ops.ofG (H := H) (Ops.pack (H := H) t0 b k)) (Ops.mul alpha (sigGo t0 b alpha (k + 1) (n - 1)))
  else Ops.zero
termination_by n.toNat
decreasing_by exact pred_lt h

/-- The sum-check's claim after rounds `i, …, i + n - 1` from `c` (`claimGo`): round `i` reads
its message `(c0, c2)` and the coins at `cb + 2 i`; the claim becomes
`q(a) = c0 + a (c + c2 + a c2)`, plus `b (e0 + a e1)` in a fold round (`i < tf`). -/
def claimLoop (t0 : T) (cb tf i n : UInt64) (c : H) : H :=
  if h : 0 < n then
    let a := Ops.get (H := H) t0 (cb + 2 * i)
    let c2 := Ops.pext (H := H) 1 (2 * i + 1)
    let q := Ops.add (Ops.pext (H := H) 1 (2 * i)) (Ops.mul a (Ops.add (Ops.add c c2) (Ops.mul a c2)))
    let c' := if i < tf then
        Ops.add q (Ops.mul (Ops.get (H := H) t0 (cb + 2 * i + 1))
          (Ops.add (Ops.pext (H := H) 2 (2 * i)) (Ops.mul a (Ops.pext (H := H) 2 (2 * i + 1)))))
      else q
    claimLoop t0 cb tf (i + 1) (n - 1) c'
  else c
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push the final polynomial's coefficients `i, …, i + n - 1`. -/
def pushFin (i n : UInt64) (t : T) : T :=
  if h : 0 < n then pushFin (i + 1) (n - 1) (Ops.push t (Ops.pext (H := H) 3 i)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `hcLayers n half` of the block of `N` entries at `b`, each layer pushed after the one before. -/
def hcGo (b N half n : UInt64) (t : T) : T :=
  if h : 0 < n then hcGo (b + N) N (2 * half) (n - 1) (Ops.bfly (H := H) t b half N) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- One step of `mleEval` at `r`: entries `j, …, j + n - 1` of the pairs of the block at `b`,
`v[2j] + r (v[2j + 1] + v[2j])`. -/
def mleLayer (t0 : T) (b : UInt64) (r : H) (j n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let x := Ops.get (H := H) t0 (b + 2 * j)
    mleLayer t0 b r (j + 1) (n - 1) (Ops.push t (Ops.add x (Ops.mul r (Ops.add (Ops.get (H := H) t0 (b + 2 * j + 1)) x))))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `mleEval` of the block of `N` entries at `b` (the last pushed) at the coins' first
coordinates `j, …, j + n - 1` (`rb + 2 j`); its value pushed last. -/
def mleGo (rb j n b N : UInt64) (t : T) : T :=
  if h : 0 < n then
    mleGo rb (j + 1) (n - 1) (b + N) (N / 2) (mleLayer (H := H) t b (Ops.get (H := H) t (rb + 2 * j)) 0 (N / 2) t)
  else Ops.push t (if N == 0 then Ops.zero else Ops.get (H := H) t b)
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `P_low~(r_tail)` (`finalEvalOf`): the final polynomial's `N = 2^fv` low coefficients, their
`hcTransform`, its `mleEval` at the `n` coordinates from `rb`; pushed last. -/
def finalEvalC (rb fv n : UInt64) (t : T) : T :=
  let N := (1 : UInt64) <<< fv
  let b := Ops.len (H := H) t
  let t := pushFin (H := H) 0 N t
  let t := hcGo (H := H) b N 1 fv t
  mleGo (H := H) rb 0 n (b + N * fv) N t

/-! ### `W~(r')` (`wEvalOf`, `RingFrobCoeffs`) -/

/-- Word `u` of `dualBasis` (`gf64::dual_basis`), `u < 64`. -/
def dualW (u : UInt64) : UInt64 :=
  if u == 0 then 0x2aaaaaaaaaaaaaa9
  else if u == 1 then 0xbffffffffffffff0
  else if u == 2 then 0x5ffffffffffffff8
  else if u == 3 then 0x555555555555555
  else if u == 4 then 0xa80000000000000e
  else if u == 5 then 0x5400000000000007
  else if u == 6 then 0xaa0000000000000e
  else if u == 7 then 0x5500000000000007
  else if u == 8 then 0xaa8000000000000e
  else if u == 9 then 0x5540000000000007
  else if u == 10 then 0xaaa000000000000e
  else if u == 11 then 0x5550000000000007
  else if u == 12 then 0xaaa800000000000e
  else if u == 13 then 0x5554000000000007
  else if u == 14 then 0xaaaa00000000000e
  else if u == 15 then 0x5555000000000007
  else if u == 16 then 0xaaaa80000000000e
  else if u == 17 then 0x5555400000000007
  else if u == 18 then 0xaaaaa0000000000e
  else if u == 19 then 0x5555500000000007
  else if u == 20 then 0xaaaaa8000000000e
  else if u == 21 then 0x5555540000000007
  else if u == 22 then 0xaaaaaa000000000e
  else if u == 23 then 0x5555550000000007
  else if u == 24 then 0xaaaaaa800000000e
  else if u == 25 then 0x5555554000000007
  else if u == 26 then 0xaaaaaaa00000000e
  else if u == 27 then 0x5555555000000007
  else if u == 28 then 0xaaaaaaa80000000e
  else if u == 29 then 0x5555555400000007
  else if u == 30 then 0xaaaaaaaa0000000e
  else if u == 31 then 0x5555555500000007
  else if u == 32 then 0xaaaaaaaa8000000e
  else if u == 33 then 0x5555555540000007
  else if u == 34 then 0xaaaaaaaaa000000e
  else if u == 35 then 0x5555555550000007
  else if u == 36 then 0xaaaaaaaaa800000e
  else if u == 37 then 0x5555555554000007
  else if u == 38 then 0xaaaaaaaaaa00000e
  else if u == 39 then 0x5555555555000007
  else if u == 40 then 0xaaaaaaaaaa80000e
  else if u == 41 then 0x5555555555400007
  else if u == 42 then 0xaaaaaaaaaaa0000e
  else if u == 43 then 0x5555555555500007
  else if u == 44 then 0xaaaaaaaaaaa8000e
  else if u == 45 then 0x5555555555540007
  else if u == 46 then 0xaaaaaaaaaaaa000e
  else if u == 47 then 0x5555555555550007
  else if u == 48 then 0xaaaaaaaaaaaa800e
  else if u == 49 then 0x5555555555554007
  else if u == 50 then 0xaaaaaaaaaaaaa00e
  else if u == 51 then 0x5555555555555007
  else if u == 52 then 0xaaaaaaaaaaaaa80e
  else if u == 53 then 0x5555555555555407
  else if u == 54 then 0xaaaaaaaaaaaaaa0e
  else if u == 55 then 0x5555555555555507
  else if u == 56 then 0xaaaaaaaaaaaaaa8e
  else if u == 57 then 0x5555555555555547
  else if u == 58 then 0xaaaaaaaaaaaaaaae
  else if u == 59 then 0x5555555555555557
  else if u == 60 then 0xaaaaaaaaaaaaaaa6
  else if u == 61 then 0x5555555555555553
  else if u == 62 then 0xaaaaaaaaaaaaaaa4
  else 0x5555555555555552
/-- Squaring in `F_2[Y]/(Y^5 + Y^2 + 1)` on 5-bit masks (`sqF32`). -/
@[inline] def sqF32w (m : UInt64) : UInt64 :=
  (if m &&& 1 != 0 then 1 else 0) ^^^ (if m &&& 2 != 0 then 4 else 0) ^^^ (if m &&& 4 != 0 then 16 else 0)
    ^^^ (if m &&& 8 != 0 then 10 else 0) ^^^ (if m &&& 16 != 0 then 13 else 0)

/-- Entry `v` of `dualYFrob b` (`dual_y_frob[b][v]`), `b, v < 5`. -/
def dualYw (b v : UInt64) : UInt64 :=
  let m : UInt64 := if v == 0 then 23 else if v == 1 then 25 else if v == 2 then 9 else if v == 3 then 22 else 11
  let m := if 0 < b then sqF32w m else m
  let m := if 1 < b then sqF32w m else m
  let m := if 2 < b then sqF32w m else m
  if 3 < b then sqF32w m else m

/-- Push `cur, cur alpha, …` (`n` entries): `powList`. -/
def powGo (alpha cur : H) (n : UInt64) (t : T) : T :=
  if h : 0 < n then powGo alpha (Ops.mul cur alpha) (n - 1) (Ops.push t cur) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push the words `dualW u, …` on the word list (`n` entries). -/
def pushDual (u n : UInt64) (t : T) : T :=
  if h : 0 < n then pushDual (u + 1) (n - 1) (Ops.pushW (H := H) t (dualW u)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `s_tab[a]` for `n` values of `a` (`sum_u pows[u] dual_u^(2^a)`), the words
`dual_u^(2^a)` at `wb`; the next row of words is pushed as their squares. -/
def sTabGo (bP wb n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let t := Ops.push t (Ops.dot t bP wb 64 (Ops.zero : H))
    let wb' := Ops.lenW (H := H) t
    sTabGo bP wb' (n - 1) (Ops.sqW (H := H) t wb 64)
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `acc` plus `Y^d x` for every `d` from `d` (`n` values) whose bit is set in the mask `m`,
`x = Y^d pows[64 v]`. -/
def tInner (x : H) (m d n : UInt64) (acc : H) : H :=
  if h : 0 < n then
    tInner (Ops.mulY x) m (d + 1) (n - 1) (if (m >>> d) &&& 1 == 1 then Ops.add acc x else acc)
  else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `t_tab[b]` summed over `v` from `v` (`n` values). -/
def tOuter (t0 : T) (bP b v n : UInt64) (acc : H) : H :=
  if h : 0 < n then tOuter t0 bP b (v + 1) (n - 1) (tInner (H := H) (Ops.get (H := H) t0 (bP + 64 * v)) (dualYw b v) 0 5 acc)
  else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push `t_tab[b], …` (`n` entries). -/
def pushT (bP b n : UInt64) (t : T) : T :=
  if h : 0 < n then pushT bP (b + 1) (n - 1) (Ops.push t (tOuter (H := H) t bP b 0 5 Ops.zero)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push the coefficients `c_i = t_tab[i % 5] s_tab[i % 64]`, `i` from `i` (`n` entries). -/
def pushCoef (t0 : T) (bT bS i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    pushCoef t0 bT bS (i + 1) (n - 1) (Ops.push t (Ops.mul (Ops.get (H := H) t0 (bT + i % 5)) (Ops.get (H := H) t0 (bS + i % 64))))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **`RingFrobCoeffs::new(powers_alpha(alpha))`** (`frobCoeffs (powersAlpha alpha)`): the 320
coefficients pushed last, in order. -/
def frobCoeffsC (alpha : H) (t : T) : T :=
  let bP := Ops.len (H := H) t
  let t := powGo (H := H) alpha Ops.one 320 t
  let wb := Ops.lenW (H := H) t
  let t := pushDual (H := H) 0 64 t
  let bS := Ops.len (H := H) t
  let t := sTabGo (H := H) bP wb 64 t
  let bT := Ops.len (H := H) t
  let t := pushT (H := H) bP 0 5 t
  pushCoef (H := H) t bT bS 0 320 t

/-- Push `add one (r_j)` for the coins' first coordinates `j, …` (`n` entries, `rb + 2 j`). -/
def pushOnePlus (t0 : T) (rb j n : UInt64) (t : T) : T :=
  if h : 0 < n then pushOnePlus t0 rb (j + 1) (n - 1) (Ops.push t (Ops.add Ops.one (Ops.get (H := H) t0 (rb + 2 * j)))) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push coordinates `j, …` of claim `i`'s point (`n` entries). -/
def pushPt (i j n : UInt64) (t : T) : T :=
  if h : 0 < n then pushPt i (j + 1) (n - 1) (Ops.push t (Ops.cpt (H := H) i j)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `RingFrobCoeffs::eval` without its zero test, from term `i` (`n` terms): `acc` plus
`c_i w^(2^i) prod_j (1 + r'_j + z_j^(2^i))`, the coefficients at `cb`, `1 + r'` at `ob`, the
`m` coordinates `z^(2^i)` at `zb`, `w^(2^i)` as `w`; the sum pushed last. -/
def frobGo (cb ob m i n : UInt64) (w : H) (zb : UInt64) (acc : H) (t : T) : T :=
  if h : 0 < n then
    let acc := Ops.add acc (Ops.mul (Ops.get (H := H) t (cb + i)) (Ops.prod t ob zb m w))
    let zb' := Ops.len (H := H) t
    frobGo cb ob m (i + 1) (n - 1) (Ops.sq w) zb' acc (Ops.sqRun (H := H) t zb m)
  else Ops.push t acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `acc` plus the claims' `RingFrobCoeffs::eval(r', z_i[6..], ep eta^j)` from claim `i`
(`n` claims); the sum pushed last. -/
def claimsW (cb ob m : UInt64) (eta : H) (i n : UInt64) (ep acc : H) (t : T) : T :=
  if h : 0 < n then
    let zb := Ops.len (H := H) t
    let t := pushPt (H := H) i 6 m t
    let t := frobGo (H := H) cb ob m 0 320 ep zb Ops.zero t
    let f := Ops.get (H := H) t (Ops.len (H := H) t - 1)
    claimsW cb ob m eta (i + 1) (n - 1) (Ops.mul ep eta) (Ops.add acc f) t
  else Ops.push t acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **`W~(r')`** (`wEvalOf claims eta alpha r'`), `r'` the `m` coins' first coordinates from `rb`;
pushed last. -/
def wEvalC (eta alpha : H) (rb m : UInt64) (t : T) : T :=
  let t := frobCoeffsC (H := H) alpha t
  let cb := Ops.len (H := H) t - 320
  let ob := Ops.len (H := H) t
  let t := pushOnePlus (H := H) t rb 0 m t
  claimsW (H := H) cb ob m eta 0 (Ops.claim H 0 0) Ops.one Ops.zero t

/-- **The sum-check's last claim** (`BinPcsVerify.sumcheckOk`), the coins pushed from `c0` on
(`eta`, `alpha`, then a pair per round): `claimGo` from `sigma` equals
`P_low~(r_tail) W~(r')`. -/
def sumcheckC (c0 : UInt64) (t : T) : T :=
  let eta := Ops.get (H := H) t c0
  let alpha := Ops.get (H := H) t (c0 + 1)
  let wv := wordVars H
  let tf := totalFolds H
  let b := Ops.len (H := H) t
  let t := pushComb (H := H) eta (Ops.claim H 0 0) 0 64 t
  let fin := claimLoop (H := H) t (c0 + 2) tf 0 wv (sigGo (H := H) t b alpha 0 320)
  let t := finalEvalC (H := H) (c0 + 2 + 2 * tf) (finalVars H) (wv - tf) t
  let fe := Ops.get (H := H) t (Ops.len (H := H) t - 1)
  let t := wEvalC (H := H) eta alpha (c0 + 2) wv t
  Ops.assertZero t (Ops.add fin (Ops.mul fe (Ops.get (H := H) t (Ops.len (H := H) t - 1))))

/-! ## The checks before the query phase -/

/-- The checks of `verifyAt` before the query phase, on a statement and proof the code takes and a
transcript that has bound the statement: the coins (`coinsAfter`), the column checks, the
sum-check's last claim, the grinding checks. -/
def algebra (t : T) : T :=
  let c0 := Ops.len (H := H) t
  let w0 := Ops.lenW (H := H) t
  let t := colsC (H := H) (coinsAfter (H := H) t)
  let t := sumcheckC (H := H) c0 t
  if powOk H (Ops.getW (H := H) t w0) then t else Ops.assertZero t (Ops.one : H)

/-- The binding (`bindC`) and `algebra` when the code takes the statement (`wordsOk`), the claims
(`claimsOk`) and the proof's lengths (`shapeOk`) and the token has `room`; else the evaluation is
refused. -/
def algebraChecked (rh : UInt64) (t : T) : T :=
  if wordsOk H && room (H := H) t && claimsOk H && shapeOk H then algebra (H := H) (bindC (H := H) rh t)
  else Ops.assertZero t (Ops.one : H)

/-! ## A claim on the committed words (`WordClaim`, `verify_bound_with_words`)

The statement may carry, after the descriptor and the binding word, a claim `V~(r') = value` on
the committed words, `V~(r) = Σ_j w_j eq(r, idx_j)` (`UniformZkByteVerify.WordClaim.mle`). From word
`wcBase = 11 + nStages`: `0` when there is none, else `1 + n` for `n` terms; then per term `j` its
index (word `wcBase + 1 + 6 j`) and its weight's five limbs (`c₀` first); then the value's five
limbs. The claim enters the sum-check's last claim as the `K`-th batched claim does
(`sumcheckOkWithWords`): `σ + η^K value` and `W~(r') + η^K V~(r')`. -/

/-- The element whose limbs are the statement words `b + k, …, b + k + n - 1`, the first lowest:
`ofG w_k + Y (ofG w_(k+1) + Y (…))` (`BinPcsVerify.extOf`). -/
def extW (b k n : UInt64) : H :=
  if h : 0 < n then Ops.add (Ops.ofG (H := H) (Ops.word H (b + k))) (Ops.mulY (extW b (k + 1) (n - 1)))
  else Ops.zero
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `acc` or'd with the indices of terms `j, …, j + n - 1` from word `b`. -/
def wcMaskGo (H : Type) {T : Type} [Ops H T] (b j n acc : UInt64) : UInt64 :=
  if h : 0 < n then wcMaskGo H b (j + 1) (n - 1) (acc ||| Ops.word H (b + 1 + 6 * j)) else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `acc` plus the number of set bits among bits `i, …, i + n - 1` of `m`. -/
def popGo (m i n acc : UInt64) : UInt64 :=
  if h : 0 < n then popGo m (i + 1) (n - 1) (acc + ((m >>> i) &&& 1)) else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `BinPcsVerify`'s `wcBad` negated, for a statement that carries a word claim: fewer than
`2^24` terms, fewer than 1,024 evaluation claims, every index below `2^wordVars`, and at most 22
index bits used between them (`WORD_CLAIM_INDEX_BITS`). -/
def wcOk (H : Type) {T : Type} [Ops H T] : Bool :=
  let b := wcBase H
  let n := wcTerms H
  let wv := wordVars H
  n < 0x1000000 && Ops.claim H 0 0 < 1024
    && allFrom n (fun j => 64 ≤ wv || (Ops.word H (b + 1 + 6 * j) >>> wv) == 0) 0
    && popGo (wcMaskGo H b 0 n 0) 0 64 0 ≤ 22

/-- `acc η^n`. -/
def etaPowGo (eta : H) (n : UInt64) (acc : H) : H :=
  if h : 0 < n then etaPowGo eta (n - 1) (Ops.mul acc eta) else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `acc ∏_(b ≤ i < b + n) (r_i if bit i of idx else 1 + r_i)`, `r_i` the coins' first coordinate
at scratch entry `rb + 2 i` (`eqAtIndex r' idx`). -/
def eqIdxGo (t0 : T) (rb idx i n : UInt64) (acc : H) : H :=
  if h : 0 < n then
    let r := Ops.get (H := H) t0 (rb + 2 * i)
    let f := if (idx >>> i) &&& 1 == 1 then r else Ops.add Ops.one r
    eqIdxGo t0 rb idx (i + 1) (n - 1) (Ops.mul acc f)
  else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `acc + Σ_j w_j eq(r', idx_j)` over terms `j, …, j + n - 1` of the word claim from word `b`,
`r'` the `m` coins' first coordinates from `rb` (`WordClaim.mle`). -/
def wcMleGo (t0 : T) (rb m b j n : UInt64) (acc : H) : H :=
  if h : 0 < n then
    let e := eqIdxGo (H := H) t0 rb (Ops.word H (b + 1 + 6 * j)) 0 m Ops.one
    wcMleGo t0 rb m b (j + 1) (n - 1) (Ops.add acc (Ops.mul (extW (H := H) (b + 2 + 6 * j) 0 5) e))
  else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The sum-check's last claim with the word claim** (`sumcheckOkWithWords`): `sumcheckC` with
`σ + η^K value` for `σ` and `W~(r') + η^K V~(r')` for `W~(r')`. -/
def sumcheckWC (c0 : UInt64) (t : T) : T :=
  let eta := Ops.get (H := H) t c0
  let alpha := Ops.get (H := H) t (c0 + 1)
  let wv := wordVars H
  let tf := totalFolds H
  let K := Ops.claim H 0 0
  let wb := wcBase H
  let n := wcTerms H
  let b := Ops.len (H := H) t
  let t := pushComb (H := H) eta K 0 64 t
  let ek := etaPowGo (H := H) eta K Ops.one
  let sig := Ops.add (sigGo (H := H) t b alpha 0 320) (Ops.mul ek (extW (H := H) (wb + 1 + 6 * n) 0 5))
  let fin := claimLoop (H := H) t (c0 + 2) tf 0 wv sig
  let t := finalEvalC (H := H) (c0 + 2 + 2 * tf) (finalVars H) (wv - tf) t
  let fe := Ops.get (H := H) t (Ops.len (H := H) t - 1)
  let t := wEvalC (H := H) eta alpha (c0 + 2) wv t
  let wAll := Ops.add (Ops.get (H := H) t (Ops.len (H := H) t - 1))
    (Ops.mul ek (wcMleGo (H := H) t (c0 + 2) wv wb 0 n Ops.zero))
  Ops.assertZero t (Ops.add fin (Ops.mul fe wAll))

/-- `algebra` with the word claim's sum-check (`sumcheckWC`). -/
def algebraWC (t : T) : T :=
  let c0 := Ops.len (H := H) t
  let w0 := Ops.lenW (H := H) t
  let t := colsC (H := H) (coinsAfter (H := H) t)
  let t := sumcheckWC (H := H) c0 t
  if powOk H (Ops.getW (H := H) t w0) then t else Ops.assertZero t (Ops.one : H)

/-! ## The query phase: the twiddle table (`BinPcsVerify.twBases`, `twiddle`, `point`)

The table of `Subspaces::coset(d, steps)` lies on the word list from `tb`, `d + 1` words a step:
row `s` is the step's offset `o_s`, then its twiddle basis `tw_s` (`d - s - 1` words) padded with
zeros to `d` words. -/

/-- `X^j` in `GF(2^64)` as a word (`BinPcsVerify.xPow`): zero from `j = 64`. -/
@[inline] def xPowW (j : UInt64) : UInt64 := if j < 64 then (1 : UInt64) <<< j else 0

/-- `w^2 + w` in `GF(2^64)`. -/
@[inline] def sqp (H : Type) {T : Type} [Ops H T] (w : UInt64) : UInt64 := Ops.gmul H w w ^^^ w

/-- Entry `i` of step `s`'s basis on `d` points: `X^i` at step `0`, else `w^2 + w` of entry `i`
of the twiddle basis in the row before, at `pb`; zero from `i = d - s` on. -/
@[inline] def basisAt (t0 : T) (d s pb i : UInt64) : UInt64 :=
  if i + s < d then (if s == 0 then xPowW i else sqp H (Ops.getW (H := H) t0 (pb + 1 + i))) else 0

/-- Push `basisAt (i + 1) · g` for `i` from `i` (`n` words): the step's twiddle basis. -/
def pushTw (t0 : T) (d s pb g i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    pushTw t0 d s pb g (i + 1) (n - 1) (Ops.pushW (H := H) t (Ops.gmul H (basisAt (H := H) t0 d s pb (i + 1)) g))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Rows `s, …, s + n - 1` of the table (`twBasesGo`): with `g` the inverse of the basis's
first entry, the offset `shift · g` and the basis's other entries times `g`; the next step's
shift is `o^2 + o`, its basis `w^2 + w` of this one's twiddle basis (the row before at `pb`). -/
def twRows (d s n pb shift : UInt64) (t : T) : T :=
  if h : 0 < n then
    let g := Ops.ginv H (basisAt (H := H) t d s pb 0)
    let o := Ops.gmul H shift g
    let rb := Ops.lenW (H := H) t
    let t := pushTw (H := H) t d s pb g 0 d (Ops.pushW (H := H) t o)
    twRows d (s + 1) (n - 1) rb (sqp H o) t
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The twiddle table** of `Subspaces::coset(d0, wordVars + 1)` (`twBases (d0 r) (wordVars r + 1)`),
pushed on the word list. -/
def twTable (t : T) : T := twRows (H := H) (d0 H) 0 (wordVars H + 1) 0 (xPowW (d0 H)) t

/-- `Subspaces::twiddle(step, j)` read from the table at `tb` (`d + 1` words a row, `steps` rows):
the row's offset plus its basis entries at the set bits of `j` (`xorBits`); zero past the last
step. -/
@[inline] def twiddleC (t0 : T) (tb d steps step j : UInt64) : UInt64 :=
  if step < steps then
    let rb := tb + step * (d + 1)
    Ops.xorBits (H := H) t0 (rb + 1) j (if d < 64 then d else 64) (Ops.getW (H := H) t0 rb)
  else 0

/-- `Subspaces::point(step, idx)`: `(idx & 1) + twiddle(step, idx >> 1)`. -/
@[inline] def pointC (t0 : T) (tb d steps step idx : UInt64) : UInt64 :=
  (idx &&& (1 : UInt64)) ^^^ twiddleC (H := H) t0 tb d steps step (idx >>> (1 : UInt64))

/-! ## The query phase: the drawn fiber indices sorted, without repeats -/

/-- Push the words `b + i, …` (`n` of them), read from `t0`. -/
def copyGo (t0 : T) (b i n : UInt64) (t : T) : T :=
  if h : 0 < n then copyGo t0 b (i + 1) (n - 1) (Ops.pushW (H := H) t (Ops.getW (H := H) t0 (b + i))) else t
termination_by n.toNat
decreasing_by exact pred_lt h

theorem add_pred_lt {a b : UInt64} (h : 0 < a) : (a - 1).toNat + b.toNat < a.toNat + b.toNat := by
  have := pred_lt h; omega

theorem pred_add_lt {a b : UInt64} (h : 0 < b) : a.toNat + (b - 1).toNat < a.toNat + b.toNat := by
  have := pred_lt h; omega

/-- The merge of the words `i, …` (`ni` of them) and `j, …` (`nj`), read from `t0`, pushed: of the
two first words the left one when it is at most the right one (`List.merge`). -/
def mergeGo (t0 : T) (i ni j nj : UInt64) (t : T) : T :=
  if h : 0 < ni then
    if h' : 0 < nj then
      let a := Ops.getW (H := H) t0 i
      let b := Ops.getW (H := H) t0 j
      if a ≤ b then mergeGo t0 (i + 1) (ni - 1) j nj (Ops.pushW (H := H) t a)
      else mergeGo t0 i ni (j + 1) (nj - 1) (Ops.pushW (H := H) t b)
    else copyGo (H := H) t0 i 0 ni t
  else copyGo (H := H) t0 j 0 nj t
termination_by ni.toNat + nj.toNat
decreasing_by
  · exact add_pred_lt h
  · exact pred_add_lt h'

theorem half_lt {n : UInt64} (h : 1 < n) : (n / 2).toNat < n.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_div]; simp; omega

theorem sub_half_lt {n : UInt64} (h : 1 < n) : (n - n / 2).toNat < n.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h
  have hd : (n / 2).toNat = n.toNat / 2 := by rw [UInt64.toNat_div]; simp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hd]; omega)), hd]
  simp at this; omega

/-- **Merge sort** of the words `src, …` (`n` of them): the first `n / 2` sorted, then the rest,
each pushing its sorted words last, then the two merged (`mergeGo`). It pushes the `n` words
sorted last, after the halves' work (`n` words a level of the recursion). -/
def msortGo (src n : UInt64) (t : T) : T :=
  if h : 1 < n then
    let a := n / 2
    let t := msortGo src a t
    let ia := Ops.lenW (H := H) t - a
    let t := msortGo (src + a) (n - a) t
    let ib := Ops.lenW (H := H) t - (n - a)
    mergeGo (H := H) t ia a ib (n - a) t
  else copyGo (H := H) t src 0 n t
termination_by n.toNat
decreasing_by
  · exact half_lt h
  · exact sub_half_lt h

/-- The distinct words among the words `b + i, …` (`n` of them, increasing), read from `t0`,
pushed: each that is the last or differs from the next (`dedupSorted`). -/
def dedupGo (t0 : T) (b i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let a := Ops.getW (H := H) t0 (b + i)
    let t := if n == 1 || a != Ops.getW (H := H) t0 (b + i + 1) then Ops.pushW (H := H) t a else t
    dedupGo t0 b (i + 1) (n - 1) t
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-! ## The query phase: the Merkle openings (`BinPcsVerify.climb`, `climbAll`, `rootFromOpening`)

Digests are handles into the digest list (`lenD` of them; the kernels `leafGf`, `leafExt`, `node`,
`iroot`, `sib` each push one). A level of a climb lies on the word list as pairs: a node's heap
index, then its digest's handle. -/

/-- What a refused climb pushes last: no sibling cursor is `2^64 - 1`. -/
@[inline] def stopW : UInt64 := 0xffffffffffffffff

/-- The evaluation refused. -/
@[inline] def refuse (t : T) : T := Ops.assertZero t (Ops.one : H)

/-- One level `lvl` (`half = 2^(height - lvl)`) of tree `tree`'s climb (`BinPcsVerify.climb`), on
the `n` pairs from pair `i` of the level at `lb` (read from `t0`), the siblings of opening `s` from
the cursor `sc` (`ns` of them): a node with its partner, or with the next sibling; the next level's
pairs pushed, then the cursor after the siblings used. A lone node with no sibling left refuses
the evaluation and pushes `stopW`. -/
def climbGo (t0 : T) (tree lvl half lb s ns i n sc : UInt64) (t : T) : T :=
  if h : 0 < n then
    let nd := Ops.getW (H := H) t0 (lb + 2 * i)
    let d := Ops.getW (H := H) t0 (lb + 2 * i + 1)
    let p := nd >>> 1
    if h2 : (decide (1 < n) && Ops.getW (H := H) t0 (lb + 2 * i + 2) == nd ^^^ 1) = true then
      let dh := Ops.lenD (H := H) t
      let t := Ops.node (H := H) t tree lvl (p - half) d (Ops.getW (H := H) t0 (lb + 2 * i + 3))
      climbGo t0 tree lvl half lb s ns (i + 2) (n - 2) sc (Ops.pushW (H := H) (Ops.pushW (H := H) t p) dh)
    else if sc < ns then
      let sh := Ops.lenD (H := H) t
      let t := Ops.sib (H := H) t s sc
      let dh := Ops.lenD (H := H) t
      let t := if nd &&& 1 == 0 then Ops.node (H := H) t tree lvl (p - half) d sh
        else Ops.node (H := H) t tree lvl (p - half) sh d
      climbGo t0 tree lvl half lb s ns (i + 1) (n - 1) (sc + 1) (Ops.pushW (H := H) (Ops.pushW (H := H) t p) dh)
    else Ops.pushW (H := H) (refuse (H := H) t) stopW
  else Ops.pushW (H := H) t sc
termination_by n.toNat
decreasing_by
  · exact sub_two_lt (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1)
  · exact pred_lt h

/-- `rem` levels of tree `tree`'s climb from level `lvl` (`BinPcsVerify.climbAll`), the level's
`m` pairs at `lb`, the siblings of opening `s` (`ns` of them) from the cursor `sc`: `climbGo` per
level at `half = 2^(rem - 1)`; after the last level its first digest handle and the cursor pushed.
A refused level ends it (`stopW` pushed last). -/
def climbAllC (tree s ns rem lvl lb m sc : UInt64) (t : T) : T :=
  if h : 0 < rem then
    let nb := Ops.lenW (H := H) t
    let t := climbGo (H := H) t tree lvl ((1 : UInt64) <<< (rem - 1)) lb s ns 0 m sc t
    let e := Ops.lenW (H := H) t - 1
    let c := Ops.getW (H := H) t e
    if c == stopW then t else climbAllC tree s ns (rem - 1) (lvl + 1) nb ((e - nb) >>> 1) c t
  else Ops.pushW (H := H) (Ops.pushW (H := H) t (Ops.getW (H := H) t (lb + 1))) sc
termination_by rem.toNat
decreasing_by exact pred_lt h

/-- Whether the pairs `i, …, i + n` at `lb` have strictly increasing indices. -/
def incrGo (t0 : T) (lb i n : UInt64) : Bool :=
  if h : 0 < n then
    Ops.getW (H := H) t0 (lb + 2 * i) < Ops.getW (H := H) t0 (lb + 2 * i + 2) && incrGo t0 lb (i + 1) (n - 1)
  else true
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push the `n` pairs at `lb` from pair `i`, `hp` added to each index. -/
def pushHeap (t0 : T) (lb hp i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    pushHeap t0 lb hp (i + 1) (n - 1) (Ops.pushW (H := H)
      (Ops.pushW (H := H) t (hp + Ops.getW (H := H) t0 (lb + 2 * i))) (Ops.getW (H := H) t0 (lb + 2 * i + 1)))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The root of tree `tree`'s opening is the digest `eh`** (`BinPcsVerify.rootFromOpening` at
height `h` is `some` of it), the leaves' `m` pairs (index, digest handle) at `lb`, the siblings
opening `tree`'s; else the evaluation is refused. -/
def rootCheck (tree h lb m eh : UInt64) (t : T) : T :=
  let ns := Ops.pword H 3 tree
  if m == 0 || !incrGo (H := H) t lb 0 (m - 1) then refuse (H := H) t
  else if h == 0 then
    if m == 1 && Ops.getW (H := H) t lb == 0 && ns == 0 then
      Ops.assertDigEq (H := H) t (Ops.getW (H := H) t (lb + 1)) eh
    else refuse (H := H) t
  else if 64 ≤ h || Ops.getW (H := H) t (lb + 2 * (m - 1)) >>> h != 0 then refuse (H := H) t
  else
    let nb := Ops.lenW (H := H) t
    let t := pushHeap (H := H) t lb ((1 : UInt64) <<< h) 0 m t
    let t := climbAllC (H := H) tree tree ns h 1 nb m 0 t
    let e := Ops.lenW (H := H) t - 1
    let c := Ops.getW (H := H) t e
    if c == stopW then t
    else if c == ns then Ops.assertDigEq (H := H) t (Ops.getW (H := H) t (e - 1)) eh
    else refuse (H := H) t

/-- Push the leaves of opening `tree` for the `n` queried fiber indices from `i` (word `qb + i`):
per query the pair (the index, the handle of its leaf digest), the leaf of its `2^k` symbols:
opening `0`'s base symbols at tree `0` (`leafGf`), else the scratch list's from `fb` (`leafExt`). -/
def leaves (t0 : T) (tree qb fb k i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let q := Ops.getW (H := H) t0 (qb + i)
    let dh := Ops.lenD (H := H) t
    let t := if tree == 0 then Ops.leafGf (H := H) t 0 q (i <<< k) ((1 : UInt64) <<< k)
      else Ops.leafExt (H := H) t tree q (fb + (i <<< k)) ((1 : UInt64) <<< k)
    leaves t0 tree qb fb k (i + 1) (n - 1) (Ops.pushW (H := H) (Ops.pushW (H := H) t q) dh)
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The Merkle check of stage `tree`**: the leaves of its `nq` queried fiber indices (words from
`qb`; their symbols `2^k` each, opening `0`'s base symbols at tree `0`, else the scratch list's
from `fb`), climbed at height `h` to the digest `eh` (`rootCheck`). -/
def merkleStage (tree h qb nq fb k eh : UInt64) (t : T) : T :=
  let lb := Ops.lenW (H := H) t
  rootCheck (H := H) tree h lb nq eh (leaves (H := H) t tree qb fb k 0 nq t)

/-! ## The query phase: the opened fibers rebuilt, checked and folded (`OpenedFibers::rebuild`,
`BinPcsVerify.rebuildGo`, `foldFiber`, `fill`, with `merkleGo`)

A stage's fold challenges of round `r` are the coins' pair `r`, scratch entries `c0 + 2 + 2 r` and
`c0 + 3 + 2 r`. A stage's queried fiber indices lie on the word list, its symbols (`2^k` a fiber,
in the fibers' order) on the scratch list, and its folds' scratch indices on the word list, one per
fiber. -/

/-- Entries `u, …, u + n - 1` of one layer of a fiber's fold (`foldFiberGo`), from the layer
before at `src`: entry `u` is `fold_pair` of entries `2u`, `2u + 1` at the twiddle and point of
`baseJ + u` at round `st`, with the round's challenges `a`, `b`. -/
def foldLayer (t0 : T) (tb d steps src baseJ st : UInt64) (a b : H) (u n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let lo := Ops.get (H := H) t0 (src + 2 * u)
    let hi := Ops.get (H := H) t0 (src + 2 * u + 1)
    let x := twiddleC (H := H) t0 tb d steps st (baseJ + u)
    let y := pointC (H := H) t0 tb d steps (st + 1) (baseJ + u)
    foldLayer t0 tb d steps src baseJ st a b (u + 1) (n - 1) (Ops.push t (Ops.foldPair lo hi x y a b))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Layers `loc, …, loc + n - 1` of the fold of fiber index `q`'s `2^k` symbols, the stage's first
round `step`, the layer before at `src`: each layer pushed after the one before (`foldFiberGo`). -/
def foldGo (c0 tb d steps q k step loc n src : UInt64) (t : T) : T :=
  if h : 0 < n then
    let r := step + loc
    let a := Ops.get (H := H) t (c0 + 2 + 2 * r)
    let b := Ops.get (H := H) t (c0 + 3 + 2 * r)
    let nb := Ops.len (H := H) t
    let t := foldLayer (H := H) t tb d steps src (q <<< (k - 1 - loc)) r a b 0 (((1 : UInt64) <<< (k - loc)) >>> 1) t
    foldGo c0 tb d steps q k step (loc + 1) (n - 1) nb t
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The fold of a fiber** (`BinPcsVerify.foldFiber`): fiber index `q`'s `2^k` symbols at `src`
folded by the rounds from `step`, the result pushed last (the symbol itself at `k = 0`). -/
def foldFiberC (c0 tb d steps q k step src : UInt64) (t : T) : T :=
  if k == 0 then Ops.push t (Ops.get (H := H) t src) else foldGo (H := H) c0 tb d steps q k step 0 k src t

/-- The folds of fibers `i, …, i + n - 1` of a stage (fiber index the word `qb + i`, symbols
`2^k` each from `fb`): each fiber's fold (`foldFiberC`), then its scratch index pushed on the word
list. -/
def foldsGo (c0 tb d steps k step qb fb i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let t := foldFiberC (H := H) c0 tb d steps (Ops.getW (H := H) t (qb + i)) k step (fb + (i <<< k)) t
    foldsGo c0 tb d steps k step qb fb (i + 1) (n - 1) (Ops.pushW (H := H) t (Ops.len (H := H) t - 1))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push the proof's values `pext k i, …, pext k (i + n - 1)`. -/
def pushExts (k i n : UInt64) (t : T) : T :=
  if h : 0 < n then pushExts k (i + 1) (n - 1) (Ops.push t (Ops.pext (H := H) k i)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- A stage's queried fiber indices (`dedupSorted (prev.map (· >>> k))`) from the previous stage's,
the words `pq + i, …` (`n` of them, `np` from `pq` in all): word `i` shifted right by `k` is pushed
unless word `i + 1` shifts to the same. -/
def nextQGo (t0 : T) (pq np k i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let v := Ops.getW (H := H) t0 (pq + i) >>> k
    let t := if i + 1 < np && Ops.getW (H := H) t0 (pq + i + 1) >>> k == v then t else Ops.pushW (H := H) t v
    nextQGo t0 pq np k (i + 1) (n - 1) t
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- The first cursor from `c` at which the words from `pq` (`np` of them) are at least `p`, or
`np` (`dropWhile (· < p)`). -/
def skipLt (t0 : T) (pq np p c : UInt64) : UInt64 :=
  if h : c < np then (if Ops.getW (H := H) t0 (pq + c) < p then skipLt t0 pq np p (c + 1) else c) else c
termination_by (np - c).toNat
decreasing_by exact sub_succ_lt h

/-- **A stage's symbols** (`BinPcsVerify.fill`) at the flat positions `x, …` (`n` of them):
position `x` is symbol `x &&& (2^k - 1)` of fiber `x >>> k`, whose index is the word
`qb + (x >>> k)`; a position the previous stage folded (its positions from `pq`, `np` of them,
their folds' scratch indices from `pfi`, cursor `c`) takes that fold, any other the next symbol
opening `s` sends (cursor `j`). -/
def fillGo (t0 : T) (s qb k pq np pfi x n c j : UInt64) (t : T) : T :=
  if h : 0 < n then
    let p := (Ops.getW (H := H) t0 (qb + (x >>> k)) <<< k) + (x &&& (((1 : UInt64) <<< k) - 1))
    let c := skipLt (H := H) t0 pq np p c
    if c < np && Ops.getW (H := H) t0 (pq + c) == p then
      fillGo t0 s qb k pq np pfi (x + 1) (n - 1) c j (Ops.push t (Ops.get (H := H) t0 (Ops.getW (H := H) t0 (pfi + c))))
    else fillGo t0 s qb k pq np pfi (x + 1) (n - 1) c (j + 1) (Ops.push t (Ops.pext (H := H) (4 + s) j))
  else t
termination_by n.toNat
decreasing_by all_goals exact pred_lt h

/-! ## The query phase: the final codeword at the last stage's positions (`final_codeword_at`) -/

/-- Steps `step, …, step + n - 1` of `final_codeword_at` at position `pos` from the `len` entries
at `src`: each step pairs the entries at the point of `pos` (`pointC`) and halves `pos`; after the
last step its one entry pushed again, last. -/
def fcSteps (tb d steps step n pos src len : UInt64) (t : T) : T :=
  if h : 0 < n then
    let x := pointC (H := H) t tb d steps step pos
    let nb := Ops.len (H := H) t
    let t := Ops.halve (H := H) t src x (len >>> 1)
    fcSteps tb d steps (step + 1) (n - 1) (pos >>> 1) nb (len >>> 1) t
  else Ops.push t (Ops.get (H := H) t src)
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The final codeword's check** (`queryPhase`'s last): for the last stage's positions `pq + i,
…` (`n` of them) and their folds (scratch indices from word `pfi + i`), the final polynomial at
the position (`final_codeword_at`: its `2^finalVars` low coefficients at `cb` paired step by step
from round `totalFolds`, plus the high one times the point at round `wordVars`) is the fold. -/
def finalGo (tb steps cb pq pfi i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let fv := finalVars H
    let pos := Ops.getW (H := H) t (pq + i)
    let t := fcSteps (H := H) tb (d0 H) steps (totalFolds H) fv pos cb ((1 : UInt64) <<< fv) t
    let v := Ops.add (Ops.get (H := H) t (Ops.len (H := H) t - 1))
      (Ops.mulG (Ops.pext (H := H) 3 ((1 : UInt64) <<< fv)) (pointC (H := H) t tb (d0 H) steps (wordVars H) (pos >>> fv)))
    finalGo tb steps cb pq pfi (i + 1) (n - 1) (Ops.assertZero t (Ops.add v (Ops.get (H := H) t (Ops.getW (H := H) t (pfi + i)))))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-! ### The final codeword whole (`BinPcsVerify.finalCodeword`, `final_codeword`) -/

/-- `acc` followed by bits `i, …, i + n - 1` of `x`, the first highest: `bitRev x n` from `i = 0`,
`acc = 0`. -/
def bitRevW (x i n acc : UInt64) : UInt64 :=
  if h : 0 < n then bitRevW x (i + 1) (n - 1) ((acc <<< 1) ||| ((x >>> i) &&& 1)) else acc
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push `x` `n` times. -/
def pushRep (x : H) (n : UInt64) (t : T) : T :=
  if h : 0 < n then pushRep x (n - 1) (Ops.push t x) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Blocks `b, …, b + n - 1` of `final_codeword`'s first layer, `rep` entries each: block `b`
holds the final polynomial's coefficient `bitRev b vars`. -/
def fcFill (vars rep b n : UInt64) (t : T) : T :=
  if h : 0 < n then fcFill vars rep (b + 1) (n - 1) (pushRep (Ops.pext (H := H) 3 (bitRevW b 0 vars 0)) rep t)
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Push `w ^^^ e` for the words `wb + j, …` (`n` of them). -/
def xorGo (wb e j n : UInt64) (t : T) : T :=
  if h : 0 < n then xorGo wb e (j + 1) (n - 1) (Ops.pushW (H := H) t (Ops.getW (H := H) t (wb + j) ^^^ e)) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- With `twiddle(step, j)` for `j < 2^i` from word `wb` (the table's row of the step at `rb`), push
it for `j < 2^(i + n)`: the entries `2^i ≤ j < 2^(i + 1)` are those below `2^i` plus basis entry
`i`. -/
def twAll (rb wb i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    twAll rb wb (i + 1) (n - 1) (xorGo (H := H) wb (Ops.getW (H := H) t (rb + 1 + i)) 0 ((1 : UInt64) <<< i) t)
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Layers `s = n - 1, …, 0` of `final_codeword` on `2^dF` entries, the first at `src`: layer `s`
at step `tf + s` and half `2^(dF - s - 1)`, its twiddles pushed first (`twAll` from the step's row
of the table at `tb`, `d + 1` words a row). -/
def fcLayers (tb d dF tf src n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let s := n - 1
    let hb := dF - s - 1
    let rb := tb + (tf + s) * (d + 1)
    let twb := Ops.lenW (H := H) t
    let t := twAll (H := H) rb twb 0 hb (Ops.pushW (H := H) t (Ops.getW (H := H) t rb))
    let nb := Ops.len (H := H) t
    fcLayers tb d dF tf nb (n - 1) (Ops.fcLayer (H := H) t src twb hb ((1 : UInt64) <<< (dF - 1)))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- For the last stage's positions `pq + i, …` (`n` of them) and their folds (scratch indices
from word `pfi + i`), the codeword's entry at the position (the `N` entries from `cw`, zero past
them) is the fold. -/
def finalAtGo (cw N pq pfi i n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let pos := Ops.getW (H := H) t (pq + i)
    let c := if pos < N then Ops.get (H := H) t (cw + pos) else Ops.zero
    finalAtGo cw N pq pfi (i + 1) (n - 1) (Ops.assertZero t (Ops.add c (Ops.get (H := H) t (Ops.getW (H := H) t (pfi + i)))))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Whether the final codeword's check takes the whole codeword (the transform: `finalVars + 1`
layers of `2^(dF - 1)` products, `dF = finalVars + logInvRate`) rather than the point form at each
of the `np` positions (`2^finalVars` products each): `final_evaluator`'s choice, more positions
than `(finalVars + 1) 2^(logInvRate - 1)`. -/
@[inline] def fcWhole (H : Type) {T : Type} [Ops H T] (np : UInt64) : Bool :=
  1 ≤ logInvRate H && logInvRate H < 32 && ((finalVars H + 1) <<< (logInvRate H - 1)) < np

/-- The final codeword's check for the last stage's fiber indices from word `pq` (`np` of them)
and their folds' scratch indices from word `pfi`: with many positions (`fcWhole`) the codeword whole
(`fcFill`, `fcLayers`) read at them (`finalAtGo`), else the final polynomial's low coefficients
pushed and the point form at each (`finalGo`); then `pq`, `np`, `pfi` pushed, in that order, last. -/
def finalCheck (tb steps pq np pfi : UInt64) (t : T) : T :=
  let t := if fcWhole H np then
      let fv := finalVars H
      let dF := fv + logInvRate H
      let src := Ops.len (H := H) t
      let t := fcFill (H := H) (fv + 1) ((1 : UInt64) <<< (dF - (fv + 1))) 0 ((1 : UInt64) <<< (fv + 1)) t
      let t := fcLayers (H := H) tb (d0 H) dF (totalFolds H) src (fv + 1) t
      let N := (1 : UInt64) <<< dF
      finalAtGo (H := H) (Ops.len (H := H) t - N) N pq pfi 0 np t
    else
      let cb := Ops.len (H := H) t
      let t := pushExts (H := H) 3 0 ((1 : UInt64) <<< finalVars H) t
      finalGo (H := H) tb steps cb pq pfi 0 np t
  Ops.pushW (H := H) (Ops.pushW (H := H) (Ops.pushW (H := H) t pq) np) pfi

/-- **The stages after `0`** (`rebuildGo`, with `merkleGo`'s check of each): stages `s, …,
s + n - 1`, the height before stage `s` `d`, its first round `step`, the previous stage's fiber
indices from word `pq` (`np` of them) and their folds' scratch indices from word `pfi`. Per stage:
its fiber indices (`nextQGo`); its opening's lengths (no base symbols, as many extension symbols
as its fibers have positions the previous stage did not fold), else the evaluation is refused and
ends; its symbols (`fillGo`); its Merkle check against inner root `s - 1` (`merkleStage`); its
folds (`foldsGo`). After the last stage, the final codeword's check (`finalCheck`). -/
def stagesC (c0 tb steps s n d step pq np pfi : UInt64) (t : T) : T :=
  if h : 0 < n then
    let k := fold H s
    let qb := Ops.lenW (H := H) t
    let t := nextQGo (H := H) t pq np k 0 np t
    let nq := Ops.lenW (H := H) t - qb
    let m := nq <<< k
    if Ops.pword H 4 s == 0 && Ops.pword H 5 s == (if np ≤ m then m - np else 0) then
      let fb := Ops.len (H := H) t
      let t := fillGo (H := H) t s qb k pq np pfi 0 m 0 0 t
      let rh := Ops.lenD (H := H) t
      let t := merkleStage (H := H) s (d - k) qb nq fb k rh (Ops.iroot (H := H) t (s - 1))
      let fi := Ops.lenW (H := H) t
      let t := foldsGo (H := H) c0 tb (d0 H) steps k step qb fb 0 nq t
      stagesC c0 tb steps (s + 1) (n - 1) (d - k) (step + k) qb nq fi t
    else refuse (H := H) t
  else finalCheck (H := H) tb steps pq np pfi t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The query phase** (`BinPcsVerify.queryPhase`), from the twiddle table at word `tb`, the sorted stage-`0` fiber
indices from word `qb` (`nq` of them), the coins from scratch entry `c0` and the commitment root
the digest `rh`: the proof's shape (an opening a stage, stage `0`'s base symbols `2^k` a fiber and
no extension symbols), stage `0`'s Merkle check, its fibers' base symbols pushed as elements and
folded, then the later stages and the final codeword's check (`stagesC`). -/
def queryStages (c0 tb qb nq rh : UInt64) (t : T) : T :=
  let k := fold H 0
  if Ops.pword H 0 5 == nStages H && Ops.pword H 4 0 == nq <<< k && Ops.pword H 5 0 == 0 then
    let t := merkleStage (H := H) 0 (d0 H - k) qb nq 0 k rh t
    let fb := Ops.len (H := H) t
    let t := pushExts (H := H) 4 0 (nq <<< k) t
    let fi := Ops.lenW (H := H) t
    let t := foldsGo (H := H) c0 tb (d0 H) (wordVars H + 1) k 0 qb fb 0 nq t
    stagesC (H := H) c0 tb (wordVars H + 1) 1 (nStages H - 1) (d0 H - k) k qb nq fi t
  else refuse (H := H) t

/-! ## The verifier, one entry -/

/-- **The opening's verifier** (`BinPcsVerify.verifyAt` at the coins of the binding), the
commitment root the digest `rh`: on a statement the code takes (`wordsOk`), claims it takes
(`claimsOk`), a proof of the row's lengths (`shapeOk`) and a token with `room`, the binding
(`bindC`), the checks before the query phase (`algebra`: the coins from scratch entry `len t`, the
grinding word and the drawn fiber indices from word `lenW t`), the twiddle table, the drawn indices
sorted (`msortGo`) and without repeats (`dedupGo`, from word `qb`), then the query phase
(`queryStages`); else the evaluation is refused. -/
def verifyBoundC (rh : UInt64) (t : T) : T :=
  if wordsOk H && room (H := H) t && claimsOk H && shapeOk H then
    let t := bindC (H := H) rh t
    let c0 := Ops.len (H := H) t
    let w0 := Ops.lenW (H := H) t
    let t := algebra (H := H) t
    let tb := Ops.lenW (H := H) t
    let t := twTable (H := H) t
    let t := msortGo (H := H) (w0 + 1) (queries H) t
    let qb := Ops.lenW (H := H) t
    let t := dedupGo (H := H) t (qb - queries H) 0 (queries H) t
    queryStages (H := H) c0 tb qb (Ops.lenW (H := H) t - qb) rh t
  else refuse (H := H) t

/-- **The opening's verifier with a word claim** (`BinPcsCWcVerify.verifyWordsAt` at the coins of
the binding): `verifyBoundC` with the word claim's checks (`wcOk`) and sum-check (`algebraWC`). -/
def verifyBoundWC (rh : UInt64) (t : T) : T :=
  if wordsOk H && room (H := H) t && claimsOk H && wcOk H && shapeOk H then
    let t := bindC (H := H) rh t
    let c0 := Ops.len (H := H) t
    let w0 := Ops.lenW (H := H) t
    let t := algebraWC (H := H) t
    let tb := Ops.lenW (H := H) t
    let t := twTable (H := H) t
    let t := msortGo (H := H) (w0 + 1) (queries H) t
    let qb := Ops.lenW (H := H) t
    let t := dedupGo (H := H) t (qb - queries H) 0 (queries H) t
    queryStages (H := H) c0 tb qb (Ops.lenW (H := H) t - qb) rh t
  else refuse (H := H) t

/-- **The one entry**: on a binding word of `0` (inside a proof) or `1` (bare), `verifyBoundWC`
when the statement carries a word claim (`wcPresent`), else `verifyBoundC`; on any other binding
word the evaluation is refused. -/
def verifyBoundAll (rh : UInt64) (t : T) : T :=
  if bindW H ≤ 1 then
    if wcPresent H then verifyBoundWC (H := H) rh t else verifyBoundC (H := H) rh t
  else refuse (H := H) t

end ops

/-! ## Exports -/

/-- `1` when the statement is one the code computes on exactly (`wordsOk`), else `0`. -/
@[export bp_words_ok] def wordsOkC (cx : UInt64) : UInt64 := if wordsOk (Hd cx) then 1 else 0

/-- The binding and the coins (`bindC`, `coinsAfter`) from the token `t`, the commitment root the
digest `rh`; the token after them (`coinsChecked`: words the code does not take refuse the
evaluation at once). -/
@[export bp_coins] def coinsE (cx t rh : UInt64) : UInt64 :=
  coinsChecked (H := Hd cx) (T := Tk cx) rh t

/-- The binding and the checks of an opening before its query phase (`algebraChecked`) from the
token `t`, the commitment root the digest `rh`; the token after them. -/
@[export bp_algebra] def algebraC (cx t rh : UInt64) : UInt64 :=
  algebraChecked (H := Hd cx) (T := Tk cx) rh t

/-- The twiddle table (`twTable`) pushed from the token `t`; the token after it. -/
@[export bp_tw_table] def twTableC (cx t : UInt64) : UInt64 := twTable (H := Hd cx) (T := Tk cx) t

/-- `Subspaces::twiddle(step, j)` from the table at `tb` (`twiddleC`). -/
@[export bp_twiddle] def twiddleE (cx t tb step j : UInt64) : UInt64 :=
  twiddleC (H := Hd cx) (T := Tk cx) t tb (d0 (Hd cx)) (wordVars (Hd cx) + 1) step j

/-- `Subspaces::point(step, idx)` from the table at `tb` (`pointC`). -/
@[export bp_point] def pointE (cx t tb step idx : UInt64) : UInt64 :=
  pointC (H := Hd cx) (T := Tk cx) t tb (d0 (Hd cx)) (wordVars (Hd cx) + 1) step idx

/-- The `n` words from `src` sorted (`msortGo`: the sorted words pushed last); the token after them. -/
@[export bp_msort] def msortC (cx t src n : UInt64) : UInt64 := msortGo (H := Hd cx) (T := Tk cx) src n t

/-- The distinct words among the last `n` words (increasing) pushed (`dedupGo`); the token after them. -/
@[export bp_dedup_last] def dedupLastC (cx t n : UInt64) : UInt64 :=
  dedupGo (H := Hd cx) (T := Tk cx) t (Ops.lenW (H := Hd cx) t - n) 0 n t

/-- The query phase (`queryStages`: every stage's opened fibers rebuilt, checked and folded, and
the final codeword's check), the coins from
scratch entry `c0`, the twiddle table at word `tb`, the sorted fiber indices from word `qb` (`nq`
of them), the commitment root the digest `rh`; the token after them. -/
@[export bp_query_stages] def queryStagesC (cx t c0 tb qb nq rh : UInt64) : UInt64 :=
  queryStages (H := Hd cx) (T := Tk cx) c0 tb qb nq rh t

/-- **The opening's verifier** (`verifyBoundAll`: by the binding word bare or inside a proof,
`verifyBoundC`, or `verifyBoundWC` when the statement carries a word claim) from the token `t`, the
commitment root the digest `rh`; the token after it. -/
@[export bp_verify_bound] def verifyBoundE (cx t rh : UInt64) : UInt64 :=
  verifyBoundAll (H := Hd cx) (T := Tk cx) rh t

end Dsig.Verifier.BinPcsC
