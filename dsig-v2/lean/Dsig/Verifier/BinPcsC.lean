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

The transcript's replay of an opening inside a proof (`BinPcsVerify.coinsBound`): `coinsBound`.
The checks (`colsOk`, the sum-check's last claim, grinding) and the query phase follow in this
module, over the same operations.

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

* `pext k i`: a `GF(2^320)` value the proof sends, as a handle: `k = 0` the lanes (claim `i / 64`,
  lane `i % 64`), `k = 1` the sum-check's rounds (round `i / 2`, `c0` at even `i`, `c2` at odd),
  `k = 2` the fold terms (`e0`, `e1` likewise), `k = 3` the final polynomial's coefficient `i`;
  zero past what the proof sends.
* `pword k i`: a word the proof sends: `k = 0` its lengths (`i` = `0` lanes, `1` sum-check rounds,
  `2` fold terms, `3` inner roots, `4` final coefficients, `5` openings, `6` canopies), `k = 1` the
  grinding nonce, `k = 2` word `i % 8` (little-endian) of inner root `i / 8`; zero past them.
* `push`, `get`, `len`: the scratch list of handles (only grows; `get t i` is entry `i` for
  `i < len t`). `pushW`, `getW`, `lenW`: the scratch list of words, the same way.
* `align`, `absorbWord t w`, `absorbExt t h` (its five limbs, `c₀` first), `drawExt t` (five drawn
  words as an element, pushed on the scratch list), `drawWord t` (one drawn word, read back with
  `drawn`): `BinTranscript`'s `align`, `absorb_word`, `absorb_ext`, `challenge_ext`, `draw_word`.
* `assertZero t h`: the evaluation is refused unless `h` is zero; the token unchanged.
* `claim k i`: the claims the opening is checked against: `k = 0` their number, `k = 1` the
  number of coordinates of claim `i`'s point; zero past them.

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

/-- The statement is a parameter set the code computes on exactly: `6 ≤ bitVars ≤ 70`, the rate
and every count small, `finalVars ≤ wordVars` and `finalVars ≤ 32`, `powBits ≤ 63`, one to 64
stages of at most 64 folds each, a stage-`0` fiber index of fewer than 64 bits, fewer than `2^24`
queries. -/
def wordsOk (H : Type) {T : Type} [Ops H T] : Bool :=
  6 ≤ bitVars H && bitVars H ≤ 70 && logInvRate H ≤ 63 && finalVars H ≤ wordVars H
    && finalVars H ≤ 32 && powBits H ≤ 63 && 1 ≤ nStages H
    && nStages H ≤ 64 && allFrom (nStages H) (fun j => fold H j ≤ 64) 0
    && fold H 0 ≤ d0 H && queryBits H < 64 && queries H < 0x1000000

section ops

variable {H T : Type} [Ops H T]

/-! ## The transcript's coins (`BinPcsVerify.coinsBound`) -/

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

/-- **The coins of an opening inside a proof** (`BinPcsVerify.coinsBound`): align, absorb the
lanes, draw `eta` and `alpha`, the fold rounds stage by stage with the inner roots between them,
absorb the final polynomial, the tail rounds, absorb the grinding nonce and draw the grinding word,
then the query indices. Pushed: `eta`, `alpha`, every round's pair (a tail round's as `(r, 0)`);
on the word list the grinding word, then the indices in the order drawn. -/
def coinsBound (t : T) : T :=
  let t := Ops.align (H := H) t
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

/-- `coinsBound` on a statement the code takes (`wordsOk`) and a token with `room`; else the
evaluation is refused. -/
def coinsBoundChecked (t : T) : T :=
  if wordsOk H && room (H := H) t then coinsBound (H := H) t else Ops.assertZero t (Ops.one : H)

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

end ops

/-! ## Exports -/

/-- `1` when the statement is one the code computes on exactly (`wordsOk`), else `0`. -/
@[export bp_words_ok] def wordsOkC (cx : UInt64) : UInt64 := if wordsOk (Hd cx) then 1 else 0

/-- The coins of an opening inside a proof (`coinsBound`) from the token `t`; the token after
them (`coinsBoundChecked`: words the code does not take refuse the evaluation at once). -/
@[export bp_coins_bound] def coinsBoundC (cx t : UInt64) : UInt64 :=
  coinsBoundChecked (H := Hd cx) (T := Tk cx) t

end Dsig.Verifier.BinPcsC
