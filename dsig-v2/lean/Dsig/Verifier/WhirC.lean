-- SPDX-License-Identifier: AGPL-3.0-or-later
/-! # The WHIR opening's verifier, as scalar code

The verifier of `crates/dsig-whir/src/verifier.rs` (`verify_rounds_with_round0_inner` and
`verify_rounds_core`: one opening, with or without zero knowledge, with or without grinding) written
so that `lean -c` turns it into C that needs no Lean runtime, in the form of
`Dsig.Verifier.BinPcsC`: every value is a `UInt64`, `Ext5` elements and digests are handles that the
operations of `Ops` combine, base-field elements are words, and every effect (the scratch lists, the
transcript, a refusal) goes through a token each operation takes and returns. `dsig-whir` compiles
this module with `lean-c-link` (its `build.rs`) and supplies the operations (`wh_*`,
`src/lean_arena.rs`).

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own).

## The statement's words (`word i`, zero past them)

| word | |
|---|---|
| 0 | the coordinates of a claim's point (`config.num_vars`) |
| 1 | `1` in zero-knowledge mode, else `0` |
| 2 | the variables of the committed polynomial (`vars`) |
| 3 | the out-of-domain points of the committed word (`ood0`) |
| 4 | the number of rounds |
| 5, 6 | `final_vars`, `final_dim` |
| 7 | the grinding bits of every round's query challenge |
| 8 | bit 0: the claims are absorbed here (`verify_claims_and_rounds_with_round0`); bit 1: the last round's leaves are sent without their pivot value (`COMPRESSED_FINAL_LEAVES`); bit 2: round `0`'s opening is the caller's to check (`round0_fold`) |
| `9 + 4 i` on | round `i`'s `fold_vars`, `log_domain`, `queries`, `ood_next` |

## The operations

* `zero`, `one`: handles of the field's constants.
* `claim k i`: `k = 0` the number of claims, `k = 1` the coordinates of claim `i`'s point; `cpt i j`,
  `cval i`: claim `i`'s coordinate `j` and its value, as handles; zero past them.
* `pext k r i`: a value the proof sends, as a handle: `k = 0` out-of-domain answer `i` of the
  committed word, `k = 1` coefficient `i` of the final polynomial, `k = 2` round `r`'s sum-check
  messages (`c0` of variable `i / 2` at even `i`, `c2` at odd), `k = 3` round `r`'s mask claim,
  `k = 4` round `r`'s out-of-domain answer `i`, `k = 5` extension value `i` of round `r`'s opening,
  `k = 6` base value `i` of round `r`'s opening as an element; zero past what the proof sends.
* `pword k r i`: a word of the proof: `k = 0` its lengths (`i` = `0` out-of-domain answers, `1`
  rounds, `2` final coefficients, `3` nonces), `k = 1` the nonce of round `r`, `k = 2` round `r`'s
  lengths (`i` = `0` sum-check messages, `1` a mask claim present, `2` a next root present, `3`
  out-of-domain answers, `4` base values, `5` extension values, `6` salts, `7` siblings); zero past
  them.
* `push`, `get`, `len`: the scratch list of handles (only grows; `get t i` is entry `i < len t`).
  `pushW`, `getW`, `lenW`: the scratch list of words; `pushD t w d` pushes the word `w` with the
  digest `d` beside it, which `getD t i` reads.
* `msgWord t w`, `msgExt t h`: a word, or an element's five limbs, appended to the pending message;
  `absorb t l`: the pending message absorbed under label `l` (`absorb_words`; `0` `whir/claims`,
  `1` `whir/claim-point`, `2` `whir/claim-value`, `3` `whir/ood`, `4` `whir/sumcheck`, `5`
  `whir/mask`, `6` `whir/final`, `7` `whir/pow`), and emptied; `absorbRoot t r`: round `r`'s next
  root absorbed (`absorb_bytes` under `whir/root`); `drawExt t`: a challenge of `Ext5`, pushed;
  `drawWord t`: a drawn word, pushed on the word list.
* `add`, `sub`, `mul`, `inv` (zero at zero): the field `Ext5`; `mulF h a` its product with the
  base-field word `a`; `isZero h`: `1` when `h` is zero, else `0`.
* `fmul a b`, `finv a`: the product and the inverse (zero at zero) in the base field, on canonical
  words.
* `fail t c`: the evaluation is refused with the class `c`; `bad t`: nonzero once it is refused.
* `leaf0 k b n`: the digest of leaf `k` of round `0`'s opening, over its base values `b, …,
  b + n - 1` (with the commitment's nonce, salt `k` and mask value `k` in zero-knowledge mode);
  `leafExt t b n`: the digest of the leaf of scratch entries `b, …, b + n - 1`; `node a b`: the
  digest of two children; `sib r j`: sibling `j` of round `r`'s opening; `root r`: the root round
  `r`'s opening is checked against (the commitment's at `0`, else round `r - 1`'s next root);
  `digEq a b`: `1` when two digests are equal, else `0`.
* `round0 t qb nq cb`: the caller's check of round `0`'s opening (statement word 8, bit 2) at the
  `nq` fiber indices from word `qb`, with the round's challenges from scratch entry `cb` (then `β`
  with a mask claim): its `nq` folded values pushed, or the evaluation refused with its class.

The token is `len t + 2^32 lenW t` in the compiled instance, and all ones once refused.

## The classes of a refusal (`WhirError`)

`1` `Claims`, `2` `Shape`, `3 + 256 r` `Merkle { round: r }`, `4` `FinalFold`, `5` `FinalClaim`,
`6 + 256 r` `ProofOfWork { round: r }`.
-/

namespace Dsig.Verifier.WhirC

set_option autoImplicit false

@[extern "wh_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "wh_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "wh_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "wh_claim", never_extract] opaque cClaim : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_cpt", never_extract] opaque cCpt : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_cval", never_extract] opaque cCval : UInt64 → UInt64 → UInt64
@[extern "wh_pext", never_extract] opaque cPext : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_pword", never_extract] opaque cPword : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_push_w", never_extract] opaque cPushW : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_push_d", never_extract] opaque cPushD : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_get_w", never_extract] opaque cGetW : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_get_d", never_extract] opaque cGetD : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_msg_word", never_extract] opaque cMsgWord : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_msg_ext", never_extract] opaque cMsgExt : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_absorb", never_extract] opaque cAbsorb : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_absorb_root", never_extract] opaque cAbsorbRoot : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_draw_ext", never_extract] opaque cDrawExt : UInt64 → UInt64 → UInt64
@[extern "wh_draw_word", never_extract] opaque cDrawWord : UInt64 → UInt64 → UInt64
@[extern "wh_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_sub", never_extract] opaque cSub : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_inv", never_extract] opaque cInv : UInt64 → UInt64 → UInt64
@[extern "wh_mul_f", never_extract] opaque cMulF : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_is_zero", never_extract] opaque cIsZero : UInt64 → UInt64 → UInt64
@[extern "wh_fmul", never_extract] opaque cFmul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_finv", never_extract] opaque cFinv : UInt64 → UInt64 → UInt64
@[extern "wh_fail", never_extract] opaque cFail : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_leaf0", never_extract] opaque cLeaf0 : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_leaf_ext", never_extract] opaque cLeafExt : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_node", never_extract] opaque cNode : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_sib", never_extract] opaque cSib : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_root", never_extract] opaque cRoot : UInt64 → UInt64 → UInt64
@[extern "wh_dig_eq", never_extract] opaque cDigEq : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wh_round0", never_extract] opaque cRound0 : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the code is written over: element handles `H`, digest handles `D`, tokens `T`. -/
class Ops (H : Type) (D : outParam Type) (T : outParam Type) where
  zero : H
  one : H
  word : UInt64 → UInt64
  claim : UInt64 → UInt64 → UInt64
  cpt : UInt64 → UInt64 → H
  cval : UInt64 → H
  pext : UInt64 → UInt64 → UInt64 → H
  pword : UInt64 → UInt64 → UInt64 → UInt64
  push : T → H → T
  get : T → UInt64 → H
  len : T → UInt64
  pushW : T → UInt64 → T
  pushD : T → UInt64 → D → T
  getW : T → UInt64 → UInt64
  getD : T → UInt64 → D
  lenW : T → UInt64
  msgWord : T → UInt64 → T
  msgExt : T → H → T
  absorb : T → UInt64 → T
  absorbRoot : T → UInt64 → T
  drawExt : T → T
  drawWord : T → T
  add : H → H → H
  sub : H → H → H
  mul : H → H → H
  inv : H → H
  mulF : H → UInt64 → H
  isZero : H → UInt64
  fmul : UInt64 → UInt64 → UInt64
  finv : UInt64 → UInt64
  fail : T → UInt64 → T
  bad : T → UInt64
  leaf0 : UInt64 → UInt64 → UInt64 → D
  leafExt : T → UInt64 → UInt64 → D
  node : D → D → D
  sib : UInt64 → UInt64 → D
  root : UInt64 → D
  digEq : D → D → UInt64
  round0 : T → UInt64 → UInt64 → UInt64 → T

/-- An element handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A digest handle of that evaluation. -/
def Dh (_ : UInt64) : Type := UInt64

/-- A token of that evaluation: the two scratch lists' lengths, or all ones once refused. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Dh cx) (Tk cx) where
  zero := cZero cx
  one := cOne cx
  word := cWord cx
  claim := cClaim cx
  cpt := cCpt cx
  cval := cCval cx
  pext := cPext cx
  pword := cPword cx
  push := cPush cx
  get := cGet cx
  len := fun (t : UInt64) => t &&& 0xffffffff
  pushW := cPushW cx
  pushD := cPushD cx
  getW := cGetW cx
  getD := cGetD cx
  lenW := fun (t : UInt64) => t >>> 32
  msgWord := cMsgWord cx
  msgExt := cMsgExt cx
  absorb := cAbsorb cx
  absorbRoot := cAbsorbRoot cx
  drawExt := cDrawExt cx
  drawWord := cDrawWord cx
  add := cAdd cx
  sub := cSub cx
  mul := cMul cx
  inv := cInv cx
  mulF := cMulF cx
  isZero := cIsZero cx
  fmul := cFmul cx
  finv := cFinv cx
  fail := cFail cx
  bad := fun (t : UInt64) => if t == 0xffffffffffffffff then 1 else 0
  leaf0 := cLeaf0 cx
  leafExt := cLeafExt cx
  node := cNode cx
  sib := cSib cx
  root := cRoot cx
  digEq := cDigEq cx
  round0 := cRound0 cx

theorem pred_lt {j : UInt64} (h : 0 < j) : (j - 1).toNat < j.toNat := by
  have h' : 0 < j.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

theorem sub_two_lt {n : UInt64} (h : 1 < n) : (n - 2).toNat < n.toNat := by
  have h' : 1 < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

theorem add_pred_lt {a b : UInt64} (h : 0 < a) : (a - 1).toNat + b.toNat < a.toNat + b.toNat := by
  have := pred_lt h; omega

theorem pred_add_lt {a b : UInt64} (h : 0 < b) : a.toNat + (b - 1).toNat < a.toNat + b.toNat := by
  have := pred_lt h; omega

theorem half_lt {n : UInt64} (h : 1 < n) : (n / 2).toNat < n.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_div]; simp; omega

theorem sub_half_lt {n : UInt64} (h : 1 < n) : (n - n / 2).toNat < n.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h
  have hd : (n / 2).toNat = n.toNat / 2 := by rw [UInt64.toNat_div]; simp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hd]; omega)), hd]
  simp at this; omega

theorem shr_one_lt {e : UInt64} (h : 0 < e) : (e >>> 1).toNat < e.toNat := by
  have h' : 0 < e.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]; omega

/-- `f i`, `f (i + 1)`, …, `n` steps on a state. -/
@[specialize] def forN {α : Type} (f : UInt64 → α → α) (i n : UInt64) (a : α) : α :=
  if h : 0 < n then forN f (i + 1) (n - 1) (f i a) else a
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Every `i` from `i` (`n` of them) has `p i`. -/
@[specialize] def allN (p : UInt64 → Bool) (i n : UInt64) : Bool :=
  if h : 0 < n then (if p i then allN p (i + 1) (n - 1) else false) else true
termination_by n.toNat
decreasing_by exact pred_lt h

/-! ## The classes of a refusal -/

@[inline] def eClaims : UInt64 := 1
@[inline] def eShape : UInt64 := 2
@[inline] def eMerkle (r : UInt64) : UInt64 := (r <<< (8 : UInt64)) + 3
@[inline] def eFinalFold : UInt64 := 4
@[inline] def eFinalClaim : UInt64 := 5
@[inline] def ePow (r : UInt64) : UInt64 := (r <<< (8 : UInt64)) + 6

/-! ## The statement -/

/-- Word `i` of the statement. -/
@[inline] def rd (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 := Ops.word H i

@[inline] def nVars (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 0
@[inline] def zkW (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 1
@[inline] def mVars (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 2
@[inline] def ood0 (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 3
@[inline] def nRounds (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 4
@[inline] def finalVars (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 5
@[inline] def finalDim (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 6
@[inline] def grind (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 7
@[inline] def modeW (H : Type) {D T : Type} [Ops H D T] : UInt64 := rd H 8
/-- Round `i`'s `fold_vars`, `log_domain`, `queries`, `ood_next`. -/
@[inline] def kOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 := rd H (9 + 4 * i)
@[inline] def dOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 := rd H (10 + 4 * i)
@[inline] def tOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 := rd H (11 + 4 * i)
@[inline] def sOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 := rd H (12 + 4 * i)

/-- The claims are absorbed by this code (`absorb_claims`). -/
@[inline] def absorbsClaims (H : Type) {D T : Type} [Ops H D T] : Bool := modeW H &&& 1 == 1
/-- The last round's leaves come without their pivot value. -/
@[inline] def compressed (H : Type) {D T : Type} [Ops H D T] : Bool := modeW H &&& 2 == 2
/-- Round `i`'s opening is the caller's to check: round `0` with statement word 8's bit 2. -/
@[inline] def custom (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : Bool := i == 0 && modeW H &&& 4 == 4

/-- `1` in the round that sends a mask claim (round `0` in zero-knowledge mode), else `0`. -/
@[inline] def maskOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 :=
  if zkW H == 1 && i == 0 then 1 else 0

/-- `1` when the schedule grinds, else `0`. -/
@[inline] def grinds (H : Type) {D T : Type} [Ops H D T] : UInt64 := if grind H == 0 then 0 else 1

/-- The folded variables of rounds `0, …, i - 1`. -/
def offOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 :=
  forN (fun j (acc : UInt64) => acc + kOf H j) 0 i 0

/-- The elements round `i`'s part of the transcript draws: its sum-check challenges, `β` with a
mask claim, and before the last round the next word's out-of-domain points and `γ`. -/
@[inline] def coinsOf (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : UInt64 :=
  kOf H i + maskOf H i + (if i + 1 < nRounds H then sOf H i + 1 else 0)

/-- Where round `i`'s drawn elements start on the scratch list, the opening's coins from `c0`:
after the committed word's out-of-domain points, `γ`, and the rounds before. -/
def cbOf (H : Type) {D T : Type} [Ops H D T] (c0 i : UInt64) : UInt64 :=
  forN (fun j (acc : UInt64) => acc + coinsOf H j) 0 i (c0 + ood0 H + 1)

/-- Where round `i`'s drawn words start on the word list, the opening's from `w0`: per round the
grinding word when the schedule grinds, then its `queries` fiber indices. -/
def wbOf (H : Type) {D T : Type} [Ops H D T] (w0 i : UInt64) : UInt64 :=
  forN (fun j (acc : UInt64) => acc + grinds H + tOf H j) 0 i w0

/-- The statement is a parameter set the code computes on exactly: 1 to 54 rounds, each folding at
most 16 variables of a domain of at most `2^54` points (the field's two-adicity) with fewer than
`2^20` queries and `2^16` out-of-domain points; at most 64 variables, a claim's point no longer;
the rounds' folds and `final_vars ≤ 16` make up the variables; 1 to `2^final_vars` final
coefficients; at most 30 grinding bits. -/
def wordsOk (H : Type) {D T : Type} [Ops H D T] : Bool :=
  1 ≤ nRounds H && nRounds H ≤ 54 && zkW H ≤ 1 && nVars H ≤ mVars H && mVars H ≤ 64
    && finalVars H ≤ 16 && 1 ≤ finalDim H && finalDim H ≤ (1 : UInt64) <<< finalVars H
    && grind H ≤ 30 && ood0 H ≤ 0xffff && modeW H ≤ 7
    && allN (fun i => kOf H i ≤ 16 && kOf H i ≤ dOf H i && dOf H i ≤ 54 && tOf H i ≤ 0xfffff
        && sOf H i ≤ 0xffff) 0 (nRounds H)
    && offOf H (nRounds H) + finalVars H == mVars H

/-- `WhirError::Claims` negated: 1 to `2^16` claims, each at a point of `num_vars` coordinates. -/
def claimsOk (H : Type) {D T : Type} [Ops H D T] : Bool :=
  let K := Ops.claim H 0 0
  1 ≤ K && K ≤ 0x10000 && allN (fun i => Ops.claim H 1 i == nVars H) 0 K

/-! ## The base field on words -/

/-- `p = 2^61 - 2^54 + 1` has `2^-1 = (p + 1) / 2`. -/
@[inline] def inv2W : UInt64 := 0xfe0000000000001

/-- A primitive `2^54`-th root of unity, `3^127` (`Fp::two_adic_generator(54)`, `p61Root2Pow54`). -/
@[inline] def root54 : UInt64 := 878887558841786394

/-- `x^(2^n)`. -/
def fsqN (H : Type) {D T : Type} [Ops H D T] (x n : UInt64) : UInt64 :=
  if h : 0 < n then fsqN H (Ops.fmul H x x) (n - 1) else x
termination_by n.toNat
decreasing_by exact pred_lt h

/-- The generator of the domain of `2^d` points (`Fp::two_adic_generator(d)`), `d ≤ 54`. -/
@[inline] def gen (H : Type) {D T : Type} [Ops H D T] (d : UInt64) : UInt64 := fsqN H root54 (54 - d)

/-- `acc · x^e` (`Fp::pow`). -/
def fpowGo (H : Type) {D T : Type} [Ops H D T] (x e acc : UInt64) : UInt64 :=
  if h : 0 < e then
    fpowGo H (Ops.fmul H x x) (e >>> 1) (if e &&& 1 == 1 then Ops.fmul H acc x else acc)
  else acc
termination_by e.toNat
decreasing_by exact shr_one_lt h

@[inline] def fpow (H : Type) {D T : Type} [Ops H D T] (x e : UInt64) : UInt64 := fpowGo H x e 1

section ops

variable {H D T : Type} [Ops H D T]

/-- Entry `k` from the end of the scratch list (`k = 1` the last). -/
@[inline] def top (t : T) (k : UInt64) : H := Ops.get t (Ops.len (H := H) t - k)

/-- The evaluation refused. -/
@[inline] def dead (t : T) : Bool := Ops.bad (H := H) t != 0

/-! ## The transcript's replay (`coins`)

Everything the verifier absorbs is the statement's or the proof's, so the transcript runs first,
on its own. Drawn elements are pushed on the scratch list in the order drawn (`cbOf`), drawn words
on the word list (`wbOf`): per round the grinding word when the schedule grinds, then one word per
query (a fiber index is its low `log_domain - fold_vars` bits; with no bits nothing is drawn and
the word is `0`). -/

/-- One message under label `lab`: the proof's values `pext k r i, …, pext k r (i + n - 1)`. -/
def absorbExts (lab k r i n : UInt64) (t : T) : T :=
  Ops.absorb (H := H) (forN (fun j t => Ops.msgExt t (Ops.pext (H := H) k r j)) i n t) lab

/-- `n` challenges drawn (`draw_exts`). -/
def drawN (n : UInt64) (t : T) : T := forN (fun _ t => Ops.drawExt (H := H) t) 0 n t

/-- The claims absorbed: their number, then each claim's point and value. -/
def absorbClaims (t : T) : T :=
  let K := Ops.claim H 0 0
  let t := Ops.absorb (H := H) (Ops.msgWord (H := H) t K) 0
  forN (fun i t =>
    let t := Ops.absorb (H := H) (forN (fun j t => Ops.msgExt t (Ops.cpt (H := H) i j)) 0 (Ops.claim H 1 i) t) 1
    Ops.absorb (H := H) (Ops.msgExt t (Ops.cval (H := H) i)) 2) 0 K t

/-- `check_grinding`'s transcript: with grinding, round `i`'s nonce absorbed and one word drawn. -/
def grindCoins (i : UInt64) (t : T) : T :=
  if grind H == 0 then t
  else Ops.drawWord (H := H) (Ops.absorb (H := H) (Ops.msgWord (H := H) t (Ops.pword H 1 i 0)) 7)

/-- `sample_queries`' transcript: round `i`'s `queries` words. -/
def queryCoins (i : UInt64) (t : T) : T :=
  let bits := dOf H i - kOf H i
  forN (fun _ t => if bits == 0 then Ops.pushW (H := H) t 0 else Ops.drawWord (H := H) t) 0 (tOf H i) t

/-- Round `i`'s transcript: per folded variable its message `(c0, c2)` and its challenge; the mask
claim and `β`; then, before the last round, the next root, the out-of-domain points, their
answers, the grinding and query words, and `γ`; in the last round the final polynomial, the
grinding and query words. -/
def roundCoins (i : UInt64) (t : T) : T :=
  let t := forN (fun j t =>
    Ops.drawExt (H := H) (Ops.absorb (H := H)
      (Ops.msgExt (Ops.msgExt t (Ops.pext (H := H) 2 i (2 * j))) (Ops.pext (H := H) 2 i (2 * j + 1))) 4))
    0 (kOf H i) t
  let t := if maskOf H i == 1 then
      Ops.drawExt (H := H) (Ops.absorb (H := H) (Ops.msgExt t (Ops.pext (H := H) 3 i 0)) 5)
    else t
  if i + 1 < nRounds H then
    let t := drawN (H := H) (sOf H i) (Ops.absorbRoot (H := H) t i)
    let t := absorbExts (H := H) 3 4 i 0 (sOf H i) t
    Ops.drawExt (H := H) (queryCoins (H := H) i (grindCoins (H := H) i t))
  else
    let t := absorbExts (H := H) 6 1 0 0 (finalDim H) t
    queryCoins (H := H) i (grindCoins (H := H) i t)

/-- **The transcript of an opening**, from a transcript that holds the statement: the claims when
this code absorbs them, the committed word's out-of-domain points, their answers, `γ`, then the
rounds. -/
def coins (t : T) : T :=
  let t := if absorbsClaims H then absorbClaims (H := H) t else t
  let t := drawN (H := H) (ood0 H) t
  let t := absorbExts (H := H) 3 0 0 0 (ood0 H) t
  let t := Ops.drawExt (H := H) t
  forN (fun i t => roundCoins (H := H) i t) 0 (nRounds H) t

/-! ## Polynomials and weights -/

/-- `1 - a - b + a b + a b`, the one-variable factor of `eq` (`poly::eq_eval`). -/
@[inline] def eq1 (a b : H) : H :=
  let ab := Ops.mul a b
  Ops.add (Ops.add (Ops.sub (Ops.sub Ops.one a) b) ab) ab

/-- `h(r)` for the sum-check message `(c0, c2)` of a round with claim `c` (`quadratic_step`). -/
@[inline] def quad (c c0 c2 r : H) : H :=
  Ops.add c0 (Ops.mul r (Ops.add (Ops.sub (Ops.sub (Ops.sub c c0) c0) c2) (Ops.mul r c2)))

/-- Push `y, y^2, y^4, …` (`n` entries): `pow_point`. -/
def pushPow (y : H) (n : UInt64) (t : T) : T :=
  if h : 0 < n then pushPow (Ops.mul y y) (n - 1) (Ops.push t y) else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- One step of `mle_eval_coeffs` at `p` on the `L` entries at `src` (read from `t0`): the
`(L + 1) / 2` entries `c[2j] + p c[2j + 1]` (`c[2j]` alone when it is the last) pushed. -/
def mleLayer (t0 : T) (src L : UInt64) (p : H) (t : T) : T :=
  forN (fun j t =>
    let lo := Ops.get (H := H) t0 (src + 2 * j)
    Ops.push t (if 2 * j + 1 < L then Ops.add lo (Ops.mul p (Ops.get (H := H) t0 (src + 2 * j + 1))) else lo))
    0 ((L + 1) / 2) t

/-- `mle_eval_coeffs` of the `L` entries at `src` at the coordinates `pb + j, …` (`n` of them):
each layer pushed after the one before, the value pushed last (zero for no entries). -/
def mleGo (pb j n src L : UInt64) (t : T) : T :=
  if h : 0 < n then
    let nb := Ops.len (H := H) t
    let t := mleLayer (H := H) t src L (Ops.get (H := H) t (pb + j)) t
    mleGo pb (j + 1) (n - 1) nb ((L + 1) / 2) t
  else Ops.push t (if L == 0 then (Ops.zero : H) else Ops.get (H := H) t src)
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **A weight term's value on the final polynomial** (`final_weighted_sum`'s term without its
coefficient): for the point of `mVars - off` coordinates at `pb`, entered when `off` variables
were bound, `eq(head, r[off..]) · P(tail)`, pushed last; every sum-check challenge lies at `ra`,
the final polynomial's coefficients at `fb`. -/
def termW (ra fb off pb : UInt64) (t : T) : T :=
  let head := mVars H - off - finalVars H
  let e := forN (fun j acc => Ops.mul acc (eq1 (Ops.get (H := H) t (pb + j)) (Ops.get (H := H) t (ra + off + j))))
    0 head (Ops.one : H)
  let t := mleGo (H := H) (pb + head) 0 (finalVars H) fb (finalDim H) t
  Ops.push t (Ops.mul e (top (H := H) t 1))

/-- One constraint enters the running sums: with `(c, σ, w)` the last three entries of `t0`, the
constraint's value `v`, and its term's value the last entry of `t`, push `(c g, σ + c v, w + c W)`. -/
def accum (t0 : T) (v g : H) (t : T) : T :=
  let c := top (H := H) t0 3
  let t' := Ops.push t (Ops.mul c g)
  let t' := Ops.push t' (Ops.add (top (H := H) t0 2) (Ops.mul c v))
  Ops.push t' (Ops.add (top (H := H) t0 1) (Ops.mul c (top (H := H) t 1)))

/-- A constraint `P(pow(y)) = v` entered at offset `off` with the running coefficient
(`accum` on its term). -/
def powTerm (ra fb off : UInt64) (y v g : H) (t0 : T) : T :=
  let pb := Ops.len (H := H) t0
  accum (H := H) t0 v g (termW (H := H) ra fb off pb (pushPow (H := H) y (mVars H - off) t0))

/-- **The claims and the committed word's out-of-domain answers combined**
(`verify_rounds_with_round0_inner`): from `(1, 0, 0)`, claim `i` enters with its point
`(z, 0, …)` and value, then answer `j` with `pow(ω_j)`, each with the next power of `γ`. The
coins lie from `c0`. The last three entries are then `(γ^n, σ, w)`. -/
def claimTerms (c0 ra fb : UInt64) (t : T) : T :=
  let g := Ops.get (H := H) t (c0 + ood0 H)
  let t := Ops.push (Ops.push (Ops.push t (Ops.one : H)) (Ops.zero : H)) (Ops.zero : H)
  let t := forN (fun i t0 =>
    let pb := Ops.len (H := H) t0
    let t := forN (fun j t => Ops.push t (Ops.cpt (H := H) i j)) 0 (mVars H) t0
    accum (H := H) t0 (Ops.cval (H := H) i) g (termW (H := H) ra fb 0 pb t)) 0 (Ops.claim H 0 0) t
  forN (fun j t0 => powTerm (H := H) ra fb 0 (Ops.get (H := H) t0 (c0 + j)) (Ops.pext (H := H) 0 0 j) g t0)
    0 (ood0 H) t

/-! ## The drawn fiber indices sorted, without repeats (`sample_queries`) -/

/-- Push the words `b + i, …` (`n` of them), read from `t0`. -/
def copyGo (t0 : T) (b i n : UInt64) (t : T) : T :=
  forN (fun j t => Ops.pushW (H := H) t (Ops.getW (H := H) t0 (b + j))) i n t

/-- The merge of the words `i, …` (`ni` of them) and `j, …` (`nj`), read from `t0`, pushed: of the
two first words the left one when it is at most the right one. -/
def mergeGo (t0 : T) (i ni j nj : UInt64) (t : T) : T :=
  if h : 0 < ni then
    if h' : 0 < nj then
      let a := Ops.getW (H := H) t0 i
      let b := Ops.getW (H := H) t0 j
      if a ≤ b then mergeGo t0 (i + 1) (ni - 1) j nj (Ops.pushW (H := H) t a)
      else mergeGo t0 i ni (j + 1) (nj - 1) (Ops.pushW (H := H) t b)
    else copyGo (H := H) t0 0 i ni t
  else copyGo (H := H) t0 0 j nj t
termination_by ni.toNat + nj.toNat
decreasing_by
  · exact add_pred_lt h
  · exact pred_add_lt h'

/-- **Merge sort** of the words `src, …` (`n` of them): the first `n / 2` sorted, then the rest,
each pushing its sorted words last, then the two merged. It pushes the `n` words sorted last. -/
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

/-- The distinct words among the words `b, …` (`n` of them, increasing), read from `t0`, pushed:
each that is the last or differs from the next. -/
def dedupGo (t0 : T) (b n : UInt64) (t : T) : T :=
  forN (fun i t =>
    let a := Ops.getW (H := H) t0 (b + i)
    if i + 1 == n || a != Ops.getW (H := H) t0 (b + i + 1) then Ops.pushW (H := H) t a else t) 0 n t

/-- **Round `i`'s drawn fiber indices, sorted**: its drawn words from `rawb`, each cut to the low
`log_domain - fold_vars` bits, then sorted; the sorted indices are the last `queries` words. -/
def queriesC (i rawb : UInt64) (t : T) : T :=
  let n := tOf H i
  let mask := ((1 : UInt64) <<< (dOf H i - kOf H i)) - 1
  let mb := Ops.lenW (H := H) t
  let t := forN (fun j t => Ops.pushW (H := H) t (Ops.getW (H := H) t (rawb + j) &&& mask)) 0 n t
  msortGo (H := H) mb n t

/-! ## The Merkle openings (`root_from_opening`)

A level of a climb lies on the word list: a node's heap index, its digest beside it. -/

/-- What a refused climb pushes last: no sibling cursor is `2^64 - 1`. -/
@[inline] def stopW : UInt64 := 0xffffffffffffffff

/-- One level of round `r`'s climb on the `n` nodes from node `i` of the level at `lb` (read from
`t0`), the opening's siblings from the cursor `sc` (`ns` of them): a node with its partner, or with
the next sibling; the next level's nodes pushed, then the cursor after the siblings used. A lone
node with no sibling left pushes `stopW`. -/
def climbGo (t0 : T) (r lb ns i n sc : UInt64) (t : T) : T :=
  if h : 0 < n then
    let nd := Ops.getW (H := H) t0 (lb + i)
    let d := Ops.getD (H := H) t0 (lb + i)
    let p := nd >>> 1
    if h2 : (decide (1 < n) && Ops.getW (H := H) t0 (lb + i + 1) == nd ^^^ 1) = true then
      climbGo t0 r lb ns (i + 2) (n - 2) sc
        (Ops.pushD (H := H) t p (Ops.node (H := H) d (Ops.getD (H := H) t0 (lb + i + 1))))
    else if sc < ns then
      let s := Ops.sib (H := H) r sc
      climbGo t0 r lb ns (i + 1) (n - 1) (sc + 1)
        (Ops.pushD (H := H) t p (if nd &&& 1 == 0 then Ops.node (H := H) d s else Ops.node (H := H) s d))
    else Ops.pushW (H := H) t stopW
  else Ops.pushW (H := H) t sc
termination_by n.toNat
decreasing_by
  · exact sub_two_lt (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1)
  · exact pred_lt h

/-- `rem` levels of round `r`'s climb, the level's `m` nodes at `lb`, the siblings (`ns` of them)
from the cursor `sc`: `climbGo` per level; after the last level its first node and the cursor
pushed again. A refused level ends it (`stopW` pushed last). -/
def climbAll (r ns rem lb m sc : UInt64) (t : T) : T :=
  if h : 0 < rem then
    let nb := Ops.lenW (H := H) t
    let t := climbGo (H := H) t r lb ns 0 m sc t
    let e := Ops.lenW (H := H) t - 1
    let c := Ops.getW (H := H) t e
    if c == stopW then t else climbAll r ns (rem - 1) nb (e - nb) c t
  else Ops.pushW (H := H) (Ops.pushD (H := H) t 0 (Ops.getD (H := H) t lb)) sc
termination_by rem.toNat
decreasing_by exact pred_lt h

/-- **The root of round `r`'s opening is the round's root** (`root_from_opening` at height `h` is
`Some` of it), the leaves' `m` nodes (fiber index, leaf digest) at `lb`, increasing and below
`2^h`; else the evaluation is refused with `Merkle { round: r }`. -/
def rootCheck (r h lb m : UInt64) (t : T) : T :=
  let ns := Ops.pword H 2 r 7
  if m == 0 then Ops.fail (H := H) t (eMerkle r)
  else if h == 0 then
    if m == 1 && Ops.getW (H := H) t lb == 0 && ns == 0
        && Ops.digEq (H := H) (Ops.getD (H := H) t lb) (Ops.root (H := H) r) == 1 then t
    else Ops.fail (H := H) t (eMerkle r)
  else
    let nb := Ops.lenW (H := H) t
    let t := forN (fun j t =>
      Ops.pushD (H := H) t (((1 : UInt64) <<< h) + Ops.getW (H := H) t (lb + j)) (Ops.getD (H := H) t (lb + j)))
      0 m t
    let t := climbAll (H := H) r ns h nb m 0 t
    let e := Ops.lenW (H := H) t - 1
    let c := Ops.getW (H := H) t e
    if c != stopW && c == ns && Ops.digEq (H := H) (Ops.getD (H := H) t (e - 1)) (Ops.root (H := H) r) == 1 then t
    else Ops.fail (H := H) t (eMerkle r)

/-! ## The folds of an opened fiber (`fold_fiber`, `recover_folded_leaf`) -/

/-- Entries `s, …, s + n - 1` of one fold of a fiber by `r`, from the layer at `src` (read from
`t0`): entry `s` is `(a + b) / 2 + r (a - b) scale` for the pair `a`, `b` at `s`, `s + half`, the
scale `1 / (2 x)` at the pair's point, `zinv` times the one before. -/
def foldLayer (t0 : T) (src half : UInt64) (r : H) (scale zinv s n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let a := Ops.get (H := H) t0 (src + s)
    let b := Ops.get (H := H) t0 (src + s + half)
    foldLayer t0 src half r (Ops.fmul H scale zinv) zinv (s + 1) (n - 1)
      (Ops.push t (Ops.add (Ops.mulF (Ops.add a b) inv2W) (Ops.mul r (Ops.mulF (Ops.sub a b) scale))))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The fold of a fiber** (`fold_fiber`): the `2 half` values at `src` folded by the challenges
`rb + j, …` (`n` of them, halving each time), `xinv` and `zinv` the inverses of the fiber's first
point and of its generator; each layer pushed after the one before, the value pushed last. -/
def foldGo (rb j n src half xinv zinv : UInt64) (t : T) : T :=
  if h : 0 < n then
    let nb := Ops.len (H := H) t
    let t := foldLayer (H := H) t src half (Ops.get (H := H) t (rb + j)) (Ops.fmul H xinv inv2W) zinv 0 half t
    foldGo rb (j + 1) (n - 1) nb (half >>> 1) (Ops.fmul H xinv xinv) (Ops.fmul H zinv zinv) t
  else Ops.push t (Ops.get (H := H) t src)
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Half of a step of `fold_fiber_weights_into` at challenge `r`: entry `s` of the layer at `src`
times `1 / 2 + r scale` (`sign = 0`) or `1 / 2 - r scale` (else), `s` from `s` (`n` entries). -/
def wLayer (t0 : T) (src : UInt64) (r : H) (sign scale zinv s n : UInt64) (t : T) : T :=
  if h : 0 < n then
    let tt := Ops.mulF r scale
    let hf := Ops.mulF (Ops.one : H) inv2W
    let w := if sign == 0 then Ops.add hf tt else Ops.sub hf tt
    wLayer t0 src r sign (Ops.fmul H scale zinv) zinv (s + 1) (n - 1)
      (Ops.push t (Ops.mul (Ops.get (H := H) t0 (src + s)) w))
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- **The fold's weights** (`fold_fiber_weights_into`): from the `2^u` weights at `src`, the
challenges `rb + n - 1` down to `rb`, each doubling the weights (the squares `xinv^(2^i)`,
`zinv^(2^i)` of the fiber's inverse point and generator at challenge `i`); the weights of the
whole fold are the last pushed. -/
def wGo (rb xinv zinv u n src : UInt64) (t : T) : T :=
  if h : 0 < n then
    let i := n - 1
    let r := Ops.get (H := H) t (rb + i)
    let sc := Ops.fmul H (fsqN H xinv i) inv2W
    let zi := fsqN H zinv i
    let half := (1 : UInt64) <<< u
    let nb := Ops.len (H := H) t
    let t := wLayer (H := H) t src r 0 sc zi 0 half t
    let t := wLayer (H := H) t src r 1 sc zi 0 half t
    wGo rb xinv zinv (u + 1) (n - 1) nb t
  else t
termination_by n.toNat
decreasing_by exact pred_lt h

/-- The largest `p < n` whose weight at `wb + p` is not zero, `0` when no other is
(`fold_fiber_pivot`: the weights sum to one). -/
def pivotGo (t0 : T) (wb n : UInt64) : UInt64 :=
  if h : 1 < n then
    if Ops.isZero (Ops.get (H := H) t0 (wb + (n - 1))) == 1 then pivotGo t0 wb (n - 1) else n - 1
  else 0
termination_by n.toNat
decreasing_by exact pred_lt (UInt64.lt_trans (by decide) h)

/-- Value `s` of a leaf sent without its value at `pv`: the opening's extension value at
`rbase + s` before the pivot, at `rbase + s - 1` after it. -/
@[inline] def reducedAt (r rbase pv s : UInt64) : H :=
  Ops.pext (H := H) 5 r (rbase + (if s < pv then s else s - 1))

/-- **A leaf sent without its pivot value, recovered** (`recover_folded_leaf`): the `width - 1`
values of round `r`'s opening from `rbase`, the fold's weights the `width` entries at `wb`, the
fold's value `expected`; the `width` values of the whole leaf pushed last. -/
def recoverLeaf (r rbase wb width : UInt64) (expected : H) (t : T) : T :=
  let pv := pivotGo (H := H) t wb width
  let part := forN (fun s acc =>
    if s == pv then acc else Ops.add acc (Ops.mul (Ops.get (H := H) t (wb + s)) (reducedAt (H := H) r rbase pv s)))
    0 width (Ops.zero : H)
  let missing := Ops.mul (Ops.sub expected part) (Ops.inv (Ops.get (H := H) t (wb + pv)))
  forN (fun s t => Ops.push t (if s == pv then missing else reducedAt (H := H) r rbase pv s)) 0 width t

/-- `horner` of the `n` coefficients at `fb` at `y`. -/
def hornerC (t0 : T) (fb n : UInt64) (y : H) : H :=
  forN (fun u acc => Ops.add (Ops.mul acc y) (Ops.get (H := H) t0 (fb + (n - 1 - u)))) 0 n (Ops.zero : H)

/-! ## A round's checks -/

/-- Round `i`'s shape (`verify_rounds_core`'s first check of a round). -/
def roundShapeOk (H : Type) {D T : Type} [Ops H D T] (i : UInt64) : Bool :=
  Ops.pword H 2 i 0 == kOf H i && Ops.pword H 2 i 1 == maskOf H i
    && Ops.pword H 2 i 2 == (if i + 1 < nRounds H then 1 else 0) && Ops.pword H 2 i 3 == sOf H i

/-- The lengths of round `i`'s opening of `nq` whole leaves (`folded_values_at`): in round `0` the
base values, and a mask value and a salt per leaf in zero-knowledge mode; later the extension
values. -/
def openShapeOk (H : Type) {D T : Type} [Ops H D T] (i nq : UInt64) : Bool :=
  let w := (1 : UInt64) <<< kOf H i
  if i == 0 then
    Ops.pword H 2 i 4 == nq * w && Ops.pword H 2 i 5 == nq * zkW H && Ops.pword H 2 i 6 == nq * zkW H
  else Ops.pword H 2 i 4 == 0 && Ops.pword H 2 i 5 == nq * w && Ops.pword H 2 i 6 == 0

/-- The lengths of the last round's opening of `nq` leaves without their pivot values
(`verify_compressed_final`). -/
def cmpShapeOk (H : Type) {D T : Type} [Ops H D T] (i nq : UInt64) : Bool :=
  let w := (1 : UInt64) <<< kOf H i
  Ops.pword H 2 i 4 == 0 && Ops.pword H 2 i 5 == nq * (w - 1) && Ops.pword H 2 i 6 == 0

/-- **Round `i`'s opening of whole leaves, checked** (`folded_values_at` before its folds): its
lengths, else `Shape`; its values pushed (`2^k` a leaf, base values as elements in round `0`); the
leaves' digests at the fiber indices `qb + j` (`nq` of them); the climb to the round's root, else
`Merkle`. The values lie from the scratch length before the call. When the opening is the caller's
to check (`custom`), its check instead (`round0`), which pushes one folded value a fiber there. -/
def openCheck (i cb qb nq : UInt64) (t : T) : T :=
  if custom H i then Ops.round0 (H := H) t qb nq cb
  else if openShapeOk H i nq then
    let k := kOf H i
    let w := (1 : UInt64) <<< k
    let ob := Ops.len (H := H) t
    let t := forN (fun j t => Ops.push t (Ops.pext (H := H) (if i == 0 then 6 else 5) i j)) 0 (nq * w) t
    let lb := Ops.lenW (H := H) t
    let t := forN (fun j t =>
      Ops.pushD (H := H) t (Ops.getW (H := H) t (qb + j))
        (if i == 0 then Ops.leaf0 (H := H) j (j * w) w else Ops.leafExt (H := H) t (ob + j * w) w)) 0 nq t
    rootCheck (H := H) i (dOf H i - k) lb nq t
  else Ops.fail (H := H) t eShape

/-- The value of fiber `j` of round `i` (`fold_opened`): the fold of its `2^k` values at
`ob + j 2^k` by the round's challenges at `cb`, plus `β` times its mask value with a mask claim;
`q` its index. The fold's layers pushed, the value last. The caller's value `ob + j` when the
opening is the caller's to check. -/
def fiberValue (i cb ob j q : UInt64) (t : T) : T :=
  if custom H i then Ops.push t (Ops.get (H := H) t (ob + j)) else
  let k := kOf H i
  let w := (1 : UInt64) <<< k
  let xinv := Ops.finv H (fpow H (gen H (dOf H i)) q)
  let zinv := Ops.finv H (gen H k)
  let t := foldGo (H := H) cb 0 k (ob + j * w) (w >>> 1) xinv zinv t
  if maskOf H i == 1 then
    Ops.push t (Ops.add (top (H := H) t 1) (Ops.mul (Ops.get (H := H) t (cb + k)) (Ops.pext (H := H) 5 i j)))
  else t

/-- The point fiber `q` of round `i` folds to, as an element (`fiber_point`). -/
@[inline] def fiberPt (i q : UInt64) : H :=
  Ops.mulF (Ops.one : H) (fpow H (gen H (dOf H i - kOf H i)) q)

/-- **The shift constraints of round `i` before the last** (`verify_rounds_core`): with `(σ, w)`
the claim after the round's sum-check and the weights' running sum, from `(γ, σ, w)` the next
word's out-of-domain answers enter at its points, then each fiber's value at its fiber point, all
at offset `off`. The fiber indices lie at `qb` (`nq` of them), their values at `ob`. The last two
entries are then the new `(σ, w)`. -/
def shiftTerms (ra fb i cb qb nq ob off : UInt64) (sigma wacc : H) (t : T) : T :=
  let k := kOf H i
  let ob0 := cb + k + maskOf H i
  let g := Ops.get (H := H) t (ob0 + sOf H i)
  let t := Ops.push (Ops.push (Ops.push t g) sigma) wacc
  let t := forN (fun j t0 =>
    powTerm (H := H) ra fb off (Ops.get (H := H) t0 (ob0 + j)) (Ops.pext (H := H) 4 i j) g t0) 0 (sOf H i) t
  forN (fun j t0 =>
    let q := Ops.getW (H := H) t0 (qb + j)
    let t := fiberValue (H := H) i cb ob j q t0
    let v := top (H := H) t 1
    let pb := Ops.len (H := H) t
    accum (H := H) t0 v g
      (termW (H := H) ra fb off pb (pushPow (H := H) (fiberPt (H := H) i q) (mVars H - off) t))) 0 nq t

/-- **The last round's fibers against the final polynomial** (`FinalFold`): each fiber's value is
the final polynomial (its coefficients at `fb`) at the fiber's point. -/
def finalFolds (fb i cb qb nq ob : UInt64) (t : T) : T :=
  forN (fun j t0 =>
    if dead (H := H) t0 then t0
    else
      let q := Ops.getW (H := H) t0 (qb + j)
      let t := fiberValue (H := H) i cb ob j q t0
      if Ops.isZero (Ops.sub (hornerC (H := H) t fb (finalDim H) (fiberPt (H := H) i q)) (top (H := H) t 1)) == 1
      then t else Ops.fail (H := H) t eFinalFold) 0 nq t

/-- **The last round's opening of leaves without their pivot values**
(`verify_compressed_final`): its lengths, else `Shape`; per fiber the final polynomial at its
point, the fold's weights, the leaf recovered and its digest; the climb to the round's root, else
`Merkle`. -/
def cmpCheck (fb i cb qb nq : UInt64) (t : T) : T :=
  if cmpShapeOk H i nq then
    let k := kOf H i
    let w := (1 : UInt64) <<< k
    let zinv := Ops.finv H (gen H k)
    let lb := Ops.lenW (H := H) t
    let t := forN (fun j t =>
      let q := Ops.getW (H := H) t (qb + j)
      let expected := hornerC (H := H) t fb (finalDim H) (fiberPt (H := H) i q)
      let xinv := Ops.finv H (fpow H (gen H (dOf H i)) q)
      let src := Ops.len (H := H) t
      let t := wGo (H := H) cb xinv zinv 0 k src (Ops.push t (Ops.one : H))
      let fl := Ops.len (H := H) t
      let t := recoverLeaf (H := H) i (j * (w - 1)) (fl - w) w expected t
      Ops.pushD (H := H) t q (Ops.leafExt (H := H) t fl w)) 0 nq t
    rootCheck (H := H) i (dOf H i - k) lb nq t
  else Ops.fail (H := H) t eShape

/-- **Round `i`'s checks** (`verify_rounds_core`'s loop body), on a token whose last two entries
are the claim `σ` and the weights' running sum `w`: the round's shape; the sum-check steps and the
mask step; the grinding word's low bits; the fiber indices; the opening; then the shift
constraints (before the last round) or the final polynomial's checks. The coins lie from `c0` and
`w0`, the sum-check challenges at `ra`, the final polynomial at `fb`. The last two entries are
then the new `(σ, w)`. -/
def roundCheck (c0 w0 ra fb i : UInt64) (t : T) : T :=
  if !roundShapeOk H i then Ops.fail (H := H) t eShape
  else
    let k := kOf H i
    let cb := cbOf H c0 i
    let wb := wbOf H w0 i
    let wacc := top (H := H) t 1
    let sigma := forN (fun j s =>
      quad s (Ops.pext (H := H) 2 i (2 * j)) (Ops.pext (H := H) 2 i (2 * j + 1)) (Ops.get (H := H) t (cb + j)))
      0 k (top (H := H) t 2)
    let sigma := if maskOf H i == 1 then
        Ops.add sigma (Ops.mul (Ops.get (H := H) t (cb + k)) (Ops.pext (H := H) 3 i 0))
      else sigma
    if grind H != 0 && Ops.getW (H := H) t wb &&& (((1 : UInt64) <<< grind H) - 1) != 0 then
      Ops.fail (H := H) t (ePow i)
    else
      let t := queriesC (H := H) i (wb + grinds H) t
      let qb := Ops.lenW (H := H) t
      let t := dedupGo (H := H) t (qb - tOf H i) (tOf H i) t
      let nq := Ops.lenW (H := H) t - qb
      if i + 1 < nRounds H then
        let ob := Ops.len (H := H) t
        let t := openCheck (H := H) i cb qb nq t
        if dead (H := H) t then t
        else shiftTerms (H := H) ra fb i cb qb nq ob (offOf H (i + 1)) sigma wacc t
      else if i == 0 || !compressed H then
        let ob := Ops.len (H := H) t
        let t := openCheck (H := H) i cb qb nq t
        if dead (H := H) t then t
        else
          let t := finalFolds (H := H) fb i cb qb nq ob t
          if dead (H := H) t then t else Ops.push (Ops.push t sigma) wacc
      else
        let t := cmpCheck (H := H) fb i cb qb nq t
        if dead (H := H) t then t else Ops.push (Ops.push t sigma) wacc

/-! ## The verifier, one entry -/

/-- The proof's lengths (`verify_rounds_core`'s first check): a round per round of the schedule,
`final_dim` final coefficients, a nonce per round when the schedule grinds and none otherwise. -/
def shapeOk (H : Type) {D T : Type} [Ops H D T] : Bool :=
  Ops.pword H 0 0 1 == nRounds H && Ops.pword H 0 0 2 == finalDim H
    && Ops.pword H 0 0 3 == grinds H * nRounds H

/-- **The checks of an opening on the transcript's coins** (pushed from `c0` on the scratch list
and `w0` on the word list): the proof's lengths; every sum-check challenge pushed again, in order;
the final polynomial pushed; the claims combined (`claimTerms`); the rounds (`roundCheck`); and
the final polynomial under the weights is the claim, else `FinalClaim`. -/
def checks (c0 w0 : UInt64) (t : T) : T :=
  if !shapeOk H then Ops.fail (H := H) t eShape
  else
    let ra := Ops.len (H := H) t
    let t := forN (fun i t =>
      forN (fun j t => Ops.push t (Ops.get (H := H) t (cbOf H c0 i + j))) 0 (kOf H i) t) 0 (nRounds H) t
    let fb := Ops.len (H := H) t
    let t := forN (fun j t => Ops.push t (Ops.pext (H := H) 1 0 j)) 0 (finalDim H) t
    let t := claimTerms (H := H) c0 ra fb t
    let t := forN (fun i t => if dead (H := H) t then t else roundCheck (H := H) c0 w0 ra fb i t) 0 (nRounds H) t
    if dead (H := H) t then t
    else if Ops.isZero (Ops.sub (top (H := H) t 1) (top (H := H) t 2)) == 1 then t
    else Ops.fail (H := H) t eFinalClaim

/-- **The opening's verifier** (`verify_rounds_with_round0_inner` after `check_canonical`), from a
transcript that holds the statement: a statement the code takes (`wordsOk`), else `Shape`; the
claims (`claimsOk`), else `Claims`; `ood0` out-of-domain answers, else `Shape`; the transcript's
replay (`coins`); the checks on its coins (`checks`). -/
def verifyC (t : T) : T :=
  if !wordsOk H then Ops.fail (H := H) t eShape
  else if !claimsOk H then Ops.fail (H := H) t eClaims
  else if Ops.pword H 0 0 0 != ood0 H then Ops.fail (H := H) t eShape
  else
    let c0 := Ops.len (H := H) t
    let w0 := Ops.lenW (H := H) t
    checks (H := H) c0 w0 (coins (H := H) t)

end ops

/-! ## Exports -/

/-- **The opening's verifier** (`verifyC`) from the token `t`; the token after it, all ones when
the evaluation is refused. -/
@[export wh_verify] def verifyE (cx t : UInt64) : UInt64 := verifyC (H := Hd cx) (T := Tk cx) t

end Dsig.Verifier.WhirC
