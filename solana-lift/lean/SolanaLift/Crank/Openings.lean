-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Transcript
import SolanaLift.Crank.Upload

/-!
# The openings, and a call of the check

After the program: the queries in order, each once, and the factors of the folds (`factorsF`); for each stage the fibers that the queries read, folded and hashed (`leavesF`, `leafF`), and the tree over
them, from the leaves up to the root that the transcript has (`treeF`); last, that what the folds leave is the final polynomial's values (`finalF`). Each goes on from where the check is and sets `mGo` when
its phase is over. `crank` is the instruction.
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## Where the scratch has what -/

def places (stage : E) : E := at_ mQuery + band stage 1 * lit (8 * maxQueries)
def folds (stage : E) : E := at_ mQuery + (band stage 1 * 3 + 3) * lit (8 * maxQueries)
def digests : E := at_ mQuery + lit (8 * 9 * maxQueries)
def nodes : E := at_ mQuery + lit (8 * 2 * maxQueries)
def stageVars (s : E) : E := w8 (at_ mKey + lit (8 * kStageVars) + shl s 3)
/-- The words of step `t`, of which there are one fewer each step. -/
def stepAt (t : E) : E := at_ mKey + shl (k kSteps + t * k kDomain - shr (t * (t - 1)) 1) 3
/-- `d := ` how many variables the stages before `s` fold. -/
def foldsBefore (d i : Nat) (s : E) : Stm := put d 0 ++ forTo i 0 s (put d (at_ d + stageVars (at_ i)))
def factorRow (t : E) : E := at_ mFactors + t * lit (24 * factorVars)

/-! ## The queries and the factors -/

/-- Of the `eN` words at `eP`, masked with `eX`, each once and in order at `eQ`; `eN` is how many. The words above that many are free. -/
def sortF : Code :=
  .seq [ldm r6 eP, ldm r1 eN, lsh r1 3, add r1 r6, ldm r7 eQ, mov r8 r7] <| .all [
    -- `r6` the next word, up to the end at `-8`; `r7` the first place, `r8` the end of those there.
    .ops [st64 fp (-8) r1],
    .loop (.all [
      .ops [ld64 r1 r6 0, ldm r0 eX, and r1 r0, mov r2 r8, movi r5 0],
      -- `r2` goes down to where the word belongs.
      .loop (.all [.ops [movi r4 0], .unless ⟨.eq, r2, .reg r7⟩ (.all [.ops [ld64 r3 r2 (-8)], .unless ⟨.le, r3, .reg r1⟩ [addi r2 (-8), movi r4 1], .unless ⟨.ne, r3, .reg r1⟩ [movi r5 1]])]) ⟨.ne, r4, .imm 0⟩,
      .unless ⟨.ne, r5, .imm 0⟩ (.all [
        .ops [mov r3 r8],
        .unless ⟨.eq, r3, .reg r2⟩ <| .loop [ld64 r0 r3 (-8), st64 r3 0 r0, addi r3 (-8)] ⟨.ne, r3, .reg r2⟩,
        .ops [st64 r2 0 r1, addi r8 8]]),
      .ops [addi r6 8, ld64 r0 fp (-8)]]) ⟨.ne, r6, .reg r0⟩,
    .ops [sub r8 r7, rsh r8 3, stm eN r8], fine]

def fT := V 13 0
def fI := V 13 1
def fAll := V 13 2
def fLen := V 13 3
def fSteps := V 13 4
def fRow := V 13 5
def fAt := V 13 6
def fG := V 13 7

/-- The queries in order, each once; then by fold the factor `x_j + alpha + beta y_j` at `0` and what each bit of `j` adds. The check's place: folds done and one more. -/
def factorsF : Stm := .all [
  put fG 1,
  .unless (ne (pl 0) 0) <| .all [
    put fG 0,
    take (k kQueries * k kQueries * 10 + k kQueries * 200) <| .all [
      put eP (at_ mDraws + shl (k kQueryDraws) 3), put eN (k kQueries), put eX (shl 1 (k kDomain - stageVars 0) - 1), put eQ (places 0), .call fSort, setPl 3 (at_ eN), setPl 0 1, put fG 1]],
  .unless (eq (at_ fG) 0) <| .all [
    foldsBefore fAll fI (k kStages),
    eachWhile fG (le (pl 0) (at_ fAll)) ((k kDomain + 1 - pl 0) * lit (pScaled + 200) + 2000) (.all [
      put fT (pl 0 - 1), put fAt (at_ mDraws + shl (w8 (at_ mKey + shl (k kFolds + at_ fT) 3)) 3), valueS (lit v1) (at_ fAt), valueS (lit v2) (at_ fAt + 24),
      put fLen (k kDomain - at_ fT), put fSteps (stepAt (at_ fT)), put fRow (factorRow (at_ fT)),
      scaleAccS (lit v1) (lit v2) (w8 (at_ fSteps + shl (at_ fLen) 3)), .st .b8 (lit v1) 0 (bxor (w8 (lit v1)) (w8 (at_ fSteps))), cp (at_ fRow) (lit v1),
      forTo fI 0 (at_ fLen - 1) (.all [
        cp (lit v3) (lit v2), .unless (eq (at_ fI) 0) (scaleS (lit v3) (lit v2) (w8 (at_ fSteps + shl (at_ fLen + at_ fI) 3))),
        .st .b8 (lit v3) 0 (bxor (w8 (lit v3)) (w8 (at_ fSteps + shl (at_ fI) 3) 8)), cp (nth (at_ fRow) (at_ fI + 1)) (lit v3)]),
      setPl 0 (at_ fT + 2)]),
    when (gt (pl 0) (at_ fAll)) <| .all [
      put fI (pl 3), setCk cPhase (lit phLeaves), zero 72 (at_ mC) (8 * cAt), setPl 2 (k kAbsorbed), setPl 3 (at_ fI), put mGo 1]]]

/-! ## The fibers -/

/-- `domain, be64 tree, be64 level, be64 index, 0`, of which all but the index are small. -/
def header (domain : E) (tree level index : E) : Stm := .all [
  .st .b8 (lit hdr) 0 domain, .st .b8 (lit hdr) 8 (band tree 255), .st .b8 (lit hdr) 16 (band level 255), putBe64 (lit hdr) 17 index, .st .b1 (lit hdr) 25 0]

def qS := V 14 0
def qQ := V 14 1
def qVars := V 14 2
def qWidth := V 14 3
def qPlace := V 14 4
def qAt := V 14 5
def qFirst := V 14 6
def qI := V 14 7
def qMet := V 14 8
def qKnown := V 14 9
def qBefore := V 14 10
def qT := V 14 11
def qRow := V 14 12
def qHalf := V 14 13
def qLow := V 14 14
def qJ := V 14 15
def qBit := V 14 16
def qU := V 14 17
def qV := V 14 18
def qB := V 14 19
def qF := V 14 20

/-- The fiber of query `qQ` of stage `qS`, of `qVars` variables: its digest, and its fold. A fiber of the first stage has values of the base field, and the first fold wants of each two the first and the
sum; of a later stage, the values that the stage before folded are not sent. -/
def leafF : Stm := .all [
  put qWidth (shl 1 (at_ qVars)), put qPlace (w8 (places (at_ qS) + shl (at_ qQ) 3)), put qAt (at_ mProof + shl (pl 2) 3), header 0x1A (at_ qS) 0 (at_ qPlace),
  put qV (digests + shl (at_ qQ) 5),
  .unless (ne (at_ qS) 0) <| .all [
    must 870 (le (at_ qAt + shl (at_ qWidth) 3) (at_ mEnd)), hash (at_ qV) [(lit hdr, 26), (at_ qAt, shl (at_ qWidth) 3)],
    forTo qI 0 (shr (at_ qWidth) 1) (.all [
      put qU (at_ qAt + shl (at_ qI) 4), put qJ (lit raws + shl (at_ qI) 4), toTowerS (w8 (at_ qU)), .st .b8 (at_ qJ) 0 (at_ twO), toTowerS (bxor (w8 (at_ qU)) (w8 (at_ qU) 8)), .st .b8 (at_ qJ) 8 (at_ twO)]),
    put qAt (at_ qAt + shl (at_ qWidth) 3)],
  .unless (eq (at_ qS) 0) <| .all [
    put qKnown (places (at_ qS - 1)), put qBefore (pl 4), put qMet (pl 5),
    forTo qI 0 (at_ qWidth) (.all [
      put qJ 0, .unless (ge (at_ qMet) (at_ qBefore)) <| .unless (ne (w8 (at_ qKnown + shl (at_ qMet) 3)) (bor (shl (at_ qPlace) (at_ qVars)) (at_ qI))) (put qJ 1),
      .unless (ne (at_ qJ) 1) (.all [
        cp (nth (lit vbuf) (at_ qI)) (nth (folds (at_ qS - 1)) (at_ qMet)), wordsS (nth (lit raws) (at_ qI)) (nth (lit vbuf) (at_ qI)), put qMet (at_ qMet + 1)]),
      .unless (eq (at_ qJ) 1) (.all [
        must 870 (le (at_ qAt + 24) (at_ mEnd)), cp (nth (lit raws) (at_ qI)) (at_ qAt), valueS (nth (lit vbuf) (at_ qI)) (at_ qAt), put qAt (at_ qAt + 24)])]),
    setPl 5 (at_ qMet), hash (at_ qV) [(lit hdr, 26), (lit raws, at_ qWidth * 24)]],
  -- The folds: `lo + (x + alpha + beta y) (lo + hi)`, at the points under this place.
  foldsBefore qFirst qI (at_ qS),
  forTo qT 0 (at_ qVars) (.all [
    put qRow (factorRow (at_ qFirst + at_ qT)), put qHalf (shr (at_ qWidth) (at_ qT + 1)), put qLow (at_ qVars - 1 - at_ qT),
    cp (lit fbuf) (at_ qRow), put qJ (at_ qPlace), put qBit (nth (at_ qRow + 24) (at_ qLow)),
    .unless (eq (at_ qJ) 0) (.loop (.all [
      .unless (eq (band (at_ qJ) 1) 0) (add3 (lit fbuf) (lit fbuf) (at_ qBit)), put qJ (shr (at_ qJ) 1), put qBit (at_ qBit + 24)]) (ne (at_ qJ) 0)),
    forTo qB 0 (at_ qLow) (.all [
      put qBit (nth (at_ qRow + 24) (at_ qB)), put qF (nth 0 (shl 1 (at_ qB))),
      put qU (lit fbuf), put qJ (lit fbuf + at_ qF), .loop (add3 (at_ qU + at_ qF) (at_ qU) (at_ qBit) ++ put qU (at_ qU + 24)) (lt (at_ qU) (at_ qJ))]),
    put qF 0, .unless (ne (at_ qS + at_ qT) 0) (put qF 1),
    .unless (ne (at_ qF) 1) (forTo qI 0 (at_ qHalf) (.all [
      put qU (lit raws + shl (at_ qI) 4), put qB (nth (lit vbuf) (at_ qI)), scaleS (at_ qB) (nth (lit fbuf) (at_ qI)) (w8 (at_ qU) 8), .st .b8 (at_ qB) 0 (bxor (w8 (at_ qB)) (w8 (at_ qU)))])),
    .unless (eq (at_ qF) 1) (forTo qI 0 (at_ qHalf) (.all [
      put qU (nth (lit vbuf) (shl (at_ qI) 1)), add3 (lit v1) (at_ qU) (at_ qU + 24), cp (lit v2) (at_ qU), mulAccS (lit v2) (nth (lit fbuf) (at_ qI)) (lit v1), cp (nth (lit vbuf) (at_ qI)) (lit v2)]))]),
  cp (nth (folds (at_ qS)) (at_ qQ)) (lit vbuf), setPl 2 (shr (at_ qAt - at_ mProof) 3)]

def sFrom := V 15 0
def sTo := V 15 1
def sN := V 15 2
def sM := V 15 3
def sIx := V 15 4
def sG := V 15 5
def sW := V 15 6
def sBits := V 15 7

/-- The check's place: stage, queries done, words of the proof read, queries, queries of the stage before and those of them met. -/
def leavesF : Stm := .loop (.all [
  put sG 0, put qS (pl 0), put qQ (pl 1), put qVars (stageVars (at_ qS)), put sW 1,
  -- The places of a later stage are those of the one before without the bits that it folds.
  .unless (eq (at_ qS) 0) <| .unless (ne (at_ qQ) 0) <| .unless (ne (pl 6) 0) <| .all [
    put sW 0, put sN (pl 3),
    take (at_ sN * 60) <| .all [
      put sFrom (places (at_ qS - 1)), put sTo (places (at_ qS)), put sM 0,
      forTo sIx 0 (at_ sN) (.all [
        put sBits (shr (w8 (at_ sFrom + shl (at_ sIx) 3)) (at_ qVars)), put sW 1, .unless (eq (at_ sM) 0) (.unless (ne (w8 (at_ sTo + shl (at_ sM - 1) 3)) (at_ sBits)) (put sW 0)),
        .unless (eq (at_ sW) 0) (.st .b8 (at_ sTo + shl (at_ sM) 3) 0 (at_ sBits) ++ put sM (at_ sM + 1))]),
      setPl 4 (at_ sN), setPl 5 0, setPl 3 (at_ sM), setPl 6 1, put sW 1]],
  .unless (eq (at_ sW) 0) <| .all [
    put sN (pl 3),
    .unless (ne (at_ qQ) (at_ sN)) <| .all [
      -- The tree over these leaves, from the leaves up.
      copyN nodes (places (at_ qS)) (shl (at_ qQ) 3), setPl 6 0, setPl 7 (at_ qQ), setCk cPhase (lit phTree), put mGo 1],
    .unless (eq (at_ qQ) (at_ sN)) <| .all [
      put qWidth (shl 1 (at_ qVars)), put sTo (at_ qWidth * lit pProduct), put sM (at_ qWidth * 3),
      .unless (ne (at_ qS) 0) (put sTo (shr (at_ qWidth) 1 * lit (pScaled + 250 + pProduct)) ++ put sM (at_ qWidth)),
      -- The fiber's words are written, or the whole proof is.
      put sW 1, .unless (le (pl 2 + at_ sM) (at_ mThere)) (.unless (eq (at_ mThere) (ck cProof)) (put sW 0)),
      .unless (eq (at_ sW) 0) <| .all [
        -- Each fold adds up what the bits of the place add to its factor.
        put sIx (w8 (places (at_ qS) + shl (at_ qQ) 3)), bitsS (shr (at_ sIx) 32), put sBits (at_ bN), .unless (eq (at_ sBits) 0) (put sBits (at_ sBits + 32)),
        .unless (ne (at_ sBits) 0) (bitsS (at_ sIx) ++ put sBits (at_ bN)),
        take (at_ sTo + at_ qWidth * lit pLoad + 1500 + (at_ sBits * lit pPlaceBit + 400) * at_ qVars) (.all [.call fLeaf, setPl 1 (at_ qQ + 1), put sG 1])]]]]) (ne (at_ sG) 0)

/-! ## The tree -/

def eS := V 16 0
def eHeight := V 16 1
def eLevel := V 16 2
def eCount := V 16 3
def eI := V 16 4
def eM := V 16 5
def eAt := V 16 6
def eNode := V 16 7
def eOne := V 16 8
def eOther := V 16 9
def eLeft := V 16 10
def eG := V 16 11
def eRoot := V 16 12

/-- The check's place: the stage, the words of the proof read, and at six and seven the level and how many nodes are known in it. A node whose sibling is not known takes it from the proof. -/
def treeF : Stm := .all [
  put eS (pl 0), foldsBefore eHeight eI (at_ eS + 1), put eHeight (k kDomain - at_ eHeight),
  .loop (.all [
    put eG 0, put eLevel (pl 6), put eCount (pl 7),
    .unless (ne (at_ eLevel) (at_ eHeight)) <| .all [
      put eRoot (at_ mProof + shl (w8 (at_ mKey + lit (8 * kStageRoots) + shl (at_ eS) 3)) 3), must 880 (eq (at_ eCount) 1), put eOne digests, same 881 32 (at_ eOne) (at_ eRoot),
      .unless (ge (at_ eS + 1) (k kStages)) (setPl 0 (at_ eS + 1) ++ setPl 1 0 ++ setPl 6 0 ++ setCk cPhase (lit phLeaves)),
      .unless (lt (at_ eS + 1) (k kStages)) (must 882 (eq (pl 2) (ck cProof)) ++ setPl 1 0 ++ setCk cPhase (lit phFinal)), put mGo 1],
    .unless (eq (at_ eLevel) (at_ eHeight)) <| .all [
      -- A sibling a node at most.
      put eM 1, .unless (le (pl 2 + shl (at_ eCount) 2) (at_ mThere)) (.unless (eq (at_ mThere) (ck cProof)) (put eM 0)),
      .unless (eq (at_ eM) 0) <| take (at_ eCount * lit pHash) <| .all [
        put eI 0, put eM 0, put eAt (at_ mProof + shl (pl 2) 3), .st .b8 (lit hdr) 0 0x1B, .st .b8 (lit hdr) 8 (band (at_ eS) 255), .st .b8 (lit hdr) 16 (band (at_ eLevel + 1) 255), put slices (lit hdr), put (slices + 8) 26,
        when (lt (at_ eI) (at_ eCount)) <| .loop (.all [
          put eNode (w8 (nodes + shl (at_ eI) 3)), put eOne (digests + shl (at_ eI) 5), putBe64 (lit hdr) 17 (shr (at_ eNode) 1), .st .b1 (lit hdr) 25 0,
          put eOther 0, .unless (ge (at_ eI + 1) (at_ eCount)) (.unless (ne (w8 (nodes + shl (at_ eI) 3) 8) (bxor (at_ eNode) 1)) (put eOther 1)),
          put eLeft (digests + shl (at_ eM) 5),
          .unless (ne (at_ eOther) 1) (put (slices + 16) (at_ eOne) ++ put (slices + 24) 64 ++ .sys sysKeccak [lit slices, 2, at_ eLeft]),
          .unless (eq (at_ eOther) 1) (.all [
            must 883 (le (at_ eAt + 32) (at_ mEnd)), put (slices + 16) (at_ eOne), put (slices + 32) (at_ eAt),
            .unless (eq (band (at_ eNode) 1) 0) (put (slices + 16) (at_ eAt) ++ put (slices + 32) (at_ eOne)), put (slices + 24) 32, put (slices + 40) 32, put eAt (at_ eAt + 32),
            .sys sysKeccak [lit slices, 3, at_ eLeft]]),
          .st .b8 (nodes + shl (at_ eM) 3) 0 (shr (at_ eNode) 1), put eI (at_ eI + 1 + at_ eOther), put eM (at_ eM + 1)]) (lt (at_ eI) (at_ eCount)),
        setPl 2 (shr (at_ eAt - at_ mProof) 3), setPl 6 (at_ eLevel + 1), setPl 7 (at_ eM), put eG 1]]]) (ne (at_ eG) 0)]

/-! ## The final polynomial -/

def pStep := V 17 0
def pJ := V 17 1
def pW := V 17 2
def pX := V 17 3

/-- `pX := ` the coordinate of the point `pJ` of the code after `pStep` folds. -/
def pointF : Stm := .all [
  put pW (stepAt (at_ pStep)), put pX (bxor (w8 (at_ pW)) (band (at_ pJ) 1)), put pJ (shr (at_ pJ) 1),
  .unless (eq (at_ pJ) 0) (.loop (.all [
    put pW (at_ pW + 8), .unless (eq (band (at_ pJ) 1) 0) (put pX (bxor (at_ pX) (w8 (at_ pW)))), put pJ (shr (at_ pJ) 1)]) (ne (at_ pJ) 0))]

def yS := V 18 0
def yQ := V 18 1
def yVars := V 18 2
def yPlace := V 18 3
def yFirst := V 18 4
def yT := V 18 5
def yIx := V 18 6
def ySrc := V 18 7
def yG := V 18 8
def yL := V 18 9
def yTo := V 18 10
def yRest := V 18 11

/-- The final polynomial at the place of query `yQ` is what the folds left there. -/
def evaluateF : Stm := .all [
  put yPlace (w8 (places (at_ yS) + shl (at_ yQ) 3)), foldsBefore yFirst yIx (at_ yS + 1), put ySrc (at_ mFrob),
  forTo yT 0 (at_ yVars) (.all [
    put pStep (at_ yFirst + at_ yT), put pJ (at_ yPlace), .call fPoint,
    forTo yIx 0 (shl 1 (at_ yVars - 1 - at_ yT)) (.all [
      cp (lit v1) (nth (at_ ySrc) (shl (at_ yIx) 1)), scaleAccS (lit v1) (nth (at_ ySrc + 24) (shl (at_ yIx) 1)) (at_ pX), cp (nth (lit vbuf) (at_ yIx)) (lit v1)]),
    put ySrc (lit vbuf), put yPlace (shr (at_ yPlace) 1)]),
  put pStep (at_ yFirst + at_ yVars), put pJ (at_ yPlace), .call fPoint,
  -- A polynomial without variables has no fold, and its first value is not looked at.
  .unless (ne (at_ yVars) 0) (zero3 (lit vbuf)),
  scaleAccS (lit vbuf) (nth (at_ mFrob) (shl 1 (at_ yVars))) (at_ pX), same 890 24 (lit vbuf) (nth (folds (at_ yS)) (at_ yQ))]

/-- The check's place: at one the queries done, at three those of the last stage. At the end, what was proved goes where whoever uses the check finds it whatever its key. -/
def finalF : Stm := .all [
  put yVars (k kFinalVars), put yS (pl 0),
  .loop (.all [
    put yG 0, put yQ (pl 1),
    .unless (ne (at_ yQ) (pl 3)) <| .all [
      put yL (shl (k kStatementLen) 3), put yTo (at_ mC + lit (8 * cLen)), copyN (at_ yTo) (at_ mProof + shl (k kStatement) 3) (at_ yL),
      -- After a shorter statement come the header's words after it, as the key has them, and zeros after those.
      put yT (k kStatement + k kStatementLen), put ySrc (at_ mKey + shl (k kHeaderAt + at_ yT) 3), put yRest (k kHeader - at_ yT),
      minTo yRest (at_ yRest) (lit statementWords - k kStatementLen),
      .unless (eq (at_ yRest) 0) (copyN (at_ yTo + at_ yL) (at_ ySrc) (shl (at_ yRest) 3)),
      put yL (at_ yL + shl (at_ yRest) 3), fillZero (at_ yTo + at_ yL) (lit (8 * (statementWords + toldWords)) - at_ yL),
      setCk cPhase (lit phDone), zero 72 (at_ mC) (8 * cAt)],
    .unless (eq (ck cPhase) (lit phDone)) <| .all [
      put yL (shl 1 (at_ yVars) * lit (pScaled + 350) + 500), .unless (ne (at_ yQ) 0) (put yL (at_ yL + shl (lit pLoad) (at_ yVars))),
      take (at_ yL) <| .all [
        .unless (ne (at_ yQ) 0) (forTo yIx 0 (shl 1 (at_ yVars) + 1) (valueS (nth (at_ mFrob) (at_ yIx)) (nth (at_ mProof + shl (k kFinalAt) 3) (at_ yIx)))),
        .call fEvaluate, setPl 1 (at_ yQ + 1), put yG 1]]]) (ne (at_ yG) 0)]

/-! ## A call -/

def phasesF : Stm := .loop (.all [
  put mGo 0, put mPhase (ck cPhase), must 895 (ne (at_ mPhase) 0), must 895 (le (at_ mPhase) (lit Settle.kSettled)),
  .unless (ne (at_ mPhase) (lit phProgram)) (.call fProgram), .unless (ne (at_ mPhase) (lit phFactors)) (.call fFactors), .unless (ne (at_ mPhase) (lit phLeaves)) (.call fLeaves),
  .unless (ne (at_ mPhase) (lit phTree)) (.call fTree), .unless (ne (at_ mPhase) (lit phFinal)) (.call fFinal)]) (ne (at_ mGo) 0)

def xWords := V 19 0
def xFrom := V 19 1
def xAll := V 19 2

/-- Data: the compute units to spend, and a number that nothing reads: calls that go out together are one transaction if they are alike. Accounts: payer (signer), sealed key, the sealed rows of circuits it
names, check. The call goes on over the words of the proof that are there from the first on, and a call that finds nothing to go on with does nothing. -/
def crank : Stm :=
  let c := acct 3
  .all [
    must 900 (eq (at_ countAt) 4), must 901 (eq ixl 9), must 902 (ne (acct 1) c), must 902 (ne (acct 2) c), opened (acct 0) c,
    same 903 32 c (acct 1) (Settle.cw cKey) (aData + sDigest), sealed 904 (acct 1) mKey mKeyN, sealed 905 (acct 2) mBook mBookN, .call fSound,
    same 906 32 (at_ mKey) (acct 2) (8 * kBook) (aData + sDigest),
    put mC (c + lit aData), .unless (ne (ck cPhase) 0) (setCk cPhase (lit phProgram)),
    -- The check has the room that its key asks for, and a proof as long as its keys' are.
    put xWords (shr (w8 c aLen) 3), put xAll (ck cProof), put xFrom (ck cFrom), must 907 (le (at_ mState) (at_ xWords)), must 907 (eq (at_ xWords - at_ mState) (at_ xAll)),
    must 907 (ge (at_ xAll) (k kAbsorbed)),
    put mDraws (at_ mC + lit (8 * cLen)), put mRegs (at_ mDraws + shl (k kDraws) 3), put mNregs (k kRegs), put mFrob (nth (at_ mRegs) (at_ mNregs)), put mQuery (at_ mFrob + lit (8 * frobWords)),
    put mFactors (at_ mQuery + lit (8 * queryWords)), put mProof (at_ mFactors + lit (8 * factorWords)), put mEnd (at_ mProof + shl (at_ xAll) 3),
    put mOps (at_ mKey + shl (k kOps) 3), put mOpsEnd (at_ mOps + shl (k (kOps + 1)) 1), put mConsts (at_ mKey + shl (k kConsts) 3), put mNconsts (k (kConsts + 1)),
    put mScalars (at_ mKey + shl (k kScalars) 3), put mNscalars (k (kScalars + 1)), put mLaying 0,
    -- The words that are there: the key's, and those of the pieces that came, in order from the first.
    put bW (at_ mC + lit (8 * cMarks)), .call fMarks, subTo mThere (at_ xAll) (at_ xFrom), .unless (le (at_ mThere) (at_ bN * lit (piece / 8))) (put mThere (at_ bN * lit (piece / 8))),
    put mThere (at_ mThere + at_ xFrom), .unless (le (at_ mThere) (at_ xAll)) (put mThere (at_ xAll)),
    subTo mLeft (w4 ixd 1) (lit pCall), .call fPhases]

end SolanaLift.Crank
