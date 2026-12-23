import PanZk.Zkvm.FpRaggedCore

/-!
Mask bank of a child's regions batch (`dsig_slab::word_ops::RaggedSimdWordAndCo`),
its first run. Query zero is the shared outer sum-check, query one the inner
sum-check of all regions, then two seal equations per product: `2 + 2 k` queries
for `k` regions, the entry's rows region zero.

The inner sum-check starts from `Σ_m γ^(3m) (A_m + γ B_m + γ² C_m + const_m)`, has
`N = max_m n_m` rounds for regions of `n_m` inner variables, and leaves
`Σ_m γ^(3m) χ_m val_m W_m`, `χ_m = Π_{n_m ≤ j < N} (1 + ρ_j)`
(`PanZk.Zkvm.RaggedInner.terminal`), so region `m` reads the prefix of `n_m`
draws of the one inner point. The segment values follow the last round, one a
region. Each segment pad is reused in ClaimBatch, where region `m`'s claim is
claim `m`.

The caller supplies the authenticated shape, draw and absorbed views, the
public wiring and constant evaluations, and the final batch ordinal.
-/

namespace PanZk.Zkvm.FpRagged
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.FpBank
set_option autoImplicit false
set_option maxRecDepth 2048

/-- Coefficient products in three modes: eq(τ,r), the zero suffix ∏(1+r),
and the ClaimBatch prefix factor ∏ρ. -/
def factorRow : SemSrc := SP.regionC 3 "ragged_factor" 1 7 do
  let z ← SP.const 0#64
  let one ← SP.const 1#64
  let ptr ← SP.arg0; let left ← SP.arg1
  let mode ← SP.carryIn 0; let tau ← SP.carryIn 1
  let acc ← SP.extFromWords (← (List.range 5).mapM fun i => SP.carryIn (2+i))
  let eq ← SP.isZero mode
  let prod ← SP.eq mode (← SP.const 2#64)
  let t ← arenaWordsDyn eq tau 5
  let extra ← SP.extFromWords [← SP.xor (t.getD 0 z) (← SP.mux prod z one),
    t.getD 1 z, t.getD 2 z, t.getD 3 z, t.getD 4 z]
  let next ← SP.extToWords (← SP.extMul acc (← SP.extAdd extra (← atExt ptr)))
  let more ← SP.ltu one left
  let r ← SP.callNext more (← SP.const 3#64) (← addC ptr 5) (← SP.sub left one)
    ([mode, ← addC tau 5] ++ next)
  SP.mux more r (← packExt5 (← SP.isZero more) next)

def factors (mode ptr tau n : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let one ← SP.const 1#64
  let en ← SP.neZero n
  let idW := [one,z,z,z,z]
  let ans ← SP.callC en (← SP.const 3#64) ptr n
    ([← SP.const (BitVec.ofNat 64 mode),tau] ++ idW)
  let ws ← unpackExt5 en ans
  SP.extFromWords (← (List.range 5).mapM fun i =>
    SP.mux en (ws.getD i z) (idW.getD i z))

/-- All tape addresses are word offsets derived from the bounded header: the
regions `k`, the outer rounds `w`, the ordinal `q` of the batch query, the batch
challenges `n`, the sends, the inner rounds `m`, and the words `p` the transcript
holds unpermuted when the run starts. The expected bank coefficients are
continuous and include zeros. -/
structure Views where
  k : Nat
  w : Nat
  q : Nat
  n : Nat
  sends : Nat
  m : Nat
  start : Nat
  tau : Nat
  alpha : Nat
  outer : Nat
  gamma : Nat
  inner : Nat
  challenge : Nat
  desc : Nat
  msg : Nat
  finals : Nat
  msgInner : Nat
  values : Nat
  products : Nat
  cross : Nat
  opened : Nat
  coeff : Nat

def views : SP Views := do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let h ← readCells one z 3
  let k := h.getD 0 z; let w := h.getD 1 z
  let q := h.getD 2 z; let n := h.getD 3 z
  let sends := h.getD 4 z; let m := h.getD 5 z
  let p := (← arenaWordsAt one 21 1).getD 0 z
  let forty ← SP.const 40#64
  let threeK ← SP.add k (← SP.shl k 1)
  let threeW ← SP.add w (← SP.shl w 1)
  -- `3 w` outer sends, three finals and a value a region, two sends an inner round.
  let expect ← SP.add threeW (← SP.add (← SP.shl k 2) (← SP.shl m 1))
  SP.trapIf (← orAll [← SP.isZero k, ← SP.neZero (← SP.shr k 16),
    ← SP.isZero w, ← SP.ltu forty w, ← SP.isZero n, ← SP.ltu forty n,
    ← SP.isZero m, ← SP.ltu forty m, ← neqWords [sends] [expect],
    ← SP.ltu (← SP.const 16#64) p,
    ← SP.ltu q (← addC (← SP.shl k 1) 2)])
  let tau ← plus5 (← SP.const 22#64) n
  let alpha ← plus5 tau w; let outer ← addC alpha 5
  let gamma ← plus5 outer w; let inner ← addC gamma 5
  let challenge ← plus5 inner m; let desc ← addC challenge 5
  let start ← SP.add desc (← SP.shl threeK 2)
  let msg ← addC (← SP.add start p) 2
  let finals ← plus15 msg w; let msgInner ← plus15 finals k
  let values ← plus5 msgInner (← SP.shl m 1)
  let products ← plus5 msg sends; let cross ← plus5 products k
  let opened ← plus5 cross k; let coeff ← plus5 opened k
  return ⟨k,w,q,n,sends,m,start,tau,alpha,outer,gamma,inner,challenge,desc,msg,finals,msgInner,
    values,products,cross,opened,coeff⟩

def readCarry (i : Nat) : SP Nat := do
  SP.extFromWords (← (List.range 5).mapM fun j => SP.carryIn (i+j))

def checkAt (ptr : Nat) (values : List Nat) : SP Unit := do
  let expected ← arenaWordsDyn (← SP.const 1#64) ptr (5 * values.length)
  SP.trapIf (← neqWords (← values.flatMapM SP.extToWords) expected)

/-- One region's coefficients. Carried: the outer weight `α^m eq(τ, r)`, the
weight `λ Πρ γ^(3m)` of the region's claim at the start of the inner sum-check,
the weight `λ γ^(3m)` of its product at the end of it, the seal and batch
weights, the public total, and whether a region of all the outer and of all the
inner variables has been seen. -/
def regionRow : SemSrc := SP.regionC 4 "ragged_region" 1 32 do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let i ← SP.arg0; let count ← SP.arg1
  let v ← views
  let outerWeight ← readCarry 0; let claimWeight ← readCarry 5
  let innerWeight ← readCarry 10; let sealWeight ← readCarry 15
  let batchWeight ← readCarry 20; let acc ← readCarry 25
  let outerSeen ← SP.carryIn 30; let innerSeen ← SP.carryIn 31
  let descriptor ← arenaWordsDyn one (← SP.add v.desc (← SP.shl (← SP.add i (← SP.shl i 1)) 2)) 12
  let width := descriptor.getD 0 z; let n := descriptor.getD 1 z
  let wire ← SP.extFromWords ((descriptor.drop 2).take 5)
  let constant ← SP.extFromWords (descriptor.drop 7)
  SP.trapIf (← orAll [← SP.ltu v.w width, ← SP.isZero width, ← SP.ltu v.m n, ← SP.isZero n])
  let outerSeen ← SP.or outerSeen (← SP.eq width v.w)
  let innerSeen ← SP.or innerSeen (← SP.eq n v.m)
  -- The zero-suffix selectors of the two sum-checks at the draws past the region's own.
  let suffix ← factors 1 (← plus5 v.outer width) z (← SP.sub v.w width)
  let gate ← SP.extMul outerWeight suffix
  let chi ← factors 1 (← plus5 v.inner n) z (← SP.sub v.m n)
  let valuePtr ← plus5 v.values i
  let valueCoef ← SP.extMul (← SP.extMul innerWeight chi) wire
  checkAt (← SP.add v.coeff (← SP.sub valuePtr v.msg)) [← SP.extAdd valueCoef batchWeight]
  let lambda ← atExt (← SP.const 6#64)
  let gamma ← atExt v.gamma
  let f ← plus15 v.finals i
  let a ← atExt f; let b ← atExt (← addC f 5); let c ← atExt (← addC f 10)
  let p ← atExt (← plus5 v.products i)
  let tieWeight ← SP.extMul sealWeight lambda
  let prod ← productContribution a b p (← atExt (← plus5 v.cross i))
    (← atExt (← plus5 v.opened i)) (← atExt v.challenge) sealWeight tieWeight
  let wb ← SP.extMul claimWeight gamma
  let wbb ← SP.extMul wb gamma
  let wc ← SP.extAdd gate wbb
  checkAt (← SP.add v.coeff (← SP.sub f v.msg)) [
    ← SP.extAdd claimWeight (prod.getD 1 z), ← SP.extAdd wb (prod.getD 2 z), wc]
  checkAt (← plus15 (← plus5 v.coeff v.sends) i) [
    ← SP.extAdd gate (prod.getD 3 z), sealWeight, tieWeight]
  let mut total ← SP.extAdd acc (prod.getD 0 z)
  for (value, weight) in [(a,claimWeight),(b,wb),(c,wc),(p,gate),(constant,claimWeight),
      (← atExt valuePtr,valueCoef)] do
    total ← SP.extAdd total (← SP.extMul value weight)
  let g3 ← SP.extMul (← SP.extMul gamma gamma) gamma
  let nextWeights ← pure [← SP.extMul outerWeight (← atExt v.alpha),
    ← SP.extMul wbb gamma, ← SP.extMul innerWeight g3, ← SP.extMul tieWeight lambda,
    ← SP.extMul batchWeight (← atExt (← SP.const 11#64)), total]
  let j ← addC i 1
  let more ← SP.ltu j count
  let full ← SP.const 0xffffffffffffffff#64
  SP.trapIf (← SP.and (← SP.isZero more) (← neqWords [outerSeen,innerSeen] [full,full]))
  let r ← SP.callNext more (← SP.const 4#64) j count
    ((← nextWeights.flatMapM SP.extToWords) ++ [outerSeen,innerSeen])
  SP.mux more r (← packExt5 (← SP.isZero more) (← SP.extToWords total))

/-- Replay a complete ragged transcript interval. Input starts with the words
the transcript holds unpermuted, then the run's ordinal and the region count.
Output is the state at an isolated align after the last opened product.
State pins come from the outer verifier in this differential. -/
def duplexRow : SemSrc := SP.regionC 5 "ragged_duplex" 1 25 do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let five ← SP.const 5#64; let fifteen ← SP.const 15#64
  let sixteen ← SP.const 16#64; let seventeen ← SP.const 17#64
  let v ← views
  let ptr ← SP.arg0; let draw ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn

  -- First draw packs the complete τ and α at rate 17, then each cubic
  -- or quadratic message produces one field element in a fresh block. The
  -- values, products and cross terms are one interval, before the seal draw.
  let prefixDraw ← SP.ltu draw v.outer
  let outer ← SP.ltu ptr v.finals
  let finals ← SP.ltu ptr v.msgInner
  let inner ← SP.ltu ptr v.values
  let beforeOpen ← SP.ltu ptr v.opened
  let remaining ← SP.mux prefixDraw (← SP.sub v.msg ptr)
    (← SP.mux outer fifteen (← SP.mux finals (← SP.sub v.msgInner ptr)
      (← SP.mux inner (← SP.const 10#64) (← SP.sub (← SP.mux beforeOpen v.opened v.coeff) ptr))))
  let close ← SP.ltu remaining seventeen
  let len ← SP.mux close remaining sixteen
  let drawLeft ← SP.sub v.outer draw
  let tauWords ← SP.mux (← SP.ltu drawLeft seventeen) drawLeft seventeen
  let consume ← SP.and close (← SP.mux prefixDraw tauWords (← SP.and beforeOpen five))

  -- Reproduce the word duplex with domain 0x30 and rate-word 16 padding.
  let msg ← arenaWordsDyn one ptr 16
  let mut input : List Nat := []
  for i in List.range 25 do
    let mut lane := st.getD i z
    if i < 17 then
      let j ← SP.const (BitVec.ofNat 64 i)
      let pad ← SP.and (← SP.eq j len) (← SP.const 0x30#64)
      let word ← SP.and (← SP.ltu j len) (msg.getD i z)
      lane ← SP.xor lane (← SP.xor word pad)
      if i = 16 then lane ← SP.xor lane (← SP.const 0x8000000000000000#64)
    input := input ++ [lane]
  let out ← SP.perm input
  let expected ← arenaWordsDyn (← SP.neZero consume) draw 17
  let mut bad := z
  for i in List.range 17 do
    let diff ← SP.xor (out.getD i z) (expected.getD i z)
    bad ← SP.or bad (← SP.and (← SP.ltu (← SP.const (BitVec.ofNat 64 i)) consume) diff)
  let nextPtr ← SP.add ptr len; let nextDraw ← SP.add draw consume
  let more ← SP.ltu nextPtr v.coeff
  let fin ← SP.isZero more
  let statePtr ← plus15 (← plus5 v.coeff v.sends) v.k
  let after ← arenaWordsDyn fin (← addC statePtr 25) 25
  SP.trapIf (← orAll [← SP.neZero bad,
    ← SP.and fin (← neqWords (out ++ [nextPtr,nextDraw]) (after ++ [v.coeff,v.desc]))])
  SP.callNext more (← SP.const 5#64) nextPtr nextDraw out

/-- The regions batch is the child's first run, so its run word is zero. -/
def replay (v : Views) : SP Unit := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let statePtr ← plus15 (← plus5 v.coeff v.sends) v.k
  let st ← arenaWordsDyn one statePtr 25
  SP.trapIf (← neqWords (← arenaWordsDyn one (← SP.subK v.msg 2#64) 2) [z,v.k])
  let _ ← SP.callC one (← SP.const 5#64) v.start v.tau st
  pure ()

def entry : SemSrc := SP.region 0 "ragged_bank" 1 do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let v ← views
  replay v
  let lambda ← atExt (← SP.const 6#64)
  let unit ← SP.extConst 1
  let (_, outerSum) ← reverseCheck 2 true v.outer v.msg v.coeff v.w unit (← SP.extConst 0)
  let (claimWeight, sum) ← reverseCheck 1 false v.inner v.msgInner
    (← SP.add v.coeff (← SP.sub v.msgInner v.msg)) v.m lambda outerSum
  let gate ← factors 0 v.outer v.tau v.w
  let opens ← SP.extMul lambda lambda
  let batch ← SP.extMul (← batchPower lambda v.q) (← factors 2 (← SP.const 22#64) z v.n)
  let carry ← [gate, claimWeight, lambda, opens, batch, sum].flatMapM SP.extToWords
  let answer ← SP.callC one (← SP.const 4#64) z v.k (carry ++ [z,z])
  SP.trapIf (← neqWords (← unpackExt5 one answer) (← arenaWordsAt one 16 5))
  return z

def book : SemBook :=
  { name := "fp_ragged_bank", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [entry, reverseRow 1 false, reverseRow 2 true, factorRow, regionRow, duplexRow] }

end PanZk.Zkvm.FpRagged

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination .sembook")
  IO.FS.writeBinFile path (PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook PanZk.Zkvm.FpRagged.book)
