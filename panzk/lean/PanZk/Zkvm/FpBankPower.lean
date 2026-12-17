import PanZk.Zkvm.FpRaggedCore

/-! Query ordinals in the registered counter, reflected upgrade and HOL leaves. -/
namespace PanZk.Zkvm.FpBank

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase
set_option autoImplicit false

/-- The hidden shape vector commits only to the sum of sends and three
slots per product. The registration must also fix the decomposition,
the number of non-product equations and the public header length. -/
structure Run where
  family : Nat
  sends : Nat
  products : Nat
  claims : Nat
  checks : Nat
  header : Nat

def Run.slots (r : Run) := max 1 (r.sends + 3 * r.products)
def Run.queries (r : Run) := r.checks + 2 * r.products

/-- PointerLinkCo without shared batches. One target index check, two
share sums, one row check per host, and one batch per lifted claim. -/
private def pointer (sends hosts targets chunks : Nat) : Run :=
  let claims := targets + 2 * hosts
  ⟨3, sends, 1 + 2 * hosts * chunks, claims, 3 + hosts + claims, 1⟩

private inductive Profile where
  | counter
  | upgrade
  | hol

private def leafRuns (profile : Profile) : List Run :=
  let entry : Run := ⟨0, 56, 1, 1, 2, 2⟩
  let regions (sends k : Nat) : Run := ⟨1, sends, k, k, 1 + k, 2⟩
  let simd (sends : Nat) : Run := ⟨6, sends, 1, 1, 2, 7⟩
  let wiring : Run := ⟨8, 24, 0, 1, 2, 43⟩
  match profile with
  | .hol =>
    [entry, regions 428 11, simd 106, pointer 1211 12 1 3,
      pointer 405 4 1 2, pointer 1023 8 11 2, wiring]
  | .upgrade =>
    [entry, regions 536 14, simd 118, pointer 2223 15 1 5,
      pointer 829 7 1 3, pointer 2210 14 14 4, wiring]
  | .counter =>
    [entry, regions 59 1, pointer 122 2 1 1, pointer 84 1 1 1,
      simd 79, ⟨7, 66, 0, 2, 2, 1⟩, wiring]

#guard ((leafRuns .counter).map Run.queries).sum == 49
#guard ((leafRuns .upgrade).map Run.queries).sum == 800
#guard ((leafRuns .hol).map Run.queries).sum == 384

private def word (n : Nat) : SP Nat := SP.const (BitVec.ofNat 64 n)

/-- Multiply by a statically known power. All branches resolve during
book generation, including the zero exponent. -/
private def advance (x l n : Nat) : SP Nat := do
  let mut acc := x
  let mut power := l
  for j in List.range n.log2.succ do
    if n.testBit j then acc ← SP.extMul acc power
    if j < n.log2 then power ← SP.extMul power power
  return acc

/-- The final α and cross slots occur once each, in opens and ties.
They are absent from all lifted claims. -/
private def pairAt (en endWord : Nat) : SP (Nat × Nat) := do
  let ws ← arenaWordsDyn en (← SP.subK endWord 10#64) 10
  return (← SP.extFromWords (ws.take 5), ← SP.extFromWords (ws.drop 5))

/-- Bind the final scale in the packed opening. For leaves we derive the
ordinal from the registered schedule, checking run boundaries, shape,
claim count and the final product pair of every product-bearing run.
For a predecessor we enforce only the relative scale at the terminal
channel seal. Its absolute ordinal depends on the active program. -/
private def checkSchedule (parent : Bool) (runs : List Run) (extraFamily : Option Nat)
    (en childCops cumCops pCops aUnifOff start nClaims bits count coeff l : Nat)
    (scale : List Nat) : SP Unit := do
  let z ← word 0
  let cops ← SP.add pCops (← mul5SP cumCops)
  let nm ← addC aUnifOff 2
  let base ← SP.shl coeff 1
  let batchSlots ← SP.shl bits 1
  if parent then
    let last ← SP.subK (← SP.add cops (← mul5SP childCops)) 5#64
    let run ← readCells en last 5
    let p := run.getD 4 z
    let cross := run.getD 6 z
    let afterSeal ← SP.add cross (← SP.shl (← mul5SP p) 1)
    let bankSlots ← SP.sub count batchSlots
    SP.trapIf (← SP.and en (← orAll [
      ← SP.isZero p, ← SP.ltu bankSlots (← word 3), ← SP.ltu childCops (← word 2),
      ← neqWords [run.getD 0 z, run.getD 1 z, run.getD 2 z, run.getD 8 z, afterSeal]
        [z, ← word 1, ← word 9, nm, start]]))
    let (a,t) ← pairAt en (← SP.add base (← mul5SP bankSlots))
    SP.trapIf (← SP.and en (← orAll [
      ← extNonZero (← SP.extAdd (← SP.extMul a l) t),
      ← neqWords (← SP.extToWords (← SP.extMul t l)) scale]))
  else
    let mut slots := 0
    let mut power ← SP.extConst 1
    -- The child-plan row has already pinned run zero to aRootOff + 6.
    let (_, first) ← SP.consRead en (← addC cops 2)
    let mut cursor := first
    for (r,i) in runs.zipIdx do
      let run ← readCells en (← addC cops (5*i)) 5
      slots := slots + r.slots
      let stop ← addC cursor (r.header + 5 * r.slots)
      let cross ← if r.products = 0 then pure z else
        addC cursor (r.header + 5 * (r.sends + r.products))
      let expected ← [i == 0, i + 1 == runs.length].mapM fun b => word (if b then 1 else 0)
      let shape ← [r.family, r.sends, r.products].mapM word
      SP.trapIf (← SP.and en (← neqWords ((run.take 7) ++ [run.getD 8 z])
        (expected ++ shape ++ [cursor, cross, nm])))
      if r.products > 0 then
        let (a,t) ← pairAt en (← addC base (5 * slots))
        power ← advance power l (r.queries - 2)
        let ties ← SP.extMul power l
        SP.trapIf (← SP.and en (← orAll [
          ← extNonZero (← SP.extAdd a power), ← extNonZero (← SP.extAdd t ties)]))
        power ← SP.extMul ties l
      else
        power ← advance power l r.queries
      cursor := stop
    if let some family := extraFamily then
      let extra ← readCells en (← addC cops (5 * runs.length)) 5
      SP.trapIf (← SP.and en (← neqWords (extra.take 3)
        [← word 1, ← word 1, ← word family]))
    let expectedCops := runs.length + extraFamily.toList.length
    SP.trapIf (← SP.and en (← neqWords ([childCops, nClaims, count, start] ++ scale)
      ([← word expectedCops, ← word (runs.map Run.claims).sum, ← addC batchSlots slots,
        cursor] ++ (← SP.extToWords power))))

/-- The sequential register chooses counter or reflected upgrade at emission. -/
def checkBatchPower (parent upgrade : Bool) :=
  checkSchedule parent (leafRuns (if upgrade then .upgrade else .counter)) none

/-- Both positions in the pair carry a HOL leaf, with independent banks. -/
def checkHolBatchPower := checkSchedule false (leafRuns .hol) none

/-- The verifier selects the entire run grammar before emission. -/
def checkRegistered (runs : List Run) := checkSchedule false runs none

/-- A parallel RAM leaf has one additional parent-level Twist descriptor
after its 21 registered SemVM coprocessors. It contributes no child PCS
query exponent, but its position and family are fixed by the caller. -/
def checkRegisteredWithTwist (runs : List Run) := checkSchedule false runs (some 10)

end PanZk.Zkvm.FpBank
