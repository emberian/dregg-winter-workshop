import PanZk.Zkvm.FpRaggedCore

/-! Query ordinals of a registered leaf's hidden runs. The runs come from a grammar the
verifier's recorder wrote for the leaf (`SemVmProgram::registered_grammar`), never from
counts copied by hand: the counter, reflected upgrade, HOL, journal and q22 leaves all
register theirs so. -/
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

/-- A predecessor child: only the relative scale at its terminal channel seal. -/
def checkParent := checkSchedule true [] none

/-- The verifier selects the entire run grammar before emission. -/
def checkRegistered (runs : List Run) := checkSchedule false runs none

/-- A leaf folded beside a Twist turn has one additional parent-level Twist
descriptor after its registered SemVM coprocessors. It contributes no child
PCS query exponent, but its position and family are fixed by the caller. The
parallel RAM leaves carry no turn (their op rows are the memory argument,
`GigacircuitShardRegions.shardBook_sound`), so `FpPcs` registers them with
`checkRegistered`. -/
def checkRegisteredWithTwist (runs : List Run) := checkSchedule false runs (some 10)

end PanZk.Zkvm.FpBank
