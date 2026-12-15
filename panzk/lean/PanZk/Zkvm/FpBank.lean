import PanZk.Zkvm.SemVmQueryPhase

/-!
Local transcript checks for the hidden product seals and folded mask bank.
The replay authenticates the five challenge limbs and the locator together.
A locator is (reset:1, call:31, absorbed end:32), most significant bit first.
Addresses are words in the absorbed stream, cells in the challenge stream.
-/

namespace PanZk.Zkvm.FpBank

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase

set_option autoImplicit false

/-- Return the authenticated ordinal of an enabled, non-reset draw ending at
`wordEnd`. Restrict reads to child draws, excluding later matrix draws. -/
private def drawAt (en pSqueezed draw wordEnd : Nat) : SP Nat := do
  let (_, nDraws) ← SP.consRead en (← SP.const 6#64)
  let (_, locator) ← SP.consRead en (← SP.addK (← idx3 pSqueezed draw) 2#64)
  let call ← SP.shr locator 32
  let low ← SP.and locator (← SP.const 0xffffffff#64)
  SP.trapIf (← SP.and en (← orAll [
    ← SP.isZero (← SP.ltu draw nDraws),
    ← SP.neZero (← SP.shr call 31),
    ← neqWords [low] [wordEnd]]))
  return call

/-- For every product-bearing run, including Twist, the products immediately
precede the cross terms and the seal challenge is drawn at their end.
The factors and product equations still require algebraic verification. -/
def checkSeal (hasProd products aRunOff aCrossOff sealIdx pAbsorbed pSqueezed : Nat) : SP Unit := do
  let fiveP ← SP.add products (← SP.shl products 2)
  let crossEnd ← SP.add (← SP.add pAbsorbed aCrossOff) fiveP
  let _ ← drawAt hasProd pSqueezed sealIdx crossEnd
  let activeBad ← orAll [
    ← SP.neZero (← SP.shr products 32),
    ← SP.neZero (← SP.shr aRunOff 32),
    ← SP.neZero (← SP.shr aCrossOff 32),
    ← SP.isZero (← SP.ltu (← SP.add aRunOff fiveP) aCrossOff)]
  let inactiveBad ← SP.neZero (← SP.or aCrossOff sealIdx)
  SP.trapIf (← SP.mux hasProd activeBad inactiveBad)

/-- ClaimBatch's last c0 pad has coefficient one, hence a bank query is
always present. The draw following all ρ absorbs exactly the final five
words. Read its own descriptor to bind the snapshot used by the opening. -/
def checkBankDraw (rhoIdx bitVars aBatchValOff snapCell pAbsorbed pSqueezed gammaCall : Nat) : SP Unit := do
  let one ← SP.const 1#64
  let endWord ← SP.addK (← SP.add pAbsorbed aBatchValOff) 5#64
  let call ← drawAt one pSqueezed (← SP.add rhoIdx bitVars) endWord
  let (nDuplex, pDuplex) ← SP.consRead one (← SP.const 2#64)
  let (flags, recordedSnap) ← SP.consRead one (← SP.add pDuplex call)
  let expected ← SP.addK (← SP.add gammaCall bitVars) 1#64
  SP.trapIf (← orAll [
    ← SP.isZero (← SP.ltu call nDuplex), ← SP.isZero snapCell,
    ← neqWords [call, flags, recordedSnap] [expected, ← SP.const 22#64, snapCell]])

end PanZk.Zkvm.FpBank
