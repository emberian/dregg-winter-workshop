-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# `BOND` of the node's vault, when its accounts are one another in way 4 of 5

The states after each leg are worked out and written down here (`states%`), with the regions, the joins and the statements of the leg; the kernel checks each leg.
-/

namespace SolanaLift.Vault.Node.NodeBond4

set_option autoImplicit false
set_option maxRecDepth 100000
-- One after another, for the memory.
set_option Elab.async false

def runsl : List Nat := states% (bondWay.shapes_.getD 3 [])
def runsU : List Nat := states% (regionsOf bondWay.accounts (whoAt bondWay.accounts runsl))
def runsJ : List Join := states% (bondWay.joins (whoAt bondWay.accounts runsl))
theorem runsJe : bondWay.joins (whoAt bondWay.accounts runsl) = runsJ := by decide +kernel
theorem runsc0 : bondWay.Comes runsl 0 (bondWay.start runsl) := bondWay.starts runsl
def runsp1 : List Stm := states% ((bondWay.row.drop 0).take 30)
def runss1 : List Trail := states% ((goOn runsU runsJ runsp1 (bondWay.start runsl)).getD [])
theorem runsc1 : bondWay.Comes runsl 30 runss1 := runsc0.more (U := runsU) (J := runsJ) (p := runsp1) (mid' := runss1) 30 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp2 : List Stm := states% ((bondWay.row.drop 30).take 30)
def runss2 : List Trail := states% ((goOn runsU runsJ runsp2 runss1).getD [])
theorem runsc2 : bondWay.Comes runsl 60 runss2 := runsc1.more (U := runsU) (J := runsJ) (p := runsp2) (mid' := runss2) 30 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp3 : List Stm := states% ((bondWay.row.drop 60).take 15)
def runss3 : List Trail := states% ((goOn runsU runsJ runsp3 runss2).getD [])
theorem runsc3 : bondWay.Comes runsl 75 runss3 := runsc2.more (U := runsU) (J := runsJ) (p := runsp3) (mid' := runss3) 15 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp4 : List Stm := states% ((bondWay.row.drop 75).take 15)
def runss4 : List Trail := states% ((goOn runsU runsJ runsp4 runss3).getD [])
theorem runsc4 : bondWay.Comes runsl 90 runss4 := runsc3.more (U := runsU) (J := runsJ) (p := runsp4) (mid' := runss4) 15 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp5 : List Stm := states% ((bondWay.row.drop 90).take 8)
def runss5 : List Trail := states% ((goOn runsU runsJ runsp5 runss4).getD [])
theorem runsc5 : bondWay.Comes runsl 98 runss5 := runsc4.more (U := runsU) (J := runsJ) (p := runsp5) (mid' := runss5) 8 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp6 : List Stm := states% ((bondWay.row.drop 98).take 8)
def runss6 : List Trail := states% ((goOn runsU runsJ runsp6 runss5).getD [])
theorem runsc6 : bondWay.Comes runsl 106 runss6 := runsc5.more (U := runsU) (J := runsJ) (p := runsp6) (mid' := runss6) 8 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp7 : List Stm := states% ((bondWay.row.drop 106).take 8)
def runss7 : List Trail := states% ((goOn runsU runsJ runsp7 runss6).getD [])
theorem runsc7 : bondWay.Comes runsl 114 runss7 := runsc6.more (U := runsU) (J := runsJ) (p := runsp7) (mid' := runss7) 8 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp8 : List Stm := states% ((bondWay.row.drop 114).take 8)
def runss8 : List Trail := states% ((goOn runsU runsJ runsp8 runss7).getD [])
theorem runsc8 : bondWay.Comes runsl 122 runss8 := runsc7.more (U := runsU) (J := runsJ) (p := runsp8) (mid' := runss8) 8 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp9 : List Stm := states% ((bondWay.row.drop 122).take 8)
def runss9 : List Trail := states% ((goOn runsU runsJ runsp9 runss8).getD [])
theorem runsc9 : bondWay.Comes runsl 130 runss9 := runsc8.more (U := runsU) (J := runsJ) (p := runsp9) (mid' := runss9) 8 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp10 : List Stm := states% ((bondWay.row.drop 130).take 30)
def runss10 : List Trail := states% ((goOn runsU runsJ runsp10 runss9).getD [])
theorem runsc10 : bondWay.Comes runsl 160 runss10 := runsc9.more (U := runsU) (J := runsJ) (p := runsp10) (mid' := runss10) 30 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
/-! What is asked of the states at the end, some at a time. -/
theorem runs_cut {p : Trail → Bool} (k : Nat) (l : List Trail) (a : (l.take k).all p = true) (b : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, a, b]; rfl
theorem runs_ok0 : List.all (runss10.take 3) (bondWay.ok (whoAt bondWay.accounts runsl)) = true := by decide +kernel
theorem runs_ok1 : List.all ((runss10.drop 3).take 3) (bondWay.ok (whoAt bondWay.accounts runsl)) = true := by decide +kernel
theorem runs_ok2 : List.all (((runss10.drop 3).drop 3).take 3) (bondWay.ok (whoAt bondWay.accounts runsl)) = true := by decide +kernel
theorem runs_ok3 : List.all (((runss10.drop 3).drop 3).drop 3) (bondWay.ok (whoAt bondWay.accounts runsl)) = true := by decide +kernel
theorem runs : bondWay.Ends runsl := .inr ⟨160, runss10, by decide +kernel, runsc10, (runs_cut 3 _ runs_ok0 (runs_cut 3 _ runs_ok1 (runs_cut 3 _ runs_ok2 runs_ok3)))⟩

end SolanaLift.Vault.Node.NodeBond4
