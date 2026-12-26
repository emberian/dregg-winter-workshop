-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# `SEND` of a token account, when its accounts are one another in way 3 of 4

The states after each leg are worked out and written down here (`states%`), with the regions, the joins and the statements of the leg; the kernel checks each leg.
-/

namespace SolanaLift.Vault.Node.NodeSend3

set_option autoImplicit false
set_option maxRecDepth 100000
-- One after another, for the memory.
set_option Elab.async false

def runsl : List Nat := states% (sendWay.shapes_.getD 2 [])
def runsU : List Nat := states% (regionsOf sendWay.accounts (whoAt sendWay.accounts runsl))
def runsJ : List Join := states% (sendWay.joins (whoAt sendWay.accounts runsl))
theorem runsJe : sendWay.joins (whoAt sendWay.accounts runsl) = runsJ := by decide +kernel
theorem runsc0 : sendWay.Comes runsl 0 (sendWay.start runsl) := sendWay.starts runsl
def runsp1 : List Stm := states% ((sendWay.row.drop 0).take 60)
def runss1 : List Trail := states% ((goOn runsU runsJ runsp1 (sendWay.start runsl)).getD [])
theorem runsc1 : sendWay.Comes runsl 60 runss1 := runsc0.more (U := runsU) (J := runsJ) (p := runsp1) (mid' := runss1) 60 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp2 : List Stm := states% ((sendWay.row.drop 60).take 40)
def runss2 : List Trail := states% ((goOn runsU runsJ runsp2 runss1).getD [])
theorem runsc2 : sendWay.Comes runsl 100 runss2 := runsc1.more (U := runsU) (J := runsJ) (p := runsp2) (mid' := runss2) 40 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp3 : List Stm := states% ((sendWay.row.drop 100).take 20)
def runss3 : List Trail := states% ((goOn runsU runsJ runsp3 runss2).getD [])
theorem runsc3 : sendWay.Comes runsl 120 runss3 := runsc2.more (U := runsU) (J := runsJ) (p := runsp3) (mid' := runss3) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp4 : List Stm := states% ((sendWay.row.drop 120).take 20)
def runss4 : List Trail := states% ((goOn runsU runsJ runsp4 runss3).getD [])
theorem runsc4 : sendWay.Comes runsl 140 runss4 := runsc3.more (U := runsU) (J := runsJ) (p := runsp4) (mid' := runss4) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp5 : List Stm := states% ((sendWay.row.drop 140).take 20)
def runss5 : List Trail := states% ((goOn runsU runsJ runsp5 runss4).getD [])
theorem runsc5 : sendWay.Comes runsl 160 runss5 := runsc4.more (U := runsU) (J := runsJ) (p := runsp5) (mid' := runss5) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp6 : List Stm := states% ((sendWay.row.drop 160).take 20)
def runss6 : List Trail := states% ((goOn runsU runsJ runsp6 runss5).getD [])
theorem runsc6 : sendWay.Comes runsl 180 runss6 := runsc5.more (U := runsU) (J := runsJ) (p := runsp6) (mid' := runss6) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp7 : List Stm := states% ((sendWay.row.drop 180).take 20)
def runss7 : List Trail := states% ((goOn runsU runsJ runsp7 runss6).getD [])
theorem runsc7 : sendWay.Comes runsl 200 runss7 := runsc6.more (U := runsU) (J := runsJ) (p := runsp7) (mid' := runss7) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp8 : List Stm := states% ((sendWay.row.drop 200).take 20)
def runss8 : List Trail := states% ((goOn runsU runsJ runsp8 runss7).getD [])
theorem runsc8 : sendWay.Comes runsl 220 runss8 := runsc7.more (U := runsU) (J := runsJ) (p := runsp8) (mid' := runss8) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp9 : List Stm := states% ((sendWay.row.drop 220).take 20)
def runss9 : List Trail := states% ((goOn runsU runsJ runsp9 runss8).getD [])
theorem runsc9 : sendWay.Comes runsl 240 runss9 := runsc8.more (U := runsU) (J := runsJ) (p := runsp9) (mid' := runss9) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp10 : List Stm := states% ((sendWay.row.drop 240).take 20)
def runss10 : List Trail := states% ((goOn runsU runsJ runsp10 runss9).getD [])
theorem runsc10 : sendWay.Comes runsl 260 runss10 := runsc9.more (U := runsU) (J := runsJ) (p := runsp10) (mid' := runss10) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp11 : List Stm := states% ((sendWay.row.drop 260).take 20)
def runss11 : List Trail := states% ((goOn runsU runsJ runsp11 runss10).getD [])
theorem runsc11 : sendWay.Comes runsl 280 runss11 := runsc10.more (U := runsU) (J := runsJ) (p := runsp11) (mid' := runss11) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp12 : List Stm := states% ((sendWay.row.drop 280).take 20)
def runss12 : List Trail := states% ((goOn runsU runsJ runsp12 runss11).getD [])
theorem runsc12 : sendWay.Comes runsl 300 runss12 := runsc11.more (U := runsU) (J := runsJ) (p := runsp12) (mid' := runss12) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp13 : List Stm := states% ((sendWay.row.drop 300).take 20)
def runss13 : List Trail := states% ((goOn runsU runsJ runsp13 runss12).getD [])
theorem runsc13 : sendWay.Comes runsl 320 runss13 := runsc12.more (U := runsU) (J := runsJ) (p := runsp13) (mid' := runss13) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp14 : List Stm := states% ((sendWay.row.drop 320).take 20)
def runss14 : List Trail := states% ((goOn runsU runsJ runsp14 runss13).getD [])
theorem runsc14 : sendWay.Comes runsl 340 runss14 := runsc13.more (U := runsU) (J := runsJ) (p := runsp14) (mid' := runss14) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp15 : List Stm := states% ((sendWay.row.drop 340).take 20)
def runss15 : List Trail := states% ((goOn runsU runsJ runsp15 runss14).getD [])
theorem runsc15 : sendWay.Comes runsl 360 runss15 := runsc14.more (U := runsU) (J := runsJ) (p := runsp15) (mid' := runss15) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp16 : List Stm := states% ((sendWay.row.drop 360).take 20)
def runss16 : List Trail := states% ((goOn runsU runsJ runsp16 runss15).getD [])
theorem runsc16 : sendWay.Comes runsl 380 runss16 := runsc15.more (U := runsU) (J := runsJ) (p := runsp16) (mid' := runss16) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
def runsp17 : List Stm := states% ((sendWay.row.drop 380).take 20)
def runss17 : List Trail := states% ((goOn runsU runsJ runsp17 runss16).getD [])
theorem runsc17 : sendWay.Comes runsl 400 runss17 := runsc16.more (U := runsU) (J := runsJ) (p := runsp17) (mid' := runss17) 20 (by decide +kernel) runsJe (by decide +kernel) (by decide +kernel)
/-! What is asked of the states at the end, some at a time. -/
theorem runs_cut {p : Trail → Bool} (k : Nat) (l : List Trail) (a : (l.take k).all p = true) (b : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, a, b]; rfl
theorem runs_ok0 : List.all (runss17.take 3) (sendWay.ok (whoAt sendWay.accounts runsl)) = true := by decide +kernel
theorem runs_ok1 : List.all ((runss17.drop 3).take 3) (sendWay.ok (whoAt sendWay.accounts runsl)) = true := by decide +kernel
theorem runs_ok2 : List.all (((runss17.drop 3).drop 3).take 3) (sendWay.ok (whoAt sendWay.accounts runsl)) = true := by decide +kernel
theorem runs_ok3 : List.all (((runss17.drop 3).drop 3).drop 3) (sendWay.ok (whoAt sendWay.accounts runsl)) = true := by decide +kernel
theorem runs : sendWay.Ends runsl := .inr ⟨400, runss17, by decide +kernel, runsc17, (runs_cut 3 _ runs_ok0 (runs_cut 3 _ runs_ok1 (runs_cut 3 _ runs_ok2 runs_ok3)))⟩

end SolanaLift.Vault.Node.NodeSend3
