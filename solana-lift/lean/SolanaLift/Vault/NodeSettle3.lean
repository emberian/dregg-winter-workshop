-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# `SETTLE` of the node's vault, in the ways 11 to 15 of 15 in which its accounts can be the same

The states after each leg are worked out and written down here (`states%`), with the regions, the joins and the statements of the leg; the kernel checks each leg.
-/

namespace SolanaLift.Vault.Node.NodeSettle3

set_option autoImplicit false
set_option maxRecDepth 100000
-- One after another, for the memory.
set_option Elab.async false

def w0l : List Nat := states% (settleWay.shapes_.getD 10 [])
def w0U : List Nat := states% (regionsOf settleWay.accounts (whoAt settleWay.accounts w0l))
def w0J : List Join := states% (settleWay.joins (whoAt settleWay.accounts w0l))
theorem w0Je : settleWay.joins (whoAt settleWay.accounts w0l) = w0J := by decide +kernel
theorem w0c0 : settleWay.Comes w0l 0 (settleWay.start w0l) := settleWay.starts w0l
def w0p1 : List Stm := states% ((settleWay.row.drop 0).take 60)
def w0s1 : List Trail := states% ((goOn w0U w0J w0p1 (settleWay.start w0l)).getD [])
theorem w0c1 : settleWay.Comes w0l 60 w0s1 := w0c0.more (U := w0U) (J := w0J) (p := w0p1) (mid' := w0s1) 60 (by decide +kernel) w0Je (by decide +kernel) (by decide +kernel)
def w0p2 : List Stm := states% ((settleWay.row.drop 60).take 60)
def w0s2 : List Trail := states% ((goOn w0U w0J w0p2 w0s1).getD [])
theorem w0c2 : settleWay.Comes w0l 120 w0s2 := w0c1.more (U := w0U) (J := w0J) (p := w0p2) (mid' := w0s2) 60 (by decide +kernel) w0Je (by decide +kernel) (by decide +kernel)
def w0p3 : List Stm := states% ((settleWay.row.drop 120).take 120)
def w0s3 : List Trail := states% ((goOn w0U w0J w0p3 w0s2).getD [])
theorem w0c3 : settleWay.Comes w0l 240 w0s3 := w0c2.more (U := w0U) (J := w0J) (p := w0p3) (mid' := w0s3) 120 (by decide +kernel) w0Je (by decide +kernel) (by decide +kernel)
theorem w0 : settleWay.Ends w0l := Way.ends_leg w0c3 (by decide +kernel)

def w1l : List Nat := states% (settleWay.shapes_.getD 11 [])
def w1U : List Nat := states% (regionsOf settleWay.accounts (whoAt settleWay.accounts w1l))
def w1J : List Join := states% (settleWay.joins (whoAt settleWay.accounts w1l))
theorem w1Je : settleWay.joins (whoAt settleWay.accounts w1l) = w1J := by decide +kernel
theorem w1c0 : settleWay.Comes w1l 0 (settleWay.start w1l) := settleWay.starts w1l
def w1p1 : List Stm := states% ((settleWay.row.drop 0).take 60)
def w1s1 : List Trail := states% ((goOn w1U w1J w1p1 (settleWay.start w1l)).getD [])
theorem w1c1 : settleWay.Comes w1l 60 w1s1 := w1c0.more (U := w1U) (J := w1J) (p := w1p1) (mid' := w1s1) 60 (by decide +kernel) w1Je (by decide +kernel) (by decide +kernel)
def w1p2 : List Stm := states% ((settleWay.row.drop 60).take 60)
def w1s2 : List Trail := states% ((goOn w1U w1J w1p2 w1s1).getD [])
theorem w1c2 : settleWay.Comes w1l 120 w1s2 := w1c1.more (U := w1U) (J := w1J) (p := w1p2) (mid' := w1s2) 60 (by decide +kernel) w1Je (by decide +kernel) (by decide +kernel)
def w1p3 : List Stm := states% ((settleWay.row.drop 120).take 120)
def w1s3 : List Trail := states% ((goOn w1U w1J w1p3 w1s2).getD [])
theorem w1c3 : settleWay.Comes w1l 240 w1s3 := w1c2.more (U := w1U) (J := w1J) (p := w1p3) (mid' := w1s3) 120 (by decide +kernel) w1Je (by decide +kernel) (by decide +kernel)
theorem w1 : settleWay.Ends w1l := Way.ends_leg w1c3 (by decide +kernel)

def w2l : List Nat := states% (settleWay.shapes_.getD 12 [])
def w2U : List Nat := states% (regionsOf settleWay.accounts (whoAt settleWay.accounts w2l))
def w2J : List Join := states% (settleWay.joins (whoAt settleWay.accounts w2l))
theorem w2Je : settleWay.joins (whoAt settleWay.accounts w2l) = w2J := by decide +kernel
theorem w2c0 : settleWay.Comes w2l 0 (settleWay.start w2l) := settleWay.starts w2l
def w2p1 : List Stm := states% ((settleWay.row.drop 0).take 60)
def w2s1 : List Trail := states% ((goOn w2U w2J w2p1 (settleWay.start w2l)).getD [])
theorem w2c1 : settleWay.Comes w2l 60 w2s1 := w2c0.more (U := w2U) (J := w2J) (p := w2p1) (mid' := w2s1) 60 (by decide +kernel) w2Je (by decide +kernel) (by decide +kernel)
def w2p2 : List Stm := states% ((settleWay.row.drop 60).take 60)
def w2s2 : List Trail := states% ((goOn w2U w2J w2p2 w2s1).getD [])
theorem w2c2 : settleWay.Comes w2l 120 w2s2 := w2c1.more (U := w2U) (J := w2J) (p := w2p2) (mid' := w2s2) 60 (by decide +kernel) w2Je (by decide +kernel) (by decide +kernel)
def w2p3 : List Stm := states% ((settleWay.row.drop 120).take 120)
def w2s3 : List Trail := states% ((goOn w2U w2J w2p3 w2s2).getD [])
theorem w2c3 : settleWay.Comes w2l 240 w2s3 := w2c2.more (U := w2U) (J := w2J) (p := w2p3) (mid' := w2s3) 120 (by decide +kernel) w2Je (by decide +kernel) (by decide +kernel)
theorem w2 : settleWay.Ends w2l := Way.ends_leg w2c3 (by decide +kernel)

def w3l : List Nat := states% (settleWay.shapes_.getD 13 [])
def w3U : List Nat := states% (regionsOf settleWay.accounts (whoAt settleWay.accounts w3l))
def w3J : List Join := states% (settleWay.joins (whoAt settleWay.accounts w3l))
theorem w3Je : settleWay.joins (whoAt settleWay.accounts w3l) = w3J := by decide +kernel
theorem w3c0 : settleWay.Comes w3l 0 (settleWay.start w3l) := settleWay.starts w3l
def w3p1 : List Stm := states% ((settleWay.row.drop 0).take 60)
def w3s1 : List Trail := states% ((goOn w3U w3J w3p1 (settleWay.start w3l)).getD [])
theorem w3c1 : settleWay.Comes w3l 60 w3s1 := w3c0.more (U := w3U) (J := w3J) (p := w3p1) (mid' := w3s1) 60 (by decide +kernel) w3Je (by decide +kernel) (by decide +kernel)
def w3p2 : List Stm := states% ((settleWay.row.drop 60).take 60)
def w3s2 : List Trail := states% ((goOn w3U w3J w3p2 w3s1).getD [])
theorem w3c2 : settleWay.Comes w3l 120 w3s2 := w3c1.more (U := w3U) (J := w3J) (p := w3p2) (mid' := w3s2) 60 (by decide +kernel) w3Je (by decide +kernel) (by decide +kernel)
def w3p3 : List Stm := states% ((settleWay.row.drop 120).take 120)
def w3s3 : List Trail := states% ((goOn w3U w3J w3p3 w3s2).getD [])
theorem w3c3 : settleWay.Comes w3l 240 w3s3 := w3c2.more (U := w3U) (J := w3J) (p := w3p3) (mid' := w3s3) 120 (by decide +kernel) w3Je (by decide +kernel) (by decide +kernel)
theorem w3 : settleWay.Ends w3l := Way.ends_leg w3c3 (by decide +kernel)

def w4l : List Nat := states% (settleWay.shapes_.getD 14 [])
def w4U : List Nat := states% (regionsOf settleWay.accounts (whoAt settleWay.accounts w4l))
def w4J : List Join := states% (settleWay.joins (whoAt settleWay.accounts w4l))
theorem w4Je : settleWay.joins (whoAt settleWay.accounts w4l) = w4J := by decide +kernel
theorem w4c0 : settleWay.Comes w4l 0 (settleWay.start w4l) := settleWay.starts w4l
def w4p1 : List Stm := states% ((settleWay.row.drop 0).take 60)
def w4s1 : List Trail := states% ((goOn w4U w4J w4p1 (settleWay.start w4l)).getD [])
theorem w4c1 : settleWay.Comes w4l 60 w4s1 := w4c0.more (U := w4U) (J := w4J) (p := w4p1) (mid' := w4s1) 60 (by decide +kernel) w4Je (by decide +kernel) (by decide +kernel)
def w4p2 : List Stm := states% ((settleWay.row.drop 60).take 60)
def w4s2 : List Trail := states% ((goOn w4U w4J w4p2 w4s1).getD [])
theorem w4c2 : settleWay.Comes w4l 120 w4s2 := w4c1.more (U := w4U) (J := w4J) (p := w4p2) (mid' := w4s2) 60 (by decide +kernel) w4Je (by decide +kernel) (by decide +kernel)
def w4p3 : List Stm := states% ((settleWay.row.drop 120).take 120)
def w4s3 : List Trail := states% ((goOn w4U w4J w4p3 w4s2).getD [])
theorem w4c3 : settleWay.Comes w4l 240 w4s3 := w4c2.more (U := w4U) (J := w4J) (p := w4p3) (mid' := w4s3) 120 (by decide +kernel) w4Je (by decide +kernel) (by decide +kernel)
theorem w4 : settleWay.Ends w4l := Way.ends_leg w4c3 (by decide +kernel)

end SolanaLift.Vault.Node.NodeSettle3
