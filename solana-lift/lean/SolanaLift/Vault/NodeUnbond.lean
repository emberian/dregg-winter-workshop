-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# `UNBOND` of the node's vault, in each way in which its accounts can be the same

The states after each leg are worked out and written down here (`states%`), with the regions, the joins and the statements of the leg; the kernel checks each leg.
-/

namespace SolanaLift.Vault.Node.NodeUnbond

set_option autoImplicit false
set_option maxRecDepth 100000
-- One after another, for the memory.
set_option Elab.async false

def w0l : List Nat := states% (unbondWay.shapes_.getD 0 [])
def w0U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w0l))
def w0J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w0l))
theorem w0Je : unbondWay.joins (whoAt unbondWay.accounts w0l) = w0J := by decide +kernel
theorem w0c0 : unbondWay.Comes w0l 0 (unbondWay.start w0l) := unbondWay.starts w0l
def w0p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w0s1 : List Trail := states% ((goOn w0U w0J w0p1 (unbondWay.start w0l)).getD [])
theorem w0c1 : unbondWay.Comes w0l 30 w0s1 := w0c0.more (U := w0U) (J := w0J) (p := w0p1) (mid' := w0s1) 30 (by decide +kernel) w0Je (by decide +kernel) (by decide +kernel)
def w0p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w0s2 : List Trail := states% ((goOn w0U w0J w0p2 w0s1).getD [])
theorem w0c2 : unbondWay.Comes w0l 60 w0s2 := w0c1.more (U := w0U) (J := w0J) (p := w0p2) (mid' := w0s2) 30 (by decide +kernel) w0Je (by decide +kernel) (by decide +kernel)
def w0p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w0s3 : List Trail := states% ((goOn w0U w0J w0p3 w0s2).getD [])
theorem w0c3 : unbondWay.Comes w0l 120 w0s3 := w0c2.more (U := w0U) (J := w0J) (p := w0p3) (mid' := w0s3) 60 (by decide +kernel) w0Je (by decide +kernel) (by decide +kernel)
theorem w0 : unbondWay.Ends w0l := Way.ends_leg w0c3 (by decide +kernel)

def w1l : List Nat := states% (unbondWay.shapes_.getD 1 [])
def w1U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w1l))
def w1J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w1l))
theorem w1Je : unbondWay.joins (whoAt unbondWay.accounts w1l) = w1J := by decide +kernel
theorem w1c0 : unbondWay.Comes w1l 0 (unbondWay.start w1l) := unbondWay.starts w1l
def w1p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w1s1 : List Trail := states% ((goOn w1U w1J w1p1 (unbondWay.start w1l)).getD [])
theorem w1c1 : unbondWay.Comes w1l 30 w1s1 := w1c0.more (U := w1U) (J := w1J) (p := w1p1) (mid' := w1s1) 30 (by decide +kernel) w1Je (by decide +kernel) (by decide +kernel)
def w1p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w1s2 : List Trail := states% ((goOn w1U w1J w1p2 w1s1).getD [])
theorem w1c2 : unbondWay.Comes w1l 60 w1s2 := w1c1.more (U := w1U) (J := w1J) (p := w1p2) (mid' := w1s2) 30 (by decide +kernel) w1Je (by decide +kernel) (by decide +kernel)
def w1p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w1s3 : List Trail := states% ((goOn w1U w1J w1p3 w1s2).getD [])
theorem w1c3 : unbondWay.Comes w1l 120 w1s3 := w1c2.more (U := w1U) (J := w1J) (p := w1p3) (mid' := w1s3) 60 (by decide +kernel) w1Je (by decide +kernel) (by decide +kernel)
theorem w1 : unbondWay.Ends w1l := Way.ends_leg w1c3 (by decide +kernel)

def w2l : List Nat := states% (unbondWay.shapes_.getD 2 [])
def w2U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w2l))
def w2J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w2l))
theorem w2Je : unbondWay.joins (whoAt unbondWay.accounts w2l) = w2J := by decide +kernel
theorem w2c0 : unbondWay.Comes w2l 0 (unbondWay.start w2l) := unbondWay.starts w2l
def w2p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w2s1 : List Trail := states% ((goOn w2U w2J w2p1 (unbondWay.start w2l)).getD [])
theorem w2c1 : unbondWay.Comes w2l 30 w2s1 := w2c0.more (U := w2U) (J := w2J) (p := w2p1) (mid' := w2s1) 30 (by decide +kernel) w2Je (by decide +kernel) (by decide +kernel)
def w2p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w2s2 : List Trail := states% ((goOn w2U w2J w2p2 w2s1).getD [])
theorem w2c2 : unbondWay.Comes w2l 60 w2s2 := w2c1.more (U := w2U) (J := w2J) (p := w2p2) (mid' := w2s2) 30 (by decide +kernel) w2Je (by decide +kernel) (by decide +kernel)
def w2p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w2s3 : List Trail := states% ((goOn w2U w2J w2p3 w2s2).getD [])
theorem w2c3 : unbondWay.Comes w2l 120 w2s3 := w2c2.more (U := w2U) (J := w2J) (p := w2p3) (mid' := w2s3) 60 (by decide +kernel) w2Je (by decide +kernel) (by decide +kernel)
theorem w2 : unbondWay.Ends w2l := Way.ends_leg w2c3 (by decide +kernel)

def w3l : List Nat := states% (unbondWay.shapes_.getD 3 [])
def w3U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w3l))
def w3J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w3l))
theorem w3Je : unbondWay.joins (whoAt unbondWay.accounts w3l) = w3J := by decide +kernel
theorem w3c0 : unbondWay.Comes w3l 0 (unbondWay.start w3l) := unbondWay.starts w3l
def w3p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w3s1 : List Trail := states% ((goOn w3U w3J w3p1 (unbondWay.start w3l)).getD [])
theorem w3c1 : unbondWay.Comes w3l 30 w3s1 := w3c0.more (U := w3U) (J := w3J) (p := w3p1) (mid' := w3s1) 30 (by decide +kernel) w3Je (by decide +kernel) (by decide +kernel)
def w3p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w3s2 : List Trail := states% ((goOn w3U w3J w3p2 w3s1).getD [])
theorem w3c2 : unbondWay.Comes w3l 60 w3s2 := w3c1.more (U := w3U) (J := w3J) (p := w3p2) (mid' := w3s2) 30 (by decide +kernel) w3Je (by decide +kernel) (by decide +kernel)
def w3p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w3s3 : List Trail := states% ((goOn w3U w3J w3p3 w3s2).getD [])
theorem w3c3 : unbondWay.Comes w3l 120 w3s3 := w3c2.more (U := w3U) (J := w3J) (p := w3p3) (mid' := w3s3) 60 (by decide +kernel) w3Je (by decide +kernel) (by decide +kernel)
theorem w3 : unbondWay.Ends w3l := Way.ends_leg w3c3 (by decide +kernel)

def w4l : List Nat := states% (unbondWay.shapes_.getD 4 [])
def w4U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w4l))
def w4J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w4l))
theorem w4Je : unbondWay.joins (whoAt unbondWay.accounts w4l) = w4J := by decide +kernel
theorem w4c0 : unbondWay.Comes w4l 0 (unbondWay.start w4l) := unbondWay.starts w4l
def w4p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w4s1 : List Trail := states% ((goOn w4U w4J w4p1 (unbondWay.start w4l)).getD [])
theorem w4c1 : unbondWay.Comes w4l 30 w4s1 := w4c0.more (U := w4U) (J := w4J) (p := w4p1) (mid' := w4s1) 30 (by decide +kernel) w4Je (by decide +kernel) (by decide +kernel)
def w4p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w4s2 : List Trail := states% ((goOn w4U w4J w4p2 w4s1).getD [])
theorem w4c2 : unbondWay.Comes w4l 60 w4s2 := w4c1.more (U := w4U) (J := w4J) (p := w4p2) (mid' := w4s2) 30 (by decide +kernel) w4Je (by decide +kernel) (by decide +kernel)
def w4p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w4s3 : List Trail := states% ((goOn w4U w4J w4p3 w4s2).getD [])
theorem w4c3 : unbondWay.Comes w4l 120 w4s3 := w4c2.more (U := w4U) (J := w4J) (p := w4p3) (mid' := w4s3) 60 (by decide +kernel) w4Je (by decide +kernel) (by decide +kernel)
theorem w4 : unbondWay.Ends w4l := Way.ends_leg w4c3 (by decide +kernel)

def w5l : List Nat := states% (unbondWay.shapes_.getD 5 [])
def w5U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w5l))
def w5J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w5l))
theorem w5Je : unbondWay.joins (whoAt unbondWay.accounts w5l) = w5J := by decide +kernel
theorem w5c0 : unbondWay.Comes w5l 0 (unbondWay.start w5l) := unbondWay.starts w5l
def w5p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w5s1 : List Trail := states% ((goOn w5U w5J w5p1 (unbondWay.start w5l)).getD [])
theorem w5c1 : unbondWay.Comes w5l 30 w5s1 := w5c0.more (U := w5U) (J := w5J) (p := w5p1) (mid' := w5s1) 30 (by decide +kernel) w5Je (by decide +kernel) (by decide +kernel)
def w5p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w5s2 : List Trail := states% ((goOn w5U w5J w5p2 w5s1).getD [])
theorem w5c2 : unbondWay.Comes w5l 60 w5s2 := w5c1.more (U := w5U) (J := w5J) (p := w5p2) (mid' := w5s2) 30 (by decide +kernel) w5Je (by decide +kernel) (by decide +kernel)
def w5p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w5s3 : List Trail := states% ((goOn w5U w5J w5p3 w5s2).getD [])
theorem w5c3 : unbondWay.Comes w5l 120 w5s3 := w5c2.more (U := w5U) (J := w5J) (p := w5p3) (mid' := w5s3) 60 (by decide +kernel) w5Je (by decide +kernel) (by decide +kernel)
theorem w5 : unbondWay.Ends w5l := Way.ends_leg w5c3 (by decide +kernel)

def w6l : List Nat := states% (unbondWay.shapes_.getD 6 [])
def w6U : List Nat := states% (regionsOf unbondWay.accounts (whoAt unbondWay.accounts w6l))
def w6J : List Join := states% (unbondWay.joins (whoAt unbondWay.accounts w6l))
theorem w6Je : unbondWay.joins (whoAt unbondWay.accounts w6l) = w6J := by decide +kernel
theorem w6c0 : unbondWay.Comes w6l 0 (unbondWay.start w6l) := unbondWay.starts w6l
def w6p1 : List Stm := states% ((unbondWay.row.drop 0).take 30)
def w6s1 : List Trail := states% ((goOn w6U w6J w6p1 (unbondWay.start w6l)).getD [])
theorem w6c1 : unbondWay.Comes w6l 30 w6s1 := w6c0.more (U := w6U) (J := w6J) (p := w6p1) (mid' := w6s1) 30 (by decide +kernel) w6Je (by decide +kernel) (by decide +kernel)
def w6p2 : List Stm := states% ((unbondWay.row.drop 30).take 30)
def w6s2 : List Trail := states% ((goOn w6U w6J w6p2 w6s1).getD [])
theorem w6c2 : unbondWay.Comes w6l 60 w6s2 := w6c1.more (U := w6U) (J := w6J) (p := w6p2) (mid' := w6s2) 30 (by decide +kernel) w6Je (by decide +kernel) (by decide +kernel)
def w6p3 : List Stm := states% ((unbondWay.row.drop 60).take 60)
def w6s3 : List Trail := states% ((goOn w6U w6J w6p3 w6s2).getD [])
theorem w6c3 : unbondWay.Comes w6l 120 w6s3 := w6c2.more (U := w6U) (J := w6J) (p := w6p3) (mid' := w6s3) 60 (by decide +kernel) w6Je (by decide +kernel) (by decide +kernel)
theorem w6 : unbondWay.Ends w6l := Way.ends_leg w6c3 (by decide +kernel)

end SolanaLift.Vault.Node.NodeUnbond
