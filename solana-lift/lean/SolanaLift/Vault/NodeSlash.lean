-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# `SLASH` and `SHARE` of the node's vault

The states after each leg are worked out and written down here (`states%`), with the regions, the joins and the statements of the leg; the kernel checks each leg.
-/

namespace SolanaLift.Vault.Node.NodeSlash

set_option autoImplicit false
set_option maxRecDepth 100000
-- One after another, for the memory.
set_option Elab.async false

def slash0l : List Nat := states% (slashWay.shapes_.getD 0 [])
def slash0U : List Nat := states% (regionsOf slashWay.accounts (whoAt slashWay.accounts slash0l))
def slash0J : List Join := states% (slashWay.joins (whoAt slashWay.accounts slash0l))
theorem slash0Je : slashWay.joins (whoAt slashWay.accounts slash0l) = slash0J := by decide +kernel
theorem slash0c0 : slashWay.Comes slash0l 0 (slashWay.start slash0l) := slashWay.starts slash0l
def slash0p1 : List Stm := states% ((slashWay.row.drop 0).take 40)
def slash0s1 : List Trail := states% ((goOn slash0U slash0J slash0p1 (slashWay.start slash0l)).getD [])
theorem slash0c1 : slashWay.Comes slash0l 40 slash0s1 := slash0c0.more (U := slash0U) (J := slash0J) (p := slash0p1) (mid' := slash0s1) 40 (by decide +kernel) slash0Je (by decide +kernel) (by decide +kernel)
def slash0p2 : List Stm := states% ((slashWay.row.drop 40).take 40)
def slash0s2 : List Trail := states% ((goOn slash0U slash0J slash0p2 slash0s1).getD [])
theorem slash0c2 : slashWay.Comes slash0l 80 slash0s2 := slash0c1.more (U := slash0U) (J := slash0J) (p := slash0p2) (mid' := slash0s2) 40 (by decide +kernel) slash0Je (by decide +kernel) (by decide +kernel)
def slash0p3 : List Stm := states% ((slashWay.row.drop 80).take 60)
def slash0s3 : List Trail := states% ((goOn slash0U slash0J slash0p3 slash0s2).getD [])
theorem slash0c3 : slashWay.Comes slash0l 140 slash0s3 := slash0c2.more (U := slash0U) (J := slash0J) (p := slash0p3) (mid' := slash0s3) 60 (by decide +kernel) slash0Je (by decide +kernel) (by decide +kernel)
theorem slash0 : slashWay.Ends slash0l := Way.ends_leg slash0c3 (by decide +kernel)

def slash1l : List Nat := states% (slashWay.shapes_.getD 1 [])
def slash1U : List Nat := states% (regionsOf slashWay.accounts (whoAt slashWay.accounts slash1l))
def slash1J : List Join := states% (slashWay.joins (whoAt slashWay.accounts slash1l))
theorem slash1Je : slashWay.joins (whoAt slashWay.accounts slash1l) = slash1J := by decide +kernel
theorem slash1c0 : slashWay.Comes slash1l 0 (slashWay.start slash1l) := slashWay.starts slash1l
def slash1p1 : List Stm := states% ((slashWay.row.drop 0).take 40)
def slash1s1 : List Trail := states% ((goOn slash1U slash1J slash1p1 (slashWay.start slash1l)).getD [])
theorem slash1c1 : slashWay.Comes slash1l 40 slash1s1 := slash1c0.more (U := slash1U) (J := slash1J) (p := slash1p1) (mid' := slash1s1) 40 (by decide +kernel) slash1Je (by decide +kernel) (by decide +kernel)
def slash1p2 : List Stm := states% ((slashWay.row.drop 40).take 40)
def slash1s2 : List Trail := states% ((goOn slash1U slash1J slash1p2 slash1s1).getD [])
theorem slash1c2 : slashWay.Comes slash1l 80 slash1s2 := slash1c1.more (U := slash1U) (J := slash1J) (p := slash1p2) (mid' := slash1s2) 40 (by decide +kernel) slash1Je (by decide +kernel) (by decide +kernel)
def slash1p3 : List Stm := states% ((slashWay.row.drop 80).take 60)
def slash1s3 : List Trail := states% ((goOn slash1U slash1J slash1p3 slash1s2).getD [])
theorem slash1c3 : slashWay.Comes slash1l 140 slash1s3 := slash1c2.more (U := slash1U) (J := slash1J) (p := slash1p3) (mid' := slash1s3) 60 (by decide +kernel) slash1Je (by decide +kernel) (by decide +kernel)
theorem slash1 : slashWay.Ends slash1l := Way.ends_leg slash1c3 (by decide +kernel)

def share0l : List Nat := states% (shareWay.shapes_.getD 0 [])
def share0U : List Nat := states% (regionsOf shareWay.accounts (whoAt shareWay.accounts share0l))
def share0J : List Join := states% (shareWay.joins (whoAt shareWay.accounts share0l))
theorem share0Je : shareWay.joins (whoAt shareWay.accounts share0l) = share0J := by decide +kernel
theorem share0c0 : shareWay.Comes share0l 0 (shareWay.start share0l) := shareWay.starts share0l
def share0p1 : List Stm := states% ((shareWay.row.drop 0).take 40)
def share0s1 : List Trail := states% ((goOn share0U share0J share0p1 (shareWay.start share0l)).getD [])
theorem share0c1 : shareWay.Comes share0l 40 share0s1 := share0c0.more (U := share0U) (J := share0J) (p := share0p1) (mid' := share0s1) 40 (by decide +kernel) share0Je (by decide +kernel) (by decide +kernel)
def share0p2 : List Stm := states% ((shareWay.row.drop 40).take 40)
def share0s2 : List Trail := states% ((goOn share0U share0J share0p2 share0s1).getD [])
theorem share0c2 : shareWay.Comes share0l 80 share0s2 := share0c1.more (U := share0U) (J := share0J) (p := share0p2) (mid' := share0s2) 40 (by decide +kernel) share0Je (by decide +kernel) (by decide +kernel)
def share0p3 : List Stm := states% ((shareWay.row.drop 80).take 60)
def share0s3 : List Trail := states% ((goOn share0U share0J share0p3 share0s2).getD [])
theorem share0c3 : shareWay.Comes share0l 140 share0s3 := share0c2.more (U := share0U) (J := share0J) (p := share0p3) (mid' := share0s3) 60 (by decide +kernel) share0Je (by decide +kernel) (by decide +kernel)
theorem share0 : shareWay.Ends share0l := Way.ends_leg share0c3 (by decide +kernel)

def share1l : List Nat := states% (shareWay.shapes_.getD 1 [])
def share1U : List Nat := states% (regionsOf shareWay.accounts (whoAt shareWay.accounts share1l))
def share1J : List Join := states% (shareWay.joins (whoAt shareWay.accounts share1l))
theorem share1Je : shareWay.joins (whoAt shareWay.accounts share1l) = share1J := by decide +kernel
theorem share1c0 : shareWay.Comes share1l 0 (shareWay.start share1l) := shareWay.starts share1l
def share1p1 : List Stm := states% ((shareWay.row.drop 0).take 40)
def share1s1 : List Trail := states% ((goOn share1U share1J share1p1 (shareWay.start share1l)).getD [])
theorem share1c1 : shareWay.Comes share1l 40 share1s1 := share1c0.more (U := share1U) (J := share1J) (p := share1p1) (mid' := share1s1) 40 (by decide +kernel) share1Je (by decide +kernel) (by decide +kernel)
def share1p2 : List Stm := states% ((shareWay.row.drop 40).take 40)
def share1s2 : List Trail := states% ((goOn share1U share1J share1p2 share1s1).getD [])
theorem share1c2 : shareWay.Comes share1l 80 share1s2 := share1c1.more (U := share1U) (J := share1J) (p := share1p2) (mid' := share1s2) 40 (by decide +kernel) share1Je (by decide +kernel) (by decide +kernel)
def share1p3 : List Stm := states% ((shareWay.row.drop 80).take 60)
def share1s3 : List Trail := states% ((goOn share1U share1J share1p3 share1s2).getD [])
theorem share1c3 : shareWay.Comes share1l 140 share1s3 := share1c2.more (U := share1U) (J := share1J) (p := share1p3) (mid' := share1s3) 60 (by decide +kernel) share1Je (by decide +kernel) (by decide +kernel)
theorem share1 : shareWay.Ends share1l := Way.ends_leg share1c3 (by decide +kernel)

end SolanaLift.Vault.Node.NodeSlash
