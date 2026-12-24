-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersAside

/-! # `bond`, when its accounts are one another in way 1 of 5

By a new staker and by one that is there. The run is checked in parts: each goes on from the states that the one before it came to, which are worked out and written down here (`written%`), and the kernel checks each part. -/

namespace SolanaLift.Vault.Stakers.Bond1

set_option autoImplicit false
set_option maxRecDepth 100000

def shape : List Nat := bondShapes.getD 0 []
def from_ (y : Staged) (k j : Nat) (mid : List Trail) : Option (List Trail) := stages (regionsOf bondKs (whoAt bondKs shape)) (bondJ (whoAt bondKs shape)) 12000 (((y.stages (whoAt bondKs shape)).drop k).take j) mid
def start : List Trail := [⟨⟨begins bondKs (whoAt bondKs shape), [], []⟩, []⟩]
abbrev Comes (y : Staged) (k : Nat) (mid : List Trail) : Prop := comesTo bondKs bondJ 12000 y shape k mid

theorem new_0 : Comes bondThrough 0 start := rfl
def new1 : List Trail := written% (from_ bondThrough (0) 9 start).getD []
theorem new_1 : Comes bondThrough (0 + 9) new1 := new_0.more 9 (by decide +kernel)
def new2 : List Trail := written% (from_ bondThrough (0 + 9) 6 new1).getD []
theorem new_2 : Comes bondThrough (0 + 9 + 6) new2 := new_1.more 6 (by decide +kernel)
def new3 : List Trail := written% (from_ bondThrough (0 + 9 + 6) 3 new2).getD []
theorem new_3 : Comes bondThrough (0 + 9 + 6 + 3) new3 := new_2.more 3 (by decide +kernel)
def new4 : List Trail := written% (from_ bondThrough (0 + 9 + 6 + 3) 9 new3).getD []
theorem new_4 : Comes bondThrough (0 + 9 + 6 + 3 + 9) new4 := new_3.more 9 (by decide +kernel)
theorem bond_1 : bondOk bondThrough shape = true := new_4.ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem old_0 : Comes bondPast 0 start := rfl
def old1 : List Trail := written% (from_ bondPast (0) 9 start).getD []
theorem old_1 : Comes bondPast (0 + 9) old1 := old_0.more 9 (by decide +kernel)
def old2 : List Trail := written% (from_ bondPast (0 + 9) 6 old1).getD []
theorem old_2 : Comes bondPast (0 + 9 + 6) old2 := old_1.more 6 (by decide +kernel)
def old3 : List Trail := written% (from_ bondPast (0 + 9 + 6) 2 old2).getD []
theorem old_3 : Comes bondPast (0 + 9 + 6 + 2) old3 := old_2.more 2 (by decide +kernel)
def old4 : List Trail := written% (from_ bondPast (0 + 9 + 6 + 2) 1 old3).getD []
theorem old_4 : Comes bondPast (0 + 9 + 6 + 2 + 1) old4 := old_3.more 1 (by decide +kernel)
def old5 : List Trail := written% (from_ bondPast (0 + 9 + 6 + 2 + 1) 1 old4).getD []
theorem old_5 : Comes bondPast (0 + 9 + 6 + 2 + 1 + 1) old5 := old_4.more 1 (by decide +kernel)
def old6 : List Trail := written% (from_ bondPast (0 + 9 + 6 + 2 + 1 + 1) 1 old5).getD []
theorem old_6 : Comes bondPast (0 + 9 + 6 + 2 + 1 + 1 + 1) old6 := old_5.more 1 (by decide +kernel)
def old7 : List Trail := written% (from_ bondPast (0 + 9 + 6 + 2 + 1 + 1 + 1) 7 old6).getD []
theorem old_7 : Comes bondPast (0 + 9 + 6 + 2 + 1 + 1 + 1 + 7) old7 := old_6.more 7 (by decide +kernel)
theorem bond_past_1 : bondOk bondPast shape = true := old_7.ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SolanaLift.Vault.Stakers.Bond1
