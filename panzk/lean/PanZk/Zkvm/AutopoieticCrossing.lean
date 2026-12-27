-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AutopoieticSound
import PanZk.Zkvm.VenueFlowCrossing

/-! Identify the two signed public outputs under a physical interpretation
of the committed reserves and the three fee pots. Endowment and LP income
can be in either asset. Transferring between them changes neither total.
The balance interpretation and the pot transition are explicit premises. -/
namespace PanZk.Zkvm.GeneralVenueBook.Autopoietic
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book VenueFlowCrossing

set_option autoImplicit false
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {r : SRec} {p q : Pots} {cash tokens n : Nat}

abbrev balances (m : Heap) (i cash tokens : Nat) (p : Pots) : Prop :=
  (recAt m (w64 i)).a = w64 (cash + p.all) ∧ (recAt m (w64 i)).b = w64 tokens

def returned (H : Comp) (m : Heap) (r : SRec) (money goods : Word) : Prop :=
  Paid m r.ret (chainFrom H (dgAt r.carry 4) (opening m 28 42 62)) (recAt m (w64 36)).a money goods

theorem difference {a b c : Nat} (h : a = b + c) : w64 a - w64 b = w64 c := by
  rw [h]
  unfold w64
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem reverse_difference {a b c : Nat} (h : a = b + c) : w64 b - w64 a = - w64 c := by
  rw [← difference h]
  rw [BitVec.neg_sub, BitVec.add_comm, BitVec.add_neg_eq_sub]

/-- Orders sell n units of the base asset. After the fee split, only
the net proceeds leave as lamports. -/
theorem sale_outputs (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) {x : Sale} (split : p.after x.s = some q)
    (old : balances mem 60 (cash + x.raw) tokens p)
    (now : balances mem 62 cash (tokens + n) q) :
    returned H mem r (- w64 x.paid) (w64 n) := by
  have pay := (sound hs run start ok).2.2.2.2
  have fee := fee_is_somebodys split
  have sold := sale_paid x
  have eq : cash + x.raw + p.all = cash + q.all + x.paid := by omega
  rw [old.1,old.2,now.1,now.2,reverse_difference eq,difference (b := tokens) (c := n) rfl] at pay
  exact pay

/-- Orders buy n units of the base asset. The amount taken includes
the three fee credits and excludes the keeper rebate. -/
theorem purchase_outputs (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) {x : Purchase} (split : p.after x.s = some q)
    (old : balances mem 60 cash (tokens + n) p)
    (now : balances mem 62 (cash + x.raw) tokens q) :
    returned H mem r (w64 x.gave) (- w64 n) := by
  have pay := (sound hs run start ok).2.2.2.2
  have fee := fee_is_somebodys split
  have bought := purchase_gave x
  have eq : cash + x.raw + q.all = cash + p.all + x.gave := by omega
  rw [old.1,old.2,now.1,now.2,difference eq,reverse_difference (b := tokens) (c := n) rfl] at pay
  exact pay

#assert_std_axioms sale_outputs purchase_outputs
end PanZk.Zkvm.GeneralVenueBook.Autopoietic
