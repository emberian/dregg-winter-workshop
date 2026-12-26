-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Whole.Clean
import SolanaLift.Vault.Given

/-!
# Replay exclusion from the settlement instruction and its two input keys

Only the account walk has to be observed to classify a run. The history
supplies both executions, their root checks, writes and the intervening
account continuity.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Crossing
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

def walkedKey (m : GuestMem) (i : Nat) : Dg :=
  dgOf m ((wd m (table + 8 * i)).getD 0 + .ofNat aKey)

/-- Before dispatch, inspect the instruction byte and entries 1 and 2 of
the account table. There is no observation of either account's data. -/
def SettleInput (r : Past_) (v a : Dg) : Prop :=
  ∃ n m, accounts.eval r.runtime Vault.statements (n + 1) 0 r.input = .ok m ∧ Flat m ∧
    (w1 ixd).val m = some (.ofNat opSettle) ∧ walkedKey m 1 = v ∧ walkedKey m 2 = a

private theorem walkedKey_eq {g₀ g m : GuestMem} {A L : Nat → Nat} {D l i : Nat}
    (b : Began g₀ g 7 A L D l) (f : Flat m) (k : Keeps [(tagAt, 8)] m g) (hi : i < 7) :
    walkedKey m i = keyOf_ g A i := by
  have t : table = 12884901920 := rfl
  have x : tagAt = 12884903064 := rfl
  have a : aKey = 8 := rfl
  have lo : input = 17179869184 := rfl
  have w := b.walked.walk.table i hi
  rw [k.wd f (by omega) (by intro z hz; cases List.mem_singleton.mp hz; simp only; omega)] at w
  unfold walkedKey keyOf_
  rw [w, Option.getD_some, ← UInt64.ofNat_add]
  have h := b.small hi
  symm
  apply k.dg
  · rw [lit_toNat (by omega)]
    intro z hz
    cases List.mem_singleton.mp hz
    simp only
    omega
  · rw [lit_toNat (by omega)]
    omega

/-- Recover the instruction byte and both original input keys from the
dispatcher's account walk. The intervening tag store cannot redirect either
key, even though it changes the heap. -/
theorem SettleInput.of_walk {r : Past_} {g : GuestMem} {A L : Nat → Nat} {D l : Nat}
    (flat : Flat r.input) (walk : Walks r.runtime r.input g)
    (began : Began r.input g 7 A L D l) (tag : wd g tagAt = some (.ofNat opSettle)) :
    SettleInput r (keyOf_ g A 1) (keyOf_ g A 2) := by
  obtain ⟨n, m, t, eval, src, kept, stored⟩ := walk
  obtain ⟨_, _, _, _, _, account, _⟩ := walked flat eval
  rw [at_val] at stored
  exact ⟨n, m, eval, account.flat, src.trans (stored.symm.trans tag),
    walkedKey_eq began account.flat kept (by decide), walkedKey_eq began account.flat kept (by decide)⟩

/-- Changing either public account changes the request, independent of
the supplied evaluation fuel. -/
#tooth wrong_input_keys : ∀ {r : Past_} {v a w b : Dg}, SettleInput r v a →
    (v ≠ w ∨ a ≠ b) → ¬ SettleInput r w b := by
  rintro r v a w b ⟨_, _, one, _, _, hv, ha⟩ changed ⟨_, _, two, _, _, hw, hb⟩
  cases Stm.eval_one one two
  exact changed.elim (fun bad => bad (hv.symm.trans hw)) (fun bad => bad (ha.symm.trans hb))

theorem Transition.settled {day : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked}
    {I v a : Dg} {Vs : Dg → Prop} {r : Past_}
    (t : Transition day K Q I Vs r) (req : SettleInput r v a) : Settlement I r v a := by
  obtain ⟨g, _, c, A, _, _, _, op, walk, b, tag, ops, count, _, _, _, _, result⟩ := t
  obtain ⟨n, m, read, flat, byte, vk, ak⟩ := req
  obtain ⟨_, _, _, read', src, k, stored⟩ := walk
  cases Stm.eval_one read read'
  rw [at_val] at stored
  have e := congrArg UInt64.toNat (Option.some.inj
    (tag.symm.trans (stored.trans (src.symm.trans byte))))
  have small : op < 256 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ops
    omega
  rw [lit_toNat (by omega), lit_toNat (by decide)] at e
  subst op
  have seven : c = 7 := List.mem_singleton.mp count
  subst c
  rw [walkedKey_eq b flat k (by decide)] at vk ak
  rw [← vk, ← ak]
  exact (result rfl).2.2

#assert_std_axioms SettleInput.of_walk wrong_input_keys Transition.settled
end SolanaLift.Vault.Clean

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault Dsig.Piop
open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

variable {E ι M : Type} [LawfulIntegralDomain E] {d : Deployment E ι M}

theorem CleanAssumes.settled (a : CleanAssumes d) {r : Past_} (hr : r ∈ d.setup.runs)
    {v x : Dg} (req : Clean.SettleInput r v x) : Clean.Settlement d.setup.program r v x :=
  ((solana_squared_clean_history a).steps r hr).settled req

theorem CleanAssumes.no_replay_of_inputs (a : CleanAssumes d)
    {front back : List Past_} {newer older : Past_}
    (adj : d.setup.runs = front ++ newer :: older :: back)
    {v x y : Dg} (first : Clean.SettleInput older v x) (second : Clean.SettleInput newer v y) :
    Clean.wordsAt (newer.before y) 168 ≠ Clean.wordsAt (older.before x) 168 :=
  a.no_replay adj (a.settled (by rw [adj]; simp) first) (a.settled (by rw [adj]; simp) second)

#assert_std_axioms CleanAssumes.settled CleanAssumes.no_replay_of_inputs
end SolanaLift.SolanaSquared.Whole
