-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords

/-!
# What a leg that a program took says

A closed proof stands for verifiers that take a leg when the program its key is takes it (`Ran`, `closedBackend`). What that is worth is what is proved of the
program:

* `bookH_inj`: the hash that a lane's run reads the machine's symbol as has no two pairs of numbers with one value, unless two blocks that the run asked have
  one digest (`Broken`). So a verifier's "or the commitment has a second preimage" (`AgileVerifier.Clash`), which is true of any hash of more bits than it
  gives, is here the collision of two asked blocks and nothing else.
* `Ran.kept`: the leg is a step of any cell that the program is an admitted verifier of (`AgileVerifier.Admits`), from the state that the commitment before
  opens to: the commitment after opens to a state within the floor of the cell's ports, with what came in and went out as the leg's (`Kept`). The step's
  context is the leg's digest, so what a holder signs of it is good for this leg alone. The programs of this book are of one message, so no challenge is drawn
  and none can be lucky.
* `wallet_kept`: for the two programs of this book, without a hypothesis about them: they are the verifiers of the wallet with two assets and a guard key, whose
  admission is a theorem (`direct_admits`, `tree_admits`). No asset leaves the wallet and its key stays, but in a step that the holder of the key signed.

`ClosedProgramKey.program_is_not_one` says of the key that nobody signs for such an account as for a key of one.

What these do not say. The balances a program commits to are the program's own count: lamports that an entry of the queue credits to the account come without a
leg, and no leg of the wallet's programs pays them out. A one-time key's number is a word of the message, so that each signature has a number of its own rests
with the holder of the guard key. And a leg in which nothing leaves needs no signature, so anybody who knows the state can make one, which uses one of the
account's counts: a signature made for the count before it is then of no leg.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.ZkLean
open PanZk.ZkLean.AgileVerifier (tapeOf accepts)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- **The book's hash has no two pairs of numbers with one value**, unless two asked blocks have one digest. -/
theorem bookH_inj (nb : ¬ Broken H Q) {a b a' b' : Nat} (h : bookH H Q a b = bookH H Q a' b') : a = a' ∧ b = b' := by
  unfold bookH at h
  split at h <;> split at h
  · rename_i p p'
    obtain ⟨e₁, e₂⟩ := block_inj nb p.2.2 p'.2.2 (nat_inj h)
    exact ⟨(nat_cellOf p.1).symm.trans ((congrArg Dg.nat e₁).trans (nat_cellOf p'.1)),
      (nat_cellOf p.2.1).symm.trans ((congrArg Dg.nat e₂).trans (nat_cellOf p'.2.1))⟩
  · have lt := Dg.nat_lt_two_pow (H (cellOf a) (cellOf b))
    rw [h] at lt
    exact absurd lt (Nat.not_lt.2 (Nat.le_add_right _ _))
  · have lt := Dg.nat_lt_two_pow (H (cellOf a') (cellOf b'))
    rw [← h] at lt
    exact absurd lt (Nat.not_lt.2 (Nat.le_add_right _ _))
  · exact AgileVerifier.hashInj_inj (Nat.add_left_cancel h)

/-- The tape of a step's statement is the machine's `head`. -/
theorem tapeOf_head (pre post ctx : Nat) : tapeOf [pre, post, ctx] = AgileVerifier.head pre post ctx := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- **A leg that a program took is a step of any cell the program verifies.** -/
theorem Ran.kept (nb : ¬ Broken H Q) {before com : Dg} {d0 a d1 : Word} {vk y : Dg} (ran : Ran H Q before com d0 a d1 vk y) :
    ∃ (i : Nat) (p : Prog) (asset : Word) (vkw : List Dg), programs[i]? = some p ∧ vkw.length = p.keyWords ∧ vk = programKey H i asset vkw ∧
      ∀ {id : AgileVerifier.Identity} {im : AgileVerifier.Impl}, im.code = p.code → im.rounds = 0 →
        AgileVerifier.vkOf (bookInterp H Q) im.vk = tapeOf (vkw.map Dg.nat) → AgileVerifier.Admits id im →
        AgileVerifier.Holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex (AgileVerifier.vkOf (bookInterp H Q) im.vk) im.labels →
        ∀ s : Nat → Nat, AgileVerifier.holds (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex im.inv s →
          before.nat = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex im.com s →
          AgileVerifier.Kept (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex id.ports im.com im.view im.inv s com.nat y.nat
            (tapeOf [(flowIn d0).toNat, (flowIn d1).toNat]) (tapeOf [(flowOut d0).toNat, (flowOut d1).toNat]) := by
  obtain ⟨i, p, asset, vkw, msg, hp, len, key, _, _, acc⟩ := ran
  refine ⟨i, p, asset, vkw, hp, len, key, ?_⟩
  intro id im hc hr hv adm lbl s hi hb
  rw [tapeOf_head, hb, ← hc, ← hv] at acc
  have acc' : accepts (bookInterp H Q) im.code (AgileVerifier.vkOf (bookInterp H Q) im.vk) im.rounds
      (AgileVerifier.head (AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex im.com s) com.nat y.nat)
      (tapeOf [(flowIn d0).toNat, (flowIn d1).toNat]) (tapeOf [(flowOut d0).toNat, (flowOut d1).toNat]) y.nat [msg.map Dg.nat] = true := by
    rw [hr]; exact acc
  rcases AgileVerifier.accepts_sound (bookInterp H Q) AgileVerifier.alu64_lawful adm lbl s hi com.nat y.nat _ _ y.nat [msg.map Dg.nat] acc' with g | l
  · exact g _ (fun k => k) fun c => absurd c (AgileVerifier.no_clash _ _ _ (fun _ _ _ _ e => bookH_inj nb e) im.com s)
  · rw [hr] at l
    exact False.elim l

/-- The wallet's implementation that program `i` of this book verifies: a chain, or a tree. -/
def walletImpl : Nat → AgileVerifier.Impl
  | 0 => AgileVerifier.directImpl
  | _ => AgileVerifier.treeImpl

/-- **A leg of a wallet that the closed book took keeps the wallet's floor**, unless two asked blocks have one digest. The key is one of the wallet's two
programs, with no tape; and from any state `s` that the commitment before opens to in that program's layout, the commitment after opens to a state in which
each asset is what it was and what came in less what went out, and nothing went out and the guard key stayed unless the holder of the key signed the digest of
this step (`Kept`, of `walletPorts`). -/
theorem wallet_kept (nb : ¬ Broken H Q) {before com : Dg} {d0 a d1 : Word} {vk y : Dg} (ran : Ran H Q before com d0 a d1 vk y) :
    ∃ (i : Nat) (asset : Word), i < 2 ∧ vk = programKey H i asset [] ∧
      ∀ s : Nat → Nat, before.nat = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex (walletImpl i).com s →
        AgileVerifier.Kept (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex AgileVerifier.wallet.ports (walletImpl i).com (walletImpl i).view
          (walletImpl i).inv s com.nat y.nat (tapeOf [(flowIn d0).toNat, (flowIn d1).toNat]) (tapeOf [(flowOut d0).toNat, (flowOut d1).toNat]) := by
  obtain ⟨i, p, asset, vkw, hp, len, key, kept⟩ := ran.kept nb
  match i, hp with
  | 0, hp =>
    obtain rfl : p = ⟨PanZk.ZkLean.AgileVerifier.directCode, 0⟩ := (Option.some.inj hp).symm
    obtain rfl : vkw = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨0, asset, by decide, key, fun s hb => kept (id := AgileVerifier.wallet) (im := AgileVerifier.directImpl) rfl rfl rfl AgileVerifier.direct_admits trivial s trivial hb⟩
  | 1, hp =>
    obtain rfl : p = ⟨PanZk.ZkLean.AgileVerifier.treeCode, 0⟩ := (Option.some.inj hp).symm
    obtain rfl : vkw = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨1, asset, by decide, key, fun s hb => kept (id := AgileVerifier.wallet) (im := AgileVerifier.treeImpl) rfl rfl rfl AgileVerifier.tree_admits trivial s trivial hb⟩
  | _ + 2, hp => exact absurd hp (by simp [programs])

#assert_std_axioms bookH_inj tapeOf_head Ran.kept wallet_kept

end PanZk.Zkvm.SolanaSquared.Book
