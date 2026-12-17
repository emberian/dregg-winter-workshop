-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Room
import Dreggference.R1Composition
import PanZk.Bushel.AuthorizedCharge

/-!
# Buying from the proceeds of a managed R1 job

Every theorem here is about `Ledger` below: a list of opened leaves, a
list of spent numbers and a reserve. It is a hand-written economic model
of ChainShieldedPool.settle_payword and apply_spend_transition (D12, one
pool and asset, pub_out = 0), and nothing here is proved about that Rust
type. Commitments, the nullifier derivation, frames, retained tickets,
assets and vault balances are not modelled. A leaf records the
authenticated private opening. The first position appended by PayWord is
the provider's real Pool5Spend input. Its dummy sibling contributes zero
but burns a distinct nullifier. All three spend outputs occupy positions,
even the zero-value padding note.

Two things are shared with the Rust as linked code and not by reading.
The guard of `purchase` is D12Room.Payable, which the wallet decides with
the compiled D12Room.split64 and D12Room.onward64. The R1 schedule that
`circulate` instantiates is the table printed for r1_group.

As in R1Composition the host authenticates the mandate, selected history,
funded order and delivery cut. It binds each principal to its owner root
and authenticates the spend authority independently of the voucher. Here
nf maps an index to the nullifier of its actual opening on this one
ordered history. Proof admission, secret ownership, hash binding, fresh
salts, scope, inclusion, nonzero commitments, room, durable atomic commit
and memo delivery remain host or cryptographic premises. A retained exit
ticket reserves checkpoint space only. It is never a spend credential.
No claim of Rust refinement, liveness or security across forks.
-/

namespace Dreggference.R1Circulation
open R1Session R1Delivery R1Composition
set_option autoImplicit false

inductive Leaf (W : Type) where
  | channel (commitment worker payer locked : Nat) (root : W)
  | note (owner amount : Nat)
  deriving DecidableEq

structure Ledger (W : Type) where
  leaves : List (Leaf W)
  spent : List Nat
  reserve : Nat

variable {W : Type} (nf : Nat → Nat)

/-- The no-withdrawal branch of apply_verified_outputs. -/
def post (s : Ledger W) (burn : List Nat) (out : List (Leaf W)) : Option (Ledger W) :=
  if 0 ∉ burn ∧ burn.Nodup ∧ ∀ n ∈ burn, n ∉ s.spent then
    some { s with leaves := s.leaves ++ out, spent := burn ++ s.spent }
  else none

theorem no_replay {s : Ledger W} {burn : List Nat} {n : Nat}
    (used : n ∈ s.spent) (retry : n ∈ burn) (out : List (Leaf W)) :
    post s burn out = none := by
  exact ite_eq_right fun ok => ok.2.2 n retry used

def proceeds (worker payer : Nat) (p : Split) : List (Leaf W) :=
  .note worker p.paid :: (if p.refund = 0 then [] else [.note payer p.refund])

/-- The singleton is the actual transfers trace for this channel. -/
def retain [DecidableEq W] (s : Ledger W) (index leaf worker payer : Nat)
    (root : W) (trace : List Split) : Option (Ledger W) :=
  match trace with
  | [p] =>
    if 0 < p.paid ∧ s.leaves[index]? =
        some (.channel leaf worker payer (p.paid + p.refund) root) then
      post s [nf index] (proceeds worker payer p)
    else none
  | _ => none

/-- The provider chooses a private purchase with positive change. The
authenticated principal is a separate input from the opened note. -/
def purchase (s : Ledger W) (index principal supplier amount dummy paddingOwner : Nat) :
    Option (Ledger W) :=
  match s.leaves[index]? with
  | some (.note owner balance) =>
    if principal = owner ∧ D12Room.Payable balance amount then
      post s [nf index, dummy]
        [.note supplier amount, .note owner (balance - amount), .note paddingOwner 0]
    else none
  | _ => none

theorem purchase_confined {s next : Ledger W}
    {index principal supplier amount dummy paddingOwner owner balance : Nat}
    (opening : s.leaves[index]? = some (.note owner balance))
    (ok : purchase nf s index principal supplier amount dummy paddingOwner = some next) :
    principal = owner ∧ 0 < amount ∧ amount < balance ∧
    next.reserve = s.reserve ∧ next.spent = [nf index, dummy] ++ s.spent ∧
    next.leaves = s.leaves ++
      [.note supplier amount, .note owner (balance - amount), .note paddingOwner 0] := by
  simp only [purchase, opening] at ok
  split at ok
  · rename_i valid
    unfold post at ok
    split at ok
    · cases ok
      exact ⟨valid.1, valid.2.1, valid.2.2, rfl, rfl, rfl⟩
    · contradiction
  · contradiction

/-- The fresh nullifiers required by the two ordered transactions. -/
structure Fresh (s : Ledger W) (index dummy : Nat) : Prop where
  nonzero : 0 ∉ [nf index, nf s.leaves.length, dummy]
  distinct : [nf index, nf s.leaves.length, dummy].Nodup
  unused : ∀ n ∈ [nf index, nf s.leaves.length, dummy], n ∉ s.spent

/-- Collect any split of a funded channel and buy from the proceeds. The
split, the amount and the ledger are arbitrary: nothing here refers to
the R1 price, group size or group count. The payment, the change and the
payer's refund are the whole deposit, and the reserve does not move. -/
theorem retain_then_purchase [DecidableEq W] (s : Ledger W)
    (index leaf worker payer supplier amount dummy paddingOwner : Nat) (root : W) (p : Split)
    (funded : s.leaves[index]? = some (.channel leaf worker payer (p.paid + p.refund) root))
    (fresh : Fresh nf s index dummy)
    (price : D12Room.Payable p.paid amount) :
    amount + (p.paid - amount) + p.refund = p.paid + p.refund ∧ 0 < p.paid - amount ∧
    ∃ mid final : Ledger W,
      retain nf s index leaf worker payer root [p] = some mid ∧
      mid.leaves = s.leaves ++ proceeds worker payer p ∧
      mid.leaves[s.leaves.length]? = some (.note worker p.paid) ∧
      mid.reserve = s.reserve ∧
      (∀ who to cost pad dst next,
        purchase nf mid s.leaves.length who to cost pad dst = some next →
          who = worker ∧ cost < p.paid) ∧
      purchase nf mid s.leaves.length worker supplier amount dummy paddingOwner = some final ∧
      final.leaves = mid.leaves ++
        [.note supplier amount, .note worker (p.paid - amount), .note paddingOwner 0] ∧
      final.reserve = s.reserve ∧
      final.spent = [nf s.leaves.length, dummy, nf index] ++ s.spent ∧
      (∀ burn out, nf index ∈ burn ∨ nf s.leaves.length ∈ burn →
        post final burn out = none) := by
  have apos : 0 < amount := price.1
  have alt : amount < p.paid := price.2
  refine ⟨by omega, by omega, ?_⟩
  let mid : Ledger W := ⟨s.leaves ++ proceeds worker payer p, nf index :: s.spent, s.reserve⟩
  have opened : mid.leaves[s.leaves.length]? = some (.note worker p.paid) := by
    simp [mid, proceeds]
  obtain ⟨nz, diff, unused⟩ := fresh
  simp at nz diff unused
  have collected : retain nf s index leaf worker payer root [p] = some mid := by
    simp [retain, funded, show 0 < p.paid by omega, post, nz, unused, mid]
  have bought : ∃ final, purchase nf mid s.leaves.length worker supplier amount dummy
      paddingOwner = some final := by
    simp [purchase, opened, price, post, mid, nz, diff, unused, Ne.symm diff.1.1, Ne.symm diff.1.2]
  obtain ⟨final, purchaseOk⟩ := bought
  obtain ⟨_, _, _, reserve, spent, outputs⟩ := purchase_confined nf opened purchaseOk
  refine ⟨mid, final, collected, rfl, opened, rfl, ?_, purchaseOk, outputs, reserve, spent, ?_⟩
  · intro who to cost pad dst next ok
    obtain ⟨owner, _, less, _⟩ := purchase_confined nf opened ok
    exact ⟨owner, less⟩
  · intro burn out again
    rcases again with channel | receipt
    · exact no_replay (by simp [spent, mid]) channel out
    · exact no_replay (by simp [spent]) receipt out

variable {D E : Type} [DecidableEq D] (b : Leg D E)

/-- `retain_then_purchase` for one R1 job. R1Session fixes that job at
four groups of 24 projections and two units a group, so the split is
`tick * 2` earned and `(capacity base - tick) * 2` refunded. The worker's
first winning claim pays for an independent purchase. Arbitrary subsequent
claims, even timeout, add no transfers. Neither the payer nor the provider
needs to authorise a second debit of the channel. -/
theorem circulate [DecidableEq W] {base tick : Nat} {earlier : List Event}
    (terms : b.order.capacity = capacity base)
    (groups : ∀ k, k < tick → accepted b k)
    (cut : base + tick = 4 → ordered (.earned :: earlier) = true)
    (pos : 0 < tick) {hash : W → W} {word root : W}
    (voucher : TabEscrow.iter hash tick word = root) (now : Nat) (rest : List (Attempt W))
    (s : Ledger W) (index payer supplier amount dummy paddingOwner : Nat)
    (funded : s.leaves[index]? = some (.channel b.order.leaf b.order.worker payer
      (b.order.capacity * b.order.unitPrice) root))
    (fresh : Fresh nf s index dummy)
    (price : D12Room.Payable (tick * 2) amount) :
    let earned := tick * 2
    let refund := (capacity base - tick) * 2
    let change := earned - amount
    let receipt := s.leaves.length
    (∀ k, k < tick → (b.release k).leaf = b.order.leaf ∧
      (b.release k).tick = k + 1 ∧ (b.release k).increment = 2 ∧
      (b.winner k).state.spent = 0) ∧
    (∀ m, 24 * base ≤ m → m < 24 * (base + tick) →
      Checked b b.order.worker b.order.leaf m) ∧
    (base + tick = 4 → Delivered b earlier b.order.worker b.order.leaf) ∧
    amount + change = earned ∧ 0 < change ∧
    amount + change + refund = b.order.capacity * b.order.unitPrice ∧
    ∃ mid final : Ledger W,
      retain nf s index b.order.leaf b.order.worker payer root
        (transfers hash base root none (⟨now, tick, word⟩ :: rest)) = some mid ∧
      mid.leaves = s.leaves ++ proceeds b.order.worker payer ⟨earned, refund⟩ ∧
      mid.leaves[receipt]? = some (.note b.order.worker earned) ∧
      mid.reserve = s.reserve ∧
      (∀ who to cost pad dst next, purchase nf mid receipt who to cost pad dst = some next →
        who = b.order.worker ∧ cost < earned) ∧
      purchase nf mid receipt b.order.worker supplier amount dummy paddingOwner = some final ∧
      final.leaves = mid.leaves ++
        [.note supplier amount, .note b.order.worker change, .note paddingOwner 0] ∧
      final.reserve = s.reserve ∧
      final.spent = [nf receipt, dummy, nf index] ++ s.spent ∧
      (∀ burn out, nf index ∈ burn ∨ nf receipt ∈ burn → post final burn out = none) := by
  obtain ⟨paid, releases, checks, delivery⟩ := earned_split b terms groups cut pos voucher now rest
  have bound := ((prefix_of_groups b terms groups cut).bounds pos).1
  have split := (schedule pos bound).2.2.1
  have unit : b.order.unitPrice = 2 := by
    obtain ⟨_, step, _, _, cost, rate, _⟩ :=
      PanZk.Bushel.AgentContinuation.R1Authorization.authorize_sound
        (b.host 0) b.order (groups 0 pos)
    simpa [step, cost] using rate
  rw [terms, unit, ← split] at funded
  have apos : 0 < amount := price.1
  have alt : amount < tick * 2 := price.2
  obtain ⟨_, _, mid, final, collected, rest⟩ :=
    retain_then_purchase nf s index b.order.leaf b.order.worker payer supplier amount dummy
      paddingOwner root ⟨tick * 2, (capacity base - tick) * 2⟩ funded fresh price
  dsimp only at collected rest ⊢
  refine ⟨releases, checks, delivery, by omega, by omega, by rw [terms, unit]; omega,
    mid, final, ?_, rest⟩
  rw [paid]
  exact collected

open PanZk.Bushel.AgentContinuation
open PanZk.Bushel.AgentContinuation.AuthorizedCharge

/-- The provider's suspended tool call specifies which earned position
to spend and whom to pay. Its form digest includes this specification. -/
structure Invoice where
  receipt : Nat
  supplier : Nat

/-- Apply to the opening and purchase produced by `circulate`. The
premise `take … = some (out, next)` is PanZk's abstract World and take
(Bushel.AuthorizedCharge): this theorem adds nothing to what that model
grants, and combines it with `purchase` on the list ledger. This
separate agent action meters the supplier payment once. The R1 buyer's
observations incur no such debit. The host binds the grant's asset to
our pool asset and admits the D12 proof independently of the action. -/
theorem agent_purchase {K P : Type} [DecidableEq K]
    (world : World D Invoice E K P) (f : Form D Invoice K)
    (auth : Check D E K) (m : Mandate D) (a : FillStmt D K × P) (now : Nat)
    {pending : Pending D E} {liveGrant : D} {out : Outcome D} {next : Option (Pending D E)}
    (approved : take world f auth m a now liveGrant (some pending) = some (out, next))
    {mid final : Ledger W} {owner earned dummy paddingOwner : Nat}
    (opened : mid.leaves[f.spec.receipt]? = some (.note owner earned))
    (paid : purchase nf mid f.spec.receipt f.owner f.spec.supplier m.debit dummy paddingOwner =
      some final) :
    f.owner = owner ∧ m.form = world.formDigest f ∧ m.grant = liveGrant ∧
    auth.owner owner m = true ∧ out.debit = m.debit ∧ next = none ∧
    (∃ bounds grant, f.bounds = some bounds ∧
      world.invoke owner bounds.slot bounds.target bounds.op = some grant ∧
      pending.spent + m.debit ≤ grant.cap ∧ m.debit ≤ bounds.maxSpend ∧
      out.asset = some bounds.asset ∧ now ≤ grant.expiry) ∧
    ∃ change, 0 < change ∧ out.debit + change = earned ∧
      final.reserve = mid.reserve ∧ final.leaves = mid.leaves ++
        [.note f.spec.supplier out.debit, .note owner change, .note paddingOwner 0] := by
  obtain ⟨principal, _, lt, reserve, _, outputs⟩ := purchase_confined nf opened paid
  obtain ⟨form, grant, _, _, signed, _, _, debit, _⟩ := pinned world f auth m a now approved
  have gone := ((take_iff world f auth m a now).mp approved).2.2.2.2
  refine ⟨principal, form, grant, principal ▸ signed, debit, gone, ?_, earned - m.debit,
    by omega, by omega, reserve, by rw [debit]; exact outputs⟩
  simpa only [principal, debit] using cumulative world f auth m a now approved

#assert_std_axioms no_replay purchase_confined retain_then_purchase circulate agent_purchase
end Dreggference.R1Circulation
