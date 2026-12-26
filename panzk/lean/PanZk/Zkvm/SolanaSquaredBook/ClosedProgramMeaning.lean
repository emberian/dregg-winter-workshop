-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords
import PanZk.ZkLean.AgileVerifierPending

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
* `wallet_kept`: for the first two programs of this book, without a hypothesis about them: they are the verifiers of the wallet with two assets and a guard key, whose
  admission is a theorem (`direct_admits`, `tree_admits`). No asset leaves the wallet and its key stays, but in a step that the holder of the key signed. The third is of an account that a panel of
  arbiters lets go, which is no cell with a guard key: what it says is in `CrossRootPanelSound`.
* `replacements_keep_the_identity`, `an_improvement_needs_nobody`, `a_deferred_layout_is_kept`: what is proved of the verifiers of an account that are replaced (`AgileVerifierChain`, `AgileVerifierPending`), with this hash. The
  excuse that a block has a second preimage is then `Clash` on two distinct blocks among those that were asked.

`ClosedProgramKey.program_is_not_one` says of the key that nobody signs for such an account as for a key of one.

What these do not say. The balances a program commits to are the program's own count: lamports that an entry of the queue credits to the account come without a
leg, and no leg of the wallet's programs pays them out. A one-time key's number is a word of the message, so that each signature has a number of its own rests
with the holder of the guard key. And a leg in which nothing leaves needs no signature, so anybody who knows the state can make one, which uses one of the
account's counts, or some, and none past the generation the account is in (`inKey`): a signature made for a count before it is then of no leg, and the holder
signs again (`Rotation.always_a_next`).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.ZkLean
open PanZk.ZkLean.AgileVerifier (tapeOf accepts)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- A pair queried in the book, as seen by the verifier interpreter. -/
def queriedWords (Q : Asked) (x y : Nat) : Prop :=
  x < 2 ^ 256 ∧ y < 2 ^ 256 ∧ Q (cellOf x) (cellOf y)

/-- Distinct inputs with one digest must both have been queried by this run.
The fallback encoding is disjoint from the range of machine digests. -/
theorem book_query_cover (H : Comp) (Q : Asked) :
    AgileVerifier.QueryCover (bookInterp H Q) (queriedWords Q) := by
  intro a b a' b' h
  change bookH H Q a b = bookH H Q a' b' at h
  unfold bookH at h
  split at h <;> split at h
  · rename_i p p'
    exact .inr ⟨p, p'⟩
  · have lt := Dg.nat_lt_two_pow (H (cellOf a) (cellOf b))
    rw [h] at lt
    exact absurd lt (Nat.not_lt.2 (Nat.le_add_right _ _))
  · have lt := Dg.nat_lt_two_pow (H (cellOf a') (cellOf b'))
    rw [← h] at lt
    exact absurd lt (Nat.not_lt.2 (Nat.le_add_right _ _))
  · exact .inl (AgileVerifier.hashInj_inj (Nat.add_left_cancel h))

/-- A recorded collision survives decoding into machine words, with the two
distinct inputs and both query receipts. -/
theorem book_queried_clash (bad : AgileVerifier.QueriedClash (bookInterp H Q) (queriedWords Q)) :
    Clash H Q := by
  obtain ⟨a, b, x, y, u, v, ne, h⟩ := bad
  change bookH H Q a b = bookH H Q x y at h
  unfold queriedWords at u v
  unfold bookH at h
  rw [if_pos u, if_pos v] at h
  refine ⟨cellOf a, cellOf b, cellOf x, cellOf y, u.2.2, v.2.2, ?_, nat_inj h⟩
  intro same
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj same
  apply ne
  exact Prod.ext ((nat_cellOf u.1).symm.trans ((congrArg Dg.nat e₁).trans (nat_cellOf v.1)))
    ((nat_cellOf u.2.1).symm.trans ((congrArg Dg.nat e₂).trans (nat_cellOf v.2.1)))

/-- No assumption on zero digests is needed for injectivity. -/
theorem book_one_to_one_of_no_clash (clean : ¬ Clash H Q) : AgileVerifier.OneToOne (bookInterp H Q) := by
  intro a b x y h
  rcases book_query_cover H Q a b x y h with same | ⟨u, v⟩
  · exact same
  · apply Prod.mk.inj
    exact Classical.byContradiction fun ne => clean (book_queried_clash ⟨a, b, x, y, u, v, ne, h⟩)

/-- **The book's hash has no two pairs of numbers with one value**, unless two asked blocks have one digest. -/
theorem bookH_inj (nb : ¬ Broken H Q) {a b a' b' : Nat} (h : bookH H Q a b = bookH H Q a' b') : a = a' ∧ b = b' :=
  book_one_to_one_of_no_clash (H := H) (Q := Q) (fun c => nb (.inl c)) a b a' b' h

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
programs, with no tape, unless it is the panel's; and from any state `s` that the commitment before opens to in that program's layout, the commitment after opens to a state in which
each asset is what it was and what came in less what went out, and nothing went out and the guard key stayed unless the holder of the key signed the digest of
this step (`Kept`, of `walletPorts`). -/
theorem wallet_kept (nb : ¬ Broken H Q) {before com : Dg} {d0 a d1 : Word} {vk y : Dg} (ran : Ran H Q before com d0 a d1 vk y) :
    (∃ (asset : Word) (vkw : List Dg), vkw.length = CrossRoot.keyWords ∧ vk = programKey H 2 asset vkw) ∨ ∃ (i : Nat) (asset : Word), i < 2 ∧ vk = programKey H i asset [] ∧
      ∀ s : Nat → Nat, before.nat = AgileVerifier.root (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex (walletImpl i).com s →
        AgileVerifier.Kept (bookInterp H Q).H (bookInterp H Q).alu (bookInterp H Q).sg (bookInterp H Q).ex AgileVerifier.wallet.ports (walletImpl i).com (walletImpl i).view
          (walletImpl i).inv s com.nat y.nat (tapeOf [(flowIn d0).toNat, (flowIn d1).toNat]) (tapeOf [(flowOut d0).toNat, (flowOut d1).toNat]) := by
  obtain ⟨i, p, asset, vkw, hp, len, key, kept⟩ := ran.kept nb
  match i, hp with
  | 0, hp =>
    obtain rfl : p = ⟨PanZk.ZkLean.AgileVerifier.directCode, 0⟩ := (Option.some.inj hp).symm
    obtain rfl : vkw = [] := List.eq_nil_of_length_eq_zero len
    exact .inr ⟨0, asset, by decide, key, fun s hb => kept (id := AgileVerifier.wallet) (im := AgileVerifier.directImpl) rfl rfl rfl AgileVerifier.direct_admits trivial s trivial hb⟩
  | 1, hp =>
    obtain rfl : p = ⟨PanZk.ZkLean.AgileVerifier.treeCode, 0⟩ := (Option.some.inj hp).symm
    obtain rfl : vkw = [] := List.eq_nil_of_length_eq_zero len
    exact .inr ⟨1, asset, by decide, key, fun s hb => kept (id := AgileVerifier.wallet) (im := AgileVerifier.treeImpl) rfl rfl rfl AgileVerifier.tree_admits trivial s trivial hb⟩
  | 2, hp =>
    obtain rfl : p = ⟨CrossRoot.panelCode, CrossRoot.keyWords⟩ := (Option.some.inj hp).symm
    exact .inl ⟨asset, vkw, len, key⟩
  | _ + 3, hp => exact absurd hp (by simp [programs])

/-! ## Replacing the verifier -/

section
open AgileVerifier (Identity Impl Mig Translation Event Cell' Run' Admits Carries Equivalent LobCost OneMessage Lucked Tracks Took Lucky)

/-- No two blocks have one value of the book's hash, unless two asked ones do. -/
theorem book_one_to_one (nb : ¬ Broken H Q) : AgileVerifier.OneToOne (bookInterp H Q) := fun _ _ _ _ e => bookH_inj nb e

/-- **An account keeps its identity through any number of replacements of its verifier**, by its holders or by strangers, with a change of layout deferred or not. The blocks that its verifiers hashed are among `Q`. Then the verifier in
force is admitted for the identity; and the root held opens to a state that was reached from the first by steps within the floor and replacements that read the same at every port (`Tracks`). Otherwise two of the blocks in `Q` have one
digest; or a verifier of several rounds is among them, and a challenge that it drew was one of the few bad ones, at a named place. -/
theorem replacements_keep_the_identity {id : Identity} {g : Impl} {s₀ : Nat → Nat} (admitted : Admits id g) {es : List Event} {c : Cell'} :
    let I := bookInterp H Q
    AgileVerifier.holds I.H I.alu I.sg I.ex g.inv s₀ → Run' I id ⟨g, g, AgileVerifier.root I.H I.alu I.sg I.ex g.com s₀⟩ es c → LobCost I g es →
      Clash H Q ∨ (Admits id c.impl ∧
        ((∃ s, c.root = AgileVerifier.root I.H I.alu I.sg I.ex c.written.com s ∧ AgileVerifier.holds I.H I.alu I.sg I.ex c.written.inv s ∧ Tracks I id g s₀ es c.written s) ∨
          (¬ OneMessage g es ∧ Lucked I id g s₀ es))) := by
  intro I h₀ run cost
  by_cases nb : Clash H Q
  · exact .inl nb
  · exact .inr (AgileVerifier.history_kept (book_one_to_one_of_no_clash nb) AgileVerifier.alu64_lawful admitted h₀ run cost)

/-- **After an improvement nobody needs its author.** Let `t` be the programs that were put in force with it. Whoever has a proof for the old verifier of a step, and the holders' signatures of the same step in the new layout (`Resigned`),
has a proof for the new one by running them; or two of the blocks in `Q` have one digest. -/
theorem an_improvement_needs_nobody {id : Identity} {a b : Impl} {t : Translation} (same : Equivalent id a b t) {s : Nat → Nat} {post ctx : Nat} {inn out m g : Nat → Nat} :
    let I := bookInterp H Q
    let old := AgileVerifier.root I.H I.alu I.sg I.ex a.com s
    let new := AgileVerifier.root I.H I.alu I.sg I.ex b.com (AgileVerifier.look I.H I.alu I.sg I.ex t.to s)
    let after := AgileVerifier.root I.H I.alu I.sg I.ex b.com (AgileVerifier.landed I.H I.alu I.sg I.ex a.com t.nxt s post ctx inn out m)
    AgileVerifier.holds I.H I.alu I.sg I.ex a.inv s →
    AgileVerifier.Acc I.H I.alu I.sg I.ex a.code (AgileVerifier.vkOf I a.vk) (AgileVerifier.head old post ctx) inn out (AgileVerifier.single m) AgileVerifier.zeros →
    AgileVerifier.Resigned I.H I.alu I.sg I.ex id.ports a.view s (AgileVerifier.dig I.H id.ports ctx old post inn out) (AgileVerifier.dig I.H id.ports ctx new after inn out) g →
      Clash H Q ∨ AgileVerifier.Acc I.H I.alu I.sg I.ex b.code (AgileVerifier.vkOf I b.vk) (AgileVerifier.head new after ctx) inn out
        (AgileVerifier.single (AgileVerifier.tab I.H I.alu I.sg I.ex (AgileVerifier.seen s old post ctx inn out g m) t.wit AgileVerifier.zeros)) AgileVerifier.zeros := by
  intro I old new after hi took signed
  by_cases nb : Clash H Q
  · exact .inl nb
  · exact .inr (AgileVerifier.ransom_eliminated (book_one_to_one_of_no_clash nb) AgileVerifier.alu64_lawful same hi took g signed)

/-- **The holders move the root to a layout that was deferred, and step**: when both verifiers take one message, the root that they move it to opens to a state that reads at every port as the old one does, and the step from there is within the
floor; or two of the blocks in `Q` have one digest. -/
theorem a_deferred_layout_is_kept {id : Identity} {old new : Impl} {mg : Mig} (admitted : Admits id new) (carries : Carries mg old new) (one : new.rounds = 0) (one' : mg.rounds = 0) {s : Nat → Nat} {mid post ctx : Nat}
    {inn out : Nat → Nat} {msgs msgs' : Nat → Nat → Nat} {chals chals' : Nat → Nat} :
    let I := bookInterp H Q
    AgileVerifier.Holds I.H I.alu I.sg I.ex (AgileVerifier.vkOf I new.vk) new.labels → AgileVerifier.holds I.H I.alu I.sg I.ex old.inv s →
    Took I mg.code mg.vk mg.rounds (AgileVerifier.pair (AgileVerifier.root I.H I.alu I.sg I.ex old.com s) mid) AgileVerifier.zeros AgileVerifier.zeros msgs chals →
    Took I new.code new.vk new.rounds (AgileVerifier.head mid post ctx) inn out msgs' chals' →
      Clash H Q ∨ ∃ s₁ s₂, mid = AgileVerifier.root I.H I.alu I.sg I.ex new.com s₁ ∧ AgileVerifier.holds I.H I.alu I.sg I.ex new.inv s₁ ∧
        (∀ i, AgileVerifier.look I.H I.alu I.sg I.ex old.view s i = AgileVerifier.look I.H I.alu I.sg I.ex new.view s₁ i) ∧
        post = AgileVerifier.root I.H I.alu I.sg I.ex new.com s₂ ∧ AgileVerifier.holds I.H I.alu I.sg I.ex new.inv s₂ ∧
        AgileVerifier.Floor I.H I.alu I.sg I.ex id.ports new.view (AgileVerifier.dig I.H id.ports ctx mid post inn out) s₁ s₂ inn out := by
  intro I lbl hi moved took
  rcases AgileVerifier.pending_migration_step_sound (book_query_cover H Q) AgileVerifier.alu64_lawful admitted lbl carries hi moved took with
    ⟨s₁, h1, h2, h3, ⟨s₂, h4, h5, h6⟩ | c | l⟩ | c | l
  · exact .inr ⟨s₁, s₂, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (book_queried_clash c.queried)
  · rw [one] at l; exact l.elim
  · exact .inl (book_queried_clash c.queried)
  · rw [one'] at l; exact l.elim

/-- The wallet accepts a deferral at the original chain root. On the guard's signature,
the exact upgrade event settles that deferred cell and completes the original history. -/
example (s₀ : Nat → Nat) (ctx : Nat) (signed : AgileVerifier.Signed (bookInterp H Q).sg (s₀ 2) ctx) :
    let I := bookInterp H Q
    let old := AgileVerifier.root I.H I.alu I.sg I.ex AgileVerifier.chainCom s₀
    let post := AgileVerifier.root I.H I.alu I.sg I.ex AgileVerifier.treeCom
      (AgileVerifier.look I.H I.alu I.sg I.ex AgileVerifier.chainToTree.to s₀)
    let start : Cell' := ⟨AgileVerifier.directImpl, AgileVerifier.directImpl, old⟩
    let pending : Cell' := ⟨AgileVerifier.treeImpl, AgileVerifier.directImpl, old⟩
    let settled : Cell' := ⟨AgileVerifier.treeImpl, AgileVerifier.treeImpl, post⟩
    let es : List Event := [.upgrade AgileVerifier.treeImpl AgileVerifier.toTree post (fun _ => s₀) AgileVerifier.zeros]
    Admits AgileVerifier.wallet AgileVerifier.directImpl ∧ Run' I AgileVerifier.wallet start [] pending ∧
      Run' I AgileVerifier.wallet pending es settled ∧ Run' I AgileVerifier.wallet start es settled := by
  obtain ⟨deferred, settle⟩ := AgileVerifier.deferred_then_settled (I := bookInterp H Q) s₀
  exact ⟨AgileVerifier.direct_admits, deferred, settle ctx signed⟩

end

#assert_std_axioms book_query_cover book_queried_clash book_one_to_one_of_no_clash
#assert_std_axioms bookH_inj tapeOf_head Ran.kept wallet_kept replacements_keep_the_identity an_improvement_needs_nobody a_deferred_layout_is_kept

end PanZk.Zkvm.SolanaSquared.Book
