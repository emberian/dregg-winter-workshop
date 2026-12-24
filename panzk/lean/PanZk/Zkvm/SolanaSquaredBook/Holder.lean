-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rotation

/-!
# What the holder of one-time keys signs

`Rotation` says what the ledger takes. A key can give itself away without the ledger taking anything: by a signature of an update that no batch had, and another of the next try. So this file is about
the wallet, and everything it signs counts, taken or not, in every ledger that it has an account in.

* `Signs`: the rule. What a holder signs in an instance is for a later nonce than all it signed there, or it is a message that it signed before, for the same nonce.
* `one_message_a_key`: whoever keeps to it signs one message with each one-time key, over all its instances, if it has other keys in each of them (`apart`). Without `apart` that is false:
  `tooth_one_tree_in_two_instances`.
* `the_next_is_taken`, `a_new_holder_changes_its_key`: and it is never stuck. Whatever it signed and nobody took, the ledger takes a leg for its next nonce, or a change of key, as long as the generation
  has one left; and one who does not know what was signed takes the last nonce but one, which signs changes of key alone (`changeKeys`), and then has keys that nothing was signed with.
* `tried_again_is_done_once`: an update that is signed again for a later batch is the same transaction, so of two tries that both reach the ledger one is taken.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type}

/-- A message that was signed: in which instance, for which nonce of the holder's account there. -/
structure Signed where
  inst : Dg
  nonce : Nat
  msg : Dg

/-- **The rule of a holder**, over all it ever signed, the newest first. -/
inductive Signs : List Signed → Prop where
  | nothing : Signs []
  | next {l : List Signed} (h : Signs l) (x : Signed) (later : ∀ y ∈ l, y.inst = x.inst → y.nonce < x.nonce) : Signs (x :: l)
  | again {l : List Signed} (h : Signs l) {x : Signed} (old : x ∈ l) : Signs (x :: l)

theorem Signs.once {l : List Signed} (h : Signs l) : ∀ x ∈ l, ∀ y ∈ l, x.inst = y.inst → x.nonce = y.nonce → x = y := by
  induction h with
  | nothing => exact fun _ m => absurd m List.not_mem_nil
  | next _ z later ih =>
    intro x mx y my ei en
    rcases List.mem_cons.1 mx with ex | hx <;> rcases List.mem_cons.1 my with ey | hy
    · rw [ex, ey]
    · subst ex; exact absurd (later y hy ei.symm) (by omega)
    · subst ey; exact absurd (later x hx ei) (by omega)
    · exact ih x hx y hy ei en
  | again _ old ih =>
    intro x mx y my
    have mx := (List.mem_cons.1 mx).elim (fun e => e ▸ old) id
    have my := (List.mem_cons.1 my).elim (fun e => e ▸ old) id
    exact ih x mx y my

/-- The one-time key that signs: the key the holder has in the instance for the nonce's generation, and the place in its tree. -/
def Signed.oneTime (key : Dg → Nat → Dg) (x : Signed) : Dg × Nat := (key x.inst (x.nonce / 2 ^ keyDepth), x.nonce % 2 ^ keyDepth)

/-- **One message a key.** `key` says which key a holder has in an instance for a generation. Where no key is for two instances or two generations, whoever keeps to the rule signs one message with each
one-time key: whatever was lost on the way, tried again or never taken. -/
theorem one_message_a_key {key : Dg → Nat → Dg} (apart : ∀ i g j e, key i g = key j e → i = j ∧ g = e) {l : List Signed} (h : Signs l) {x y : Signed} (mx : x ∈ l) (my : y ∈ l)
    (same : x.oneTime key = y.oneTime key) : x.msg = y.msg := by
  obtain ⟨ek, ep⟩ := Prod.mk.inj same
  obtain ⟨ei, eg⟩ := apart _ _ _ _ ek
  have en : x.nonce = y.nonce := by rw [← Nat.div_add_mod x.nonce (2 ^ keyDepth), ← Nat.div_add_mod y.nonce (2 ^ keyDepth), eg, ep]
  rw [h.once x mx y my ei en]

/-- **One tree in two instances signs twice**, though the holder keeps to the rule in each. -/
#tooth tooth_one_tree_in_two_instances : ∀ (key : Nat → Dg) {i j a b : Dg}, i ≠ j → a ≠ b →
    ∃ l, Signs l ∧ ∃ x ∈ l, ∃ y ∈ l, x.oneTime (fun _ => key) = y.oneTime (fun _ => key) ∧ x.msg ≠ y.msg := by
  intro key i j a b ne nm
  refine ⟨[⟨j, 0, b⟩, ⟨i, 0, a⟩], .next (.next .nothing _ fun _ m => absurd m List.not_mem_nil) _ fun y m e => ?_, ⟨i, 0, a⟩, by simp, ⟨j, 0, b⟩, by simp, rfl, nm⟩
  obtain rfl := List.mem_singleton.1 m
  exact absurd e ne

/-- The first nonce that nothing was signed for in `inst`, from `n` on. -/
def nextOf (inst : Dg) (n : Nat) : List Signed → Nat
  | [] => n
  | x :: l => if x.inst = inst then max (x.nonce + 1) (nextOf inst n l) else nextOf inst n l

theorem nextOf_ge (inst : Dg) (n : Nat) : ∀ l, n ≤ nextOf inst n l
  | [] => Nat.le_refl _
  | x :: l => by
    have := nextOf_ge inst n l
    simp only [nextOf]
    split
    · omega
    · exact this

theorem nextOf_new (inst : Dg) (n : Nat) : ∀ (l : List Signed), ∀ y ∈ l, y.inst = inst → y.nonce < nextOf inst n l
  | x :: l, y, m, e => by
    simp only [nextOf]
    rcases List.mem_cons.1 m with rfl | m
    · rw [ite_eq_left e]; omega
    · have := nextOf_new inst n l y m e
      split
      · omega
      · exact this

/-- **There is always a next.** The ledger has the holder's account at some nonce, whatever the holder signed that nobody took. For the first nonce from there that nothing was signed for, it may sign any
leg, by the rule, and the ledger takes it if the account can pay. (`left`: the generation has a leg left. A wallet changes its key long before it has not.) -/
theorem the_next_is_taken {signed : List Signed} (rule : Signs signed) {inst : Dg} {l : Ledger} {tx k x com cm : Dg} {d0 a d1 slot : Word} {v : VkAccount}
    (g : get (wide k) l = some (.vk v)) (key : v.vk = wide x) (stands : v.commitment = wide cm) (small : nextOf inst v.nonce signed < 2 ^ 64)
    (left : nextOf inst v.nonce signed % 2 ^ keyDepth < legKeys) (pays : solvent (adjust v.port (ofDeltas (deltasOf d0 a d1))) = true) {ps : Sig} {path : List Dg}
    (sig : SigOk H Q x (nextOf inst v.nonce signed) (chain H (legOf tx k com d0 a d1 cm x inst (w64 (nextOf inst v.nonce signed)) slot)) ps path) :
    Signs (⟨inst, nextOf inst v.nonce signed, chain H (legOf tx k com d0 a d1 cm x inst (w64 (nextOf inst v.nonce signed)) slot)⟩ :: signed) ∧
      ∃ g l', leg (sigBackend H Q inst) (wide tx) slot.toNat l g = some l' ∧ get (wide k) l' =
        some (.vk { v with commitment := wide com, port := adjust v.port (ofDeltas (deltasOf d0 a d1)), nonce := nextOf inst v.nonce signed + 1 }) :=
  ⟨.next rule _ fun y m e => nextOf_new inst v.nonce signed y m e, _, _, a_leg_is_taken g key stands (nextOf_ge _ _ _) small left pays sig, by rw [get_put, ite_eq_left rfl]⟩

/-- The nonce of a generation that signs a change of key and no leg. -/
def changeNonce (n : Nat) : Nat := n / 2 ^ keyDepth * 2 ^ keyDepth + legKeys

/-- **Who does not know what was signed changes the key.** A wallet that was restored somewhere else has the keys and not the list. No leg is signed for the last nonce but one, so what it signs for that is
its first message there, or, if it did this before, the same one: a change of key names no batch. Whatever was signed for a nonce before it is void then, and nothing was signed for the nonces the account
has next. -/
theorem a_new_holder_changes_its_key {cfg : Config} (bc : BookCfg H Q cfg) {inst : Dg} {s : L2State} {k x next : Dg} {v : VkAccount} (g : get (wide k) s.accounts = some (.vk v)) (key : v.vk = wide x)
    (now : v.nonce % 2 ^ keyDepth < changeKeys) (small : changeNonce v.nonce < 2 ^ 64) (free_ : v.floor = none) (known : wide next ∈ s.registry)
    (fresh : wide (chain H (handoverOf k next (w64 (changeNonce v.nonce)))) ∉ s.done) {ps : Sig} {path : List Dg}
    (sig : SigOk H Q x (changeNonce v.nonce) (chain H (changeOf H x k next (w64 (changeNonce v.nonce)) inst)) ps path) :
    (∃ s', apply cfg (sigBackend H Q inst) s (.upgrade (wide k) (wide next) (changeNonce v.nonce - v.nonce) (ps, path) (ps, path)) = some s' ∧
      get (wide k) s'.accounts = some (.vk { v with vk := wide next, nonce := firstOfNext v.nonce })) ∧
    ∀ n, n / 2 ^ keyDepth = v.nonce / 2 ^ keyDepth → n < firstOfNext v.nonce := by
  have later : v.nonce ≤ changeNonce v.nonce := by simp only [changeNonce, keyDepth, legKeys, changeKeys] at now ⊢; omega
  have left : changeNonce v.nonce % 2 ^ keyDepth < changeKeys := by simp only [changeNonce, keyDepth, legKeys, changeKeys]; omega
  have same : firstOfNext (changeNonce v.nonce) = firstOfNext v.nonce := by simp only [firstOfNext, generation, changeNonce, keyDepth, legKeys]; omega
  obtain ⟨s', run, at_⟩ := a_change_is_taken bc g key later small free_ left known fresh sig
  refine ⟨⟨s', run, by rw [at_, same]⟩, fun n e => ?_⟩
  simp only [firstOfNext, generation, keyDepth] at e ⊢
  omega

/-- **Tried again, done once.** What a holder signs again for a later batch is a leg of the same transaction, whose digest says nothing of the nonce or the slot. When a try is taken, the ledger refuses the
others, whatever verifiers it has and whenever they come. -/
theorem tried_again_is_done_once {cfg : Config} {be : Backend P} : ∀ (acts : List (Action P)) {s m t : L2State} {e again : Exec P}, apply cfg be s (.exec e) = some m → applyAll cfg be m acts = some t →
    again.tx = e.tx → apply cfg be t (.exec again) = none := by
  intro acts s m t e again first rest same
  refine no_replay (same ▸ done_stays acts rest ?_)
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears first).2
  exact List.mem_cons_self
where
  /-- What is done stays done. -/
  done_stays {cfg : Config} {be : Backend P} {d : Digest} : ∀ (acts : List (Action P)) {s t : L2State}, applyAll cfg be s acts = some t → d ∈ s.done → d ∈ t.done
    | [], _, _, h, m => by obtain rfl := Option.some.inj h; exact m
    | a :: as, s, t, h, m => by
      simp only [applyAll] at h
      split at h
      · cases h
      rename_i u e
      refine done_stays as h ?_
      cases a with
      | exec x => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears e).2; exact List.mem_cons_of_mem _ m
      | register vk => obtain rfl := (Option.some.inj e).symm; exact m
      | create vk floor c n p => obtain ⟨_, _, _, _, rfl⟩ := create_some e; exact m
      | upgrade k vk skip auth p =>
        simp only [apply] at e
        split at e
        · obtain ⟨_, _, _, _, rfl⟩ := rekey_some e; exact List.mem_cons_of_mem _ m
        · cases e
      | deposit =>
        simp only [apply] at e
        split at e
        · cases e
        split at e
        · cases e
        · obtain rfl := (Option.some.inj e).symm; exact m
      | refund d => obtain ⟨_, _, rfl⟩ := refund_some e; exact m
      | tick => obtain rfl := (Option.some.inj e).symm; exact m

#assert_std_axioms Signs.once one_message_a_key nextOf_ge nextOf_new the_next_is_taken a_new_holder_changes_its_key tried_again_is_done_once

end PanZk.Zkvm.SolanaSquared.Book
