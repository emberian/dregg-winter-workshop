-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Signature
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# An account goes on when its one-time keys are used up

A key has as many one-time keys as a generation has nonces. A change of key goes on to the first nonce of the next generation, and what is said here of the whole life of an account is said of
the list of its uses (`Uses`): every leg and every change of key the ledger took of it, with the key it was taken under and the nonce.

* `change_keeps_the_account`: a change of key needs the consent of the key before, and leaves the account's floor, commitment and balances, and everything that is not the account's.
* `a_key_is_of_its_generation`: a key made for a generation signs for no nonce of another.
* `what_is_left_out_is_void`: a leg or a change of key may be for a later nonce than the account has come to. Then nothing that was signed for a nonce up to it is taken any more.
* `each_one_time_key_signs_once`: **in the life of an account no one-time key signs twice**, whatever changes of key lie between, one back to a key of before too. `old_keys_are_silent` is the same
  about what comes before and after one use: the keys of before a change sign nothing after it that they signed for.
* `never_out_of_keys`: within the generation budget, a signature account with no floor retains an eligible change nonce and room for its successor.
  The ledger takes a signed change to a registered key with a fresh digest. `a_change_is_taken` and `a_leg_is_taken` allow skipping ahead in the generation.
  What the holder of the keys does with that is `Holder`.
* `always_a_next`: **nobody else brings an account to its end.** Whatever verifiers there are, and whatever the makers of the batches chose, an account that began at zero has, until its update `2 ^ 54 - 1`, a leg
  and a change of key left. The nonce of a leg that a proof shows is its batch's maker's to name; it is of the generation the account is in (`inKey`), so an update takes one generation of `2 ^ 54` at most.

All of it holds unless the blocks hashed are `Broken`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P} {k : Key}

/-- **A change of key changes the key.** The key before agreed to it; the account has its floor, its commitment and its balances, and the first nonce of the next generation; every other account
and all that the ledger holds is as it was. -/
theorem change_keeps_the_account {s s' : L2State} {vk : Digest} {skip : Nat} {auth p : P} (h : apply cfg be s (.upgrade k vk skip auth p) = some s') :
    ∃ v, get k s.accounts = some (.vk v) ∧ get k s'.accounts = some (.vk { v with vk, nonce := firstOfNext (v.nonce + skip) }) ∧
      be.handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth = true ∧ (∀ j, j ≠ k → get j s'.accounts = get j s.accounts) ∧
      s'.vault = s.vault ∧ s'.fees = s.fees ∧ s'.inbox = s.inbox ∧ s'.slot = s.slot ∧ s'.registry = s.registry := by
  simp only [apply] at h
  split at h
  · rename_i v g
    obtain ⟨_, _, hand, _, rfl⟩ := rekey_some h
    exact ⟨v, g, by rw [get_put, ite_eq_left rfl], hand, fun j ne => by rw [get_put, ite_eq_right (Ne.symm ne)], rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-! ## Keys of a generation -/

/-- The key of the generation `g` whose one-time key at place `j` has the ends `f j`. -/
def keyOf (H : Comp) (g : Nat) (f : Nat → List Dg) : Dg := treeRoot H keyDepth fun j => chainFrom H (genOf (g * 2 ^ keyDepth)) (f j)

/-- Its blocks were asked: whoever made the key hashed them. -/
structure KeyIn (H : Comp) (Q : Asked) (g : Nat) (f : Nat → List Dg) : Prop where
  tree : TreeIn H Q keyDepth fun j => chainFrom H (genOf (g * 2 ^ keyDepth)) (f j)
  ends : ∀ j, j < 2 ^ keyDepth → (f j).length = sigChains ∧ ChainIn H Q (genOf (g * 2 ^ keyDepth)) (f j)

/-- **A key signs for its own generation.** -/
theorem a_key_is_of_its_generation (nb : ¬ Broken H Q) {g : Nat} {f : Nat → List Dg} (made : KeyIn H Q g f) (small : g * 2 ^ keyDepth < 2 ^ 64) {i : Nat} (hi : i < 2 ^ 64)
    {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (keyOf H g f) i m s path) : i / 2 ^ keyDepth = g := by
  obtain ⟨len, plen, _, _, _, hin, up⟩ := h
  have tree := made.tree
  rw [keyOf, ← plen] at up
  rw [← plen] at tree
  obtain ⟨at_, leaf, _, _⟩ := path_opens nb tree up up rfl
  rw [plen] at at_ leaf
  obtain ⟨n, inn⟩ := made.ends _ at_
  have e := genOf_inj hi small (chainFrom_inj nb (by rw [ends_length, len, n]) hin inn leaf).1
  rw [e, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-! ## The life of an account -/

/-- A leg or a change of key that was taken of an account: under which key, for which nonce. -/
structure Use where
  key : Digest
  nonce : Nat
  leg : Bool

/-- From the account `v` to `w` by the uses `l`, first to last. In between it may be paid. -/
inductive Uses (cfg : Config) (be : Backend P) (k : Key) : VkAccount → List Use → VkAccount → Prop where
  | here (v : VkAccount) : Uses cfg be k v [] v
  | paid {v w : VkAccount} {l : List Use} (port : Balances) (rest : Uses cfg be k { v with port } l w) : Uses cfg be k v l w
  | leg {v w : VkAccount} {l : List Use} (tx : Digest) (slot : Nat) (g : Leg P) (ok : be.leg v.vk (v.states tx slot g) g.proof = true)
      (rest : Uses cfg be k (v.after g) l w) : Uses cfg be k v (⟨v.vk, v.nonce + g.skip, true⟩ :: l) w
  | change {v w : VkAccount} {l : List Use} (vk : Digest) (skip : Nat) (auth : P) (ok : be.handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth = true)
      (rest : Uses cfg be k { v with vk, nonce := firstOfNext (v.nonce + skip) } l w) : Uses cfg be k v (⟨v.vk, v.nonce + skip, false⟩ :: l) w

theorem Uses.append {v u w : VkAccount} {l m : List Use} (h : Uses cfg be k v l u) (h' : Uses cfg be k u m w) : Uses cfg be k v (l ++ m) w := by
  induction h with
  | here => exact h'
  | paid port _ ih => exact .paid port (ih h')
  | leg tx slot g ok _ ih => exact .leg tx slot g ok (ih h')
  | change vk skip auth ok _ ih => exact .change vk skip auth ok (ih h')

theorem uses_of_updated {tx : Digest} {slot : Nat} {v w : VkAccount} (u : Updated be tx slot k v w) : ∃ l, Uses cfg be k v l w := by
  induction u with
  | same v => exact ⟨[], .here v⟩
  | leg g _ ok _ ih => obtain ⟨l, h⟩ := ih; exact ⟨_, .leg tx slot g ok h⟩

/-- **What a batch did to an account is its uses**, whoever made the batch. -/
theorem uses_of_batch : ∀ (acts : List (Action P)) {s s' : L2State} {v : VkAccount}, applyAll cfg be s acts = some s' → get k s.accounts = some (.vk v) →
    ∃ w l, get k s'.accounts = some (.vk w) ∧ Uses cfg be k v l w
  | [], s, s', v, h, g => by obtain rfl := Option.some.inj h; exact ⟨v, [], g, .here v⟩
  | a :: as, s, s', v, h, g => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m e
    obtain ⟨u, gu, _, how⟩ := vkAccount_needs_its_key e g
    obtain ⟨w, l, gw, rest⟩ := uses_of_batch as h gu
    rcases how with rfl | ⟨x, _, up⟩ | ⟨vk, skip, auth, p, _, up⟩ | ⟨d, _, _, rfl⟩
    · exact ⟨w, l, gw, rest⟩
    · obtain ⟨l', first⟩ := uses_of_updated (cfg := cfg) up
      exact ⟨w, l' ++ l, gw, first.append rest⟩
    · have a := up.after
      subst a
      exact ⟨w, _, gw, .change vk skip auth up.handover rest⟩
    · exact ⟨w, l, gw, .paid _ rest⟩

/-- **An account counts on.** Every use has a nonce of its own, each greater than the one before. -/
theorem Uses.grows {v w : VkAccount} {l : List Use} (h : Uses cfg be k v l w) :
    v.nonce ≤ w.nonce ∧ (∀ u ∈ l, v.nonce ≤ u.nonce ∧ u.nonce < w.nonce) ∧ l.Pairwise fun a b => a.nonce < b.nonce := by
  have more : ∀ {n j n' : Nat} {e : Nat} {key : Digest} {leg : Bool} {l : List Use}, n ≤ j → j < n' → (n' ≤ e ∧ (∀ u ∈ l, n' ≤ u.nonce ∧ u.nonce < e) ∧ l.Pairwise fun a b => a.nonce < b.nonce) →
      n ≤ e ∧ (∀ u ∈ (⟨key, j, leg⟩ : Use) :: l, n ≤ u.nonce ∧ u.nonce < e) ∧ ((⟨key, j, leg⟩ : Use) :: l).Pairwise fun a b => a.nonce < b.nonce := by
    intro n j n' e key leg l nj lt ⟨le, all, pw⟩
    refine ⟨by omega, fun u m => ?_, List.pairwise_cons.2 ⟨fun u m => ?_, pw⟩⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨nj, by show j < e; omega⟩
      · have := all u m; omega
    · have := (all u m).1; show j < u.nonce; omega
  induction h with
  | here v => exact ⟨Nat.le_refl _, fun _ m => absurd m List.not_mem_nil, .nil⟩
  | paid _ _ ih => exact ih
  | @leg v w l _ _ g _ _ ih => exact more (Nat.le_add_right _ _) (Nat.lt_succ_self _) ih
  | @change v w l _ _ _ _ _ ih => exact more (Nat.le_add_right _ _) (lt_firstOfNext _) ih

/-- **What is left out is void.** Any later use of the account is for a later nonce than any before it: what its holder signed for the nonces that a use left out, or for the one it was for, nobody can
have taken after it. -/
theorem what_is_left_out_is_void {v w x : VkAccount} {before after : List Use} (h : Uses cfg be k v before w) (h' : Uses cfg be k w after x) {a b : Use} (ha : a ∈ before) (hb : b ∈ after) :
    a.nonce < b.nonce := by
  have := (h.grows.2.1 a ha).2
  have := (h'.grows.2.1 b hb).1
  omega

/-- The use has a one-time signature under its key. -/
def Use.Signed (H : Comp) (Q : Asked) (u : Use) : Prop := ∃ m s path, SigOk H Q (nar u.key) u.nonce m s path

/-- The one-time key it is by: the key, and the place in its tree. -/
def Use.oneTime (u : Use) : Dg × Nat := (nar u.key, u.nonce % 2 ^ keyDepth)

/-- **In the life of an account no one-time key signs twice.** Of any two uses with one-time signatures the one-time keys are two: other places of one key, or places of two. No key that comes back after a
change is an exception. (Whoever has the keys and signs two messages for one nonce gives values away, `sig_once`; the ledger takes one of the two.) -/
theorem each_one_time_key_signs_once (nb : ¬ Broken H Q) {v w : VkAccount} {l : List Use} (h : Uses cfg be k v l w) (room : w.nonce < 2 ^ 64) :
    l.Pairwise fun a b => a.Signed H Q → b.Signed H Q → a.oneTime ≠ b.oneTime := by
  obtain ⟨_, all, pw⟩ := h.grows
  refine pw.imp_of_mem fun {a b} ma mb lt => ?_
  rintro ⟨m, s, p, ok⟩ ⟨m', s', p', ok'⟩ same
  obtain ⟨key, place⟩ := Prod.mk.inj same
  rw [← key] at ok'
  exact absurd (one_nonce nb (Nat.lt_trans (all a ma).2 room) (Nat.lt_trans (all b mb).2 room) ok ok' place) (Nat.ne_of_lt lt)

/-- **The one-time keys of before are silent.** Take any use of an account, a change of key say. No one-time key that signed until then, for the change too, signs anything after it. -/
theorem old_keys_are_silent (nb : ¬ Broken H Q) {v w : VkAccount} {before after : List Use} {c : Use} (h : Uses cfg be k v (before ++ c :: after) w) (room : w.nonce < 2 ^ 64)
    {a b : Use} (ha : a ∈ before ++ [c]) (hb : b ∈ after) (sa : a.Signed H Q) (sb : b.Signed H Q) : a.oneTime ≠ b.oneTime := by
  have pw := each_one_time_key_signs_once nb h room
  rw [show before ++ c :: after = (before ++ [c]) ++ after by simp] at pw
  exact (List.pairwise_append.1 pw).2.2 a ha b hb sa sb

/-! ## A change of key is always left -/

/-- Where every leg is by a one-time key that is for one, an account that can change its key still can after them. -/
theorem a_change_is_left {v w : VkAccount} {l : List Use} (h : Uses cfg be k v l w) (few : ∀ u ∈ l, u.leg = true → u.nonce % 2 ^ keyDepth < legKeys)
    (now : v.nonce % 2 ^ keyDepth < changeKeys) : w.nonce % 2 ^ keyDepth < changeKeys := by
  induction h with
  | here => exact now
  | paid _ _ ih => exact ih few now
  | @leg v w l _ _ g _ _ ih =>
    refine ih (fun u m => few u (List.mem_cons_of_mem _ m)) ?_
    have := few _ List.mem_cons_self rfl
    show (v.nonce + g.skip + 1) % 2 ^ keyDepth < changeKeys
    simp only [keyDepth, legKeys, changeKeys] at this ⊢
    omega
  | @change v w l _ skip _ _ _ ih =>
    refine ih (fun u m => few u (List.mem_cons_of_mem _ m)) ?_
    show firstOfNext (v.nonce + skip) % 2 ^ keyDepth < changeKeys
    rw [show 2 ^ keyDepth = generation from rfl, firstOfNext_mod]
    decide

theorem legSt_nonce {v : VkAccount} {tx' : Digest} {slot' : Nat} {g : Leg P} {tx key com : Dg} {d0 a d1 : Word} {before : Dg} {nonce slot : Word}
    (e : v.states tx' slot' g = legSt tx key com d0 a d1 before nonce slot) : v.nonce + g.skip = nonce.toNat := congrArg LegStatement.nonce e

/-- A run under the signature backend preserves the reserved position within the generation.
The separate bound in `never_out_of_keys` ensures the next generation fits. -/
theorem signed_change_position (nb : ¬ Broken H Q) {inst : Dg} {acts : List (Action (Sig × List Dg))} {s s' : L2State} {v : VkAccount}
    (run : applyAll cfg (sigBackend H Q inst) s acts = some s') (g : get k s.accounts = some (.vk v)) (now : v.nonce % 2 ^ keyDepth < changeKeys) :
    ∃ w l, get k s'.accounts = some (.vk w) ∧ Uses cfg (sigBackend H Q inst) k v l w ∧ w.nonce % 2 ^ keyDepth < changeKeys ∧ (∀ u ∈ l, u.Signed H Q) ∧
      (w.nonce < 2 ^ 64 → l.Pairwise fun a b => a.oneTime ≠ b.oneTime) := by
  classical
  obtain ⟨w, l, gw, uses⟩ := uses_of_batch acts run g
  have each : ∀ u ∈ l, u.Signed H Q ∧ (u.leg = true → u.nonce % 2 ^ keyDepth < legKeys) := by
    clear gw now g run
    induction uses with
    | here => exact fun _ m => absurd m List.not_mem_nil
    | paid _ _ ih => exact ih
    | @leg v w l tx slot g ok _ ih =>
      refine List.forall_mem_cons.2 ⟨?_, ih⟩
      obtain ⟨_, _, _, _, _, _, _, x, nonce, _, ev, st, few, _, _, sig⟩ := of_decide_eq_true ok
      have en := legSt_nonce st
      have ex : x = nar v.vk := by rw [ev, nar_wide]
      rw [← en] at few sig
      rw [ex] at sig
      exact ⟨⟨_, _, _, sig⟩, fun _ => few⟩
    | @change v w l vk skip auth ok _ ih =>
      refine List.forall_mem_cons.2 ⟨?_, ih⟩
      obtain ⟨x, _, _, m, ev, _, _, en, _, _, sig⟩ := of_decide_eq_true ok
      have ex : x = nar v.vk := by rw [ev, nar_wide]
      rw [← en, ex] at sig
      exact ⟨⟨_, _, _, sig⟩, fun t => by cases t⟩
  refine ⟨w, l, gw, uses, a_change_is_left uses (fun u m => (each u m).2) now, fun u m => (each u m).1, fun room => ?_⟩
  exact (each_one_time_key_signs_once nb uses room).imp_of_mem fun {a b} ma mb ne => ne (each a ma).1 (each b mb).1

/-- **And the ledger takes the change.** The holder signs it for any nonce of the generation, from the account's on, that has a change left. The next key is registered and the change was not done; then the account has
that key and a generation of one-time keys. -/
theorem a_change_is_taken (bc : BookCfg H Q cfg) {inst : Dg} {s : L2State} {k x next : Dg} {v : VkAccount} (g : get (wide k) s.accounts = some (.vk v)) (key : v.vk = wide x)
    {n : Nat} (later : v.nonce ≤ n) (own : n / generation = v.nonce / generation) (small : n < 2 ^ 64) (free_ : v.floor = none) (left : n % 2 ^ keyDepth < changeKeys) (known : wide next ∈ s.registry)
    (fresh : wide (chain H (handoverOf k next (w64 n))) ∉ s.done) {ps : Sig} {path : List Dg}
    (sig : SigOk H Q x n (chain H (changeOf H x k next (w64 n) inst)) ps path) :
    ∃ s', apply cfg (sigBackend H Q inst) s (.upgrade (wide k) (wide next) (n - v.nonce) (ps, path) (ps, path)) = some s' ∧
      get (wide k) s'.accounts = some (.vk { v with vk := wide next, nonce := firstOfNext n }) := by
  classical
  have e : (w64 n).toNat = n := w64_toNat small
  have count : v.nonce + (n - v.nonce) = n := Nat.add_sub_of_le later
  have tx : cfg.handoverTx (wide k) n (wide next) = wide (chain H (handoverOf k next (w64 n))) := by
    have := bc.handover k next (w64 n); rwa [e] at this
  have ok : (sigBackend H Q inst).handover v.vk (wide (chain H (handoverOf k next (w64 n)))) (wide k) n (wide next) (ps, path) = true :=
    decide_eq_true ⟨x, k, next, w64 n, key, rfl, rfl, e.symm, rfl, by rw [e]; exact left, by rw [e]; exact sig⟩
  refine ⟨{ s with accounts := put (wide k) (.vk { v with vk := wide next, nonce := firstOfNext n }) s.accounts
                   done := wide (chain H (handoverOf k next (w64 n))) :: s.done }, ?_, by rw [get_put, ite_eq_left rfl]⟩
  simp only [apply, g, count, tx]
  unfold rekey
  rw [ite_eq_left]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  exact ⟨⟨⟨⟨by simpa using fresh, List.contains_iff_mem.2 known⟩, ok⟩, by rw [free_]; rfl⟩, own⟩

/-- **So with a leg.** The holder signs it for any nonce of the generation, from the account's on, that a leg may have, and names the last slot `u` that the signature is good in. In every slot up
to that one the account, if it can pay, stands where the leg says, and goes on from the nonce after: so whoever signs need not know which batch takes it, and signs once. -/
theorem a_leg_is_taken {inst : Dg} {l : Ledger} {tx k x com cm : Dg} {d0 a d1 slot u : Word} {v : VkAccount} (g : get (wide k) l = some (.vk v)) (key : v.vk = wide x)
    (stands : v.commitment = wide cm) {n : Nat} (later : v.nonce ≤ n) (own : n / generation = v.nonce / generation) (small : n < 2 ^ 64) (left : n % 2 ^ keyDepth < legKeys)
    (pays : solvent (adjust v.port (ofDeltas (deltasOf d0 a d1))) = true) (still : slot.toNat ≤ u.toNat) {ps : Sig} {path : List Dg}
    (sig : SigOk H Q x n (chain H (legOf tx k com d0 a d1 cm x inst (w64 n) u)) ps path) :
    leg (sigBackend H Q inst) (wide tx) slot.toNat l ⟨wide k, wide com, deltasOf d0 a d1, (ps, path), n - v.nonce⟩ =
      some (put (wide k) (.vk { v with commitment := wide com, port := adjust v.port (ofDeltas (deltasOf d0 a d1)), nonce := n + 1 }) l) := by
  classical
  have e : (w64 n).toNat = n := w64_toNat small
  have count : v.nonce + (n - v.nonce) = n := Nat.add_sub_of_le later
  have ok : (sigBackend H Q inst).leg v.vk (legSt tx k com d0 a d1 cm (w64 n) slot) (ps, path) = true :=
    decide_eq_true ⟨tx, k, com, d0, a, d1, cm, x, w64 n, slot, key, rfl, by rw [e]; exact left, u, still, by rw [e]; exact sig⟩
  simp only [legSt, e] at ok
  have turn : inKey v.nonce (n - v.nonce) = true := inKey_iff.2 (by rw [count]; exact own)
  simp only [leg, g, VkAccount.states, VkAccount.after, count, stands, ok, pays, turn, Bool.and_self, ite_true]

/-! ## Nobody else brings an account to its end -/

/-- How many updates of the account `k` an action has: its legs of it, or a change of its key. -/
def updatesOf (k : Key) : Action P → Nat
  | .exec e => e.legs.countP fun g => g.key == k
  | .upgrade j _ _ _ _ => if j = k then 1 else 0
  | _ => 0

theorem legAll_generation {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger} {v : VkAccount}, legAllCfg cfg be tx slot l gs = some l' → get k l = some (.vk v) →
    ∃ w, get k l' = some (.vk w) ∧ w.nonce / generation ≤ v.nonce / generation + gs.countP fun g => g.key == k
  | [], l, l', v, h, g => by simp only [legAllCfg, Option.some.injEq] at h; exact ⟨v, h ▸ g, Nat.le_add_right _ _⟩
  | x :: gs, l, l', v, h, g => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i m e
    obtain ⟨u, gu, _, _, em⟩ := legCfg_some e
    have own := inKey_iff.1 (legCfg_inKey e gu)
    subst em
    by_cases q : x.key = k
    · rw [q] at gu
      obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
      obtain ⟨w, gw, le⟩ := legAll_generation gs h (by rw [get_put, ite_eq_left q])
      refine ⟨w, gw, ?_⟩
      have more : (x :: gs).countP (fun g => g.key == k) = gs.countP (fun g => g.key == k) + 1 := List.countP_cons_of_pos (by simp [q])
      have one : (u.after x).nonce / generation ≤ u.nonce / generation + 1 := by
        show (u.nonce + x.skip + 1) / generation ≤ _
        simp only [generation] at own ⊢
        omega
      omega
    · obtain ⟨w, gw, le⟩ := legAll_generation gs h (by rw [get_put, ite_eq_right q]; exact g)
      have same : (x :: gs).countP (fun g => g.key == k) = gs.countP (fun g => g.key == k) := List.countP_cons_of_neg (by simpa using q)
      exact ⟨w, gw, by rw [same]; exact le⟩

/-- **An update takes one generation at most**, whoever named its nonce. -/
theorem generation_of_action {s s' : L2State} {act : Action P} {v : VkAccount} (h : apply cfg be s act = some s') (g : get k s.accounts = some (.vk v)) :
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.nonce / generation ≤ v.nonce / generation + updatesOf k act := by
  obtain ⟨w, gw, _, how⟩ := vkAccount_needs_its_key h g
  refine ⟨w, gw, ?_⟩
  rcases how with rfl | ⟨e, rfl, _⟩ | ⟨vk, skip, auth, p, rfl, up⟩ | ⟨d, _, _, rfl⟩
  · exact Nat.le_add_right _ _
  · obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    obtain ⟨u, gu, le⟩ := legAll_generation _ el (writeAll_vk _ ew g)
    obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans gw))
    exact le
  · simp only [apply, g] at h
    have own := rekey_inKey h
    rw [up.after]
    show firstOfNext (v.nonce + skip) / generation ≤ v.nonce / generation + if k = k then 1 else 0
    have one : firstOfNext (v.nonce + skip) / generation = v.nonce / generation + 1 := by
      rw [firstOfNext, Nat.mul_div_cancel _ (show 0 < generation by decide), own]
    rw [ite_eq_left rfl]
    exact Nat.le_of_eq one
  · exact Nat.le_add_right _ _

theorem generation_of_batch : ∀ (acts : List (Action P)) {s s' : L2State} {v : VkAccount}, applyAll cfg be s acts = some s' → get k s.accounts = some (.vk v) →
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.nonce / generation ≤ v.nonce / generation + (acts.map (updatesOf k)).sum
  | [], s, s', v, h, g => by obtain rfl := Option.some.inj h; exact ⟨v, g, Nat.le_add_right _ _⟩
  | a :: as, s, s', v, h, g => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m e
    obtain ⟨u, gu, one⟩ := generation_of_action e g
    obtain ⟨w, gw, rest⟩ := generation_of_batch as h gu
    refine ⟨w, gw, ?_⟩
    rw [List.map_cons, List.sum_cons]
    omega

/-- What the step book asks of the nonce of a leg and of a change of key for the count that the account has come to (`Step.leg`, `Step.upgrade`). -/
structure HasNext (n : Nat) : Prop where
  word : (w64 n).toNat = n
  turn : MayBe (w64 n) (w64 n)
  leg : w64 n + 1#64 ≠ 0#64
  change : nextFirst (w64 n) ≠ 0#64

theorem hasNext_of {n : Nat} (h : n / generation + 1 < 2 ^ 54) : HasNext n := by
  simp only [generation] at h
  have word : (w64 n).toNat = n := w64_toNat (by omega)
  refine ⟨word, ⟨Nat.le_refl _, rfl⟩, fun z => ?_, fun z => ?_⟩
  · have := congrArg BitVec.toNat z
    simp only [BitVec.toNat_add, word, BitVec.toNat_ofNat] at this
    omega
  · have := congrArg BitVec.toNat z
    rw [nextFirst, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, word] at this
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- **Nobody else brings an account to its end.** Take any batches, whoever made them and whatever they chose, under any verifiers: of signatures, of proofs, of programs. The account, if those batches
have not `2 ^ 54` updates of it, has a count for a leg and for a change of key, in the step book's words; and the kernel takes the leg that its key proves and it can pay, and the change that its key
agrees to, for the count it has come to. (An account begins at zero. A million updates of it a second for five hundred years are not so many.) -/
theorem always_a_next {acts : List (Action P)} {s s' : L2State} {v : VkAccount} (run : applyAll cfg be s acts = some s') (g : get k s.accounts = some (.vk v))
    (few : v.nonce / generation + (acts.map (updatesOf k)).sum + 1 < 2 ^ 54) :
    ∃ w, get k s'.accounts = some (.vk w) ∧ HasNext w.nonce ∧
      (∀ (tx : Digest) (slot : Nat) (x : Leg P), x.key = k → x.skip = 0 → be.leg w.vk (w.states tx slot x) x.proof = true → solvent (w.after x).port = true →
        SolanaSquared.leg be tx slot s'.accounts x = some (put k (.vk (w.after x)) s'.accounts)) ∧
      ∀ (vk : Digest) (auth p : P), vk ∈ s'.registry → cfg.handoverTx k w.nonce vk ∉ s'.done → be.handover w.vk (cfg.handoverTx k w.nonce vk) k w.nonce vk auth = true →
        admits be w.floor vk p = true → ∃ t, apply cfg be s' (.upgrade k vk 0 auth p) = some t ∧ get k t.accounts = some (.vk { w with vk, nonce := firstOfNext w.nonce }) := by
  obtain ⟨w, gw, le⟩ := generation_of_batch acts run g
  refine ⟨w, gw, hasNext_of (by omega), fun tx slot x key none_ ok pays => ?_, fun vk auth p known fresh agreed adm => ?_⟩
  · subst key
    unfold SolanaSquared.leg
    simp only [gw, ok, pays, none_, inKey_zero, Bool.and_self, ite_true]
  · refine ⟨{ s' with accounts := put k (.vk { w with vk, nonce := firstOfNext w.nonce }) s'.accounts, done := cfg.handoverTx k w.nonce vk :: s'.done }, ?_,
      by rw [get_put, ite_eq_left rfl]⟩
    simp only [apply, gw, Nat.add_zero]
    unfold rekey
    rw [ite_eq_left]
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    exact ⟨⟨⟨⟨by simpa using fresh, List.contains_iff_mem.2 known⟩, agreed⟩, adm⟩, trivial⟩

/-- The signature backend admits only keys encoded by the book. Neither kind of use changes the floor. -/
theorem Uses.signature_key {inst : Dg} {v w : VkAccount} {l : List Use}
    (uses : Uses cfg (sigBackend H Q inst) k v l w) (key : ∃ x, v.vk = wide x) :
    (∃ x, w.vk = wide x) ∧ w.floor = v.floor := by
  classical
  induction uses with
  | here => exact ⟨key, rfl⟩
  | paid _ _ ih => exact ih key
  | leg _ _ _ _ _ ih => exact ih key
  | change vk skip auth ok _ ih =>
    obtain ⟨_, _, x, _, _, _, ex, _⟩ := of_decide_eq_true ok
    exact ih ⟨x, ex⟩

/-- A batch within the update budget leaves the holder a word-sized change nonce and a full
successor generation. Every use has a distinct signing key and position. Once the holder
signs a fresh change to a registered key, the ledger takes it at this very nonce. -/
theorem never_out_of_keys (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    {inst k : Dg} {acts : List (Action (Sig × List Dg))} {s s' : L2State} {v : VkAccount}
    (run : applyAll cfg (sigBackend H Q inst) s acts = some s') (g : get (wide k) s.accounts = some (.vk v))
    (key : ∃ x, v.vk = wide x) (free_ : v.floor = none) (now : v.nonce % 2 ^ keyDepth < changeKeys)
    (few : v.nonce / generation + (acts.map (updatesOf (wide k))).sum + 1 < 2 ^ 54) :
    ∃ w l x, get (wide k) s'.accounts = some (.vk w) ∧ Uses cfg (sigBackend H Q inst) (wide k) v l w ∧
      w.vk = wide x ∧ w.floor = none ∧ w.nonce % 2 ^ keyDepth < changeKeys ∧ HasNext w.nonce ∧
      w.nonce < firstOfNext w.nonce ∧ firstOfNext w.nonce < 2 ^ 64 ∧
      (∀ u ∈ l, u.Signed H Q) ∧ (l.Pairwise fun a b => a.oneTime ≠ b.oneTime) ∧
      ∀ (next : Dg) (ps : Sig) (path : List Dg), wide next ∈ s'.registry →
        wide (chain H (handoverOf k next (w64 w.nonce))) ∉ s'.done →
        SigOk H Q x w.nonce (chain H (changeOf H x k next (w64 w.nonce) inst)) ps path →
        ∃ t, apply cfg (sigBackend H Q inst) s' (.upgrade (wide k) (wide next) 0 (ps, path) (ps, path)) = some t ∧
          get (wide k) t.accounts = some (.vk { w with vk := wide next, nonce := firstOfNext w.nonce }) := by
  obtain ⟨w, l, gw, uses, left, signed, unique⟩ := signed_change_position nb run g now
  obtain ⟨u, gu, le⟩ := generation_of_batch acts run g
  have same : u = w := Account.vk.inj (Option.some.inj (gu.symm.trans gw))
  subst u
  obtain ⟨⟨x, ex⟩, floor⟩ := uses.signature_key key
  have room : w.nonce / generation + 1 < 2 ^ 54 := by omega
  have fits : firstOfNext w.nonce < 2 ^ 64 := by
    unfold firstOfNext generation
    unfold generation at room
    omega
  have small := Nat.lt_trans (lt_firstOfNext w.nonce) fits
  refine ⟨w, l, x, gw, uses, ex, floor.trans free_, left, hasNext_of room, lt_firstOfNext _, fits,
    signed, unique small, fun next ps path known fresh sig => ?_⟩
  simpa only [Nat.sub_self] using
    a_change_is_taken bc gw ex (Nat.le_refl w.nonce) rfl small (floor.trans free_) left known fresh sig

/-- A reserved position alone would allow the last generation, whose successor wraps to zero. -/
#tooth tooth_last_generation_has_no_successor :
    let n := 2 ^ 64 - generation
    n % 2 ^ keyDepth < changeKeys ∧ n < 2 ^ 64 ∧ firstOfNext n = 2 ^ 64 ∧ ¬ HasNext n := by
  refine ⟨by decide, by decide, by decide, fun h => h.change ?_⟩
  decide

#assert_std_axioms change_keeps_the_account a_key_is_of_its_generation uses_of_batch Uses.grows each_one_time_key_signs_once old_keys_are_silent a_change_is_left signed_change_position
  Uses.signature_key never_out_of_keys tooth_last_generation_has_no_successor
  a_change_is_taken a_leg_is_taken what_is_left_out_is_void generation_of_batch hasNext_of always_a_next

end PanZk.Zkvm.SolanaSquared.Book
