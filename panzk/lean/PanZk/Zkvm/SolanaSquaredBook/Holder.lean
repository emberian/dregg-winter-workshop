-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Zkvm.SolanaSquaredBook.Rotation

/-!
# What the holder of one-time keys signs

`Rotation` says what the ledger takes. A key can give itself away without the ledger taking anything: by a signature of an update that no batch had, and another of the next try. So this file is about
the wallet, and everything it signs counts, taken or not, in every ledger that it has an account in.

* `Signs`: the rule. What a holder signs in an instance is for a later nonce than all it signed there, or it is a message that it signed before, for the same nonce.
* `one_message_a_key`: whoever keeps to it signs one message with each one-time key, over all its instances and all generations of its keys. Otherwise two of the blocks that were hashed for its keys collide, or
  it has the same secrets in two instances, and then the first is false: `tooth_one_tree_in_two_instances`.
* `the_next_is_taken`, `a_new_holder_changes_its_key`: and it is never stuck. Whatever it signed and nobody took, the ledger takes a leg for its next nonce, or a change of key, as long as the generation
  has one left; and one who does not know what was signed takes the last nonce but one, which signs changes of key alone (`changeKeys`), and then has keys that nothing was signed with.
* `planned`: what a wallet signs next, of the nonces that it has a list of (`step::keys::plan`, which the web wallet and the command line sign by). `planned_leg_is_new`: never a leg for a nonce of its
  list. `without_a_list_the_key_changes`: whoever has no list signs a change of key first, also where the ledger has seen nothing of the account.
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

/-- The key that a holder has in the instance `i` for the generation `g`, whose one-time key at place `j` has the ends `ends i g j`. -/
def heldKey (H : Comp) (ends : Dg → Nat → Nat → List Dg) (i : Dg) (g : Nat) : Dg := keyOf H g (ends i g)

/-- **One message a key.** Whoever signed one message a nonce in each instance (`once`), and hashed the keys that it signed with (`made`), signs one message with each one-time key, whatever was lost on the way, tried again or never taken. Two
generations have two keys, for the number of the generation is in what a key is the digest of. The other outcomes are that the blocks hashed are `Broken`, or that the holder's secrets for two of its instances
are the same: a wallet draws them from the vault's address and its own secret (`step/keys.rs`, `seed_in`), so two draws came to one. -/
theorem one_message_a_key_once {ends : Dg → Nat → Nat → List Dg} {l : List Signed} (once : ∀ x ∈ l, ∀ y ∈ l, x.inst = y.inst → x.nonce = y.nonce → x = y) (made : ∀ x ∈ l, x.nonce < 2 ^ 64 ∧ KeyIn H Q (x.nonce / 2 ^ keyDepth) (ends x.inst (x.nonce / 2 ^ keyDepth)))
    {x y : Signed} (mx : x ∈ l) (my : y ∈ l) (same : x.oneTime (heldKey H ends) = y.oneTime (heldKey H ends)) :
    x.msg = y.msg ∨ Broken H Q ∨ (x.inst ≠ y.inst ∧ x.nonce = y.nonce ∧ ∀ j, j < 2 ^ keyDepth → ends x.inst (x.nonce / 2 ^ keyDepth) j = ends y.inst (x.nonce / 2 ^ keyDepth) j) := by
  by_cases nb : Broken H Q
  · exact .inr (.inl nb)
  obtain ⟨ek, ep⟩ := Prod.mk.inj same
  obtain ⟨sx, kx⟩ := made x mx
  obtain ⟨sy, ky⟩ := made y my
  have leaf := tree_inj nb kx.tree ky.tree ek
  have open_ : ∀ j, j < 2 ^ keyDepth → genOf (x.nonce / 2 ^ keyDepth * 2 ^ keyDepth) = genOf (y.nonce / 2 ^ keyDepth * 2 ^ keyDepth) ∧
      ends x.inst (x.nonce / 2 ^ keyDepth) j = ends y.inst (y.nonce / 2 ^ keyDepth) j := fun j hj =>
    chainFrom_inj nb ((kx.ends j hj).1.trans (ky.ends j hj).1.symm) (kx.ends j hj).2 (ky.ends j hj).2 (leaf j hj)
  have eg := genOf_inj (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) sx) (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) sy) (open_ 0 (Nat.two_pow_pos _)).1
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at eg
  have en : x.nonce = y.nonce := by rw [← Nat.div_add_mod x.nonce (2 ^ keyDepth), ← Nat.div_add_mod y.nonce (2 ^ keyDepth), eg, ep]
  by_cases ei : x.inst = y.inst
  · exact .inl (by rw [once x mx y my ei en])
  · exact .inr (.inr ⟨ei, en, fun j hj => by rw [(open_ j hj).2, eg]⟩)

/-- The same of a holder that keeps to `Signs`. What is used of the rule is `Signs.once` alone: that a later signature is for a later nonce is what `the_next_is_taken` is for. -/
theorem one_message_a_key {ends : Dg → Nat → Nat → List Dg} {l : List Signed} (h : Signs l) (made : ∀ x ∈ l, x.nonce < 2 ^ 64 ∧ KeyIn H Q (x.nonce / 2 ^ keyDepth) (ends x.inst (x.nonce / 2 ^ keyDepth)))
    {x y : Signed} (mx : x ∈ l) (my : y ∈ l) (same : x.oneTime (heldKey H ends) = y.oneTime (heldKey H ends)) :
    x.msg = y.msg ∨ Broken H Q ∨ (x.inst ≠ y.inst ∧ x.nonce = y.nonce ∧ ∀ j, j < 2 ^ keyDepth → ends x.inst (x.nonce / 2 ^ keyDepth) j = ends y.inst (x.nonce / 2 ^ keyDepth) j) :=
  one_message_a_key_once h.once made mx my same

/-- The blocks that are hashed for the keys that `l` was signed with, and no others. -/
def keysAsked (H : Comp) (ends : Dg → Nat → Nat → List Dg) (l : List Signed) : Queries := l.flatMap fun x =>
  let g := x.nonce / 2 ^ keyDepth
  treeInputs H keyDepth (fun j => chainFrom H (genOf (g * 2 ^ keyDepth)) (ends x.inst g j)) ++
    (List.range (2 ^ keyDepth)).flatMap fun j => chainInputs H (genOf (g * 2 ^ keyDepth)) (ends x.inst g j)

/-- **Every holder has what is asked of it**: with whatever hash and whatever secrets, over the blocks of its own keys alone. -/
theorem keys_were_made {ends : Dg → Nat → Nat → List Dg} (full : ∀ i g j, (ends i g j).length = sigChains) (l : List Signed) :
    ∀ x ∈ l, KeyIn H (fun a b => (a, b) ∈ keysAsked H ends l) (x.nonce / 2 ^ keyDepth) (ends x.inst (x.nonce / 2 ^ keyDepth)) := fun x m => by
  have h : Covers (fun a b => (a, b) ∈ keysAsked H ends l) _ := fun a b hb => List.mem_flatMap.2 ⟨x, m, hb⟩
  exact ⟨h.split.1.tree, fun j hj => ⟨full _ _ _, Covers.chain fun a b hb => h.split.2 a b (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hb⟩)⟩⟩

/-- **The same, with the collision among the blocks of the holder's own keys.** Nothing is asked of the hash: of two messages under one one-time key, two blocks that were hashed for the keys that signed
them have one digest or the zero digest, or the holder's secrets for two of its instances are one. -/
theorem one_message_a_key_in_its_keys {ends : Dg → Nat → Nat → List Dg} (full : ∀ i g j, (ends i g j).length = sigChains) {l : List Signed} (h : Signs l)
    (small : ∀ x ∈ l, x.nonce < 2 ^ 64) {x y : Signed} (mx : x ∈ l) (my : y ∈ l) (same : x.oneTime (heldKey H ends) = y.oneTime (heldKey H ends)) :
    x.msg = y.msg ∨ Broken H (fun a b => (a, b) ∈ keysAsked H ends l) ∨
      (x.inst ≠ y.inst ∧ x.nonce = y.nonce ∧ ∀ j, j < 2 ^ keyDepth → ends x.inst (x.nonce / 2 ^ keyDepth) j = ends y.inst (x.nonce / 2 ^ keyDepth) j) :=
  one_message_a_key h (fun z m => ⟨small z m, keys_were_made full l z m⟩) mx my same

/-- A holder in two instances and two generations of one of them, of whom `one_message_a_key` speaks. -/
example (ends : Dg → Nat → Nat → List Dg) (full : ∀ i g j, (ends i g j).length = sigChains) (i j a b c : Dg) (ne : i ≠ j) :
    Signs [⟨i, 2 ^ keyDepth, a⟩, ⟨j, 0, b⟩, ⟨i, 0, c⟩] ∧ ∀ x ∈ ([⟨i, 2 ^ keyDepth, a⟩, ⟨j, 0, b⟩, ⟨i, 0, c⟩] : List Signed), x.nonce < 2 ^ 64 ∧
      KeyIn H (fun u v => (u, v) ∈ keysAsked H ends [⟨i, 2 ^ keyDepth, a⟩, ⟨j, 0, b⟩, ⟨i, 0, c⟩]) (x.nonce / 2 ^ keyDepth) (ends x.inst (x.nonce / 2 ^ keyDepth)) := by
  refine ⟨.next (.next (.next .nothing _ fun _ m => absurd m List.not_mem_nil) _ fun y m e => ?_) _ fun y m e => ?_, fun x m => ⟨?_, keys_were_made full _ x m⟩⟩
  · obtain rfl := List.mem_singleton.1 m; exact absurd e ne
  · rcases List.mem_cons.1 m with rfl | m
    · exact absurd e.symm ne
    · obtain rfl := List.mem_singleton.1 m; exact Nat.two_pow_pos _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only [keyDepth] <;> decide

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
leg, by the rule, and the ledger takes it if the account can pay. (`own`, `left`: the generation has a leg left. A wallet changes its key long before it has not.) -/
theorem the_next_is_taken {signed : List Signed} (rule : Signs signed) {inst : Dg} {l : Ledger} {tx k x com cm : Dg} {d0 a d1 slot u : Word} {v : VkAccount}
    (g : get (wide k) l = some (.vk v)) (key : v.vk = wide x) (stands : v.commitment = wide cm)
    (own : nextOf inst v.nonce signed / generation = v.nonce / generation)
    (small : nextOf inst v.nonce signed < 2 ^ 64)
    (left : nextOf inst v.nonce signed % 2 ^ keyDepth < legKeys) (pays : solvent (adjust v.port (ofDeltas (deltasOf d0 a d1))) = true) (still : slot.toNat ≤ u.toNat)
    {ps : Sig} {path : List Dg}
    (sig : SigOk H Q x (nextOf inst v.nonce signed) (chain H (legOf tx k com d0 a d1 cm x inst (w64 (nextOf inst v.nonce signed)) u)) ps path) :
    Signs (⟨inst, nextOf inst v.nonce signed, chain H (legOf tx k com d0 a d1 cm x inst (w64 (nextOf inst v.nonce signed)) u)⟩ :: signed) ∧
      ∃ g l', leg (sigBackend H Q inst) (wide tx) slot.toNat l g = some l' ∧ get (wide k) l' =
        some (.vk { v with commitment := wide com, port := adjust v.port (ofDeltas (deltasOf d0 a d1)), nonce := nextOf inst v.nonce signed + 1 }) :=
  ⟨.next rule _ fun y m e => nextOf_new inst v.nonce signed y m e, _, _, a_leg_is_taken g key stands (nextOf_ge _ _ _) own small left pays still sig, by rw [get_put, ite_eq_left rfl]⟩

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
  have own : changeNonce v.nonce / generation = v.nonce / generation := by simp only [generation, changeNonce, keyDepth, legKeys]; omega
  have same : firstOfNext (changeNonce v.nonce) = firstOfNext v.nonce := by simp only [firstOfNext, generation, changeNonce, keyDepth, legKeys]; omega
  obtain ⟨s', run, at_⟩ := a_change_is_taken bc g key later own small free_ left known fresh sig
  refine ⟨⟨s', run, by rw [at_, same]⟩, fun n e => ?_⟩
  simp only [firstOfNext, generation, keyDepth] at e ⊢
  omega

/-! ## What a wallet signs next -/

/-- The first place of a generation that a holder signs no leg with: those from here to the way out are for its change of key, one for each next key it may choose. -/
def changePlaces : Nat := legKeys + 1 - 16
/-- The place from which a holder changes its key, long before it has to. -/
def changeFrom : Nat := 768
/-- How far into a new key a holder begins, at most. -/
def jump : Nat := 256

/-- The nonce after the last leg that a list has in the generation `g`; `0` where it has none. -/
def afterLeg (g : Nat) : List Nat → Nat
  | [] => 0
  | n :: l => if n / 2 ^ keyDepth = g ∧ n % 2 ^ keyDepth < changePlaces then max (n + 1) (afterLeg g l) else afterLeg g l

/-- The nonce after the newest of a list. -/
def afterAll : List Nat → Nat
  | [] => 0
  | n :: l => max (n + 1) (afterAll l)

/-- Where the legs of the generation `g` go on that a list has, or where a holder begins in it who has none there. -/
def legIn (g : Nat) (l : List Nat) (draw : Nat) : Nat := if afterLeg g l = 0 then g * 2 ^ keyDepth + draw % jump else afterLeg g l

/-- What a holder signs next, whose account is at `now`: a change of key, if one is due, and a leg. `signed` is its list of the nonces that were signed for since the account was made, if it has one. A change
is for the `choice`th next key, and where the new key begins is drawn. -/
def planned (now : Nat) (signed : Option (List Nat)) (choice draw : Nat) : Option (Option Nat × Nat) :=
  let l := signed.getD []
  let g := now / 2 ^ keyDepth
  let next := max (afterLeg g l) now
  let change := g * 2 ^ keyDepth + (legKeys - choice)
  let leg := legIn (g + 1) l draw
  if signed.isSome ∧ now ≤ afterAll l ∧ (∀ n ∈ l, now ≤ n → n / 2 ^ keyDepth = g → n % 2 ^ keyDepth < changePlaces) ∧ next % 2 ^ keyDepth < changeFrom then some (none, next)
  else if choice < 16 ∧ now ≤ change ∧ leg / 2 ^ keyDepth = g + 1 ∧ leg % 2 ^ keyDepth < changePlaces then some (some change, leg)
  else none

theorem afterLeg_past {g : Nat} : ∀ {l : List Nat} {n : Nat}, n ∈ l → n / 2 ^ keyDepth = g → n % 2 ^ keyDepth < changePlaces → n < afterLeg g l
  | m :: l, n, h, e, p => by
    simp only [afterLeg]
    rcases List.mem_cons.1 h with rfl | h
    · rw [ite_eq_left ⟨e, p⟩]; omega
    · have := afterLeg_past h e p
      split <;> omega

/-- It is of that generation, where there is one. -/
theorem afterLeg_of {g : Nat} : ∀ {l : List Nat}, afterLeg g l ≠ 0 → afterLeg g l / 2 ^ keyDepth = g
  | [], h => absurd rfl h
  | n :: l, h => by
    simp only [afterLeg] at h ⊢
    split
    · rename_i c
      by_cases z : afterLeg g l = 0
      · rw [z, Nat.max_eq_left (Nat.zero_le _)]
        simp only [keyDepth, changePlaces, legKeys] at c ⊢; omega
      · have := afterLeg_of z
        rcases Nat.le_total (n + 1) (afterLeg g l) with le | le
        · rw [Nat.max_eq_right le]; exact this
        · rw [Nat.max_eq_left le]
          simp only [keyDepth, changePlaces, legKeys] at c ⊢; omega
    · rename_i c
      rw [ite_eq_right c] at h
      exact afterLeg_of h

/-- **A wallet signs no leg for a nonce of its list**, whatever became of what it signed. -/
theorem planned_leg_is_new {now : Nat} {signed : Option (List Nat)} {choice draw : Nat} {p : Option Nat × Nat} (h : planned now signed choice draw = some p) : p.2 ∉ signed.getD [] := by
  intro mem
  simp only [planned] at h
  split at h
  · rename_i c
    obtain rfl := Option.some.inj h
    generalize signed.getD [] = l at *
    have of : max (afterLeg (now / 2 ^ keyDepth) l) now / 2 ^ keyDepth = now / 2 ^ keyDepth := by
      rcases Nat.le_total (afterLeg (now / 2 ^ keyDepth) l) now with le | le
      · rw [Nat.max_eq_right le]
      · rw [Nat.max_eq_left le]
        by_cases z : afterLeg (now / 2 ^ keyDepth) l = 0
        · rw [z] at le ⊢; rw [Nat.le_zero.1 le]
        · exact afterLeg_of z
    have := afterLeg_past mem of (Nat.lt_trans c.2.2.2 (by decide))
    dsimp only at this; omega
  · split at h
    · rename_i c
      obtain rfl := Option.some.inj h
      generalize signed.getD [] = l at *
      have past := afterLeg_past mem c.2.2.1 c.2.2.2
      dsimp only [legIn] at past
      split at past <;> omega
    · cases h

/-- **Whoever has no list changes the key first**: what it signs is a change of key, for a place that signs no leg, and then a leg with the next key. So it is wherever the account is, at nonce 0 too: that the
ledger has seen nothing does not say that nothing was signed. -/
theorem without_a_list_the_key_changes {now choice draw : Nat} {p : Option Nat × Nat} (h : planned now none choice draw = some p) :
    ∃ c, p.1 = some c ∧ c / 2 ^ keyDepth = now / 2 ^ keyDepth ∧ changePlaces ≤ c % 2 ^ keyDepth ∧ p.2 / 2 ^ keyDepth = now / 2 ^ keyDepth + 1 := by
  simp only [planned, Option.isSome_none, Bool.false_eq_true, false_and, ite_false] at h
  split at h
  · rename_i c
    obtain rfl := Option.some.inj h
    refine ⟨_, rfl, ?_, ?_, c.2.2.1⟩
    · have := c.1; simp only [keyDepth, legKeys]; omega
    · have := c.1; simp only [keyDepth, legKeys, changePlaces]; omega
  · cases h

/-- And there is something to sign, as long as the account's key is not at its end. -/
theorem without_a_list_there_is_a_next (now draw : Nat) (left : now % 2 ^ keyDepth ≤ legKeys) : (planned now none 0 draw).isSome := by
  have d : draw % jump < 256 := Nat.mod_lt _ (by decide)
  simp only [planned, Option.isSome_none, Bool.false_eq_true, false_and, ite_false, Option.getD_none, legIn, afterLeg, ite_true]
  rw [ite_eq_left (by simp only [keyDepth, legKeys, changePlaces] at left ⊢; omega)]
  rfl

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
      | draw _ => obtain ⟨_, _, rfl⟩ := draw_some e; exact m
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

#assert_std_axioms Signs.once one_message_a_key keys_were_made one_message_a_key_in_its_keys nextOf_ge nextOf_new the_next_is_taken a_new_holder_changes_its_key planned_leg_is_new
  without_a_list_the_key_changes without_a_list_there_is_a_next tried_again_is_done_once

end PanZk.Zkvm.SolanaSquared.Book
