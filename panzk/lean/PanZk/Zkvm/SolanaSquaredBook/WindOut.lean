-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Liveness

/-!
# The end of a vault whose committee is gone

The L1 vault as a machine (`Vault`, `Moves`), its frozen part included: `bridge.rs`'s deposit, settlement, claim, `WIND_OUT`, `RECLAIM`
and `ESCAPE`, by their checks. An escape shows a path from the settled root to a record (`Opens`); the machine is given no ledger.

* `windout_solvent`: in any reachable frozen vault the lamports are at least the deposits no batch took and nobody reclaimed, the
  settled exits nobody claimed, and the lamports of every account of the settled ledger that has not left, together.
* `windout_no_double_claim`: nothing is paid twice, and no deposit that a batch took is reclaimed.
* `no_permanent_lock_under_dead_committee`: when the slots are over the vault can be frozen, and from then on each of the three can be
  paid, whatever else was paid before. No move after the last settlement has a signature of the committee or the operator among its checks.

The ledger `s` is the one under the vault's root, and `Under` says what the last settlement left true of it: its vault is what batches
took in less what they paid out, and backs what it holds (`backed_stays`, `l1_claims_chain_settles`). Whoever escapes needs the records and
the siblings, so the ledger's data: the committee certifies that it was published, and this file does not say that it was.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Sums over a list some of whose places are marked -/

def amt (l : List (Dg × Nat)) : Nat := (l.map (·.2)).sum

/-- What the marked places of `l`, which begins at place `i`, amount to; and the others. -/
def gone : List (Dg × Nat) → Nat → List Nat → Nat
  | [], _, _ => 0
  | e :: l, i, m => (if i ∈ m then e.2 else 0) + gone l (i + 1) m

def still : List (Dg × Nat) → Nat → List Nat → Nat
  | [], _, _ => 0
  | e :: l, i, m => (if i ∈ m then 0 else e.2) + still l (i + 1) m

theorem gone_still : ∀ (l : List (Dg × Nat)) (i : Nat) (m : List Nat), gone l i m + still l i m = amt l
  | [], _, _ => rfl
  | e :: l, i, m => by
    have := gone_still l (i + 1) m
    simp only [gone, still, amt, List.map_cons, List.sum_cons] at this ⊢
    split <;> omega

theorem gone_nil : ∀ (l : List (Dg × Nat)) (i : Nat), gone l i [] = 0
  | [], _ => rfl
  | e :: l, i => by simp [gone, gone_nil l (i + 1)]

theorem gone_low (j : Nat) {m : List Nat} : ∀ (l : List (Dg × Nat)) (i : Nat), j < i → gone l i (j :: m) = gone l i m
  | [], _, _ => rfl
  | e :: l, i, h => by
    have : i ≠ j := by omega
    simp only [gone, List.mem_cons, this, false_or, gone_low j l (i + 1) (by omega)]

/-- One more place marked. -/
theorem gone_cons {j n : Nat} {to : Dg} {m : List Nat} (fresh : j ∉ m) : ∀ (l : List (Dg × Nat)) (i : Nat), i ≤ j → l[j - i]? = some (to, n) →
    gone l i (j :: m) = gone l i m + n
  | [], _, _, h => by simp at h
  | e :: l, i, le, h => by
    by_cases q : i = j
    · subst q
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [gone, List.mem_cons, true_or, ite_true, fresh, ite_false, gone_low i l (i + 1) (by omega)]; omega
    · rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at h
      simp only [gone, List.mem_cons, q, false_or, gone_cons fresh l (i + 1) (by omega) h]; omega

/-- A place that is not marked is among the others. -/
theorem still_ge {j n : Nat} {to : Dg} {m : List Nat} (fresh : j ∉ m) : ∀ (l : List (Dg × Nat)) (i : Nat), i ≤ j → l[j - i]? = some (to, n) → n ≤ still l i m := by
  intro l i le h
  have := gone_cons fresh l i le h
  have a := gone_still l i m
  have b := gone_still l i (j :: m)
  omega

theorem amt_append (l m : List (Dg × Nat)) : amt (l ++ m) = amt l + amt m := by simp [amt]

theorem amt_take_drop (l : List (Dg × Nat)) (n : Nat) : amt (l.take n) + amt (l.drop n) = amt l := by
  rw [← amt_append, List.take_append_drop]

/-! ## The vault -/

/-- What an L1 vault keeps, but for its committee, its seat and its rent. -/
structure Vault where
  /-- Every deposit recorded: who gets it back, and lamports. -/
  deposits : List (Dg × Nat)
  /-- How many of them batches took in. -/
  inbox : Nat
  /-- Every exit of a settled batch: to whom, and lamports. -/
  exits : List (Dg × Nat)
  /-- The root of the settled ledger. -/
  root : Dg
  /-- The slot of the last settlement, the lease, and the slots past it. -/
  settledAt : Nat
  lease : Nat
  wind : Nat
  frozen : Bool
  claimed : List Nat
  reclaimed : List Nat
  /-- The places of the ledger that left, and with how much. -/
  escaped : List (Nat × Nat)
  lamports : Nat

def Vault.taken (v : Vault) : Nat := amt (v.deposits.take v.inbox)
def Vault.untaken (v : Vault) : List (Dg × Nat) := v.deposits.drop v.inbox
def Vault.left (v : Vault) : Nat := (v.escaped.map (·.2)).sum

/-- The lamports a record says its account has (`wind_out::Escape::read`). -/
def lamportsOf : List Dg → Nat
  | [_, _, m, _, _, pt] => if m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64 then m.b.toNat else if m.a = tagPlain ∨ m.a = tagFloor then (if pt.a = 0#64 then 0 else pt.b.toNat) else 0
  | _ => 0

/-- `to` may have the lamports of the record: it is a Solana account's own address, or the holder of the account's key signed for it. -/
def May (signs : Dg → Dg → Dg → Prop) (to : Dg) : List Dg → Prop
  | [k, x, m, _, _, _] => if m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64 then to = k else signs x k to
  | _ => False

/-- `R` is a record under `root`, at the place `i`: the hashes `Escape::read` makes. -/
def Opens (H : Comp) (Q : Asked) (root : Dg) (i : Nat) (R : List Dg) : Prop :=
  ∃ (k acc done reg x y : Dg), R.head? = some k ∧ i = slotOf k ∧ ChainIn H Q Dg.zero R ∧
    (∃ sibs : List Dg, sibs.length = depth ∧ Path H Q sibs i (chain H R) acc) ∧
    ChainIn H Q Dg.zero [acc, done, x] ∧ ChainIn H Q Dg.zero [chain H [acc, done, x], reg, y] ∧ root = chain H [chain H [acc, done, x], reg, y]

/-- One instruction in slot `now`, with whom it pays. -/
inductive Moves (H : Comp) (Q : Asked) (signs : Dg → Dg → Dg → Prop) (now : Nat) : Vault → List (Dg × Nat) → Vault → Prop where
  | deposit (v : Vault) (back : Dg) (n : Nat) (live : v.frozen = false) :
      Moves H Q signs now v [] { v with deposits := v.deposits ++ [(back, n)], lamports := v.lamports + n }
  /-- A batch. What else a settlement asks, a quorum and a proof, is `l1_claims_chain_settles`'. -/
  | settle (v : Vault) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (live : v.frozen = false) (on : v.inbox ≤ inbox')
      (recorded : inbox' ≤ v.deposits.length) (covered : amt (v.exits ++ es) ≤ amt (v.deposits.take inbox')) :
      Moves H Q signs now v [] { v with inbox := inbox', exits := v.exits ++ es, root := root', settledAt := now }
  | claim (v : Vault) (i : Nat) (to : Dg) (n : Nat) (is : v.exits[i]? = some (to, n)) (fresh : i ∉ v.claimed) (rich : n ≤ v.lamports) :
      Moves H Q signs now v [(to, n)] { v with claimed := i :: v.claimed, lamports := v.lamports - n }
  | windOut (v : Vault) (live : v.frozen = false) (late : v.settledAt + v.lease + v.wind < now) : Moves H Q signs now v [] { v with frozen := true }
  | reclaim (v : Vault) (i : Nat) (to : Dg) (n : Nat) (frozen : v.frozen = true) (untaken : v.inbox ≤ i) (is : v.deposits[i]? = some (to, n))
      (fresh : i ∉ v.reclaimed) (rich : n ≤ v.lamports) :
      Moves H Q signs now v [(to, n)] { v with reclaimed := i :: v.reclaimed, lamports := v.lamports - n }
  | escape (v : Vault) (i : Nat) (to : Dg) (R : List Dg) (frozen : v.frozen = true) (opens : Opens H Q v.root i R) (may : May signs to R)
      (some_ : 0 < lamportsOf R) (fresh : i ∉ v.escaped.map (·.1)) (within : v.left + lamportsOf R ≤ v.taken - amt v.exits) (rich : lamportsOf R ≤ v.lamports) :
      Moves H Q signs now v [(to, lamportsOf R)] { v with escaped := (i, lamportsOf R) :: v.escaped, lamports := v.lamports - lamportsOf R }

/-- A vault some instructions led to from an opened one. -/
inductive Reached (H : Comp) (Q : Asked) (signs : Dg → Dg → Dg → Prop) : Vault → Prop where
  | opened (root : Dg) (now lease wind : Nat) : Reached H Q signs ⟨[], 0, [], root, now, lease, wind, false, [], [], [], 0⟩
  | then_ {v v' : Vault} {ps : List (Dg × Nat)} (now : Nat) (h : Reached H Q signs v) (m : Moves H Q signs now v ps v') : Reached H Q signs v'

variable {signs : Dg → Dg → Dg → Prop}

/-- What every instruction keeps. -/
structure Kept' (v : Vault) : Prop where
  /-- Every lamport of the vault came by a deposit and has not gone. -/
  sum : v.lamports + gone v.exits 0 v.claimed + gone v.untaken v.inbox v.reclaimed + v.left = amt v.deposits
  inbox : v.inbox ≤ v.deposits.length
  covered : amt v.exits + v.left ≤ v.taken
  live : v.frozen = false → v.reclaimed = [] ∧ v.escaped = []
  once : v.claimed.Nodup ∧ v.reclaimed.Nodup ∧ (v.escaped.map (·.1)).Nodup
  untaken : ∀ i ∈ v.reclaimed, v.inbox ≤ i
  exits : ∀ i ∈ v.claimed, i < v.exits.length

theorem gone_append {m : List Nat} (es : List (Dg × Nat)) : ∀ (l : List (Dg × Nat)) (i : Nat), (∀ j ∈ m, j < i + l.length) → gone (l ++ es) i m = gone l i m
  | [], i, h => by
    show gone es i m = 0
    suffices ∀ (es : List (Dg × Nat)) (i : Nat), (∀ j ∈ m, j < i) → gone es i m = 0 from this es i (by simpa using h)
    clear h i
    intro es
    induction es with
    | nil => intros; rfl
    | cons e es ih => intro i h; simp only [gone, ih (i + 1) fun j q => Nat.lt_succ_of_lt (h j q), show i ∉ m from fun q => Nat.lt_irrefl _ (h i q), ite_false]
  | e :: l, i, h => by
    simp only [List.cons_append, gone]
    rw [gone_append es l (i + 1) fun j q => by have := h j q; simp only [List.length_cons] at this; omega]

theorem reached_kept {v : Vault} (h : Reached H Q signs v) : Kept' v := by
  induction h with
  | opened root now lease wind => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
  | @then_ v v' ps now _ m k =>
    cases m with
    | deposit back n live =>
      obtain ⟨r, e⟩ := k.live live
      have hs := k.sum
      have ht : (v.deposits ++ [(back, n)]).take v.inbox = v.deposits.take v.inbox := List.take_append_of_le_length k.inbox
      refine ⟨?_, by have := k.inbox; simp only [List.length_append]; omega, ?_, fun _ => ⟨r, e⟩, k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, r, e, gone_nil, amt_append] at hs ⊢; simp only [amt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs ⊢; omega
      · simp only [Vault.taken, ht]; exact k.covered
    | settle inbox' es root' live on recorded covered =>
      obtain ⟨r, e⟩ := k.live live
      have hs := k.sum
      refine ⟨?_, recorded, ?_, fun _ => ⟨r, e⟩, k.once, by simp [r], fun i m => ?_⟩
      · simp only [Vault.untaken, Vault.left, r, e, gone_nil] at hs ⊢
        rw [gone_append es v.exits 0 fun j q => by simpa using k.exits j q]; exact hs
      · simp only [Vault.left, e, Vault.taken]; simpa using covered
      · have := k.exits i m; simp only [List.length_append]; omega
    | claim i to n is fresh rich =>
      have hs := k.sum
      have g := gone_cons (m := v.claimed) fresh v.exits 0 (Nat.zero_le _) (by simpa using is)
      refine ⟨?_, k.inbox, k.covered, k.live, ⟨List.nodup_cons.2 ⟨fresh, k.once.1⟩, k.once.2⟩, k.untaken, fun j m => ?_⟩
      · simp only [Vault.untaken, Vault.left] at hs ⊢; omega
      · rcases List.mem_cons.1 m with rfl | m
        · exact (List.getElem?_eq_some_iff.1 is).1
        · exact k.exits j m
    | windOut live late =>
      exact ⟨k.sum, k.inbox, k.covered, fun q => (by cases q), k.once, k.untaken, k.exits⟩
    | reclaim i to n frozen untaken is fresh rich =>
      have hs := k.sum
      have g := gone_cons (m := v.reclaimed) fresh v.untaken v.inbox untaken (by
        rw [Vault.untaken, List.getElem?_drop, show v.inbox + (i - v.inbox) = i by omega]; exact is)
      refine ⟨?_, k.inbox, k.covered, fun q => absurd (frozen.symm.trans q) (by decide), ⟨k.once.1, List.nodup_cons.2 ⟨fresh, k.once.2.1⟩, k.once.2.2⟩, fun j m => ?_, k.exits⟩
      · simp only [Vault.untaken, Vault.left] at hs g ⊢; omega
      · rcases List.mem_cons.1 m with rfl | m
        · exact untaken
        · exact k.untaken j m
    | escape i to R frozen opens may some_ fresh within rich =>
      have hs := k.sum
      refine ⟨?_, k.inbox, ?_, fun q => absurd (frozen.symm.trans q) (by decide), ⟨k.once.1, k.once.2.1, List.nodup_cons.2 ⟨fresh, k.once.2.2⟩⟩, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, List.map_cons, List.sum_cons] at hs ⊢; omega
      · have := k.covered; simp only [Vault.taken, Vault.left, List.map_cons, List.sum_cons] at this within ⊢; omega

/-- **Nothing is paid twice**, and no deposit that a batch took in is reclaimed: it is in the ledger's accounts. -/
theorem windout_no_double_claim {v : Vault} (h : Reached H Q signs v) :
    v.claimed.Nodup ∧ v.reclaimed.Nodup ∧ (v.escaped.map (·.1)).Nodup ∧ ∀ i ∈ v.reclaimed, v.inbox ≤ i :=
  ⟨(reached_kept h).once.1, (reached_kept h).once.2.1, (reached_kept h).once.2.2, (reached_kept h).untaken⟩

/-- **A freeze is for good**: every instruction leaves a frozen vault frozen, with its state, its deposits and its exits as they were. -/
theorem frozen_for_good {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q signs now v ps v') (f : v.frozen = true) :
    v'.frozen = true ∧ v'.root = v.root ∧ v'.deposits = v.deposits ∧ v'.inbox = v.inbox ∧ v'.exits = v.exits := by
  cases m with
  | deposit _ _ live => rw [f] at live; cases live
  | settle _ _ _ live => rw [f] at live; cases live
  | windOut live => rw [f] at live; cases live
  | claim => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | reclaim => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | escape => exact ⟨f, rfl, rfl, rfl, rfl⟩

/-! ## The ledger under the root -/

/-- An account's lamports. -/
def lam (a : Account) : Nat := (net a.holds native).toNat

theorem lam_int {a : Account} (g : GoodAcc a) : (lam a : Int) = net a.holds native := Int.toNat_of_nonneg (lamports_nonneg g)

/-- A record says what its account has. -/
theorem lamportsOf_enc {k : Key} {a : Account} (g : GoodAcc a) : lamportsOf (enc k a) = lam a := by
  cases g with
  | svm l x h => simp [lamportsOf, enc, lam, Account.holds, net, lim_word h]
  | token l b n x h hb => simp [lamportsOf, enc, lam, Account.holds, net, hb, lim_word h]
  | mint l b n x h hb => simp [lamportsOf, enc, lam, Account.holds, net, hb, lim_word h]
  | vk v gv =>
    have tag : ∀ b : Bool, ¬ ((if b then tagFloor else tagPlain) = 1#64 ∨ (if b then tagFloor else tagPlain) = 2#64 ∨ (if b then tagFloor else tagPlain) = 3#64) ∧
        ((if b then tagFloor else tagPlain) = tagPlain ∨ (if b then tagFloor else tagPlain) = tagFloor) := by decide
    simp only [lamportsOf, enc, ite_eq_right (tag v.floor.isSome).1, ite_eq_left (tag v.floor.isSome).2, lam, Account.holds]
    have hp := gv.port
    generalize v.port = p at hp
    cases hp with
    | none => rfl
    | one n h => simp [portW, net]; rw [lim_eq] at h; omega
    | two n b m h hb => simp [portW, net, hb]; rw [lim_eq] at h; omega

/-- The lamports of the accounts at the marked places, and of the others. -/
def leftOf : Ledger → List Nat → Nat
  | [], _ => 0
  | e :: l, m => (if slot e.1 ∈ m then lam e.2 else 0) + leftOf l m

def stays : Ledger → List Nat → Nat
  | [], _ => 0
  | e :: l, m => (if slot e.1 ∈ m then 0 else lam e.2) + stays l m

theorem leftOf_stays : ∀ {l : Ledger}, (∀ e ∈ l, GoodAcc e.2) → ∀ m : List Nat, ((leftOf l m + stays l m : Nat) : Int) = net (SolanaSquared.held l) native
  | [], _, _ => rfl
  | e :: l, g, m => by
    have ih := leftOf_stays (fun x q => g x (List.mem_cons_of_mem _ q)) m
    have hl := lam_int (g e List.mem_cons_self)
    show _ = net (e.2.holds ++ SolanaSquared.held l) native
    rw [net_append, ← ih, ← hl]
    simp only [leftOf, stays]
    split <;> omega

theorem leftOf_nil : ∀ l : Ledger, leftOf l [] = 0
  | [] => rfl
  | e :: l => by simp [leftOf, leftOf_nil l]

theorem leftOf_other {i : Nat} {m : List Nat} : ∀ {l : Ledger}, (∀ e ∈ l, slot e.1 ≠ i) → leftOf l (i :: m) = leftOf l m
  | [], _ => rfl
  | e :: l, h => by simp only [leftOf, List.mem_cons, h e List.mem_cons_self, false_or, leftOf_other fun x q => h x (List.mem_cons_of_mem _ q)]

/-- One more account leaves: no two have a place. -/
theorem leftOf_cons {e : Key × Account} {m : List Nat} (fresh : slot e.1 ∉ m) : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → e ∈ l →
    leftOf l (slot e.1 :: m) = leftOf l m + lam e.2
  | x :: l, p, q => by
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 q with rfl | q
    · simp only [leftOf, List.mem_cons, true_or, ite_true, fresh, ite_false, leftOf_other fun y hy => (p₁ y hy).symm]; omega
    · simp only [leftOf, List.mem_cons, p₁ e q, false_or, leftOf_cons fresh p₂ q]; omega

theorem stays_ge {e : Key × Account} {m : List Nat} (fresh : slot e.1 ∉ m) : ∀ {l : Ledger}, e ∈ l → lam e.2 ≤ stays l m
  | x :: l, q => by
    rcases List.mem_cons.1 q with rfl | q
    · simp only [stays, fresh, ite_false]; omega
    · have := stays_ge fresh q; simp only [stays]; omega

/-- What the last settlement left: `s` is the ledger under the vault's root, holds what its own vault backs, and that is what batches took in
less what they paid out. -/
structure Under (H : Comp) (Q : Asked) (v : Vault) (s : L2State) : Prop where
  good : Good s
  within : StateIn H Q s
  asked : RootIn H Q s
  root : v.root = rootOf H s
  backed : Backed s
  vault : net s.vault native = (v.taken : Int) - amt v.exits

/-- **A record that opens is an account of the ledger.** Nobody escapes with what the settled state does not have. -/
theorem opens_account (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Under H Q v s) {i : Nat} {R : List Dg} (h : Opens H Q v.root i R) :
    ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R := by
  obtain ⟨k, acc, done, reg, x, y, hh, rfl, hR, ⟨sibs, hl, p⟩, h₁, h₂, e⟩ := h
  have e' : chain H [chain H [acc, done, x], reg, y] = chain H [nar (header (commit H) s).accountTreeRoot, treeRoot H depth (setLeaf s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [← e, u.root]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have t := (List.cons.inj (chain_eq nb h₂ u.asked.2 e')).1
  simp only [header, commit, nar_wide] at t
  have a := (List.cons.inj (chain_eq nb h₁ u.asked.1 t)).1
  have ht := u.within.ledger.tree
  rw [← hl] at ht a
  have leaf := (path_opens nb ht p p a).2.1
  obtain ⟨b, gb, eb⟩ := get_of_leaf nb hR hh u.good.ledger.keys u.within.ledger.records leaf.symm
  exact ⟨_, mem_of_get_at gb, slot_wide k, eb⟩

/-- What left is what the accounts at those places had. -/
theorem left_is (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q signs v) : ∀ {s : L2State}, Under H Q v s → v.left = leftOf s.accounts (v.escaped.map (·.1)) := by
  induction h with
  | opened => intro s _; simp [Vault.left, leftOf_nil]
  | @then_ v v' ps now r m ih =>
    intro s u
    have k := reached_kept r
    cases m with
    | deposit back n live => simp [Vault.left, (k.live live).2, leftOf_nil]
    | settle _ _ _ live => simp [Vault.left, (k.live live).2, leftOf_nil]
    | windOut live => simp [Vault.left, (k.live live).2, leftOf_nil]
    | claim => exact ih ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
    | reclaim => exact ih ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
    | escape i to R frozen opens may some_ fresh within rich =>
      have u' : Under H Q v s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
      have l := ih u'
      obtain ⟨e, m, rfl, rfl⟩ := opens_account nb u' opens
      have c := leftOf_cons fresh u.good.ledger.slots m
      rw [lamportsOf_enc (u.good.ledger.accounts e m)]
      simp only [Vault.left, List.map_cons, List.sum_cons] at l ⊢
      omega

/-- **A frozen vault pays everybody.** Its lamports are at least the deposits no batch took and nobody reclaimed, the settled exits
nobody claimed, and the lamports of every account that has not left, all together. -/
theorem windout_solvent {v : Vault} (h : Reached H Q signs v) {s : L2State} (u : Under H Q v s) :
    Broken H Q ∨ still v.untaken v.inbox v.reclaimed + still v.exits 0 v.claimed + stays s.accounts (v.escaped.map (·.1)) ≤ v.lamports := by
  by_cases nb : Broken H Q
  · exact .inl nb
  have k := reached_kept h
  have l := left_is nb h u
  have a := gone_still v.untaken v.inbox v.reclaimed
  have b := gone_still v.exits 0 v.claimed
  have c := leftOf_stays u.good.ledger.accounts (v.escaped.map (·.1))
  have d := amt_take_drop v.deposits v.inbox
  have e := u.backed
  have f := u.vault
  have g := k.sum
  have i := k.covered
  unfold Backed supply at e
  simp only [ite_true] at e
  simp only [Vault.untaken, Vault.taken] at *
  right; omega

/-! ## Nothing is locked -/

/-- A tree has a path to each leaf, by the tree's own blocks. -/
theorem path_in : ∀ (n : Nat) (f : Nat → Dg) (i : Nat), i < 2 ^ n → TreeIn H Q n f → ∃ sibs : List Dg, sibs.length = n ∧ Path H Q sibs i (f i) (treeRoot H n f)
  | 0, f, i, hi, _ => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨[], rfl, rfl, rfl⟩
  | n + 1, f, i, hi, ⟨ht, hu⟩ => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨sibs, hl, p⟩ := path_in n (up H f) (i / 2) hj hu
    have q := ht (i / 2) hj
    by_cases m : i % 2 = 1
    · have e : up H f (i / 2) = H (f (i - 1)) (f i) := by
        unfold up; rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
      rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega] at q
      refine ⟨f (i - 1) :: sibs, by rw [List.length_cons, hl], ?_⟩
      unfold Path; rw [ite_eq_left m]
      exact ⟨q, by rw [← e]; exact p⟩
    · have e : up H f (i / 2) = H (f i) (f (i + 1)) := by unfold up; rw [show 2 * (i / 2) = i by omega]
      rw [show 2 * (i / 2) = i by omega] at q
      refine ⟨f (i + 1) :: sibs, by rw [List.length_cons, hl], ?_⟩
      unfold Path; rw [ite_eq_right m]
      exact ⟨q, by rw [← e]; exact p⟩

/-- **Each account of the ledger opens**: whoever has the ledger has the path. -/
theorem account_opens {v : Vault} {s : L2State} (u : Under H Q v s) {e : Key × Account} (m : e ∈ s.accounts) :
    Opens H Q v.root (slot e.1) (enc e.1 e.2) := by
  obtain ⟨sibs, hl, p⟩ := path_in depth (accLeaf H s.accounts) (slot e.1) (Nat.mod_lt _ (Nat.two_pow_pos _)) u.within.ledger.tree
  have leaf : accLeaf H s.accounts (slot e.1) = chain H (enc e.1 e.2) := by
    unfold accLeaf
    split
    · rename_i x hx
      have mx := List.mem_of_find?_eq_some hx
      have px : slot x.1 = slot e.1 := by simpa using List.find?_some hx
      have one : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → x ∈ l → e ∈ l → x = e := by
        intro l
        induction l with
        | nil => intro _ hx; cases hx
        | cons z l ih =>
          intro q hx he
          obtain ⟨q₁, q₂⟩ := List.pairwise_cons.1 q
          rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 he with rfl | he'
          · rfl
          · exact absurd px (q₁ _ he')
          · exact absurd px.symm (q₁ _ hx')
          · exact ih q₂ hx' he'
      rw [one u.good.ledger.slots mx m]
    · rename_i hx
      exact absurd (List.find?_eq_none.1 hx e m) (by simp)
  rw [leaf] at p
  have head : (enc e.1 e.2).head? = some (nar e.1) := by
    obtain ⟨k, a⟩ := e
    cases a with
    | svm l t x => cases t with
      | none => rfl
      | some t => obtain ⟨_, _⟩ := t; rfl
    | mint => rfl
    | vk => rfl
  refine ⟨nar e.1, treeRoot H depth (accLeaf H s.accounts), treeRoot H depth (setLeaf s.done), treeRoot H depth (setLeaf s.registry),
    ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩, ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩, head, rfl, u.within.ledger.records e m, ⟨sibs, hl, p⟩, u.asked.1, ?_, ?_⟩
  · have := u.asked.2; simpa only [header, commit, nar_wide] using this
  · rw [u.root]; simp only [rootOf, headerRoot, header, commit, nar_wide]

/-- **A dead committee locks nothing.** Once the lease and the slots past it are over with no batch settled, anybody freezes the vault. And in
a frozen vault, whatever left it before: each deposit no batch took goes back, each settled exit is claimed, and each account of the
ledger with lamports leaves with all of them for wherever its holder may send them. None of these moves asks the committee or the operator. -/
theorem no_permanent_lock_under_dead_committee (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q signs v) (now : Nat) :
    (v.frozen = false → v.settledAt + v.lease + v.wind < now → Moves H Q signs now v [] { v with frozen := true }) ∧
    (v.frozen = true → ∀ {s : L2State}, Under H Q v s →
      (∀ i to n, v.inbox ≤ i → v.deposits[i]? = some (to, n) → i ∉ v.reclaimed → ∃ v', Moves H Q signs now v [(to, n)] v') ∧
      (∀ i to n, v.exits[i]? = some (to, n) → i ∉ v.claimed → ∃ v', Moves H Q signs now v [(to, n)] v') ∧
      (∀ e ∈ s.accounts, ∀ to, May signs to (enc e.1 e.2) → 0 < lam e.2 → slot e.1 ∉ v.escaped.map (·.1) → ∃ v', Moves H Q signs now v [(to, lam e.2)] v')) := by
  refine ⟨fun live late => .windOut v live late, fun f s u => ?_⟩
  have sol := (windout_solvent h u).resolve_left nb
  refine ⟨fun i to n un is fresh => ?_, fun i to n is fresh => ?_, fun e m to may pos fresh => ?_⟩
  · have := still_ge fresh v.untaken v.inbox un (by rw [Vault.untaken, List.getElem?_drop, show v.inbox + (i - v.inbox) = i by omega]; exact is)
    exact ⟨_, .reclaim v i to n f un is fresh (by omega)⟩
  · have := still_ge fresh v.exits 0 (Nat.zero_le _) (by simpa using is)
    exact ⟨_, .claim v i to n is fresh (by omega)⟩
  · have g := u.good.ledger.accounts e m
    have here := stays_ge fresh m
    have l := left_is nb h u
    have c := leftOf_stays u.good.ledger.accounts (v.escaped.map (·.1))
    have b := u.backed
    have w := u.vault
    unfold Backed supply at b
    simp only [ite_true] at b
    rw [← lamportsOf_enc (k := e.1) g] at pos here ⊢
    exact ⟨_, .escape v (slot e.1) to (enc e.1 e.2) f (account_opens u m) may pos fresh (by omega) (by omega)⟩

/-! ## What the vault refuses -/

/-- **No freeze before its time.** -/
#tooth tooth_no_early_freeze : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)}, now ≤ v.settledAt + v.lease + v.wind → v.frozen = false →
    Moves H Q signs now v ps v' → v'.frozen = false := by
  intro now v v' ps early live m
  cases m with
  | windOut _ late => omega
  | reclaim _ _ _ f => rw [live] at f; cases f
  | escape _ _ _ f => rw [live] at f; cases f
  | deposit => exact live
  | settle => exact live
  | claim => exact live

/-- **An account leaves once**: with its place marked, no instruction marks it again, so none pays it. -/
#tooth tooth_double_escape : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} {i n : Nat}, i ∈ v.escaped.map (·.1) → Moves H Q signs now v ps v' →
    v'.escaped ≠ (i, n) :: v.escaped := by
  intro now v v' ps i n there m
  have self : ∀ {α : Type} (x : α) (l : List α), l ≠ x :: l := fun x l e => by have := congrArg List.length e; simp at this
  cases m with
  | escape j _ _ _ _ _ _ fresh =>
    intro e
    have := congrArg Prod.fst (List.cons.inj e).1
    simp only at this; subst this; exact fresh there
  | _ => exact self _ _

/-- **A deposit a batch took is not reclaimed**: its lamports are an account's. -/
#tooth tooth_reclaim_a_taken_deposit : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} {i : Nat}, i < v.inbox → Moves H Q signs now v ps v' →
    v'.reclaimed ≠ i :: v.reclaimed := by
  intro now v v' ps i taken m
  have self : ∀ {α : Type} (x : α) (l : List α), l ≠ x :: l := fun x l e => by have := congrArg List.length e; simp at this
  cases m with
  | reclaim j _ _ _ un => intro e; have := (List.cons.inj e).1; omega
  | _ => exact self _ _

/-- **No batch settles in a frozen vault**, and nobody deposits into one. -/
#tooth tooth_frozen_takes_nothing : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)}, v.frozen = true → Moves H Q signs now v ps v' →
    v'.root = v.root ∧ v'.deposits = v.deposits ∧ v'.exits = v.exits :=
  fun f m => ⟨(frozen_for_good m f).2.1, (frozen_for_good m f).2.2.1, (frozen_for_good m f).2.2.2.2⟩

/-- **Nobody escapes with more than an account has.** A record under the root that says so is the account's own. -/
#tooth tooth_forged_escape : ¬ Broken H Q → ∀ {v : Vault} {s : L2State}, Under H Q v s → ∀ {i : Nat} {R : List Dg}, (∀ e ∈ s.accounts, enc e.1 e.2 ≠ R) →
    ¬ Opens H Q v.root i R :=
  fun nb _ _ u _ _ no h => let ⟨e, m, _, q⟩ := opens_account nb u h; no e m q

#assert_std_axioms reached_kept windout_no_double_claim frozen_for_good opens_account left_is windout_solvent account_opens
  no_permanent_lock_under_dead_committee tooth_no_early_freeze tooth_double_escape tooth_reclaim_a_taken_deposit tooth_frozen_takes_nothing
  tooth_forged_escape

end PanZk.Zkvm.SolanaSquared.Book
