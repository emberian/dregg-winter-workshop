-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PrivateL3Svm

/-!
# Ledgers in ledgers, of the kernel itself

A tower of ledgers: number `i + 1` is an account of a key, `child i`, in number `i`, and settles there. Each runs by the kernel, `SolanaSquared.apply`, under rules and verifiers of its own, and goes on between
two settlements. `Step` is what happens in such a tower: some ledger takes an action that is no settlement of its child's, or takes one.

`ledgers_at_any_depth`: after any steps, of any number, in any ledgers of the tower and in any order,

* every ledger holds of each asset as much more as its own vault has gained, the top one too, whose vault is Solana's;
* every parent's port for its child covers what the child held when it last settled exactly as it did at the start.

So of each asset nothing is made at any depth. `FractalSolanaSquared.fractal_conservation_all_depths` says such a thing of a tree of balances, in which a child may also lie about itself; this one is about the kernel.

What it asks of a tower: a child's account changes by its settlements alone (`apart`). The account's key is that of the child's book, so whoever has a proof under it has settled; that is the book's soundness and
not this file's. Lamports that somebody sends to a child's account are its deposits, and come in by a settlement.
-/

namespace PanZk.Zkvm.LedgersAtAnyDepth
open PanZk.Zkvm.SolanaSquared (L2State Config Backend Action Exec Leg Key Asset net supply apply applyAll ofDeltas get apply_conserves)
open PanZk.Zkvm.PrivateL3 (vault_gains private_l3_cannot_inflate_public_l2)

set_option autoImplicit false

/-- Each ledger of the tower as it is, and as it was when its parent last took a settlement of it. -/
structure Tower where
  live : Nat → L2State
  settled : Nat → L2State

/-- The states, with another at `i`. -/
def with_ (f : Nat → L2State) (i : Nat) (s : L2State) : Nat → L2State := fun j => if j = i then s else f j

theorem with_same (f : Nat → L2State) (i : Nat) (s : L2State) : with_ f i s i = s := if_pos rfl
theorem with_other (f : Nat → L2State) {i j : Nat} (s : L2State) (ne : j ≠ i) : with_ f i s j = f j := if_neg ne

variable {P : Nat → Type} (cfg : Nat → Config) (be : ∀ i, Backend (P i)) (child : Nat → Key)

/-- What happens in a tower. -/
inductive Step (w : Tower) : Tower → Prop where
  /-- The ledger `i` takes an action, and its child's account is as it was. -/
  | act (i : Nat) (a : Action (P i)) {s : L2State} (h : apply (cfg i) (be i) (w.live i) a = some s) (apart : get (child i) s.accounts = get (child i) (w.live i).accounts) :
      Step w ⟨with_ w.live i s, w.settled⟩
  /-- The ledger `i` takes a transaction with one leg of its child's account, which moves what the child's vault gained since it settled last. -/
  | settle (i : Nat) (e : Exec (P i)) {s : L2State} (h : apply (cfg i) (be i) (w.live i) (.exec e) = some s) {g : Leg (P i)} {gs hs : List (Leg (P i))} (mine : e.legs = gs ++ g :: hs)
      (once : g.key ∉ gs.map (·.key) ∧ g.key ∉ hs.map (·.key)) (plain : e.writes = []) (its : g.key = child i)
      (moves : ∀ a, net (ofDeltas g.deltas) a = net (w.live (i + 1)).vault a - net (w.settled (i + 1)).vault a) :
      Step w ⟨with_ w.live i s, with_ w.settled (i + 1) (w.live (i + 1))⟩

/-- Steps, one after another. -/
inductive Steps : Tower → Tower → Prop where
  | done (w : Tower) : Steps w w
  | step {w m t : Tower} (s : Step cfg be child w m) (rest : Steps m t) : Steps w t

/-- What a tower of `n` ledgers keeps: `made` is what each ledger holds beyond its vault, and `slack` what each port has beyond what its child had when it settled. -/
structure Keeps (n : Nat) (made slack : Nat → Asset → Int) (w : Tower) : Prop where
  /-- Every vault counts every asset. -/
  counts : ∀ i a, (cfg i).counted a = true
  ran : ∀ i, ∃ acts, applyAll (cfg i) (be i) (w.settled i) acts = some (w.live i)
  held : ∀ i a, supply (w.live i) a - net (w.live i).vault a = made i a
  port : ∀ i, i < n → ∃ v, get (child i) (w.live i).accounts = some (.vk v) ∧ ∀ a, net v.port a - supply (w.settled (i + 1)) a = slack i a

variable {cfg be child}

theorem applyAll_snoc {Q : Type} {c : Config} {b : Backend Q} {m t : L2State} {a : Action Q} (h : apply c b m a = some t) : ∀ {acts : List (Action Q)} {s : L2State}, applyAll c b s acts = some m →
    applyAll c b s (acts ++ [a]) = some t
  | [], s, r => by obtain rfl := Option.some.inj r; simp only [List.nil_append, applyAll, h]
  | x :: xs, s, r => by
    simp only [List.cons_append, applyAll] at r ⊢
    split at r
    · cases r
    · exact applyAll_snoc h r

theorem Keeps.step {n : Nat} {made slack : Nat → Asset → Int} {w w' : Tower} (k : Keeps cfg be child n made slack w) (s : Step cfg be child w w') : Keeps cfg be child n made slack w' := by
  cases s with
  | act i a h apart =>
    refine ⟨k.counts, fun j => ?_, fun j b => ?_, fun j lt => ?_⟩ <;> by_cases q : j = i <;> dsimp only
    · subst q; rw [with_same]; obtain ⟨acts, r⟩ := k.ran j; exact ⟨_, applyAll_snoc h r⟩
    · rw [with_other _ _ q]; exact k.ran j
    · subst q; rw [with_same]; have := apply_conserves h b (k.counts _ b); have := k.held j b; omega
    · rw [with_other _ _ q]; exact k.held j b
    · subst q; rw [with_same, apart]; exact k.port j lt
    · rw [with_other _ _ q]; exact k.port j lt
  | settle i e h mine once plain its moves =>
    refine ⟨k.counts, fun j => ?_, fun j b => ?_, fun j lt => ?_⟩ <;> dsimp only
    · by_cases p : j = i + 1
      · subst p; rw [with_same, with_other _ _ (by omega)]; exact ⟨[], rfl⟩
      · rw [with_other _ _ p]
        by_cases q : j = i
        · subst q; rw [with_same]; obtain ⟨acts, r⟩ := k.ran j; exact ⟨_, applyAll_snoc h r⟩
        · rw [with_other _ _ q]; exact k.ran j
    · by_cases q : j = i
      · subst q; rw [with_same]; have := apply_conserves h b (k.counts _ b); have := k.held j b; omega
      · rw [with_other _ _ q]; exact k.held j b
    · by_cases q : j = i
      · subst q
        obtain ⟨v, there, slack_⟩ := k.port j lt
        obtain ⟨acts, r⟩ := k.ran (j + 1)
        obtain ⟨v', after, -, same⟩ := (private_l3_cannot_inflate_public_l2 h mine once plain (its ▸ there) r
          (fun a => by have := (vault_gains a acts r (k.counts _ a)).2; rw [moves a, this]; omega)).2
        rw [with_same, with_same]
        exact ⟨v', its ▸ after, fun a => (same a).trans (slack_ a)⟩
      · rw [with_other _ _ q, with_other _ _ (by omega)]; exact k.port j lt

theorem Keeps.steps {n : Nat} {made slack : Nat → Asset → Int} {w w' : Tower} (s : Steps cfg be child w w') (k : Keeps cfg be child n made slack w) : Keeps cfg be child n made slack w' := by
  induction s with
  | done => exact k
  | step s _ ih => exact ih (k.step s)

/-- **Nothing is made at any depth.** A tower whose ledgers have settled, `n` of them each with an account for the next: after any steps every ledger holds as much more as its vault gained, and every port covers
its child's last settled state as it did. -/
theorem ledgers_at_any_depth {n : Nat} {w w' : Tower} (counts : ∀ i a, (cfg i).counted a = true) (settled : w.settled = w.live) (has : ∀ i, i < n → ∃ v, get (child i) (w.live i).accounts = some (.vk v)) (s : Steps cfg be child w w') :
    (∀ i a, supply (w'.live i) a - supply (w.live i) a = net (w'.live i).vault a - net (w.live i).vault a) ∧
    ∀ i, i < n → ∀ v, get (child i) (w.live i).accounts = some (.vk v) → ∃ v', get (child i) (w'.live i).accounts = some (.vk v') ∧
      ∀ a, net v'.port a - supply (w'.settled (i + 1)) a = net v.port a - supply (w.live (i + 1)) a := by
  have port : ∀ i, ∃ p : Asset → Int, i < n → ∃ v, get (child i) (w.live i).accounts = some (.vk v) ∧ ∀ a, net v.port a = p a := fun i => by
    by_cases lt : i < n
    · obtain ⟨v, h⟩ := has i lt; exact ⟨fun a => net v.port a, fun _ => ⟨v, h, fun _ => rfl⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h lt⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice port
  have k := Keeps.steps (n := n) (made := fun i a => supply (w.live i) a - net (w.live i).vault a) (slack := fun i a => p i a - supply (w.live (i + 1)) a) s
    ⟨counts, fun i => ⟨[], by rw [settled]; rfl⟩, fun _ _ => rfl, fun i lt => by obtain ⟨v, h, e⟩ := hp i lt; exact ⟨v, h, fun a => by rw [settled, e a]⟩⟩
  refine ⟨fun i a => by have := k.held i a; omega, fun i lt v there => ?_⟩
  obtain ⟨v', h', e'⟩ := k.port i lt
  obtain ⟨v₀, h₀, e₀⟩ := hp i lt
  rw [there] at h₀
  obtain rfl := SolanaSquared.Account.vk.inj (Option.some.inj h₀)
  exact ⟨v', h', fun a => by rw [e' a, ← e₀ a]⟩

#assert_std_axioms ledgers_at_any_depth

end PanZk.Zkvm.LedgersAtAnyDepth
