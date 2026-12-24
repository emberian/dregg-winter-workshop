-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Zkvm.Rights

/-!
# A component as an account of the ledger

An account under a key (`VkAccount`) stands for a `Component` of `PanZk.Zkvm.Rights` when its commitment is of the
component's state and its port has no less than the component holds (`Stands`). The key is the component's (`KeyOf`) when a
step of the component is read from every proof under it, and every step has a proof.

* `leg_stands`: a leg that the ledger takes is a step of the component at the ledger's slot, moving what the step moves, a
  holder's only where the holder asked for that step in that transaction; and the account stands for the component after it.
  Otherwise the proof was read as a step from another state with the same commitment. So what `Honors` says of every step
  is so of every leg, whoever sends it.
* `step_is_taken`: the ledger takes every step of the component, and refuses none for what the account holds.
  `tick_is_taken`: anybody brings the component's time to the slot. `claim_is_taken`: a holder's claim that can be given up
  is a leg that the ledger takes, and it pays out of the account what the terms say.

A claim that is an asset of the ledger (`Terms.hand`) needs no signature under the key. `handed_in_was_held`: the ledger
clears an action only when what a leg takes in was given up by the writes and the other legs of the same action. So an
asset is handed in by an account that had it, as far as the action's evidence for its writes is that account's word, which
is the backend's to say. `leg_is_met`: what a leg pays out goes to the rest of its action, the fee included. That the asset
is the component's own to give out is a premise: a mint of the ledger that somebody can still write makes more of it.

The port has each asset once (`Tidy`), which an account keeps (`tidy_adjust`): the ledger asks that no entry of a port is
below zero, and of a tidy port the entries are the amounts.

What the ledger gives a component, by this: any number of assets in one account, and the slot of each leg. What these
theorems do not say: that the account keeps its key; that the component's time is not ahead of the ledger's when the
account is made; to which account of its action a step pays; and that a holder knows the state behind the commitment,
without which it has no proof to send.
-/

namespace PanZk.Zkvm.Rights.Ledger

open PanZk.Bushel (DeltaVec)
open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

variable {P S K H : Type}

/-- A port that has each asset once. -/
def Tidy (x : Balances) : Prop := (x.map Prod.fst).Nodup

theorem net_absent {a : Asset} : ∀ {x : Balances}, a ∉ x.map Prod.fst → net x a = 0
  | [], _ => rfl
  | (b, n) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [net, net_absent h.2, ite_eq_right (fun e => h.1 e.symm)]; rfl

theorem net_of_mem {a : Asset} {m : Int} : ∀ {x : Balances}, Tidy x → (a, m) ∈ x → net x a = m
  | (b, n) :: l, t, h => by
    have t' := List.nodup_cons.mp t
    rcases List.mem_cons.mp h with e | e
    · cases e
      rw [net, net_absent t'.1]; simp
    · have here : a ∈ l.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) e
      have ne : b ≠ a := fun q => by subst q; exact t'.1 here
      rw [net, ite_eq_right ne, net_of_mem t'.2 e]; omega

theorem keys_bump (a : Asset) (n : Int) {k : Asset} :
    ∀ {l : Balances}, k ∈ (bump a n l).map Prod.fst → k = a ∨ k ∈ l.map Prod.fst
  | [], h => by simp only [bump, List.map_cons, List.map_nil, List.mem_singleton] at h; exact .inl h
  | (b, m) :: l, h => by
    unfold bump at h
    split at h
    · exact .inr h
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with e | e
      · exact .inr (.inl e)
      · rcases keys_bump a n e with q | q
        · exact .inl q
        · exact .inr (.inr q)

theorem tidy_bump (a : Asset) (n : Int) : ∀ {l : Balances}, Tidy l → Tidy (bump a n l)
  | [], _ => by simp [bump, Tidy]
  | (b, m) :: l, t => by
    have t' := List.nodup_cons.mp t
    unfold bump
    split
    · exact t
    · rename_i ne
      refine List.nodup_cons.mpr ⟨fun h => ?_, tidy_bump a n t'.2⟩
      rcases keys_bump a n h with q | q
      · exact ne q
      · exact t'.1 q

theorem tidy_adjust : ∀ (x : Balances) {port : Balances}, Tidy port → Tidy (adjust port x)
  | [], _, t => t
  | (b, n) :: x, port, t => by
    show Tidy (adjust (bump b n port) x)
    exact tidy_adjust x (tidy_bump b n t)

theorem solvent_of {x : Balances} (t : Tidy x) (h : ∀ a, 0 ≤ net x a) : solvent x = true := by
  unfold solvent
  rw [List.all_eq_true]
  intro e he
  have := net_of_mem (a := e.1) (m := e.2) t he
  have := h e.1
  simp only [decide_eq_true_eq]; omega

/-- The account `v` is the component in the state `s`: its commitment is of `s`, and its port has no less than the component
holds. It may have more: anybody can pay into an account. -/
structure Stands (c : Component S Asset K H) (com : S → Digest) (v : VkAccount) (s : S) : Prop where
  commitment : v.commitment = com s
  tidy : Tidy v.port
  port : ∀ a, (c.held s a : Int) ≤ net v.port a

/-- **The key is the component's.** From a proof under it a step of the component is read, between the two commitments, at
the ledger's slot, which moves what the leg moves, and which a holder makes only where the holder asked for that very step
in that transaction (`says`). And every such step has a proof (`proves`): nobody is kept from a step of the component for
want of one. `asked h tx s x t` is the holder's word for the step from `s` to `t`: its signature on what the step does, or,
for a claim that is an asset, nothing, since the ledger takes the asset from an account only by that account's own word. -/
structure KeyOf (be : Backend P) (vk : Digest) (c : Component S Asset K H) (com : S → Digest)
    (asked : H → Digest → S → Act H Asset → S → Prop) where
  read : LegStatement → P → S × Act H Asset × S
  says : ∀ (st : LegStatement) (proof : P), be.leg vk st proof = true →
    com (read st proof).1 = st.before ∧ com (read st proof).2.2 = st.after ∧
      c.step (read st proof).1 (read st proof).2.1 (read st proof).2.2 ∧ c.now (read st proof).2.2 = st.slot ∧
      (∀ h, (read st proof).2.1.who = some h →
        asked h st.tx (read st proof).1 (read st proof).2.1 (read st proof).2.2) ∧
      ∀ a, DeltaVec.net st.deltas a = ((read st proof).2.1.put a : Int) - (read st proof).2.1.out a
  proves : ∀ (s : S) (x : Act H Asset) (t : S) (tx : Digest) (key : Key) (nonce : Nat), c.step s x t →
    (∀ h, x.who = some h → asked h tx s x t) →
    ∃ ds proof, (∀ a, DeltaVec.net ds a = (x.put a : Int) - x.out a) ∧
      be.leg vk ⟨tx, key, nonce, c.now t, com s, com t, ds⟩ proof = true

variable {be : Backend P} {c : Component S Asset K H} {com : S → Digest} {asked : H → Digest → S → Act H Asset → S → Prop} {inv : S → Prop}

/-- **A leg that the ledger takes is a step of the component**, at the ledger's slot, a holder's only where the holder asked
for it, and it moves what the step moves; and the account stands for the component after it as before. Or the proof was
read as a step from another state, which has the commitment of the account's. -/
theorem leg_stands {v : VkAccount} (key : KeyOf be v.vk c com asked) (hon : Honors c inv) {s : S} (i : inv s)
    (st : Stands c com v s) {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (at_ : get g.key l = some (.vk v)) (h : leg be tx slot l g = some l') :
    ((key.read (v.states tx slot g) g.proof).1 ≠ s ∧ com (key.read (v.states tx slot g) g.proof).1 = com s) ∨
      ∃ x t, c.step s x t ∧ c.now t = slot ∧ (∀ who, x.who = some who → asked who tx s x t) ∧ inv t ∧
        (∀ a, DeltaVec.net g.deltas a = (x.put a : Int) - x.out a) ∧
        get g.key l' = some (.vk (v.after g)) ∧ Stands c com (v.after g) t := by
  obtain ⟨w, e, ok, _, rfl⟩ := leg_some h
  rw [at_] at e
  cases e
  obtain ⟨cs, ct, step, time, sig, mv⟩ := key.says (v.states tx slot g) g.proof ok
  by_cases q : (key.read (v.states tx slot g) g.proof).1 = s
  · rw [q] at step sig
    refine .inr ⟨_, _, step, time, sig, hon.keeps i step, mv, by rw [get_put]; simp, ct.symm, tidy_adjust _ st.tidy,
      fun a => ?_⟩
    show (c.held _ a : Int) ≤ net (adjust v.port (ofDeltas g.deltas)) a
    have m : DeltaVec.net g.deltas a = _ := mv a
    have b := hon.balance i step a
    have p := st.port a
    rw [net_adjust, net_ofDeltas]; omega
  · exact .inl ⟨q, cs.trans st.commitment⟩

/-- **The ledger takes every step of the component**, in the slot that is the component's time after it: there is a leg for
it, and the account stands for the component after it. The ledger refuses none for what the account holds. -/
theorem step_is_taken {v : VkAccount} (key : KeyOf be v.vk c com asked) (hon : Honors c inv) {s t : S} {x : Act H Asset}
    (i : inv s) (st : Stands c com v s) (step : c.step s x t) {tx : Digest} (sig : ∀ who, x.who = some who → asked who tx s x t)
    {l : Ledger} {k : Key} (at_ : get k l = some (.vk v)) :
    ∃ g : Leg P, g.key = k ∧ leg be tx (c.now t) l g = some (put k (.vk (v.after g)) l) ∧ inv t ∧
      Stands c com (v.after g) t ∧ ∀ a, DeltaVec.net g.deltas a = (x.put a : Int) - x.out a := by
  obtain ⟨ds, proof, mv, ok⟩ := key.proves s x t tx k v.nonce step sig
  have fits : ∀ a, (c.held t a : Int) ≤ net (adjust v.port (ofDeltas ds)) a := fun a => by
    have m := mv a
    have b := hon.balance i step a
    have p := st.port a
    rw [net_adjust, net_ofDeltas]; omega
  have tidy : Tidy (adjust v.port (ofDeltas ds)) := tidy_adjust _ st.tidy
  refine ⟨⟨k, com t, ds, proof, 0⟩, rfl, ?_, hon.keeps i step, ⟨rfl, tidy, fits⟩, mv⟩
  have ok' : be.leg v.vk (v.states tx (c.now t) (⟨k, com t, ds, proof, 0⟩ : Leg P)) proof = true := by
    show be.leg v.vk ⟨tx, k, v.nonce + 0, c.now t, v.commitment, com t, ds⟩ proof = true
    rw [st.commitment]; exact ok
  have sol : solvent (v.after (⟨k, com t, ds, proof, 0⟩ : Leg P)).port = true :=
    solvent_of tidy fun a => Int.le_trans (Int.natCast_nonneg _) (fits a)
  unfold leg
  rw [at_]
  simp only [ok', sol, inKey_zero, Bool.and_self, ite_true]

/-- **Anybody brings the component's time to the slot**, by a leg that moves nothing. -/
theorem tick_is_taken {v : VkAccount} (key : KeyOf be v.vk c com asked) (hon : Honors c inv) {s : S} (i : inv s)
    (st : Stands c com v s) (tx : Digest) {slot : Nat} (later : c.now s ≤ slot) {l : Ledger} {k : Key}
    (at_ : get k l = some (.vk v)) :
    ∃ (g : Leg P) (t : S), g.key = k ∧ leg be tx slot l g = some (put k (.vk (v.after g)) l) ∧ inv t ∧
      Stands c com (v.after g) t ∧ c.now t = slot ∧ (∀ h j, c.has t h j = c.has s h j) ∧ ∀ a, DeltaVec.net g.deltas a = 0 := by
  obtain ⟨x, t, step, free, now, has⟩ := hon.ticks slot i later
  obtain ⟨g, gk, taken, it, stands, mv⟩ :=
    step_is_taken key hon i st step (tx := tx) (fun who w => by rw [free.1] at w; cases w) at_
  rw [now] at taken
  exact ⟨g, t, gk, taken, it, stands, now, has, fun a => by rw [mv a, free.2.2.1 a, free.2.2.2 a]; rfl⟩

/-- **A holder's claim that can be given up is taken by the ledger**, in a transaction in which the holder asked for it:
there is a leg that pays out of the account exactly what the terms say and takes in what they ask, whatever legs anybody
sent before. -/
theorem claim_is_taken {v : VkAccount} (key : KeyOf be v.vk c com asked) (hon : Honors c inv) {s : S} (i : inv s)
    (st : Stands c com v s) (who : H) (j : K) {p : Asset → Nat} (n : Nat) (can : (c.terms j).exit (c.view j s) = some p)
    (pos : 0 < n) (has : n ≤ c.has s who j) {tx : Digest}
    (sig : ∀ (x : Act H Asset) (t : S), c.step s x t → x.who = some who → x.to = some who → (∀ a, x.out a = n * p a) →
      (∀ a, x.put a = n * (c.terms j).hand a) → c.has t who j + n = c.has s who j → asked who tx s x t)
    {l : Ledger} {k : Key} (at_ : get k l = some (.vk v)) :
    ∃ (g : Leg P) (t : S), g.key = k ∧ leg be tx (c.now s) l g = some (put k (.vk (v.after g)) l) ∧ inv t ∧
      Stands c com (v.after g) t ∧ c.has t who j + n = c.has s who j ∧
      ∀ a, DeltaVec.net g.deltas a = ((n * (c.terms j).hand a : Nat) : Int) - (n * p a : Nat) := by
  obtain ⟨x, t, step, w, to, out, put_, hk, _, now, _⟩ := hon.collects who j n i can pos has
  obtain ⟨g, gk, taken, it, stands, mv⟩ :=
    step_is_taken key hon i st step (tx := tx)
      (fun who' w' => by rw [w] at w'; cases w'; exact sig x t step w to out put_ hk) at_
  rw [now] at taken
  exact ⟨g, t, gk, taken, it, stands, hk, fun a => by rw [mv a, out a, put_ a]⟩

/-! ## The action that a leg is in -/

/-- What the other parts of an action add to the ledger and take out of it: its writes, its other legs, its exits and its
fee. -/
def rest (e : Exec P) (written : Balances) (pre post : List (Leg P)) : Balances :=
  written ++ (pre ++ post).flatMap (fun g => ofDeltas g.deltas) ++ amounts e.exits ++ [(native, (e.fee : Int))]

theorem net_amounts_nonneg (a : Asset) : ∀ x : List (Asset × Nat), 0 ≤ net (amounts x) a
  | [] => Int.le_refl 0
  | (b, n) :: x => by
    have ih := net_amounts_nonneg a x
    show 0 ≤ (if b = a then (n : Int) else 0) + net (amounts x) a
    split <;> omega

/-- **What a leg moves, the rest of its action moves the other way.** What a component pays out goes to the writes, the
other legs, the exits and the fee of the action that its leg is in, and to nothing else; what it takes in came from them. -/
theorem leg_is_met {e : Exec P} {written : Balances} (bal : balanced (flow e written) = true) {pre post : List (Leg P)}
    {g : Leg P} (at_ : e.legs = pre ++ g :: post) (a : Asset) :
    net (rest e written pre post) a + DeltaVec.net g.deltas a = 0 := by
  have b := balanced_net bal a
  unfold flow at b
  rw [at_] at b
  simp only [rest, List.flatMap_append, List.flatMap_cons, net_append] at b ⊢
  rw [net_ofDeltas] at b
  omega

/-- **What a leg takes in was given up by accounts of the same action**: its writes and its other legs lose no less of the
asset than the leg takes in. So a claim that is an asset is handed in by an account that had it, by the evidence of that
action's writes or by a proof under the other account's key, and by nothing else. -/
theorem handed_in_was_held {e : Exec P} {written : Balances} (bal : balanced (flow e written) = true)
    {pre post : List (Leg P)} {g : Leg P} (at_ : e.legs = pre ++ g :: post) (a : Asset) :
    net written a + net ((pre ++ post).flatMap fun g => ofDeltas g.deltas) a + DeltaVec.net g.deltas a ≤ 0 := by
  have m := leg_is_met bal at_ a
  have x := net_amounts_nonneg a e.exits
  simp only [rest, net_append] at m
  have f : 0 ≤ net [(native, (e.fee : Int))] a := by
    simp only [net]
    split <;> omega
  omega

end PanZk.Zkvm.Rights.Ledger
