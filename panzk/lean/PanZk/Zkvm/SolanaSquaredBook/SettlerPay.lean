-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.BatchRecord
import PanZk.Zkvm.SolanaSquaredBook.WindOut

/-!
# Who is paid for settling a batch

L1 settles a batch of a step ledger beside an account in which the batch was run, or its proof checked, in as many calls as that takes (some
ninety for a proof). Each of those calls is signed by whoever opened the account. The settlement itself is one more call, and once the
account is done anybody who may settle can send it.

An exit addressed to `settlerName` is for the work. This file is the vault of `WindOut` with those accounts beside it (`Desk`). The rule is
a parameter: whom a settlement notes for the exits of its batch, given who opened the account and who signed the settlement.

* `settler_is_who_carried`: under `opener`, the rule of `bridge.rs`, the key noted for an exit signed every call of the account that settled its
  batch, and nobody else signed one. So who signs the settlement, or the claim, changes nothing about who is paid.
* `no_work_no_pay`: a key that signed no call of any such account is paid no settler's exit.
* `paying_the_signer_robs`: under the rule that pays the settlement's signer, somebody else can do all the calls, however many, and be paid
  nothing. It is the race of `Dreggference.RowService.Handoff.closing_race`.
* `desk_vault`: whoever is noted, the vault inside is one of `WindOut`'s, so nothing is paid twice there and it stays solvent.

The signatures, and that a settlement names a finished account of its own batch, are what `bridge.rs` checks; here they are premises of the
steps. That a batch has such an exit, and that it is enough for the calls, is for who makes and who certifies the batch.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- The 32 bytes `SSQ exit to whoever settled this`, as the ledger has an address (`bridge_vault::SETTLER`). -/
def settlerName : Dg := ⟨0x7469786520515353#64, 0x656f6877206f7420#64, 0x7474657320726576#64, 0x736968742064656c#64⟩

#guard [settlerName.a, settlerName.b, settlerName.c, settlerName.d].flatMap (fun w => (List.range 8).map fun i => (w.toNat >>> (8 * i)) % 256) ==
  "SSQ exit to whoever settled this".toUTF8.toList.map (·.toNat)

/-- An account in which a batch is run or its proof is checked. -/
structure Carried where
  opener : Dg
  done : Bool

/-- The vault, the accounts of the work by number, whom each exit's settlement noted, and every call of the work: its signer and
the account's number. -/
structure Desk where
  v : Vault
  work : List Carried
  noted : List Dg
  calls : List (Dg × Nat)

/-- Whom a settlement notes, by who opened the account and who signed the settlement. -/
abbrev Rule := Dg → Dg → Dg

def opener : Rule := fun o _ => o
def signer : Rule := fun _ s => s

/-- Whom exit `i`, addressed to `to`, is paid to. -/
def Desk.payee (d : Desk) (i : Nat) (to : Dg) : Dg := if to = settlerName then d.noted.getD i to else to

/-- One instruction signed by `by_`, with whom it pays. -/
inductive Does (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (rule : Rule) (now : Nat) (by_ : Dg) : Desk → List (Dg × Nat) → Desk → Prop where
  | opens (d : Desk) : Does H Q N vault rule now by_ d [] { d with work := d.work ++ [⟨by_, false⟩], calls := (by_, d.work.length) :: d.calls }
  | carries (d : Desk) (j : Nat) (done : Bool) (is : d.work[j]? = some ⟨by_, false⟩) :
      Does H Q N vault rule now by_ d [] { d with work := d.work.set j ⟨by_, done⟩, calls := (by_, j) :: d.calls }
  | settles (d : Desk) (j : Nat) (o : Dg) (is : d.work[j]? = some ⟨o, true⟩) (inbox : Nat) (es : List (Dg × Nat)) (root : Dg)
      (m : Moves H Q N vault now d.v [] { d.v with inbox := inbox, exits := d.v.exits ++ es, root := root, settledAt := now }) :
      Does H Q N vault rule now by_ d []
        { d with v := { d.v with inbox := inbox, exits := d.v.exits ++ es, root := root, settledAt := now }, noted := d.noted ++ es.map fun _ => rule o by_ }
  | claims (d : Desk) (i : Nat) (to : Dg) (n : Nat) (is : d.v.exits[i]? = some (to, n)) (fresh : i ∉ d.v.claimed) (rich : n ≤ d.v.lamports) :
      Does H Q N vault rule now by_ d [(d.payee i to, n)] { d with v := { d.v with claimed := i :: d.v.claimed, lamports := d.v.lamports - n } }
  /-- A deposit, the freeze, and what a frozen vault pays. -/
  | rest (d : Desk) (ps : List (Dg × Nat)) (v' : Vault) (m : Moves H Q N vault now d.v ps v') (exits : v'.exits = d.v.exits)
      (claimed : v'.claimed = d.v.claimed) : Does H Q N vault rule now by_ d ps { d with v := v' }

/-- A desk some instructions led to from an opened vault. -/
inductive Led (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (rule : Rule) : Desk → Prop where
  | opened (root : Dg) (now lease wind : Nat) : Led H Q N vault rule ⟨⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0, []⟩, [], [], []⟩
  | then_ {d d' : Desk} {ps : List (Dg × Nat)} (now : Nat) (by_ : Dg) (h : Led H Q N vault rule d) (m : Does H Q N vault rule now by_ d ps d') :
      Led H Q N vault rule d'

/-- **The vault inside is the vault of `WindOut`**, whatever the rule: `windout_no_double_claim`, `windout_solvent` and the others are of it. -/
theorem desk_vault {rule : Rule} {d : Desk} (h : Led H Q N vault rule d) : Reached H Q N vault d.v := by
  induction h with
  | opened root now lease wind => exact .opened root now lease wind
  | then_ now by_ _ m ih =>
    cases m with
    | opens => exact ih
    | carries => exact ih
    | settles j o is inbox es root m => exact .then_ now ih m
    | claims i to n is fresh rich => exact .then_ now ih (.claim _ i to n is fresh rich)
    | rest ps v' m => exact .then_ now ih m

/-- `w` signed every call of the finished account `j`, one at least, and nobody else signed any. -/
def Did (d : Desk) (w : Dg) (j : Nat) : Prop := d.work[j]? = some ⟨w, true⟩ ∧ (w, j) ∈ d.calls ∧ ∀ s, (s, j) ∈ d.calls → s = w

private structure Fair (d : Desk) : Prop where
  own : ∀ j c, d.work[j]? = some c → (c.opener, j) ∈ d.calls ∧ ∀ s, (s, j) ∈ d.calls → s = c.opener
  within : ∀ s j, (s, j) ∈ d.calls → j < d.work.length
  length : d.noted.length = d.v.exits.length
  noted : ∀ w ∈ d.noted, ∃ j : Nat, d.work[j]? = some ⟨w, true⟩

private theorem led_fair {d : Desk} (h : Led H Q N vault opener d) : Fair d := by
  induction h with
  | opened => exact ⟨by simp, by simp, rfl, by simp⟩
  | @then_ d d' ps now by_ _ m k =>
    cases m with
    | opens =>
      refine ⟨fun j c is => ?_, fun s j m => ?_, k.length, fun w m => ?_⟩
      · by_cases q : j < d.work.length
        · rw [List.getElem?_append_left q] at is
          obtain ⟨a, b⟩ := k.own j c is
          refine ⟨List.mem_cons_of_mem _ a, fun s m => ?_⟩
          rcases List.mem_cons.1 m with e | m
          · exact absurd (Prod.mk.inj e).2 (Nat.ne_of_lt q)
          · exact b s m
        · have e : j = d.work.length := by
            have := (List.getElem?_eq_some_iff.1 is).1
            simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
          subst e
          simp only [List.getElem?_concat_length, Option.some.injEq] at is
          subst is
          refine ⟨List.mem_cons_self, fun s m => ?_⟩
          rcases List.mem_cons.1 m with e | m
          · exact (Prod.mk.inj e).1
          · exact absurd (k.within s _ m) (Nat.lt_irrefl _)
      · simp only [List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_cons.1 m with e | m
        · rw [(Prod.mk.inj e).2]; omega
        · have := k.within s j m; omega
      · obtain ⟨j, is⟩ := k.noted w m
        exact ⟨j, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 is).1]; exact is⟩
    | carries j done is =>
      have lt := (List.getElem?_eq_some_iff.1 is).1
      refine ⟨fun i c h => ?_, fun s i m => ?_, k.length, fun w m => ?_⟩
      · by_cases q : j = i
        · subst q
          simp only [List.getElem?_set_self lt, Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_self, fun s m => ?_⟩
          rcases List.mem_cons.1 m with e | m
          · exact (Prod.mk.inj e).1
          · exact (k.own j _ is).2 s m
        · simp only [List.getElem?_set_ne q] at h
          obtain ⟨a, b⟩ := k.own i c h
          refine ⟨List.mem_cons_of_mem _ a, fun s m => ?_⟩
          rcases List.mem_cons.1 m with e | m
          · exact absurd (Prod.mk.inj e).2.symm q
          · exact b s m
      · simp only [List.length_set]
        rcases List.mem_cons.1 m with e | m
        · rw [(Prod.mk.inj e).2]; exact lt
        · exact k.within s i m
      · obtain ⟨i, h⟩ := k.noted w m
        have q : j ≠ i := by
          intro q; subst q; rw [is] at h; simp at h
        exact ⟨i, by simp only [List.getElem?_set_ne q]; exact h⟩
    | settles j o is inbox es root m =>
      refine ⟨k.own, k.within, by simp only [List.length_append, List.length_map, k.length], fun w m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact k.noted w m
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 m
        exact ⟨j, is⟩
    | claims => exact ⟨k.own, k.within, k.length, k.noted⟩
    | rest ps v' m exits claimed => exact ⟨k.own, k.within, by rw [exits]; exact k.length, k.noted⟩

/-- **The settler is who carried the batch.** Whoever signs whatever, a claim of an exit to the settler pays one key, and that key signed
every call of a finished account of the work while nobody else signed any. -/
theorem settler_is_who_carried {d d' : Desk} (h : Led H Q N vault opener d) {i n now : Nat} {by_ : Dg} {ps : List (Dg × Nat)}
    (m : Does H Q N vault opener now by_ d ps d') (is : d.v.exits[i]? = some (settlerName, n)) (fresh : i ∉ d.v.claimed) (paid : i ∈ d'.v.claimed) :
    ∃ w j, ps = [(w, n)] ∧ Did d w j := by
  have k := led_fair h
  cases m with
  | opens => exact absurd paid fresh
  | carries => exact absurd paid fresh
  | settles => exact absurd paid fresh
  | rest _ _ _ _ claimed => rw [show _ = _ from claimed] at paid; exact absurd paid fresh
  | claims i' to n' is' =>
    rcases List.mem_cons.1 paid with rfl | q
    · rw [is] at is'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj is')
      have lt : i < d.noted.length := by rw [k.length]; exact (List.getElem?_eq_some_iff.1 is).1
      obtain ⟨j, hj⟩ := k.noted d.noted[i] (List.getElem_mem lt)
      refine ⟨d.noted[i], j, ?_, hj, k.own j _ hj⟩
      simp only [Desk.payee, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    · exact absurd q fresh

/-- **No work, no pay.** -/
theorem no_work_no_pay {d d' : Desk} (h : Led H Q N vault opener d) {i n now : Nat} {by_ k : Dg} {ps : List (Dg × Nat)}
    (m : Does H Q N vault opener now by_ d ps d') (is : d.v.exits[i]? = some (settlerName, n)) (fresh : i ∉ d.v.claimed) (paid : i ∈ d'.v.claimed)
    (idle : ∀ j, (k, j) ∉ d.calls) : ∀ x ∈ ps, x.1 ≠ k := by
  obtain ⟨w, j, rfl, did⟩ := settler_is_who_carried h m is fresh paid
  intro x hx e
  obtain rfl := List.mem_singleton.1 hx
  subst e
  exact idle j did.2.1

/-- **Paying who signs the settlement robs who did the work**: `worker` signs all of any number of calls, `rival` none, and an exit of any
`n` lamports for the settler goes to `rival`. -/
theorem paying_the_signer_robs (N : Native M) (vault worker rival : Dg) (more n : Nat) :
    ∃ d d' : Desk, Led H Q N vault signer d ∧ d.v.exits = [(settlerName, n)] ∧ d.calls = List.replicate (more + 2) (worker, 0) ∧
      Does H Q N vault signer 0 rival d [(rival, n)] d' := by
  let v₀ : Vault := ⟨[], 0, [], Dg.zero, 0, 0, 0, false, [], [], [], [], 0, []⟩
  let v₁ : Vault := { v₀ with deposits := [(worker, n)], lamports := n }
  let v₂ : Vault := { v₁ with inbox := 1, exits := [(settlerName, n)] }
  have dep : Moves H Q N vault 0 v₀ [] v₁ := by simpa [v₀, v₁] using Moves.deposit (H := H) (Q := Q) (N := N) (vault := vault) (now := 0) v₀ worker n rfl
  have carried : ∀ m, Led H Q N vault signer ⟨v₁, [⟨worker, false⟩], [], List.replicate (m + 1) (worker, 0)⟩ := by
    intro m
    induction m with
    | zero => exact .then_ 0 worker (.then_ 0 worker (.opened Dg.zero 0 0 0) (.rest _ _ v₁ dep rfl rfl)) (.opens _)
    | succ m ih => exact .then_ 0 worker ih (.carries _ 0 false rfl)
  have done : Led H Q N vault signer ⟨v₁, [⟨worker, true⟩], [], List.replicate (more + 2) (worker, 0)⟩ :=
    .then_ 0 worker (carried more) (.carries _ 0 true rfl)
  have set : Moves H Q N vault 0 v₁ [] v₂ :=
    Moves.settle v₁ 1 [(settlerName, n)] Dg.zero rfl (Nat.zero_le _) (Nat.le_refl _) (by simp [v₁, v₀, amt])
  let d : Desk := ⟨v₂, [⟨worker, true⟩], [rival], List.replicate (more + 2) (worker, 0)⟩
  have claim := Does.claims (H := H) (Q := Q) (N := N) (vault := vault) (rule := signer) (now := 0) (by_ := rival) d 0 settlerName n rfl
    (by simp [d, v₂, v₁, v₀]) (Nat.le_refl _)
  have who : d.payee 0 settlerName = rival := by simp [d, Desk.payee]
  rw [who] at claim
  exact ⟨d, _, .then_ 0 rival done (.settles _ 0 worker rfl 1 _ Dg.zero set), rfl, rfl, claim⟩

#assert_std_axioms desk_vault settler_is_who_carried no_work_no_pay paying_the_signer_robs

end PanZk.Zkvm.SolanaSquared.Book
