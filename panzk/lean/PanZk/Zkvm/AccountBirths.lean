-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AccountHomes

/-!
# An address is empty on one layer at a time

`AccountHomes` moves accounts that exist. A program also asks whether an account exists, and makes it if not: that nothing is at an address is
something it reads, as it reads an account's data. So the empty address is treated here as an account is. Its content is `none`, it has one
home, it begins on Solana, and it goes down as an account does. To make an account is then a run like any other, from `none`.

**The rule**: a run on a layer may be given an address, with an account or empty, only where that address lives. No program has to know its layer,
and none is forbidden to make accounts.

* `one_ledger`: whatever happens on whatever layers, there is one ledger without layers, on which the same runs were made in the same
  order, and an address has on it what the address has wherever it lives. Creation is among the runs. So what a program can count on in one ledger,
  that an address it derives names one account, that something is made once, it can count on here.
* `one_home`: every address is in exactly one place, with one content.
* `tooth_empty_in_two_places`: without the rule, that is if an address that lives elsewhere reads as empty, a program that makes something
  once makes it twice, and no ledger without layers has that history.

**Who may send an empty address down** is who may make an account there: on Solana the runtime asks for the address's signature, a program's
for an address derived from it and the holder's for a key. The shell is made then, so the choice is made before the instance uses the address and nobody
can take it between. To make an account and send it down is the same step with something in it. An address that is never sent for lives below for good.

**Why not let an account be made below first and tell Solana after.** Until Solana has the shell, whoever may make an account at that address can make it
there, and Solana's runtime asks nobody else. One of the two must then be undone, with all that read it, or the batch that has it can be stopped
by anybody the program serves. Two layers that let an address be used without hearing from each other cannot agree on who did.
-/

namespace PanZk.Zkvm.AccountHomes

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {L K A : Type} [DecidableEq L] [DecidableEq K]

/-- Every address is on the first layer, empty. -/
def genesis (top : L) : World L K (Option A) where
  slot l _ := if l = top then some ⟨none, .here none⟩ else none
  air _ _ := none
  dead _ := false

/-- The rule: nothing comes to be at an address that is not there. What is there, empty or not, may become anything the run says. -/
def Homed (_ : L) (o : Option (Option A)) (_ : Option A) : Prop := o ≠ none

/-- A ledger without layers after a run. -/
def flat (s : K → Option A) : List (Change K (Option A)) → K → Option A
  | [] => s
  | (k, _, c') :: rs => flat (fun x => if x = k then c' else s x) rs

/-- What a ledger without layers comes to by runs. Each is given what is there. -/
inductive Flat (Runs : List (Change K (Option A)) → Prop) : (K → Option A) → Prop where
  | start : Flat Runs fun _ => none
  | run {s : K → Option A} (h : Flat Runs s) (rs : List (Change K (Option A))) (once : (rs.map (·.1)).Nodup) (runs : Runs rs)
      (there : ∀ r ∈ rs, s r.1 = r.2.1) : Flat Runs (flat s rs)

theorem flat_at : ∀ (rs : List (Change K (Option A))) (s : K → Option A), (rs.map (·.1)).Nodup →
    (∀ r ∈ rs, flat s rs r.1 = r.2.2) ∧ ∀ k, k ∉ rs.map (·.1) → flat s rs k = s k := by
  intro rs
  induction rs with
  | nil => exact fun s _ => ⟨fun _ h => (nomatch h), fun _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨k, c, c'⟩ := r
    intro s nd
    simp only [List.map_cons, List.nodup_cons] at nd
    have t := ih (fun x => if x = k then c' else s x) nd.2
    refine ⟨fun r m => ?_, fun x out => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · show flat _ rs k = c'
        rw [t.2 k nd.1]; simp
      · exact t.1 r m
    · simp only [List.map_cons, List.mem_cons, not_or] at out
      show flat _ rs x = s x
      rw [t.2 x out.2]; simp [out.1]

theorem genesis_inv {depth : L → Nat} (top : L) : Inv depth (genesis (K := K) (A := A) top) := by
  constructor <;> intros <;> simp_all [genesis] <;> (try split at * <;> simp_all)

/-- The layers together are the ledger `s`: each address began on the first, and has, wherever it lives, what `s` has. -/
def Reads (top : L) (w : World L K (Option A)) (s : K → Option A) : Prop :=
  (∀ k, Is w (top, k) (s k)) ∧ ∀ l k c, Is w (l, k) c → l = top

theorem genesis_reads (top : L) : Reads top (genesis (K := K) (A := A) top) fun _ => none := by
  have here : ∀ k, (genesis (K := K) (A := A) top).slot top k = some ⟨none, .here none⟩ := fun k => by simp [genesis]
  refine ⟨fun k => ⟨⟨_, here k⟩, _, .here (here k)⟩, fun l k c a => ?_⟩
  obtain ⟨⟨st, b⟩, _⟩ := a
  by_cases e : l = top
  · exact e
  · simp [genesis, e] at b

variable {Runs : List (Change K (Option A)) → Prop} {depth : L → Nat} {top : L} {w w' : World L K (Option A)}

/-- One step on some layer is one run of the ledger without layers, or nothing there. -/
theorem Reads.step (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {s : K → Option A} (r : Reads top w s) (f : Flat Runs s)
    (st : Step Runs depth Homed w w') : ∃ s', Flat Runs s' ∧ Reads top w' s' := by
  have moves : Moves depth w w' → ∃ s', Flat Runs s' ∧ Reads top w' s' := fun m =>
    ⟨s, f, fun k => (moving_changes_nothing h deep m _ _).1 (r.1 k), fun l k c a => r.2 l k c ((moving_changes_nothing h deep m _ _).2 a)⟩
  cases st with
  | run l rs alive once runs there fit =>
    obtain ⟨rs', names, once', given, others⟩ := a_run_is_a_run h deep once there
    have inv' : Inv depth { w with slot := ran w.slot l rs } := h.contents fun x y => (ran_slot once there x y).imp_right
      fun ⟨m, c, c', _, _, a, b⟩ => ⟨m, c, c', a, b⟩
    -- Every account the run was given began on the first layer.
    have first : ∀ x ∈ rs', x.1.1 = top := fun x m => r.2 _ _ _ (given x m).2.1
    have back : ∀ q ∈ rs, ((top, q.1), q.2) ∈ rs' := by
      intro q m
      rw [← names] at m
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
      have := first x mx
      obtain ⟨⟨a, b⟩, c⟩ := x
      dsimp only at this; subst this; exact mx
    have was : ∀ q ∈ rs, s q.1 = q.2.1 := fun q m => (r.1 q.1).unique h deep (given _ (back q m)).2.1
    obtain ⟨new, old⟩ := flat_at rs s once
    refine ⟨flat s rs, .run f rs once runs was, fun k => ?_, fun l' k c a => ?_⟩
    · by_cases m : k ∈ rs.map (·.1)
      · obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
        rw [new q mq]; exact (given _ (back q mq)).2.2
      · rw [old k m]
        refine (others _ _ fun c => m ?_).1 (r.1 k)
        obtain ⟨x, mx, e⟩ := List.mem_map.1 c
        rw [← names, List.map_map]
        exact List.mem_map.2 ⟨x, mx, congrArg Prod.snd e⟩
    · by_cases m : (l', k) ∈ rs'.map (·.1)
      · obtain ⟨x, mx, e⟩ := List.mem_map.1 m
        exact (congrArg Prod.fst e).symm.trans (first x mx)
      · exact r.2 _ _ _ ((others _ _ m).2 a)
  | born l k c alive free fit => exact absurd rfl fit
  | leave l d i k m c a b e f => exact moves (.leave w l d i k m c a b e f)
  | arrive d i k c a b e => exact moves (.arrive w d i k c a b e)
  | bounce d i k c a b e => exact moves (.bounce w d i k c a b e)
  | lift d i k c a b => exact moves (.lift w d i k c a b)
  | land l d i k m c a b => exact moves (.land w l d i k m c a b)
  | die d => exact moves (.die w d)
  | reclaim l d i k m c a b e => exact moves (.reclaim w l d i k m c a b e)
  | escape l d i k m st a b e => exact moves (.escape w l d i k m st a b e)

theorem Steps.reads (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {s : K → Option A} (r : Reads top w s) (f : Flat Runs s)
    (st : Steps Runs depth Homed w w') : Inv depth w' ∧ ∃ s', Flat Runs s' ∧ Reads top w' s' := by
  induction st generalizing s with
  | nil => exact ⟨h, s, f, r⟩
  | cons one _ ih =>
    obtain ⟨_, f', r'⟩ := r.step h deep f one
    exact ih (h.step one) r' f'

/-- **All layers are one ledger.** Whatever programs run on whatever layers and whatever moves, dies or is brought home, there is a ledger without
layers, come to by runs of the same `Runs`, each given what is there, that has at every address what the address has where it lives. -/
theorem one_ledger {N : Nat} (deep : ∀ l, depth l < N) (st : Steps Runs depth Homed (genesis top) w) : ∃ s, Flat Runs s ∧ Reads top w s :=
  (st.reads (genesis_inv top) deep (genesis_reads top) .start).2

/-- **An address lives in one place**, with one content, an account or nothing. -/
theorem one_home {N : Nat} (deep : ∀ l, depth l < N) (st : Steps Runs depth Homed (genesis top) w) (k : K) :
    ∃ p c, At w top k p c ∧ ∀ p' c', At w top k p' c' → p' = p ∧ c' = c := by
  obtain ⟨i, _, _, r⟩ := st.reads (genesis_inv top) deep (genesis_reads top) .start
  obtain ⟨⟨_, b⟩, _⟩ := r.1 k
  exact one_place i deep b

namespace Example

/-- A program that makes one thing once: whoever calls it first is its holder. -/
def Init (rs : List (Change Unit (Option Nat))) : Prop := ∃ who, rs = [((), none, some who)]

/-- The address is on the first layer; the second reads as empty what is not there, which is what `Homed` forbids. -/
def misread : World Nat Unit (Option Nat) := { genesis 0 with slot := fun _ _ => some ⟨none, .here none⟩ }

/-- The program has two holders: 5 above and 7 below. -/
def twoHolders : World Nat Unit (Option Nat) := { misread with slot := fun l _ => some ⟨none, .here (if l = 0 then some 5 else if l = 1 then some 7 else none)⟩ }

/-- On a ledger without layers it runs only where nothing is: once. -/
theorem init_once {s : Unit → Option Nat} (rs : List (Change Unit (Option Nat))) (i : Init rs) (there : ∀ r ∈ rs, s r.1 = r.2.1) :
    s () = none := by
  obtain ⟨who, rfl⟩ := i; exact there _ (List.mem_singleton.2 rfl)

/-- The first caller can actually acquire the address on the flat ledger. -/
theorem first_init (who : Nat) : Init [((), none, some who)] := ⟨who, rfl⟩

theorem holder_reachable (who : Nat) : Flat Init (fun _ => some who) := by
  have h := Flat.run (Runs := Init) .start [((), none, some who)] (by simp) (first_init who) (by simp)
  simpa [flat] using h

/-- Once the first call has succeeded, even another call by the same
holder cannot satisfy the read rule. -/
#tooth tooth_no_second_init : ∀ (who : Nat) (rs : List (Change Unit (Option Nat))),
    Init rs → ¬ ∀ r ∈ rs, some who = r.2.1 := by
  intro who rs i there
  have h : some who = (none : Option Nat) := init_once (s := fun _ => some who) rs i there
  cases h

/-- Where an address that lives elsewhere reads as empty, what is made once is made twice; on one ledger the second is refused. -/
#tooth tooth_empty_in_two_places : Steps Init id Homed misread twoHolders ∧ Is twoHolders (0, ()) (some 5) ∧ Is twoHolders (1, ()) (some 7) := by
  refine ⟨?_, ⟨⟨_, rfl⟩, _, .here rfl⟩, ⟨⟨_, rfl⟩, _, .here rfl⟩⟩
  have a := Step.run (Runs := Init) (depth := id) (may := Homed) misread 0 [((), none, some 5)] rfl (by simp) ⟨5, rfl⟩
    (by simp [misread]) (by simp [Homed])
  have b := Step.run (Runs := Init) (depth := id) (may := Homed) { misread with slot := ran misread.slot 0 [((), none, some 5)] } 1 [((), none, some 7)] rfl
    (by simp) ⟨7, rfl⟩ (by simp [misread, ran, upd]) (by simp [Homed])
  refine .cons a (.cons b ?_)
  have e : twoHolders = { misread with slot := ran (ran misread.slot 0 [((), none, some 5)]) 1 [((), none, some 7)] } := by
    simp only [twoHolders, World.mk.injEq, and_true]
    funext l u
    simp only [ran, upd, misread]
    by_cases h0 : l = 0
    · subst h0; simp
    · by_cases h1 : l = 1 <;> simp [h0, h1]
  rw [e]; exact .nil _

end Example

#assert_std_axioms one_ledger one_home genesis_inv Example.init_once
  Example.first_init Example.holder_reachable Example.tooth_no_second_init

end PanZk.Zkvm.AccountHomes
