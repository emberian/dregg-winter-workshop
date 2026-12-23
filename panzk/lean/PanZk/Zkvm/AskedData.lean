-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# L1 asks for the data

A committee signs that a batch's data is published. If it signs and publishes nothing, the state after the batch is known to nobody else, and
what it holds cannot come home (`AccountHomes.can_come_home` takes the state as known). The header that is settled commits to the state and
to the data, so a question about either has at most one answer, and L1 can check it. This is a model of a vault that lets anybody ask, and of what that
gives and costs.

**The step.** A settled batch waits for a window before it is *final*: exits are paid out of final batches, and a dead vault winds out from the
last final state. While a batch waits, anybody may ask on L1 a question about it (`ask`), and anybody may answer (`answer`), by an opening
that L1 checks under the batch's commitments. It becomes final when its window is over and all that was asked of it is answered (`final`). A
question left open past its time ends the vault at the last final state (`stop`), and the batches that waited are as if they had not been.

**Questions** are whatever opens under the header. Two kinds are of use, and the theorems are of any:
* *an account*: what the settled root has at an address, by a path. L1 checks that opening already, when a dead vault pays. Who has an account
  below needs only this one, whoever else keeps what.
* *a strip* of the published data, under the header's ZODA commitment, as light clients sample. Enough strips are the data (`enough_strips`), for
  everybody at once. A light client whose sample is not served asks for the same sample here.

**What follows**, of any committee, all of it false if it likes, and any order of steps:
* `final_is_answered`: whatever was asked of a batch that became final was answered, on L1, where everybody reads it.
* `nothing_shuts_the_door`: while a batch waits anybody can ask anything of it, and it does not become final before its window is over.
* `silence_stops`: a question open past its time stops the vault at the last final state, by one step that anybody can make, and the batch asked
  about never becomes final.
* `enough_strips`: if as many strips were asked for as the code needs, the data of the batch can be made from what is on L1.
* `who_has_the_data_can_answer`: a question stops no vault whose data one person has and shows. That is why a question has to be one that has
  an answer (`asks`).

**Why exits wait.** What was paid out of a batch that is then undone would be on Solana and in the state the vault winds out from.

**What it costs, and why it is a model and not the plan.** Nobody can prove that they were not given data, so a question says nothing about whose
fault it is, and somebody pays for every answer. If asking is free, anybody can have the operator post on Solana for as long as they like. If the asker
pays, an operator that withholds makes its users pay for their own data. And everything that leaves waits for the window, whether anybody asks or not. The
theorems say that questions with answers do not stop a vault; they say nothing of who bears the answers. The program on L1 does not do this. Where the
actions themselves are on Solana, in order, with what opens them, the state is a function of what Solana has and there is nothing to ask for.
-/

namespace PanZk.Zkvm.AskedData

set_option autoImplicit false

variable {R S A D : Type}

/-- A question about a batch: what is asked, when, and the answer if there is one. -/
structure Asked (S A : Type) where
  of : S
  at_ : Nat
  answer : Option A

/-- A settled batch that waits: what its header commits to, when it was settled, what was asked of it. -/
structure Waiting (R S A : Type) where
  root : R
  settled : Nat
  asked : List (Asked S A)

structure Vault (R S A : Type) where
  /-- The final batches, the last first, with what was asked of each. -/
  done : List (Waiting R S A)
  /-- Those that wait, the first settled first. -/
  waits : List (Waiting R S A)
  stopped : Bool

/-- `opens r s a`: L1's check that `a` answers `s` under `r`. `asks r s`: that `s` is a question about `r`, which L1 checks when it is asked: an
address, which has a path whether anything is there or not, or a place among the strips. `window`: how long a batch waits; `time`: how long an
answer may take. -/
inductive Step (opens : R → S → A → Prop) (asks : R → S → Prop) (window time now : Nat) : Vault R S A → Vault R S A → Prop where
  | settle (v : Vault R S A) (r : R) (live : v.stopped = false) :
      Step opens asks window time now v { v with waits := v.waits ++ [⟨r, now, []⟩] }
  | ask (v : Vault R S A) (l l' : List (Waiting R S A)) (b : Waiting R S A) (s : S) (live : v.stopped = false) (is : v.waits = l ++ b :: l')
      (open_ : now ≤ b.settled + window) (question : asks b.root s) :
      Step opens asks window time now v { v with waits := l ++ { b with asked := ⟨s, now, none⟩ :: b.asked } :: l' }
  | answer (v : Vault R S A) (l l' : List (Waiting R S A)) (b : Waiting R S A) (q q' : List (Asked S A)) (s : S) (t : Nat) (a : A)
      (live : v.stopped = false) (is : v.waits = l ++ b :: l') (asked : b.asked = q ++ ⟨s, t, none⟩ :: q') (ok : opens b.root s a) :
      Step opens asks window time now v { v with waits := l ++ { b with asked := q ++ ⟨s, t, some a⟩ :: q' } :: l' }
  | final (v : Vault R S A) (b : Waiting R S A) (l : List (Waiting R S A)) (live : v.stopped = false) (first : v.waits = b :: l)
      (over : b.settled + window < now) (all : ∀ q ∈ b.asked, q.answer ≠ none) :
      Step opens asks window time now v { v with done := b :: v.done, waits := l }
  | stop (v : Vault R S A) (b : Waiting R S A) (q : Asked S A) (live : v.stopped = false) (is : b ∈ v.waits) (asked : q ∈ b.asked)
      (silent : q.answer = none) (late : q.at_ + time < now) : Step opens asks window time now v { v with waits := [], stopped := true }

inductive Reach (opens : R → S → A → Prop) (asks : R → S → Prop) (window time : Nat) : Nat → Vault R S A → Prop where
  | start : Reach opens asks window time 0 ⟨[], [], false⟩
  | later {n n' : Nat} {v : Vault R S A} (h : Reach opens asks window time n v) (le : n ≤ n') : Reach opens asks window time n' v
  | step {n : Nat} {v v' : Vault R S A} (h : Reach opens asks window time n v) (s : Step opens asks window time n v v') : Reach opens asks window time n v'

variable {opens : R → S → A → Prop} {asks : R → S → Prop} {window time now : Nat} {v v' : Vault R S A}

/-- Every answer there is was checked, and a final batch has no question open. -/
theorem kept (h : Reach opens asks window time now v) :
    (∀ b ∈ v.done ++ v.waits, ∀ q ∈ b.asked, ∀ a, q.answer = some a → opens b.root q.of a) ∧ ∀ b ∈ v.done, ∀ q ∈ b.asked, q.answer ≠ none := by
  induction h with
  | start => exact ⟨fun _ m => (nomatch m), fun _ m => (nomatch m)⟩
  | later _ _ ih => exact ih
  | step _ s ih =>
    obtain ⟨good, shut⟩ := ih
    cases s with
    | settle r live =>
      refine ⟨fun b m => ?_, shut⟩
      dsimp only at m
      rw [← List.append_assoc] at m
      rcases List.mem_append.1 m with m | m
      · exact good b m
      · rw [List.mem_singleton.1 m]; exact fun _ m => (nomatch m)
    | ask l l' b s live is open_ question =>
      refine ⟨fun b' m q mq a e => ?_, shut⟩
      dsimp only at m
      rw [is] at good
      rcases List.mem_append.1 m with m | m
      · exact good b' (List.mem_append_left _ m) q mq a e
      rcases List.mem_append.1 m with m | m
      · exact good b' (List.mem_append_right _ (List.mem_append_left _ m)) q mq a e
      rcases List.mem_cons.1 m with rfl | m
      · rcases List.mem_cons.1 mq with rfl | mq
        · cases e
        · exact good b (by simp) q mq a e
      · exact good b' (by simp [m]) q mq a e
    | answer l l' b q q' s t a live is asked ok =>
      refine ⟨fun b' m x mx a' e => ?_, shut⟩
      dsimp only at m
      rw [is] at good
      rcases List.mem_append.1 m with m | m
      · exact good b' (List.mem_append_left _ m) x mx a' e
      rcases List.mem_append.1 m with m | m
      · exact good b' (List.mem_append_right _ (List.mem_append_left _ m)) x mx a' e
      rcases List.mem_cons.1 m with rfl | m
      · rcases List.mem_append.1 mx with mx | mx
        · exact good b (by simp) x (by rw [asked]; simp [mx]) a' e
        rcases List.mem_cons.1 mx with rfl | mx
        · cases e; exact ok
        · exact good b (by simp) x (by rw [asked]; simp [mx]) a' e
      · exact good b' (by simp [m]) x mx a' e
    | final b l live first over all =>
      rw [first] at good
      refine ⟨fun b' m => good b' ?_, fun b' m => ?_⟩
      · dsimp only at m; simp only [List.mem_append, List.mem_cons] at m ⊢; exact m.elim (fun m => m.elim (.inr ∘ .inl) .inl) (.inr ∘ .inr)
      · rcases List.mem_cons.1 m with rfl | m
        · exact all
        · exact shut b' m
    | stop b q live is asked silent late => exact ⟨fun b' m => good b' (by dsimp only at m; simp at m; simp [m]), shut⟩

/-- **What was asked of a final batch was answered**, by what opens under its commitments, and is on L1. -/
theorem final_is_answered (h : Reach opens asks window time now v) {b : Waiting R S A} (m : b ∈ v.done) {q : Asked S A} (asked : q ∈ b.asked) :
    ∃ a, q.answer = some a ∧ opens b.root q.of a := by
  cases e : q.answer with
  | none => exact absurd e ((kept h).2 b m q asked)
  | some a => exact ⟨a, rfl, (kept h).1 b (List.mem_append_left _ m) q asked a e⟩

/-- **Nobody can keep a question out**: while a batch waits, anything can be asked of it, by a step that asks for nobody's leave; and in its window it
does not become final. -/
theorem nothing_shuts_the_door (live : v.stopped = false) {l l' : List (Waiting R S A)} {b : Waiting R S A} (is : v.waits = l ++ b :: l')
    (soon : now ≤ b.settled + window) {s : S} (question : asks b.root s) :
    Step opens asks window time now v { v with waits := l ++ { b with asked := ⟨s, now, none⟩ :: b.asked } :: l' } ∧
      ∀ v', Step opens asks window time now v v' → b :: v.done ≠ v'.done := by
  refine ⟨.ask v l l' b s live is soon question, fun v' st e => ?_⟩
  cases st with
  | final b' _ _ _ over => simp only [List.cons.injEq, and_true] at e; subst e; omega
  | settle | ask | answer | stop => exact absurd (congrArg List.length e) (by simp)

/-- **Silence stops the vault** where everything asked was answered. Anybody can make the step, and while the question is open the batch is not final. -/
theorem silence_stops (h : Reach opens asks window time now v) (live : v.stopped = false) {b : Waiting R S A} (is : b ∈ v.waits) {q : Asked S A}
    (asked : q ∈ b.asked) (silent : q.answer = none) (late : q.at_ + time < now) :
    Reach opens asks window time now { v with waits := [], stopped := true } ∧ ∀ v', Step opens asks window time now v v' → b :: v.done ≠ v'.done := by
  refine ⟨.step h (.stop v b q live is asked silent late), fun v' st e => ?_⟩
  cases st with
  | final b' _ _ _ _ all => simp only [List.cons.injEq, and_true] at e; subst e; exact all q asked silent
  | settle | ask | answer | stop => exact absurd (congrArg List.length e) (by simp)

/-- **No question stops a vault whose data somebody has.** Whatever is open can be answered, at any time, by whoever can answer the questions about that
batch; and once it is answered it stops nothing. So only silence stops, and one person who has the data and speaks is enough. -/
theorem who_has_the_data_can_answer (h : Reach opens asks window time now v) (live : v.stopped = false) {b : Waiting R S A} (is : b ∈ v.waits)
    (has : ∀ s, asks b.root s → ∃ a, opens b.root s a) (all : ∀ q ∈ b.asked, asks b.root q.of) {q : Asked S A} (asked : q ∈ b.asked)
    (open_ : q.answer = none) : ∃ a v', Step opens asks window time now v v' ∧ Reach opens asks window time now v' ∧
      ∃ b' ∈ v'.waits, b'.root = b.root ∧ ⟨q.of, q.at_, some a⟩ ∈ b'.asked ∧ b'.asked.length = b.asked.length := by
  obtain ⟨l, l', e⟩ := List.append_of_mem is
  obtain ⟨p, p', f⟩ := List.append_of_mem asked
  obtain ⟨a, ok⟩ := has _ (all q asked)
  obtain ⟨s, t, x⟩ := q
  dsimp only at open_ ok; subst open_
  have st := Step.answer (asks := asks) (window := window) (time := time) (now := now) v l l' b p p' s t a live e f ok
  exact ⟨a, _, st, .step h st, _, List.mem_append_right _ List.mem_cons_self, rfl, by simp, by rw [f]; simp⟩

/-- What is asked of a batch is a question about it. -/
theorem asked_are_questions (h : Reach opens asks window time now v) : ∀ b ∈ v.waits, ∀ q ∈ b.asked, asks b.root q.of := by
  induction h with
  | start => exact fun _ m => (nomatch m)
  | later _ _ ih => exact ih
  | step _ s ih =>
    cases s with
    | settle r live =>
      intro b m
      rcases List.mem_append.1 m with m | m
      · exact ih b m
      · rw [List.mem_singleton.1 m]; exact fun _ m => (nomatch m)
    | ask l l' b s live is open_ question =>
      rw [is] at ih
      intro b' m q mq
      rcases List.mem_append.1 m with m | m
      · exact ih b' (List.mem_append_left _ m) q mq
      rcases List.mem_cons.1 m with rfl | m
      · rcases List.mem_cons.1 mq with rfl | mq
        · exact question
        · exact ih b (by simp) q mq
      · exact ih b' (by simp [m]) q mq
    | answer l l' b q q' s t a live is asked ok =>
      rw [is] at ih
      intro b' m x mx
      rcases List.mem_append.1 m with m | m
      · exact ih b' (List.mem_append_left _ m) x mx
      rcases List.mem_cons.1 m with rfl | m
      · rcases List.mem_append.1 mx with mx | mx
        · exact ih b (by simp) x (by rw [asked]; simp [mx])
        rcases List.mem_cons.1 mx with rfl | mx
        · exact ih b (by simp) ⟨s, t, none⟩ (by rw [asked]; simp)
        · exact ih b (by simp) x (by rw [asked]; simp [mx])
      · exact ih b' (by simp [m]) x mx
    | final b l live first over all => exact fun b' m => ih b' (by rw [first]; exact List.mem_cons_of_mem _ m)
    | stop => exact fun _ m => (nomatch m)

/-- A stopped vault stays as it is: nothing is final after. -/
theorem stopped_stays (dead : v.stopped = true) (s : Step opens asks window time now v v') : False := by
  cases s <;> simp_all

/-! ## Strips -/

/-- An erasure code: any `need` strips of the data, of different places, give it back. -/
structure Code (D S A : Type) where
  strip : D → S → A
  need : Nat
  decode : List (S × A) → Option D
  back : ∀ (d : D) (ss : List S), ss.Nodup → need ≤ ss.length → decode (ss.map fun s => (s, strip d s)) = some d

/-- What a batch was asked, with the answers. -/
def answers (b : Waiting R S A) : List (S × A) := b.asked.filterMap fun q => q.answer.map (q.of, ·)

/-- **Enough strips are the data.** The commitment is to `d`, encoded: what opens under it is a strip of `d` (for the header's ZODA commitment that
is what its samples show, `TensorZoda.zoda_matrix_vector_exact`). If the batch is final and as many different strips were asked for as the code needs, then
`d` is made from what L1 has. Nobody served it, and it is known. -/
theorem enough_strips (C : Code D S A) (h : Reach opens asks window time now v) {b : Waiting R S A} (m : b ∈ v.done) {d : D}
    (binds : ∀ s a, opens b.root s a → a = C.strip d s) (different : (b.asked.map (·.of)).Nodup) (enough : C.need ≤ b.asked.length) :
    C.decode (answers b) = some d := by
  have all : ∀ l : List (Asked S A), (∀ q ∈ l, q ∈ b.asked) →
      l.filterMap (fun q => q.answer.map (q.of, ·)) = (l.map (·.of)).map fun s => (s, C.strip d s) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons q l ih =>
      intro sub
      obtain ⟨a, e, o⟩ := final_is_answered h m (sub q List.mem_cons_self)
      rw [List.filterMap_cons, e, ih fun x mx => sub x (List.mem_cons_of_mem _ mx)]
      simp [binds _ _ o]
  rw [answers, all _ fun _ m => m]
  exact C.back d _ different (by simpa using enough)

#assert_std_axioms kept final_is_answered nothing_shuts_the_door silence_stops who_has_the_data_can_answer asked_are_questions stopped_stays enough_strips

end PanZk.Zkvm.AskedData
