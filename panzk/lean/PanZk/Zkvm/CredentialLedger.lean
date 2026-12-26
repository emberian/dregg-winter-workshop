-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CredentialGate

/-!
# The doors of a ledger from its first batch on (`solana_squared_node::doors`)

`CredentialGate` says what one presentation shows and what one book refuses. This file is about the ledger that keeps them: the issuer's lists of an
era, which a word of the issuer extends, takes people out of, or begins again with a new era; and the book, which forgets a day when it is over. An
entry of a batch is a word or an act (`Step`), and `Run` is any number of them, in whoever's batches they came: a producer, a member and a node that
follows compute the same state from the same entries.

* `tag_once_in_history`: in one scope no tag acts twice in the whole history of the ledger, though the book of a day that is over was forgotten.
* `day_sybil_bound`: the acts of a day are no more than the credentials that were in the issuer's list that day, whoever made the batches. The exception is a
  failure of the hash at the acts' own calls (`SybilBreak`).
* `revoked_stays_out`: after a word that takes a credential out, no list that an act may be shown against has it, until the next era.

`dated w` is the scope of the day `w`, and `standing` are the scopes that no day ends, as a poll's. That two days have two scopes, and that no day's is a
standing one, is asked of the days up to the last one of the history alone: they are hashes of different texts (`scope_id`).
-/

namespace PanZk.Zkvm.CredentialLedger

open PanZk.Zkvm.CredentialGate
open PanZk.Pool.PoolSpend (Pool)

set_option autoImplicit false

abbrev Scope := List (BitVec 64)
abbrev Tag := List (BitVec 64)

/-- Forget the scopes of the days before `e`. -/
def closeBefore (dated : Nat → Scope) (e : Nat) (b : Book) : Book :=
  ⟨b.acted.filter fun p => decide (p.1 ∉ (List.range e).map dated)⟩

/-- The state of the doors between two entries. -/
structure Doors where
  era : Nat
  /-- The issuer's lists of the era that an act may be shown against. -/
  trees : List Pool
  /-- The issuer's list now. -/
  current : Pool
  /-- Who has been in a list of this era, at which place. -/
  ever : Pool
  book : Book

/-- What an entry says. -/
inductive Entry where
  | word (era : Nat) (tree : Pool)
  | act (scope : Scope) (tag : Tag)

/-- `ever` with those of `t` at places that nobody has had. -/
def join (ever t : Pool) : Pool := fun j => (ever j).or (t j)

/-- One entry that a ledger with the policy `pol` takes. -/
inductive Step (pol : CredentialPolicy) (dated : Nat → Scope) (standing : List Scope) : Doors → Entry → Doors → Prop where
  /-- The issuer begins an era with the list `t`. -/
  | newEra (d : Doors) (e : Nat) (t : Pool) (he : d.era < e) :
      Step pol dated standing d (.word e t) ⟨e, [t], t, t, closeBefore dated e d.book⟩
  /-- The issuer enrolls: nobody leaves the list, and who comes gets a place that nobody has had. -/
  | enroll (d : Doors) (t : Pool) (hkeep : ∀ j x, d.current j = some x → t j = some x)
      (hnew : ∀ j x, t j = some x → d.current j = some x ∨ d.ever j = none) :
      Step pol dated standing d (.word d.era t) ⟨d.era, t :: d.trees, t, join d.ever t, d.book⟩
  /-- The issuer takes somebody out, and perhaps enrolls others: no list from before counts any more. -/
  | revoke (d : Doors) (t : Pool) (hnew : ∀ j x, t j = some x → d.current j = some x ∨ d.ever j = none) :
      Step pol dated standing d (.word d.era t) ⟨d.era, [t], t, join d.ever t, d.book⟩
  /-- Somebody acts, today or in a standing scope, by a presentation against one of the lists (`admitted_holds_credential`). -/
  | act (d : Doors) (s : Scope) (tag : Tag) (tree : Pool) (b : Book) (hs : s = dated d.era ∨ s ∈ standing) (ht : tree ∈ d.trees)
      (held : Nonempty (Held pol tree (BitVec.ofNat 64 d.era) s tag)) (hb : d.book.act s tag = some b) :
      Step pol dated standing d (.act s tag) ⟨d.era, d.trees, d.current, d.ever, b⟩

/-- The ledger before the issuer's first word. -/
def Doors.genesis : Doors := ⟨0, [], fun _ => none, fun _ => none, Book.empty⟩

/-- The entries `es`, the last one first, took a ledger from `d₀` to `d`. -/
inductive Run (pol : CredentialPolicy) (dated : Nat → Scope) (standing : List Scope) (d₀ : Doors) : List Entry → Doors → Prop where
  | nil : Run pol dated standing d₀ [] d₀
  | cons {es : List Entry} {d d' : Doors} {e : Entry} (h : Run pol dated standing d₀ es d) (hs : Step pol dated standing d e d') :
      Run pol dated standing d₀ (e :: es) d'

/-- The tags that acted in `s`. -/
def tagsIn (s : Scope) : List Entry → List Tag
  | [] => []
  | .word _ _ :: es => tagsIn s es
  | .act s' t :: es => if s' = s then t :: tagsIn s es else tagsIn s es

section
variable {pol : CredentialPolicy} {dated : Nat → Scope} {standing : List Scope}

theorem Step.era_le {d d' : Doors} {e : Entry} (h : Step pol dated standing d e d') : d.era ≤ d'.era := by
  cases h with
  | newEra e t he => exact Nat.le_of_lt he
  | enroll => exact Nat.le_refl _
  | revoke => exact Nat.le_refl _
  | act => exact Nat.le_refl _

/-- The scopes of the days up to `last` are different, and none is a standing one. -/
structure Apart (dated : Nat → Scope) (standing : List Scope) (last : Nat) : Prop where
  days : ∀ a b, a ≤ last → b ≤ last → dated a = dated b → a = b
  standing : ∀ a, a ≤ last → dated a ∉ standing

private theorem mem_closeBefore {e : Nat} {b : Book} {s : Scope} {t : Tag} :
    (s, t) ∈ (closeBefore dated e b).acted ↔ (s, t) ∈ b.acted ∧ ∀ w, w < e → dated w ≠ s := by
  simp [closeBefore]

private theorem act_mem {b b' : Book} {s : Scope} {t : Tag} (h : b.act s t = some b') :
    (s, t) ∉ b.acted ∧ b'.acted = (s, t) :: b.acted := by
  unfold Book.act at h
  by_cases hm : (s, t) ∈ b.acted
  · simp [hm] at h
  · simp only [hm, ite_false, Option.some.injEq] at h
    exact ⟨hm, by rw [← h]⟩

/-- What the history and the state have to do with each other. -/
private structure Kept (dated : Nat → Scope) (standing : List Scope) (es : List Entry) (d : Doors) : Prop where
  once : ∀ s, (tagsIn s es).Nodup
  /-- An act is in the book, or of a day that is over. -/
  there : ∀ s t, t ∈ tagsIn s es → (s, t) ∈ d.book.acted ∨ ∃ w, w < d.era ∧ s = dated w
  place : ∀ s t, t ∈ tagsIn s es → s ∈ standing ∨ ∃ w, w ≤ d.era ∧ s = dated w

private theorem kept {last : Nat} (hap : Apart dated standing last) :
    ∀ {es : List Entry} {d : Doors}, Run pol dated standing Doors.genesis es d → d.era ≤ last → Kept dated standing es d := by
  intro es d h
  induction h with
  | nil => exact fun _ => ⟨fun _ => List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩
  | @cons es d d' e _ hs ih =>
    intro hlast
    have k := ih (Nat.le_trans hs.era_le hlast)
    cases hs with
    | newEra e t he =>
      refine ⟨k.once, fun s u hu => ?_, fun s u hu => ?_⟩
      · by_cases hd : ∃ w, w < e ∧ s = dated w
        · exact .inr hd
        · rcases k.there s u hu with h | ⟨w, hw, h⟩
          · exact .inl (mem_closeBefore.2 ⟨h, fun w hw hs => hd ⟨w, hw, hs.symm⟩⟩)
          · exact absurd ⟨w, Nat.lt_trans hw he, h⟩ hd
      · rcases k.place s u hu with h | ⟨w, hw, h⟩
        · exact .inl h
        · exact .inr ⟨w, Nat.le_of_lt (Nat.lt_of_le_of_lt hw he), h⟩
    | enroll t _ _ => exact ⟨k.once, k.there, k.place⟩
    | revoke t _ => exact ⟨k.once, k.there, k.place⟩
    | act s tag tree b hplace _ _ hb =>
      obtain ⟨hnot, hacted⟩ := act_mem hb
      refine ⟨fun s' => ?_, fun s' u hu => ?_, fun s' u hu => ?_⟩
      · by_cases he : s = s'
        · subst he
          simp only [tagsIn, ite_true]
          refine List.nodup_cons.2 ⟨fun hin => ?_, k.once s⟩
          rcases k.there s tag hin with h | ⟨w, hw, h⟩
          · exact hnot h
          · rcases hplace with hp | hp
            · have := hap.days w d.era (Nat.le_trans (Nat.le_of_lt hw) hlast) hlast (h.symm.trans hp)
              omega
            · exact hap.standing w (Nat.le_trans (Nat.le_of_lt hw) hlast) (h ▸ hp)
        · simp only [tagsIn, he, ite_false]
          exact k.once s'
      · by_cases he : s = s'
        · subst he
          simp only [tagsIn, ite_true, List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact .inl (by rw [hacted]; exact List.mem_cons_self ..)
          · exact (k.there s u hu).imp (fun h => by rw [hacted]; exact List.mem_cons_of_mem _ h) id
        · simp only [tagsIn, he, ite_false] at hu
          exact (k.there s' u hu).imp (fun h => by rw [hacted]; exact List.mem_cons_of_mem _ h) id
      · by_cases he : s = s'
        · subst he
          exact hplace.symm.imp id fun h => ⟨d.era, Nat.le_refl _, h⟩
        · simp only [tagsIn, he, ite_false] at hu
          exact k.place s' u hu

/-- **No tag acts twice in a scope, in all of a ledger's history.** The book forgets a day when it is over, and nothing is lost by it: an act is taken in the scope
of the ledger's own day or in a standing one. -/
theorem tag_once_in_history {last : Nat} (hap : Apart dated standing last) {es : List Entry} {d : Doors}
    (h : Run pol dated standing Doors.genesis es d) (hlast : d.era ≤ last) (s : Scope) : (tagsIn s es).Nodup :=
  (kept hap h hlast).once s

private theorem join_of_left {a t : Pool} {j : Nat} {x : List (BitVec 64)} (h : a j = some x) : join a t j = some x := by
  simp [join, h]

private theorem join_of_new {c a t : Pool} (hc : ∀ j x, c j = some x → a j = some x)
    (hnew : ∀ j x, t j = some x → c j = some x ∨ a j = none) {j : Nat} {x : List (BitVec 64)} (h : t j = some x) : join a t j = some x := by
  rcases hnew j x h with h' | h'
  · exact join_of_left (hc j x h')
  · simp [join, h', h]

/-- Whoever is in a list of the era is in `ever`. -/
private theorem in_ever {es : List Entry} {d : Doors} (h : Run pol dated standing Doors.genesis es d) :
    (∀ j x, d.current j = some x → d.ever j = some x) ∧ ∀ t ∈ d.trees, ∀ j x, t j = some x → d.ever j = some x := by
  induction h with
  | nil => exact ⟨fun _ _ h => absurd h (by simp [Doors.genesis]), fun _ h => absurd h (by simp [Doors.genesis])⟩
  | @cons es d d' e _ hs ih =>
    obtain ⟨hc, ht⟩ := ih
    cases hs with
    | newEra e t he =>
      exact ⟨fun _ _ h => h, fun u hu j x h => by rw [List.mem_singleton.1 hu] at h; exact h⟩
    | enroll t hkeep hnew =>
      refine ⟨fun j x h => join_of_new hc hnew h, fun u hu j x h => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact join_of_new hc hnew h
      · exact join_of_left (ht u hu j x h)
    | revoke t hnew =>
      refine ⟨fun j x h => join_of_new hc hnew h, fun u hu j x h => ?_⟩
      rw [List.mem_singleton.1 hu] at h
      exact join_of_new hc hnew h
    | act s tag tree b hplace _ _ hb => exact ⟨hc, ht⟩

/-- An act shown against a list is one against any that has all of it. -/
private def lift {a b : Pool} {s : Scope} (h : ∀ j x, a j = some x → b j = some x) (x : Act pol a s) : Act pol b s :=
  ⟨x.issuerEpoch, x.tag, x.tree, fun j y hy => h j y (x.hgrows j y hy), x.held⟩

private theorem lift_tags {a b : Pool} {s : Scope} (h : ∀ j x, a j = some x → b j = some x) (l : List (Act pol a s)) :
    (l.map (lift h)).map (·.tag) = l.map (·.tag) := by
  rw [List.map_map]; rfl

/-- The acts of the day are acts against the lists of the day. -/
private theorem day_acts {last : Nat} (hap : Apart dated standing last) :
    ∀ {es : List Entry} {d : Doors}, Run pol dated standing Doors.genesis es d → d.era ≤ last →
      ∃ acts : List (Act pol d.ever (dated d.era)), acts.map (·.tag) = tagsIn (dated d.era) es := by
  intro es d h
  induction h with
  | nil => exact fun _ => ⟨[], rfl⟩
  | @cons es d d' e hrun hs ih =>
    intro hlast
    have hbefore := Nat.le_trans hs.era_le hlast
    obtain ⟨acts, hacts⟩ := ih hbefore
    have hin := in_ever hrun
    cases hs with
    | newEra e t he =>
      refine ⟨[], ?_⟩
      have hnone : tagsIn (dated e) es = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun u hu => ?_
        rcases (kept hap hrun hbefore).place _ u hu with h | ⟨w, hw, h⟩
        · exact hap.standing e hlast h
        · have := hap.days e w hlast (Nat.le_trans hw hbefore) h
          omega
      simp [tagsIn, hnone]
    | enroll t hkeep hnew => exact ⟨acts.map (lift fun _ _ h => join_of_left h), (lift_tags _ acts).trans hacts⟩
    | revoke t hnew => exact ⟨acts.map (lift fun _ _ h => join_of_left h), (lift_tags _ acts).trans hacts⟩
    | act s tag tree b hplace htree held hb =>
      by_cases he : s = dated d.era
      · subst he
        obtain ⟨held⟩ := held
        refine ⟨⟨BitVec.ofNat 64 d.era, tag, tree, hin.2 tree htree, held⟩ :: acts, ?_⟩
        simp only [List.map_cons, tagsIn, ite_true]
        rw [hacts]
      · refine ⟨acts, ?_⟩
        simp only [tagsIn, he, ite_false]
        exact hacts

/-- **The acts of a day are no more than the credentials that were in the issuer's list that day**, whoever made the batches and however often the list
changed. The exception is a failure of the hash at the acts' own calls. -/
theorem day_sybil_bound {last : Nat} (hap : Apart dated standing last) (hpk : pol.issuerPkDigest.length = 4) {es : List Entry} {d : Doors}
    (h : Run pol dated standing Doors.genesis es d) (hlast : d.era ≤ last) :
    (tagsIn (dated d.era) es).length ≤ enrolledCount pol.dCred d.ever ∨
      ∃ acts : List (Act pol d.ever (dated d.era)), acts.map (·.tag) = tagsIn (dated d.era) es ∧ SybilBreak pol d.ever (dated d.era) acts := by
  obtain ⟨acts, hacts⟩ := day_acts hap h hlast
  have hnd : (acts.map (·.tag)).Nodup := hacts ▸ tag_once_in_history hap h hlast _
  rcases enrolled_bound pol hpk d.ever (dated d.era) acts hnd with hle | hbreak
  · left
    rw [← hacts, List.length_map]
    exact hle.1
  · exact .inr ⟨acts, hacts, hbreak⟩

/-- **Whoever was taken out stays out.** The issuer's word `t` has nobody at the place `j`, which somebody has had, and no list from before it counts. Then until the next
era no list that an act may be shown against has anybody there. -/
theorem revoked_stays_out {d : Doors} {j : Nat} (hgone : d.current j = none) (hhad : d.ever j ≠ none) (halone : ∀ t ∈ d.trees, t j = none) :
    ∀ {es : List Entry} {d' : Doors}, Run pol dated standing d es d' → d'.era = d.era → ∀ t ∈ d'.trees, t j = none := by
  have key : ∀ {es : List Entry} {d' : Doors}, Run pol dated standing d es d' → d.era ≤ d'.era ∧
      (d'.era = d.era → d'.current j = none ∧ d'.ever j ≠ none ∧ ∀ t ∈ d'.trees, t j = none) := by
    intro es d' h
    induction h with
    | nil => exact ⟨Nat.le_refl _, fun _ => ⟨hgone, hhad, halone⟩⟩
    | @cons es a b e _ hs ih =>
      obtain ⟨hle, ih⟩ := ih
      refine ⟨Nat.le_trans hle hs.era_le, fun he => ?_⟩
      have out : ∀ {t : Pool}, a.era = d.era → (∀ i x, t i = some x → a.current i = some x ∨ a.ever i = none) → t j = none := by
        intro t hea hnew
        obtain ⟨h1, h2, -⟩ := ih hea
        cases ht : t j with
        | none => rfl
        | some x =>
          rcases hnew j x ht with h | h
          · rw [h1] at h; exact absurd h (by simp)
          · exact absurd h h2
      have stays : ∀ {t : Pool}, a.ever j ≠ none → join a.ever t j ≠ none := by
        intro t h
        cases hx : a.ever j with
        | none => exact absurd hx h
        | some x => simp [join, hx]
      cases hs with
      | newEra e t hlt => exact absurd he (by simp only; omega)
      | enroll t hkeep hnew =>
        obtain ⟨-, h2, h3⟩ := ih he
        refine ⟨out he hnew, stays h2, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact out he hnew
        · exact h3 u hu
      | revoke t hnew =>
        obtain ⟨-, h2, -⟩ := ih he
        exact ⟨out he hnew, stays h2, fun u hu => by rw [List.mem_singleton.1 hu]; exact out he hnew⟩
      | act s tag tree b' hplace _ _ hb => exact ih he
  intro es d' h he
  exact ((key h).2 he).2.2

end

end PanZk.Zkvm.CredentialLedger

#assert_std_axioms
  PanZk.Zkvm.CredentialLedger.tag_once_in_history
  PanZk.Zkvm.CredentialLedger.day_sybil_bound
  PanZk.Zkvm.CredentialLedger.revoked_stays_out
