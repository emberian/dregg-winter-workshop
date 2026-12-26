-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirRbr
import Dsig.ConcreteSecurity.Frac
import Dsig.Tactics.StdAxioms

/-!
# Public-coin reductions with round-by-round knowledge soundness

An interactive oracle reduction (ePrint 2026/2930, §2.4) in the vocabulary of `Dsig.Piop`: in each
of `k` rounds the prover sends a message and the verifier a challenge numbered below
`challengeCard`; at the end the verifier checks the run and names a new statement.

* `Reduction.toIop` reads a reduction between two relations as a `PublicCoinIop`: the language is
  the statements with a witness, and a run is accepted when the check passes and the new statement
  has a witness.
* `Reduction.Knowledge` is Definitions 2.11 and 2.12, the knowledge state function with its
  extractor. The state of a prefix depends on a witness. A challenge is counted when some witness
  is in the state after it while the witness extracted from it is not in the state before it. For
  each prefix and message at most `badCard` challenges are counted.
* `Knowledge.toRbr` forgets the witnesses and gives a `RbrStateFunction` of `toIop` with the same
  counts.
* `Knowledge.extraction`: on an accepted run with no counted challenge, every witness of the new
  statement is mapped by the extractors to a witness of the old one.
* `Knowledge.comp` is Lemma 2.13: the reduction that runs one after the other has the two lists of
  counts, one after the other. `Knowledge.pullback` moves a reduction along a map of statements.
* `Knowledge.Within` compares the counts, each over its number of challenges, to a list of
  fractions; `within_comp` appends two such lists.
-/

namespace Dsig.Crypto.Beep

open Dsig.Piop Dsig.ConcreteSecurity

set_option autoImplicit false

/-- A `k`-round public-coin reduction from statements `Stmt` to statements `Stmt'`. -/
structure Reduction (Stmt Stmt' Msg : Type) (k : Nat) where
  challengeCard : Fin k → Nat
  h_chal_pos : ∀ r : Fin k, 0 < challengeCard r
  check : Stmt → List (Msg × Nat) → Bool
  out : Stmt → List (Msg × Nat) → Stmt'

/-- Distinct numbers of entries that satisfy `bad` are at most the entries that do. -/
theorem index_count {α : Type} (d : α) (C : List α) (bad : α → Prop) {B : Nat}
    (hB : C.countP (fun a => @decide (bad a) (Classical.propDecidable _)) ≤ B)
    (L : List (Fin C.length)) (hnd : L.Nodup)
    (h : ∀ ch ∈ L, bad (C.getD ch.1 d)) : L.length ≤ B :=
  Nat.le_trans (Whir.fin_count d C (fun a => @decide (bad a) (Classical.propDecidable _)) L hnd
    fun ch hch => @decide_eq_true _ (Classical.propDecidable _) (h ch hch)) hB

theorem getD_append_left {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

namespace Reduction

variable {Stmt Stmt' Stmt'' Msg W Win Wmid Wout : Type} {k k₁ k₂ : Nat}

open Classical in
/-- The reduction as a public-coin protocol for the statements that have a witness. -/
noncomputable def toIop (red : Reduction Stmt Stmt' Msg k) (R : Stmt → Win → Prop)
    (R' : Stmt' → Wout → Prop) : PublicCoinIop Stmt Msg k where
  challengeCard := red.challengeCard
  h_chal_pos := red.h_chal_pos
  inLang x := ∃ w, R x w
  verify x tr := red.check x tr && decide (∃ w, R' (red.out x tr) w)

/-- Definitions 2.11 and 2.12. `State` is the knowledge state function on prefixes of a run, with
state witnesses in `W`; `ext` is the extractor of one round. `init` and `final` tie the empty and
the complete run to the two relations, `flip` bounds the challenges of a round after which some
witness is in the state while its extraction was not. -/
structure Knowledge (red : Reduction Stmt Stmt' Msg k) (W : Type)
    (R : Stmt → Win → Prop) (R' : Stmt' → Wout → Prop) where
  State : Stmt → List (Msg × Nat) → W → Prop
  ext : Stmt → List (Msg × Nat) → Msg → Nat → W → W
  lower : W → Win
  lift : Wout → W
  badCard : Fin k → Nat
  init : ∀ x w, State x [] w → R x (lower w)
  final : ∀ x tr w, tr.length = k → red.check x tr = true → R' (red.out x tr) w →
    State x tr (lift w)
  flip : ∀ (x : Stmt) (r : Fin k) (pref : List (Msg × Nat)) (m : Msg), pref.length = r.1 →
    ∀ L : List (Fin (red.challengeCard r)), L.Nodup →
      (∀ ch ∈ L, ∃ w, State x (pref ++ [(m, ch.1)]) w ∧ ¬ State x pref (ext x pref m ch.1 w)) →
      L.length ≤ badCard r

namespace Knowledge

variable {red : Reduction Stmt Stmt' Msg k} {R : Stmt → Win → Prop} {R' : Stmt' → Wout → Prop}

/-- The state function without its witnesses: a prefix is live when some witness is in its
state. -/
noncomputable def toRbr (kn : Knowledge red W R R') : RbrStateFunction (red.toIop R R') where
  Live x tr := ∃ w, kn.State x tr w
  badCard := kn.badCard
  doomed_init x hx := fun ⟨w, hw⟩ => hx ⟨kn.lower w, kn.init x w hw⟩
  accept_implies_live x tr hlen hv := by
    have hv' : (red.check x tr &&
        @decide (∃ w, R' (red.out x tr) w) (Classical.propDecidable _)) = true := hv
    rw [Bool.and_eq_true] at hv'
    obtain ⟨w, hw⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hv'.2
    exact ⟨kn.lift w, kn.final x tr w hlen hv'.1 hw⟩
  round_flip_bound x r pref m hlen hdoom L hnd hlive := by
    apply kn.flip x r pref m hlen L hnd
    intro ch hch
    obtain ⟨w, hw⟩ := Classical.not_not.mp (hlive ch hch)
    exact ⟨w, hw, fun h => hdoom ⟨_, h⟩⟩

/-- The challenge at position `i` of the run is one that `flip` counts. -/
def Flips (kn : Knowledge red W R R') (x : Stmt) (tr : List (Msg × Nat)) (i : Nat) : Prop :=
  ∃ m ch, tr[i]? = some (m, ch) ∧ ∃ w, kn.State x (tr.take i ++ [(m, ch)]) w ∧
    ¬ kn.State x (tr.take i) (kn.ext x (tr.take i) m ch w)

/-- The extractors of the first `i` rounds, last round first. -/
def extract (kn : Knowledge red W R R') (x : Stmt) (tr : List (Msg × Nat)) : Nat → W → W
  | 0, w => w
  | i + 1, w =>
    match tr[i]? with
    | some (m, ch) => extract kn x tr i (kn.ext x (tr.take i) m ch w)
    | none => extract kn x tr i w

theorem extract_state (kn : Knowledge red W R R') (x : Stmt) (tr : List (Msg × Nat)) :
    ∀ (i : Nat) (w : W), i ≤ tr.length → kn.State x (tr.take i) w →
      (∀ j, j < i → ¬ kn.Flips x tr j) → kn.State x [] (kn.extract x tr i w)
  | 0, _, _, h, _ => h
  | i + 1, w, hi, h, hgood => by
    have hlt : i < tr.length := hi
    have hget : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hlt
    have htake : tr.take i ++ [(tr[i].1, tr[i].2)] = tr.take (i + 1) :=
      List.take_append_getElem hlt
    have hstep : kn.State x (tr.take i) (kn.ext x (tr.take i) tr[i].1 tr[i].2 w) :=
      Classical.byContradiction fun hno =>
        hgood i (Nat.lt_succ_self i) ⟨_, _, hget, w, by rw [htake]; exact h, hno⟩
    have hrec := extract_state kn x tr i _ (Nat.le_of_lt hlt) hstep
      (fun j hj => hgood j (Nat.lt_succ_of_lt hj))
    rw [extract, hget]
    exact hrec

/-- **Knowledge soundness of a run.** When the verifier's check passes and no challenge of the
run is one that `flip` counts, the extractors turn every witness of the new statement into a
witness of the old one. -/
theorem extraction (kn : Knowledge red W R R') (x : Stmt) (tr : List (Msg × Nat)) (w : Wout)
    (hlen : tr.length = k) (hcheck : red.check x tr = true) (hw : R' (red.out x tr) w)
    (hgood : ∀ j, j < k → ¬ kn.Flips x tr j) :
    R x (kn.lower (kn.extract x tr k (kn.lift w))) := by
  apply kn.init
  have htake : tr.take k = tr := List.take_of_length_le (Nat.le_of_eq hlen)
  apply kn.extract_state x tr k _ (Nat.le_of_eq hlen.symm) _ hgood
  rw [htake]
  exact kn.final x tr w hlen hcheck hw

/-- The counts of the rounds, each over the number of its challenges, are at most the entries of
`errs`, in order. -/
def Within (kn : Knowledge red W R R') (errs : List Frac) : Prop :=
  errs.length = k ∧ ∀ r : Fin k,
    Frac.ofDiv (kn.badCard r) (red.challengeCard r) ≤ errs.getD r.1 1

/-- With every entry of the list at most `bound`, so is every round's fraction. -/
theorem Within.le (kn : Knowledge red W R R') {errs : List Frac} (h : kn.Within errs)
    {bound : Frac} (hb : ∀ a ∈ errs, a ≤ bound) (r : Fin k) :
    Frac.ofDiv (kn.badCard r) (red.challengeCard r) ≤ bound := by
  have hr : r.1 < errs.length := by rw [h.1]; exact r.2
  refine Frac.le_trans (h.2 r) (hb _ ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  exact List.getElem_mem hr

end Knowledge

/-! ## A reduction along a map of statements -/

/-- Run `red` on the image of a statement. -/
def pullback (red : Reduction Stmt' Stmt'' Msg k) (f : Stmt → Stmt') : Reduction Stmt Stmt'' Msg k where
  challengeCard := red.challengeCard
  h_chal_pos := red.h_chal_pos
  check x tr := red.check (f x) tr
  out x tr := red.out (f x) tr

/-- When `g` carries the witnesses of `f x` to witnesses of `x`, the pulled-back reduction has the
same counts. -/
def Knowledge.pullback {red : Reduction Stmt' Stmt'' Msg k} {Win' : Type}
    {R₀ : Stmt → Win' → Prop} {R : Stmt' → Win → Prop} {R' : Stmt'' → Wout → Prop}
    (kn : Knowledge red W R R') (f : Stmt → Stmt') (g : Win → Win')
    (hg : ∀ x w, R (f x) w → R₀ x (g w)) : Knowledge (red.pullback f) W R₀ R' where
  State x tr w := kn.State (f x) tr w
  ext x pref m ch w := kn.ext (f x) pref m ch w
  lower w := g (kn.lower w)
  lift := kn.lift
  badCard := kn.badCard
  init x w h := hg x _ (kn.init (f x) w h)
  final x tr w hlen hc hw := kn.final (f x) tr w hlen hc hw
  flip x r pref m hlen L hnd hbad := kn.flip (f x) r pref m hlen L hnd hbad

theorem Knowledge.within_pullback {red : Reduction Stmt' Stmt'' Msg k} {Win' : Type}
    {R₀ : Stmt → Win' → Prop} {R : Stmt' → Win → Prop} {R' : Stmt'' → Wout → Prop}
    (kn : Knowledge red W R R') (f : Stmt → Stmt') (g : Win → Win')
    (hg : ∀ x w, R (f x) w → R₀ x (g w)) {errs : List Frac} (h : kn.Within errs) :
    (kn.pullback f g hg).Within errs := h

/-! ## One reduction after another (Lemma 2.13) -/

/-- A function of the rounds of two phases, the first phase's rounds first. -/
def phased {α : Type} (c₁ : Fin k₁ → α) (c₂ : Fin k₂ → α) (r : Fin (k₁ + k₂)) : α :=
  if h : r.1 < k₁ then c₁ ⟨r.1, h⟩ else c₂ ⟨r.1 - k₁, by have := r.2; omega⟩

theorem phased_left {α : Type} (c₁ : Fin k₁ → α) (c₂ : Fin k₂ → α) (r : Fin (k₁ + k₂))
    (h : r.1 < k₁) : phased c₁ c₂ r = c₁ ⟨r.1, h⟩ := dite_eq_left h

theorem phased_right {α : Type} (c₁ : Fin k₁ → α) (c₂ : Fin k₂ → α) (r : Fin (k₁ + k₂))
    (h : ¬ r.1 < k₁) : phased c₁ c₂ r = c₂ ⟨r.1 - k₁, by have := r.2; omega⟩ := dite_eq_right h

/-- Run `r₁`, then `r₂` on the statement `r₁` names. -/
def comp (r₁ : Reduction Stmt Stmt' Msg k₁) (r₂ : Reduction Stmt' Stmt'' Msg k₂) :
    Reduction Stmt Stmt'' Msg (k₁ + k₂) where
  challengeCard := phased r₁.challengeCard r₂.challengeCard
  h_chal_pos r := by
    unfold phased
    split
    · exact r₁.h_chal_pos _
    · exact r₂.h_chal_pos _
  check x tr := r₁.check x (tr.take k₁) && r₂.check (r₁.out x (tr.take k₁)) (tr.drop k₁)
  out x tr := r₂.out (r₁.out x (tr.take k₁)) (tr.drop k₁)

section Comp

variable {r₁ : Reduction Stmt Stmt' Msg k₁} {r₂ : Reduction Stmt' Stmt'' Msg k₂}
  {R : Stmt → Win → Prop} {R' : Stmt' → Wmid → Prop} {R'' : Stmt'' → Wout → Prop} {W₁ W₂ : Type}

/-- The state of the composition: the first reduction's state before its last challenge, then
the first check together with the second reduction's state on the statement the first names. -/
def compState (kn₁ : Knowledge r₁ W₁ R R') (kn₂ : Knowledge r₂ W₂ R' R'') (x : Stmt)
    (tr : List (Msg × Nat)) (w : W₁ ⊕ W₂) : Prop :=
  if tr.length < k₁ then
    match w with
    | .inl w₁ => kn₁.State x tr w₁
    | .inr _ => False
  else
    match w with
    | .inl _ => False
    | .inr w₂ => r₁.check x (tr.take k₁) = true ∧
        kn₂.State (r₁.out x (tr.take k₁)) (tr.drop k₁) w₂

/-- The extractor of the composition. At the last challenge of the first reduction a witness of
the second reduction's initial state is carried to the first reduction's final state. -/
def compExt (kn₁ : Knowledge r₁ W₁ R R') (kn₂ : Knowledge r₂ W₂ R' R'') (x : Stmt)
    (pref : List (Msg × Nat)) (m : Msg) (ch : Nat) (w : W₁ ⊕ W₂) : W₁ ⊕ W₂ :=
  if pref.length + 1 < k₁ then
    match w with
    | .inl w₁ => .inl (kn₁.ext x pref m ch w₁)
    | .inr w₂ => .inr w₂
  else if pref.length < k₁ then
    match w with
    | .inl w₁ => .inl w₁
    | .inr w₂ => .inl (kn₁.ext x pref m ch (kn₁.lift (kn₂.lower w₂)))
  else
    match w with
    | .inl w₁ => .inl w₁
    | .inr w₂ => .inr (kn₂.ext (r₁.out x (pref.take k₁)) (pref.drop k₁) m ch w₂)

/-- A challenge of the first phase that the composition counts is one the first reduction
counts. -/
theorem comp_flip_left (kn₁ : Knowledge r₁ W₁ R R') (kn₂ : Knowledge r₂ W₂ R' R'') (x : Stmt)
    (pref : List (Msg × Nat)) (m : Msg) (ch : Nat) (hlt : pref.length < k₁)
    (h : ∃ w, compState kn₁ kn₂ x (pref ++ [(m, ch)]) w ∧
      ¬ compState kn₁ kn₂ x pref (compExt kn₁ kn₂ x pref m ch w)) :
    ∃ w, kn₁.State x (pref ++ [(m, ch)]) w ∧ ¬ kn₁.State x pref (kn₁.ext x pref m ch w) := by
  obtain ⟨w, hw, hno⟩ := h
  have hlen : (pref ++ [(m, ch)]).length = pref.length + 1 := by
    rw [List.length_append, List.length_cons, List.length_nil]
  unfold compState at hw hno
  unfold compExt at hno
  rw [ite_eq_left hlt] at hno
  rw [hlen] at hw
  by_cases h1 : pref.length + 1 < k₁
  · rw [ite_eq_left h1] at hw hno
    cases w with
    | inl w₁ => exact ⟨w₁, hw, hno⟩
    | inr w₂ => exact hw.elim
  · rw [ite_eq_right h1] at hw hno
    rw [ite_eq_left hlt] at hno
    cases w with
    | inl w₁ => exact hw.elim
    | inr w₂ =>
      have hk : (pref ++ [(m, ch)]).length = k₁ := by omega
      have htake : (pref ++ [(m, ch)]).take k₁ = pref ++ [(m, ch)] :=
        List.take_of_length_le (Nat.le_of_eq hk)
      have hdrop : (pref ++ [(m, ch)]).drop k₁ = [] :=
        List.drop_of_length_le (Nat.le_of_eq hk)
      have hw' : r₁.check x ((pref ++ [(m, ch)]).take k₁) = true ∧
          kn₂.State (r₁.out x ((pref ++ [(m, ch)]).take k₁)) ((pref ++ [(m, ch)]).drop k₁) w₂ := hw
      rw [htake, hdrop] at hw'
      exact ⟨kn₁.lift (kn₂.lower w₂),
        kn₁.final x _ _ hk hw'.1 (kn₂.init _ _ hw'.2), hno⟩

/-- A challenge of the second phase that the composition counts is one the second reduction
counts, on the statement the first reduction names. -/
theorem comp_flip_right (kn₁ : Knowledge r₁ W₁ R R') (kn₂ : Knowledge r₂ W₂ R' R'') (x : Stmt)
    (pref : List (Msg × Nat)) (m : Msg) (ch : Nat) (hge : k₁ ≤ pref.length)
    (h : ∃ w, compState kn₁ kn₂ x (pref ++ [(m, ch)]) w ∧
      ¬ compState kn₁ kn₂ x pref (compExt kn₁ kn₂ x pref m ch w)) :
    ∃ w, kn₂.State (r₁.out x (pref.take k₁)) (pref.drop k₁ ++ [(m, ch)]) w ∧
      ¬ kn₂.State (r₁.out x (pref.take k₁)) (pref.drop k₁)
        (kn₂.ext (r₁.out x (pref.take k₁)) (pref.drop k₁) m ch w) := by
  obtain ⟨w, hw, hno⟩ := h
  have hlen : (pref ++ [(m, ch)]).length = pref.length + 1 := by
    rw [List.length_append, List.length_cons, List.length_nil]
  have h0 : ¬ pref.length < k₁ := by omega
  have h1 : ¬ pref.length + 1 < k₁ := by omega
  unfold compState at hw hno
  unfold compExt at hno
  rw [hlen, ite_eq_right h1] at hw
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0] at hno
  cases w with
  | inl w₁ => exact hw.elim
  | inr w₂ =>
    have hw' : r₁.check x ((pref ++ [(m, ch)]).take k₁) = true ∧
        kn₂.State (r₁.out x ((pref ++ [(m, ch)]).take k₁)) ((pref ++ [(m, ch)]).drop k₁) w₂ := hw
    rw [List.take_append_of_le_length hge, List.drop_append_of_le_length hge] at hw'
    exact ⟨w₂, hw'.2, fun hs => hno ⟨hw'.1, hs⟩⟩

/-- Counts of indices move along an equation of the number of challenges. -/
theorem flip_cast {c c' : Nat} (hc : c = c') (P : Nat → Prop) (B : Nat)
    (h : ∀ L' : List (Fin c'), L'.Nodup → (∀ ch ∈ L', P ch.1) → L'.length ≤ B)
    (L : List (Fin c)) (hnd : L.Nodup) (hP : ∀ ch ∈ L, P ch.1) : L.length ≤ B := by
  subst hc
  exact h L hnd hP

/-- **Lemma 2.13.** The composition of two reductions has round-by-round knowledge soundness,
with the counts of the first followed by the counts of the second. -/
def Knowledge.comp (kn₁ : Knowledge r₁ W₁ R R') (kn₂ : Knowledge r₂ W₂ R' R'') :
    Knowledge (r₁.comp r₂) (W₁ ⊕ W₂) R R'' where
  State := compState kn₁ kn₂
  ext := compExt kn₁ kn₂
  lower w :=
    match w with
    | .inl w₁ => kn₁.lower w₁
    | .inr w₂ => kn₁.lower (kn₁.lift (kn₂.lower w₂))
  lift w := .inr (kn₂.lift w)
  badCard := phased kn₁.badCard kn₂.badCard
  init x w h := by
    unfold compState at h
    by_cases hk : ([] : List (Msg × Nat)).length < k₁
    · rw [ite_eq_left hk] at h
      cases w with
      | inl w₁ => exact kn₁.init x w₁ h
      | inr w₂ => exact h.elim
    · rw [ite_eq_right hk] at h
      cases w with
      | inl w₁ => exact h.elim
      | inr w₂ =>
        have h' : r₁.check x (([] : List (Msg × Nat)).take k₁) = true ∧
            kn₂.State (r₁.out x (([] : List (Msg × Nat)).take k₁))
              (([] : List (Msg × Nat)).drop k₁) w₂ := h
        rw [List.take_nil, List.drop_nil] at h'
        have hk0 : ([] : List (Msg × Nat)).length = k₁ := by
          have : ¬ 0 < k₁ := hk
          show 0 = k₁
          omega
        exact kn₁.init x _ (kn₁.final x [] _ hk0 h'.1 (kn₂.init _ _ h'.2))
  final x tr w hlen hcheck hw := by
    have hc : (r₁.check x (tr.take k₁) &&
        r₂.check (r₁.out x (tr.take k₁)) (tr.drop k₁)) = true := hcheck
    rw [Bool.and_eq_true] at hc
    have hk : ¬ tr.length < k₁ := by omega
    have hd : (tr.drop k₁).length = k₂ := by rw [List.length_drop]; omega
    unfold compState
    rw [ite_eq_right hk]
    exact ⟨hc.1, kn₂.final _ _ w hd hc.2 hw⟩
  flip x r pref m hlen L hnd hbad := by
    by_cases h : r.1 < k₁
    · rw [phased_left _ _ r h]
      refine flip_cast (phased_left r₁.challengeCard r₂.challengeCard r h)
        (fun ch => ∃ w, compState kn₁ kn₂ x (pref ++ [(m, ch)]) w ∧
          ¬ compState kn₁ kn₂ x pref (compExt kn₁ kn₂ x pref m ch w)) _ ?_ L hnd hbad
      intro L' hnd' hbad'
      exact kn₁.flip x ⟨r.1, h⟩ pref m hlen L' hnd' fun ch hch =>
        comp_flip_left kn₁ kn₂ x pref m ch.1 (by rw [hlen]; exact h) (hbad' ch hch)
    · rw [phased_right _ _ r h]
      refine flip_cast (phased_right r₁.challengeCard r₂.challengeCard r h)
        (fun ch => ∃ w, compState kn₁ kn₂ x (pref ++ [(m, ch)]) w ∧
          ¬ compState kn₁ kn₂ x pref (compExt kn₁ kn₂ x pref m ch w)) _ ?_ L hnd hbad
      intro L' hnd' hbad'
      have hge : k₁ ≤ pref.length := by omega
      exact kn₂.flip (r₁.out x (pref.take k₁)) ⟨r.1 - k₁, by have := r.2; omega⟩ (pref.drop k₁) m
        (by rw [List.length_drop, hlen]) L' hnd' fun ch hch =>
        comp_flip_right kn₁ kn₂ x pref m ch.1 hge (hbad' ch hch)

/-- The fractions of a composition are the two lists of fractions, one after the other. -/
theorem Knowledge.within_comp (kn₁ : Knowledge r₁ W₁ R R') (kn₂ : Knowledge r₂ W₂ R' R'')
    {e₁ e₂ : List Frac} (h₁ : kn₁.Within e₁) (h₂ : kn₂.Within e₂) :
    (kn₁.comp kn₂).Within (e₁ ++ e₂) := by
  refine ⟨by rw [List.length_append, h₁.1, h₂.1], fun r => ?_⟩
  have hb : (kn₁.comp kn₂).badCard r = phased kn₁.badCard kn₂.badCard r := rfl
  have hc : (r₁.comp r₂).challengeCard r = phased r₁.challengeCard r₂.challengeCard r := rfl
  by_cases h : r.1 < k₁
  · rw [hb, hc, phased_left _ _ r h, phased_left _ _ r h,
      getD_append_left e₁ e₂ 1 (by rw [h₁.1]; exact h)]
    exact h₁.2 ⟨r.1, h⟩
  · rw [hb, hc, phased_right _ _ r h, phased_right _ _ r h,
      getD_append_right e₁ e₂ 1 (by rw [h₁.1]; omega), h₁.1]
    exact h₂.2 ⟨r.1 - k₁, by have := r.2; omega⟩

end Comp

/-! ## The reduction of no rounds -/

/-- No rounds: the statement is kept. -/
def idle (Stmt Msg : Type) : Reduction Stmt Stmt Msg 0 where
  challengeCard := fun r => r.elim0
  h_chal_pos := fun r => r.elim0
  check _ _ := true
  out x _ := x

/-- The reduction of no rounds keeps every witness. -/
def Knowledge.idle {Stmt Msg Win : Type} (R : Stmt → Win → Prop) :
    Knowledge (Reduction.idle Stmt Msg) Win R R where
  State x _ w := R x w
  ext _ _ _ _ w := w
  lower w := w
  lift w := w
  badCard := fun r => r.elim0
  init _ _ h := h
  final _ _ _ _ _ h := h
  flip _ r := r.elim0

theorem Knowledge.within_idle {Stmt Msg Win : Type} (R : Stmt → Win → Prop) :
    (Knowledge.idle (Msg := Msg) R).Within [] :=
  ⟨rfl, fun r => r.elim0⟩

end Reduction

#assert_std_axioms index_count Reduction.Knowledge.toRbr Reduction.Knowledge.extraction
  Reduction.Knowledge.Within.le Reduction.Knowledge.pullback Reduction.Knowledge.comp
  Reduction.Knowledge.within_comp Reduction.Knowledge.idle

end Dsig.Crypto.Beep
