
/-!
# `Dsig.Datalog.SccStratification` — checked stratum assignments and perfect-model exactness

A Datalog program with negation is evaluated stratum by stratum. The order of evaluation must
come from a *checked* stratum assignment on predicates, never from the position of a rule in the
program text.

Shape of the definitions:

* `Rule α` is a ground rule `head ← pos, ¬ neg` over atoms `α`; `pred : α → PredId P` names the
  predicate of an atom (the propositional case is `α := PredId P`, `pred := id`; rules with
  variables ground to this shape with the same predicate-level edges).
* `checkSccStratification pred stratum prog` accepts when every positive body atom has
  `stratum ≤ stratum head` and every negated body atom has `stratum < stratum head`.
* `Reach pred prog q p f` is a path `q → … → p` in the predicate dependency graph; `f` records
  whether the path uses a negative edge.
* `evalBelow pred stratum prog n` is the database after strata `0, …, n - 1` were saturated in
  order, each stage running only the rules whose *head* has that stratum.
  `evalStrat … S = evalBelow … (S + 1)`.
* `Deriv prog N a` is derivability of `a` in the reduct of `prog` by `N` (negation read in `N`);
  `Stable prog M` says `M` is exactly the least model of its own reduct.

What is proved:

* `no_negative_cycle`: an accepted program has no dependency cycle through a negative edge.
* `stratum_permanence`: an atom of stratum `< m` has the same truth value at every later stage.
* `negated_premise_stable`, `fires_final`: under an accepted assignment, the negated premises of
  a rule keep the value they had when the rule's stratum was evaluated, and the rule fires in the
  final database exactly when it fired at its own stratum.
* `evalStrat_stable` and `stable_unique`: the stratified evaluator computes a stable model, and
  an accepted program has at most one; so the evaluator computes the perfect model.
* `falsifier_positional_strata_derive_permit_and_revoked`: evaluating rule groups in listed order
  with no check on `stratum head` derives both `permit` and `revoked` from
  `permit ← ¬ revoked` followed by `revoked ←`; the checker rejects that layering.
-/

namespace Dsig.Datalog.SccStratification

set_option autoImplicit false

/-- Predicate identifiers. -/
abbrev PredId (P : Nat) := Fin P

/-- A ground rule `head ← pos₁, …, ¬ neg₁, …`. -/
structure Rule (α : Type) where
  head : α
  pos : List α
  neg : List α

variable {α : Type} {P : Nat}

/-! ## 1. The checked stratum assignment -/

/-- One rule respects the assignment: `≤` on positive premises, `<` on negated premises. -/
def ruleOk (pred : α → PredId P) (stratum : PredId P → Nat) (r : Rule α) : Bool :=
  r.pos.all (fun b => decide (stratum (pred b) ≤ stratum (pred r.head))) &&
  r.neg.all (fun b => decide (stratum (pred b) < stratum (pred r.head)))

/-- The checker: every rule respects the claimed stratum assignment. -/
def checkSccStratification (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) : Bool :=
  prog.all (ruleOk pred stratum)

theorem checkSccStratification_iff (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) :
    checkSccStratification pred stratum prog = true ↔
      ∀ r ∈ prog,
        (∀ b ∈ r.pos, stratum (pred b) ≤ stratum (pred r.head)) ∧
        (∀ b ∈ r.neg, stratum (pred b) < stratum (pred r.head)) := by
  simp only [checkSccStratification, ruleOk, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

/-- `q →⁺ p`: some rule for `p` has a positive premise of predicate `q`. -/
def PosEdge (pred : α → PredId P) (prog : List (Rule α)) (q p : PredId P) : Prop :=
  ∃ r ∈ prog, pred r.head = p ∧ ∃ b ∈ r.pos, pred b = q

/-- `q →⁻ p`: some rule for `p` has a negated premise of predicate `q`. -/
def NegEdge (pred : α → PredId P) (prog : List (Rule α)) (q p : PredId P) : Prop :=
  ∃ r ∈ prog, pred r.head = p ∧ ∃ b ∈ r.neg, pred b = q

/-- Non-empty paths in the dependency graph; the flag is `true` iff a negative edge is used. -/
inductive Reach (pred : α → PredId P) (prog : List (Rule α)) : PredId P → PredId P → Bool → Prop
  | pos {q p : PredId P} : PosEdge pred prog q p → Reach pred prog q p false
  | neg {q p : PredId P} : NegEdge pred prog q p → Reach pred prog q p true
  | trans {a b c : PredId P} {f g : Bool} :
      Reach pred prog a b f → Reach pred prog b c g → Reach pred prog a c (f || g)

/-- Along a path the stratum never drops, and it rises strictly across a negative edge. -/
theorem reach_stratum (pred : α → PredId P) (stratum : PredId P → Nat) (prog : List (Rule α))
    (hok : checkSccStratification pred stratum prog = true)
    {q p : PredId P} {f : Bool} (h : Reach pred prog q p f) :
    stratum q ≤ stratum p ∧ (f = true → stratum q < stratum p) := by
  have hc := (checkSccStratification_iff pred stratum prog).mp hok
  induction h with
  | pos e =>
    obtain ⟨r, hr, rfl, b, hb, rfl⟩ := e
    exact ⟨(hc r hr).1 b hb, fun h => Bool.noConfusion h⟩
  | neg e =>
    obtain ⟨r, hr, rfl, b, hb, rfl⟩ := e
    exact ⟨Nat.le_of_lt ((hc r hr).2 b hb), fun _ => (hc r hr).2 b hb⟩
  | @trans _ _ _ f g _ _ ih1 ih2 =>
    refine ⟨Nat.le_trans ih1.1 ih2.1, fun h => ?_⟩
    cases f with
    | true => exact Nat.lt_of_lt_of_le (ih1.2 rfl) ih2.1
    | false => exact Nat.lt_of_le_of_lt ih1.1 (ih2.2 h)

/-- **No cycle through negation.** An accepted program has no dependency path from a predicate
back to itself that uses a negative edge. -/
theorem no_negative_cycle (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (hok : checkSccStratification pred stratum prog = true)
    (p : PredId P) : ¬ Reach pred prog p p true := fun h =>
  Nat.lt_irrefl _ ((reach_stratum pred stratum prog hok h).2 rfl)

/-- info: 'Dsig.Datalog.SccStratification.no_negative_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_negative_cycle

/-! ## 2. Saturation of one rule group -/

/-- A database: the set of derived atoms. -/
abbrev DB (α : Type) := α → Bool

/-- The body of `r` holds in `db`. -/
def fires (r : Rule α) (db : DB α) : Bool :=
  r.pos.all db && r.neg.all (fun b => !db b)

/-- One round of immediate consequence. -/
def step [DecidableEq α] (rules : List (Rule α)) (db : DB α) : DB α :=
  fun a => db a || rules.any (fun r => decide (r.head = a) && fires r db)

/-- Every rule whose body holds already has its head. -/
def closedB (rules : List (Rule α)) (db : DB α) : Bool :=
  rules.all (fun r => !fires r db || db r.head)

/-- Fuelled saturation: iterate `step` until `closedB`. -/
def sat [DecidableEq α] (rules : List (Rule α)) : Nat → DB α → DB α
  | 0, db => db
  | fuel + 1, db => if closedB rules db then db else sat rules fuel (step rules db)

/-- Number of rules whose head is still absent. -/
def unfired (rules : List (Rule α)) (db : DB α) : Nat :=
  rules.countP (fun r => !db r.head)

theorem step_true_iff [DecidableEq α] (rules : List (Rule α)) (db : DB α) (a : α) :
    step rules db a = true ↔
      db a = true ∨ ∃ r ∈ rules, r.head = a ∧ fires r db = true := by
  simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem step_other [DecidableEq α] (rules : List (Rule α)) (db : DB α) (a : α)
    (hno : ∀ r ∈ rules, r.head ≠ a) : step rules db a = db a := by
  cases hs : step rules db a with
  | false =>
    cases hd : db a with
    | false => rfl
    | true =>
      have := (step_true_iff rules db a).mpr (Or.inl hd)
      rw [hs] at this
      exact Bool.noConfusion this
  | true =>
    rcases (step_true_iff rules db a).mp hs with hd | ⟨r, hr, hra, _⟩
    · exact hd.symm
    · exact absurd hra (hno r hr)

theorem closedB_apply {rules : List (Rule α)} {db : DB α} (hc : closedB rules db = true)
    {r : Rule α} (hr : r ∈ rules) (hf : fires r db = true) : db r.head = true := by
  have h := List.all_eq_true.mp hc r hr
  rw [hf] at h
  exact h

theorem exists_of_not_closed {rules : List (Rule α)} {db : DB α}
    (hc : closedB rules db = false) :
    ∃ r ∈ rules, fires r db = true ∧ db r.head = false := by
  induction rules with
  | nil => exact Bool.noConfusion hc
  | cons r rs ih =>
    cases hf : fires r db with
    | false =>
      have hrs : closedB rs db = false := by
        have h := hc
        simp only [closedB, List.all_cons, hf] at h
        exact h
      obtain ⟨x, hx, h1, h2⟩ := ih hrs
      exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2⟩
    | true =>
      cases hh : db r.head with
      | false => exact ⟨r, List.mem_cons_self, hf, hh⟩
      | true =>
        have hrs : closedB rs db = false := by
          have h := hc
          simp only [closedB, List.all_cons, hf, hh] at h
          exact h
        obtain ⟨x, hx, h1, h2⟩ := ih hrs
        exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2⟩

theorem countP_le_of_imp {β : Type} (p q : β → Bool) :
    ∀ l : List β, (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl _
  | y :: l, himp => by
    have ih := countP_le_of_imp p q l (fun z hz => himp z (List.mem_cons_of_mem _ hz))
    have hy := himp y List.mem_cons_self
    rw [List.countP_cons, List.countP_cons]
    cases hpy : p y with
    | false => cases hqy : q y <;> simp <;> omega
    | true => rw [hy hpy]; simp; omega

theorem countP_lt_of_imp {β : Type} (p q : β → Bool) :
    ∀ l : List β, (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => nomatch hx
  | y :: l, himp, ⟨x, hx, hq, hp⟩ => by
    have himp' : ∀ z ∈ l, p z = true → q z = true :=
      fun z hz => himp z (List.mem_cons_of_mem _ hz)
    have hle := countP_le_of_imp p q l himp'
    have hy := himp y List.mem_cons_self
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hq, hp]; simp; omega
    · have ih := countP_lt_of_imp p q l himp' ⟨x, hx', hq, hp⟩
      cases hpy : p y with
      | false => cases hqy : q y <;> simp <;> omega
      | true => rw [hy hpy]; simp; omega

/-- A round that is not yet closed puts at least one new head into the database. -/
theorem unfired_step_lt [DecidableEq α] (rules : List (Rule α)) (db : DB α)
    (hc : closedB rules db = false) :
    unfired rules (step rules db) < unfired rules db := by
  obtain ⟨r, hr, hf, hh⟩ := exists_of_not_closed hc
  refine countP_lt_of_imp _ _ rules ?_ ⟨r, hr, ?_, ?_⟩
  · intro x _ hx
    cases hdx : db x.head with
    | false => rfl
    | true =>
      have : step rules db x.head = true := (step_true_iff rules db x.head).mpr (Or.inl hdx)
      rw [this] at hx
      exact Bool.noConfusion hx
  · rw [hh]; rfl
  · have : step rules db r.head = true :=
      (step_true_iff rules db r.head).mpr (Or.inr ⟨r, hr, rfl, hf⟩)
    rw [this]; rfl

/-- With fuel at least the number of absent heads, saturation ends closed. -/
theorem sat_closed [DecidableEq α] (rules : List (Rule α)) :
    ∀ (fuel : Nat) (db : DB α), unfired rules db ≤ fuel →
      closedB rules (sat rules fuel db) = true
  | 0, db, h => by
    cases hc : closedB rules db with
    | true => exact hc
    | false =>
      have := unfired_step_lt rules db hc
      omega
  | fuel + 1, db, h => by
    cases hc : closedB rules db with
    | true => simp only [sat, hc, ite_true]
    | false =>
      have hlt := unfired_step_lt rules db hc
      simp only [sat, hc, Bool.false_eq_true, ite_false]
      exact sat_closed rules fuel _ (by omega)

/-- Anything preserved by `step` is preserved by saturation. -/
theorem sat_induction [DecidableEq α] (rules : List (Rule α)) (Q : DB α → Prop)
    (hstep : ∀ db, Q db → Q (step rules db)) :
    ∀ (fuel : Nat) (db : DB α), Q db → Q (sat rules fuel db)
  | 0, _, h => h
  | fuel + 1, db, h => by
    cases hc : closedB rules db with
    | true => simp only [sat, hc, ite_true]; exact h
    | false =>
      simp only [sat, hc, Bool.false_eq_true, ite_false]
      exact sat_induction rules Q hstep fuel _ (hstep db h)

/-! ## 3. Stratified evaluation -/

/-- The rules whose head has stratum `s`. -/
def stratumRules (pred : α → PredId P) (stratum : PredId P → Nat) (prog : List (Rule α))
    (s : Nat) : List (Rule α) :=
  prog.filter (fun r => decide (stratum (pred r.head) = s))

/-- Saturate stratum `s` on top of `db`. -/
def stage [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (s : Nat) (db : DB α) : DB α :=
  sat (stratumRules pred stratum prog s) (stratumRules pred stratum prog s).length db

/-- The database after strata `0, …, n - 1` were saturated in order. -/
def evalBelow [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) : Nat → DB α
  | 0 => fun _ => false
  | n + 1 => stage pred stratum prog n (evalBelow pred stratum prog n)

/-- Stratified evaluation of strata `0, …, S`. -/
def evalStrat [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (S : Nat) : DB α :=
  evalBelow pred stratum prog (S + 1)

theorem mem_stratumRules {pred : α → PredId P} {stratum : PredId P → Nat}
    {prog : List (Rule α)} {s : Nat} {r : Rule α} :
    r ∈ stratumRules pred stratum prog s ↔ r ∈ prog ∧ stratum (pred r.head) = s := by
  simp only [stratumRules, List.mem_filter, decide_eq_true_eq]

/-- A stage changes only atoms of its own stratum. -/
theorem stage_other [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (s : Nat) (db : DB α) (a : α) (ha : stratum (pred a) ≠ s) :
    stage pred stratum prog s db a = db a := by
  refine sat_induction (stratumRules pred stratum prog s) (fun db' => db' a = db a) ?_ _ db rfl
  intro db' h
  rw [step_other _ db' a (fun r hr hra => ha (hra ▸ (mem_stratumRules.mp hr).2))]
  exact h

theorem stage_closed [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (s : Nat) (db : DB α) :
    closedB (stratumRules pred stratum prog s) (stage pred stratum prog s db) = true :=
  sat_closed _ _ db (List.countP_le_length)

/-- **Stratum permanence.** Once every stratum `≤ stratum (pred a)` has been evaluated, the
truth value of `a` never changes at any later stage. No acceptance hypothesis is needed: it
holds because each stage runs only the rules whose head has that stratum. -/
theorem stratum_permanence [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (a : α) {m n : Nat} (ha : stratum (pred a) < m) (hmn : m ≤ n) :
    evalBelow pred stratum prog n a = evalBelow pred stratum prog m a := by
  induction n with
  | zero =>
    have : m = 0 := Nat.le_zero.mp hmn
    subst this
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h | h
    · have : m = n + 1 := Nat.le_antisymm hmn h
      subst this
      rfl
    · have hne : stratum (pred a) ≠ n := by omega
      show stage pred stratum prog n (evalBelow pred stratum prog n) a = _
      rw [stage_other pred stratum prog n _ a hne]
      exact ih h

/-- info: 'Dsig.Datalog.SccStratification.stratum_permanence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stratum_permanence

/-- **Negated premises stay as evaluated.** Under an accepted assignment, a negated premise `b`
of a rule with head stratum `s` has, at every stage from `s` on (so in particular in the final
database), the value it had when stratum `s` started. -/
theorem negated_premise_stable [DecidableEq α] (pred : α → PredId P)
    (stratum : PredId P → Nat) (prog : List (Rule α))
    (hok : checkSccStratification pred stratum prog = true)
    {r : Rule α} (hr : r ∈ prog) {b : α} (hb : b ∈ r.neg) {n : Nat}
    (hn : stratum (pred r.head) ≤ n) :
    evalBelow pred stratum prog n b =
      evalBelow pred stratum prog (stratum (pred r.head)) b :=
  stratum_permanence pred stratum prog b
    (((checkSccStratification_iff pred stratum prog).mp hok r hr).2 b hb) hn

/-- info: 'Dsig.Datalog.SccStratification.negated_premise_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms negated_premise_stable

theorem all_congr_mem {β : Type} (f g : β → Bool) :
    ∀ l : List β, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | y :: l, h => by
    rw [List.all_cons, List.all_cons, h y List.mem_cons_self,
      all_congr_mem f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Under an accepted assignment, a rule's body has the same value in every database from the
end of its own stratum on: a rule fires in the final database exactly when it fired at its
stratum. -/
theorem fires_final [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (hok : checkSccStratification pred stratum prog = true)
    {r : Rule α} (hr : r ∈ prog) {n : Nat} (hn : stratum (pred r.head) < n) :
    fires r (evalBelow pred stratum prog n) =
      fires r (evalBelow pred stratum prog (stratum (pred r.head) + 1)) := by
  have hc := (checkSccStratification_iff pred stratum prog).mp hok r hr
  have hp : ∀ b ∈ r.pos, evalBelow pred stratum prog n b =
      evalBelow pred stratum prog (stratum (pred r.head) + 1) b := fun b hb =>
    stratum_permanence pred stratum prog b (Nat.lt_succ_of_le (hc.1 b hb)) hn
  have hq : ∀ b ∈ r.neg, (!evalBelow pred stratum prog n b) =
      (!evalBelow pred stratum prog (stratum (pred r.head) + 1) b) := fun b hb => by
    rw [stratum_permanence pred stratum prog b (Nat.lt_succ_of_lt (hc.2 b hb)) hn]
  unfold fires
  rw [all_congr_mem _ _ r.pos hp, all_congr_mem _ _ r.neg hq]

/-- info: 'Dsig.Datalog.SccStratification.fires_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fires_final

/-! ## 4. Perfect-model exactness -/

/-- Derivability in the reduct of `prog` by `N`: negated premises are read in `N`, positive
premises must themselves be derived. -/
inductive Deriv (prog : List (Rule α)) (N : α → Prop) : α → Prop
  | fire (r : Rule α) : r ∈ prog → (∀ b ∈ r.neg, ¬ N b) →
      (∀ b ∈ r.pos, Deriv prog N b) → Deriv prog N r.head

/-- `M` is a stable model: exactly the least model of the reduct of `prog` by `M`. -/
def Stable (prog : List (Rule α)) (M : DB α) : Prop :=
  ∀ a, M a = true ↔ Deriv prog (fun b => M b = true) a

theorem fires_iff (r : Rule α) (db : DB α) :
    fires r db = true ↔ (∀ b ∈ r.pos, db b = true) ∧ (∀ b ∈ r.neg, db b = false) := by
  simp only [fires, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']

/-- Every atom of every stage has a derivation in the reduct by the final database. -/
theorem evalBelow_supported [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (hok : checkSccStratification pred stratum prog = true) (S : Nat) :
    ∀ n, n ≤ S + 1 → ∀ a, evalBelow pred stratum prog n a = true →
      Deriv prog (fun b => evalStrat pred stratum prog S b = true) a
  | 0, _, _, h => Bool.noConfusion h
  | n + 1, hn, a, h => by
    have ih := evalBelow_supported pred stratum prog hok S n (Nat.le_of_succ_le hn)
    have hc := (checkSccStratification_iff pred stratum prog).mp hok
    have key := sat_induction (stratumRules pred stratum prog n)
      (fun db' =>
        (∀ a, db' a = true → Deriv prog (fun b => evalStrat pred stratum prog S b = true) a) ∧
        (∀ b, stratum (pred b) ≠ n → db' b = evalBelow pred stratum prog n b))
      (by
        intro db' ⟨hd, hsame⟩
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · rcases (step_true_iff _ db' a).mp ha with h1 | ⟨r, hr, rfl, hf⟩
          · exact hd a h1
          · obtain ⟨hrp, hrs⟩ := mem_stratumRules.mp hr
            obtain ⟨hpos, hneg⟩ := (fires_iff r db').mp hf
            refine Deriv.fire r hrp (fun b hb hfin => ?_) (fun b hb => hd b (hpos b hb))
            have hlt : stratum (pred b) < n := hrs ▸ (hc r hrp).2 b hb
            have h1 : evalStrat pred stratum prog S b = evalBelow pred stratum prog n b :=
              stratum_permanence pred stratum prog b hlt (Nat.le_of_succ_le hn)
            have h2 : db' b = evalBelow pred stratum prog n b := hsame b (Nat.ne_of_lt hlt)
            rw [h1, ← h2, hneg b hb] at hfin
            exact Bool.noConfusion hfin
        · rw [step_other _ db' b (fun r hr hrb => hb (hrb ▸ (mem_stratumRules.mp hr).2))]
          exact hsame b hb)
      (stratumRules pred stratum prog n).length (evalBelow pred stratum prog n)
      ⟨ih, fun _ _ => rfl⟩
    exact key.1 a h

/-- **The stratified evaluator computes a stable model.** With an accepted assignment whose
strata are all `≤ S`, the final database is closed under every rule and every atom in it has a
derivation whose negated premises are false in the final database. -/
theorem evalStrat_stable [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (hok : checkSccStratification pred stratum prog = true) (S : Nat)
    (hS : ∀ r ∈ prog, stratum (pred r.head) ≤ S) :
    Stable prog (evalStrat pred stratum prog S) := by
  intro a
  constructor
  · exact evalBelow_supported pred stratum prog hok S (S + 1) (Nat.le_refl _) a
  · intro h
    induction h with
    | fire r hr hneg _ ih =>
      have hs : stratum (pred r.head) < S + 1 := Nat.lt_succ_of_le (hS r hr)
      have hfin : fires r (evalStrat pred stratum prog S) = true :=
        (fires_iff r _).mpr ⟨ih, fun b hb => by
          cases hv : evalStrat pred stratum prog S b with
          | false => rfl
          | true => exact absurd hv (hneg b hb)⟩
      have hf : fires r (evalBelow pred stratum prog (stratum (pred r.head) + 1)) = true := by
        rw [← fires_final pred stratum prog hok hr hs]
        exact hfin
      have hhead : evalBelow pred stratum prog (stratum (pred r.head) + 1) r.head = true :=
        closedB_apply (stage_closed pred stratum prog (stratum (pred r.head)) _)
          (mem_stratumRules.mpr ⟨hr, rfl⟩) hf
      show evalBelow pred stratum prog (S + 1) r.head = true
      rw [stratum_permanence pred stratum prog r.head (Nat.lt_succ_self _) hs]
      exact hhead

/-- info: 'Dsig.Datalog.SccStratification.evalStrat_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalStrat_stable

/-- If two interpretations agree below stratum `n`, derivations of atoms of stratum `≤ n`
transfer from the reduct by one to the reduct by the other. -/
theorem deriv_transfer (pred : α → PredId P) (stratum : PredId P → Nat) (prog : List (Rule α))
    (hok : checkSccStratification pred stratum prog = true) (M M' : DB α) (n : Nat)
    (hag : ∀ b, stratum (pred b) < n → (M b = true ↔ M' b = true))
    {a : α} (h : Deriv prog (fun b => M b = true) a) :
    stratum (pred a) < n + 1 → Deriv prog (fun b => M' b = true) a := by
  have hc := (checkSccStratification_iff pred stratum prog).mp hok
  induction h with
  | fire r hr hneg _ ih =>
    intro hs
    refine Deriv.fire r hr (fun b hb hM' => ?_) (fun b hb => ih b hb ?_)
    · have hlt : stratum (pred b) < n :=
        Nat.lt_of_lt_of_le ((hc r hr).2 b hb) (Nat.le_of_lt_succ hs)
      exact hneg b hb ((hag b hlt).mpr hM')
    · exact Nat.lt_of_le_of_lt ((hc r hr).1 b hb) hs

/-- **An accepted program has at most one stable model.** -/
theorem stable_unique (pred : α → PredId P) (stratum : PredId P → Nat) (prog : List (Rule α))
    (hok : checkSccStratification pred stratum prog = true) (M M' : DB α)
    (hM : Stable prog M) (hM' : Stable prog M') : ∀ a, M a = M' a := by
  have agree : ∀ n b, stratum (pred b) < n → (M b = true ↔ M' b = true) := by
    intro n
    induction n with
    | zero => intro b hb; exact absurd hb (Nat.not_lt_zero _)
    | succ n ih =>
      intro b hb
      constructor
      · intro h
        exact (hM' b).mpr
          (deriv_transfer pred stratum prog hok M M' n ih ((hM b).mp h) hb)
      · intro h
        exact (hM b).mpr
          (deriv_transfer pred stratum prog hok M' M n (fun c hc => (ih c hc).symm)
            ((hM' b).mp h) hb)
  intro a
  have h := agree (stratum (pred a) + 1) a (Nat.lt_succ_self _)
  cases hma : M a with
  | true => exact (h.mp hma).symm
  | false =>
    cases hma' : M' a with
    | false => rfl
    | true =>
      have := h.mpr hma'
      rw [hma] at this
      exact Bool.noConfusion this

/-- info: 'Dsig.Datalog.SccStratification.stable_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stable_unique

/-- **Perfect-model exactness.** Under an accepted assignment with strata `≤ S`, the stratified
evaluator's result is the one stable model: any stable model equals it. -/
theorem evalStrat_perfect [DecidableEq α] (pred : α → PredId P) (stratum : PredId P → Nat)
    (prog : List (Rule α)) (hok : checkSccStratification pred stratum prog = true) (S : Nat)
    (hS : ∀ r ∈ prog, stratum (pred r.head) ≤ S) :
    Stable prog (evalStrat pred stratum prog S) ∧
      ∀ M, Stable prog M → ∀ a, M a = evalStrat pred stratum prog S a :=
  ⟨evalStrat_stable pred stratum prog hok S hS, fun M hM =>
    stable_unique pred stratum prog hok M _ hM (evalStrat_stable pred stratum prog hok S hS)⟩

/-- info: 'Dsig.Datalog.SccStratification.evalStrat_perfect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalStrat_perfect

/-! ## 5. The positional-stratum bug -/

/-- Positional evaluation: saturate the rule groups in listed order. Nothing relates a group's
position to the stratum of the heads in it. -/
def evalPositional [DecidableEq α] (groups : List (List (Rule α))) : DB α :=
  groups.foldl (fun db g => sat g g.length db) (fun _ => false)

namespace Example

/-- Two propositional predicates: `permit` and `revoked`. -/
def permit : PredId 2 := 0
def revoked : PredId 2 := 1

/-- `permit ← ¬ revoked`. -/
def grant : Rule (PredId 2) := ⟨permit, [], [revoked]⟩
/-- `revoked ←`. -/
def revoke : Rule (PredId 2) := ⟨revoked, [], []⟩

def prog : List (Rule (PredId 2)) := [grant, revoke]

/-- The layering the rule positions suggest: `grant` in group 1, `revoke` in group 2. -/
def positional : PredId 2 → Nat := fun p => if p = permit then 1 else 2
/-- A layering the checker accepts. -/
def checked : PredId 2 → Nat := fun p => if p = permit then 1 else 0

theorem not_deriv_permit :
    ∀ a, Deriv prog (fun b => evalPositional [[grant], [revoke]] b = true) a → a ≠ permit := by
  intro a h
  cases h with
  | fire r hr hneg _ =>
    intro heq
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hneg revoked List.mem_cons_self (by decide)
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · exact absurd heq (by decide)
      · exact nomatch hr''

end Example

open Example in
/-- Section 1.5 bug: group 1 `permit ← ¬ revoked`, group 2 `revoked ←`, evaluated by position.
Both atoms are derived, the result is not a stable model, and the checker rejects the positional
layering; under a checked layering the stratified evaluator derives `revoked` only. -/
theorem falsifier_positional_strata_derive_permit_and_revoked :
    (evalPositional [[grant], [revoke]] permit = true ∧
      evalPositional [[grant], [revoke]] revoked = true) ∧
    ¬ Stable prog (evalPositional [[grant], [revoke]]) ∧
    checkSccStratification id positional prog = false ∧
    checkSccStratification id checked prog = true ∧
    evalStrat id checked prog 1 revoked = true ∧
    evalStrat id checked prog 1 permit = false :=
  ⟨by decide,
   fun h => Example.not_deriv_permit _ ((h Example.permit).mp (by decide)) rfl,
   by decide, by decide, by decide, by decide⟩

/-- info: 'Dsig.Datalog.SccStratification.falsifier_positional_strata_derive_permit_and_revoked' depends on axioms: [propext] -/
#guard_msgs in #print axioms falsifier_positional_strata_derive_permit_and_revoked

/-- Dropping the strictness of the negative-edge condition admits a negative self-loop:
`p ← ¬ p` passes a `≤`-only check with the constant assignment, the checker rejects it under
every assignment, and it has no stable model. -/
theorem falsifier_nonstrict_negative_edge_admits_self_negation :
    (let r : Rule (PredId 1) := ⟨0, [], [0]⟩
     (r.neg.all (fun b => decide ((fun _ => 0 : PredId 1 → Nat) b ≤ 0)) = true) ∧
     (∀ stratum : PredId 1 → Nat, checkSccStratification id stratum [r] = false) ∧
     ∀ M : DB (PredId 1), ¬ Stable [r] M) := by
  refine ⟨by decide, fun stratum => ?_, fun M hM => ?_⟩
  · cases h : checkSccStratification id stratum [⟨0, [], [0]⟩] with
    | false => rfl
    | true =>
      have := ((checkSccStratification_iff id stratum _).mp h _ List.mem_cons_self).2 0
        List.mem_cons_self
      exact absurd this (Nat.lt_irrefl _)
  · have hno : ∀ a, Deriv [(⟨0, [], [0]⟩ : Rule (PredId 1))] (fun b => M b = true) a →
        M 0 = false := by
      intro a h
      cases h with
      | fire r hr hneg _ =>
        rcases List.mem_cons.mp hr with rfl | hr'
        · cases hv : M 0 with
          | false => rfl
          | true => exact absurd hv (hneg 0 List.mem_cons_self)
        · exact nomatch hr'
    cases hv : M 0 with
    | true =>
      have := hno 0 ((hM 0).mp hv)
      rw [hv] at this
      exact Bool.noConfusion this
    | false =>
      have hd : Deriv [(⟨0, [], [0]⟩ : Rule (PredId 1))] (fun b => M b = true) 0 :=
        Deriv.fire ⟨0, [], [0]⟩ List.mem_cons_self
          (fun b hb => by
            rcases List.mem_cons.mp hb with rfl | hb'
            · rw [hv]; exact Bool.noConfusion
            · exact nomatch hb')
          (fun b hb => nomatch hb)
      have := (hM 0).mpr hd
      rw [hv] at this
      exact Bool.noConfusion this

/--
info: 'Dsig.Datalog.SccStratification.falsifier_nonstrict_negative_edge_admits_self_negation' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in #print axioms falsifier_nonstrict_negative_edge_admits_self_negation

end Dsig.Datalog.SccStratification
