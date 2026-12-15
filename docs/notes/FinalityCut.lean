/-!
From panzk/lean run `lean -j2 ../../docs/notes/FinalityCut.lean`.

A certificate updates the checkpoint (including the next authority).
An opening identifies its finalized execution payload. A query may walk
backwards from that payload to an earlier publication. These three joins
use exact semantic values. A refinement for bytes must justify each join,
including hash binding, membership and signature origin.

Fix R := rules domain independently for the whole query. All four relations
close over the same network, scope, chain, vault and code policy. For
consensus/src/query.rs, C includes the complete relay State, B identifies
the execution header, Q fixes the 596-byte order and decision kind, n is
the publication or absence height and E is the semantic Outcome. This grants
no permission to spend twice or to treat missing evidence as an empty result.
-/
namespace FinalityCut
set_option autoImplicit false

variable {A C B Q E : Type}

def Single (r : A → A → Prop) := ∀ ⦃x y z⦄, r x y → r x z → y = z

/-! A sufficient local condition for the private relay in consensus/src/lib.rs.
Each predecessor selects its own fixed ordered authority table. The Boolean
masks denote admitted signature slots against that table. -/
namespace Relay

def tally : List Nat → List Bool → Nat
  | [], _ | _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + tally ws bs

/-- At each position either at most one certificate has a vote, or the
position is counted faulty. This is required only for distinct successors. -/
inductive Disciplined : List Bool → List Bool → List Bool → Prop
  | nil : Disciplined [] [] []
  | cons {a b f as bs fs} : (a = true → b = true → f = true) →
      Disciplined as bs fs → Disciplined (a :: as) (b :: bs) (f :: fs)

theorem bound {as bs fs : List Bool} (h : Disciplined as bs fs) (ws : List Nat) :
    tally ws as + tally ws bs ≤ ws.sum + tally ws fs := by
  induction h generalizing ws with
  | nil => cases ws <;> simp [tally]
  | @cons a b f as bs fs rule _ ih =>
    cases ws with
    | nil => simp [tally]
    | cons w ws =>
      specialize ih ws
      cases a <;> cases b <;> cases f <;> simp_all [tally] <;> omega

/-- The signer and fault masks are relative to the *old* table. The
extraction premise includes authenticating the signed pair of full states.
Only predecessors with an admitted update need a fault budget. -/
structure Quorum (cert : C → C → Prop) where
  weights : C → List Nat
  faulty : C → List Bool
  votes : C → C → List Bool → Prop
  budget : ∀ x y, cert x y → 3 * tally (weights x) (faulty x) < (weights x).sum
  extract : ∀ x y, cert x y → ∃ mask, votes x y mask ∧
    2 * (weights x).sum < 3 * tally (weights x) mask

variable {cert : C → C → Prop}

private theorem overlap {ws : List Nat} {a b f : List Bool}
    (budget : 3 * tally ws f < ws.sum)
    (qa : 2 * ws.sum < 3 * tally ws a) (qb : 2 * ws.sum < 3 * tally ws b) :
    ¬ Disciplined a b f := by
  intro bad
  have := bound bad ws
  omega

/-- Distinct rotations cannot both pass, even for the same execution hash. -/
theorem unique (v : Quorum cert)
    (discipline : ∀ x y z a b, v.votes x y a → v.votes x z b → y ≠ z →
      Disciplined a b (v.faulty x)) : Single cert := by
  intro x y z l r
  by_cases eq : y = z
  · exact eq
  · obtain ⟨a, ha, qa⟩ := v.extract x y l
    obtain ⟨b, hb, qb⟩ := v.extract x z r
    exact False.elim (overlap (v.budget x y l) qa qb (discipline x y z a b ha hb eq))

/-- Independent of uniqueness. Given a valid predecessor, only faulty
members vote for an invalid successor. Taking both masks equal tests
exactly that condition. This supplies advance in Safety.finalizedEffect. -/
theorem validated (v : Quorum cert) (authorized : C → Prop)
    (validate : ∀ x y a, authorized x → v.votes x y a → ¬ authorized y →
      Disciplined a a (v.faulty x)) :
    ∀ x y, authorized x → cert x y → authorized y := by
  intro x y safe h
  obtain ⟨a, ha, qa⟩ := v.extract x y h
  by_cases ok : authorized y
  · exact ok
  · exact False.elim (overlap (v.budget x y h) qa qa (validate x y a safe ha ok))

end Relay

/-- Forward for authority updates, backward for execution headers. -/
inductive Path (r : A → A → Prop) : A → A → Prop
  | nil {x} : Path r x x
  | cons {x y z} : r x y → Path r y z → Path r x z

variable {r : A → A → Prop} {x y z : A}

theorem Path.trans (p : Path r x y) (q : Path r y z) : Path r x z := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Path.comparable (single : Single r) (p : Path r x y) (q : Path r x z) :
    Path r y z ∨ Path r z y := by
  induction p generalizing z with
  | nil => exact .inl q
  | cons h rest ih =>
    cases q with
    | nil => exact .inr (.cons h rest)
    | cons h' rest' =>
      cases single h h'
      exact ih rest'

theorem Path.preserve (valid : A → Prop) (step : ∀ a b, valid a → r a b → valid b)
    (p : Path r x y) (start : valid x) : valid y := by
  induction p with
  | nil => exact start
  | cons h _ ih => exact ih (step _ _ start h)

theorem Path.sameHeight (height : A → Nat) (decreases : ∀ a b, r a b → height b < height a)
    (p : Path r x y) (eq : height x = height y) : x = y := by
  have le : ∀ {a b}, Path r a b → height b ≤ height a := by
    intro a b path
    induction path with
    | nil => exact Nat.le_refl _
    | cons h _ ih => exact Nat.le_trans ih (Nat.le_of_lt (decreases _ _ h))
  cases p with
  | nil => rfl
  | cons h rest =>
    have := le rest
    have := decreases _ _ h
    omega

structure Rules (C B Q E : Type) where
  certify : C → C → Prop
  openFinal : C → B → Prop
  parent : B → B → Prop
  check : B → Q → E → Prop

/-- This is the relation the verifier must enforce. The checkpoint, its
payload and the evidence block are shared across adjacent statements. -/
def Accept (R : Rules C B Q E) (height : B → Nat) (pin : C) (n : Nat) (q : Q)
    (head : C) (block : B) (effect : E) : Prop :=
  Path R.certify pin head ∧ ∃ tip, R.openFinal head tip ∧ Path R.parent tip block ∧
    height block = n ∧ R.check block q effect

variable {R : Rules C B Q E} {height : B → Nat} {pin c d : C}
  {n : Nat} {q : Q} {b b' : B} {e e' : E}

/-- Local obligations. The payload projection denotes the finalized body,
never the header attesting to it. Extending a checkpoint may skip many
execution blocks. The intervening path is a semantic obligation on the
consensus rule and need not be supplied as individual certificates. -/
structure Safety (R : Rules C B Q E) (height : B → Nat) (payload : C → B)
    (interpret : B → Q → Option E) : Prop where
  extendsPayload : ∀ a b, R.certify a b → Path R.parent (payload b) (payload a)
  opening : ∀ a t, R.openFinal a t → t = payload a
  ancestry : Single R.parent
  decreases : ∀ a b, R.parent a b → height b < height a
  evidence : ∀ a req out, R.check a req out → interpret a req = some out

variable {payload : C → B} {interpret : B → Q → Option E}

theorem Safety.history (s : Safety R height payload interpret) (h : Path R.certify c d) :
    Path R.parent (payload d) (payload c) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact ih.trans (s.extendsPayload _ _ h)

theorem Safety.exact (s : Safety R height payload interpret)
    (h : Accept R height pin n q c b e) :
    Path R.parent (payload c) b ∧ height b = n ∧ interpret b q = some e := by
  obtain ⟨_, t, opening, walk, atHeight, check⟩ := h
  rw [s.opening _ _ opening] at walk
  exact ⟨walk, atHeight, s.evidence _ _ _ check⟩

/-- The external consensus obligation is inductive. The trust assumption
concerns only the retained pin, not the supplier's head or execution block. -/
theorem Safety.finalizedEffect (s : Safety R height payload interpret)
    (authorized : C → Prop) (finalized : B → Prop)
    (anchor : authorized pin)
    (advance : ∀ a b, authorized a → R.certify a b → authorized b)
    (body : ∀ a, authorized a → finalized (payload a))
    (inherit : ∀ x y, finalized x → R.parent x y → finalized y)
    (h : Accept R height pin n q c b e) :
    authorized c ∧ finalized b ∧ height b = n ∧ interpret b q = some e := by
  have hc := h.1.preserve authorized advance anchor
  obtain ⟨walk, atHeight, result⟩ := s.exact h
  exact ⟨hc, walk.preserve finalized inherit (body c hc), atHeight, result⟩

/-- Protocols allowing many sparse updates from one pin can supply common
ancestry directly. The common descendant is a proof witness only. -/
theorem Safety.agreeUnder (s : Safety R height payload interpret)
    (common : ∃ t, Path R.parent t (payload c) ∧ Path R.parent t (payload d))
    (left : Accept R height pin n q c b e) (right : Accept R height pin n q d b' e') :
    b = b' ∧ e = e' := by
  obtain ⟨l, hl, el⟩ := s.exact left
  obtain ⟨r, hr, er⟩ := s.exact right
  obtain ⟨_, lc, rc⟩ := common
  have cmp := Path.comparable s.ancestry (lc.trans l) (rc.trans r)
  have eq : b = b' := by
    rcases cmp with h | h
    · exact h.sameHeight height s.decreases (hl.trans hr.symm)
    · exact (h.sameHeight height s.decreases (hr.trans hl.symm)).symm
  subst b'
  exact ⟨rfl, Option.some.inj (el.symm.trans er)⟩

theorem Safety.commonHistory (s : Safety R height payload interpret) (single : Single R.certify)
    (left : Path R.certify pin c) (right : Path R.certify pin d) :
    ∃ t, Path R.parent t (payload c) ∧ Path R.parent t (payload d) := by
  rcases Path.comparable single left right with h | h
  · exact ⟨payload d, s.history h, .nil⟩
  · exact ⟨payload c, .nil, s.history h⟩

/-- For the relay, Relay.unique suffices. Rotations along the two
prefixes need no overlap across different predecessors. -/
theorem Safety.agree (s : Safety R height payload interpret) (single : Single R.certify)
    (left : Accept R height pin n q c b e) (right : Accept R height pin n q d b' e') :
    b = b' ∧ e = e' :=
  s.agreeUnder (s.commonHistory single left.1 right.1) left right

namespace Intent

/-- I fixes the immutable reservation including target scope, intent,
fill key and expiry. The two queries may be at different heights. -/
inductive Question (I : Type)
  | delivered (order : I)
  | empty (order : I)

/-- Application obligations for DreggFiVaultCrossChain and solana_fill/evidence.
Both entry points use the same vMapTargetChainFilled[fillKey] at slot 103.
Set means present in the block's post-state. Even across code or account
changes, no transition may erase that bit. DRGFEV04 permits publication in
the next block. Only the actual fill must meet the inclusive deadline. -/
structure WriteOnce {I : Type} (parent : B → B → Prop)
    (read : B → Question I → Option E) where
  time : B → Nat
  expiry : I → Nat
  marked : B → I → Prop
  clock : ∀ a b, parent a b → time b ≤ time a
  persists : ∀ a b i, parent a b → marked b i → marked a i
  delivery : ∀ pub i out, read pub (.delivered i) = some out →
    ∃ f, (f = pub ∨ parent pub f) ∧ time f ≤ expiry i ∧ marked f i
  gap : ∀ a i out, read a (.empty i) = some out → expiry i < time a ∧ ¬ marked a i

variable {I : Type} {i : I} {m : Nat} {rules : Rules C B (Question I) E}
  {read : B → Question I → Option E}

/-- No relative ordering of the queries, tips or publication and gap
is assumed. Compare the gap to the *fill* on their common history. -/
theorem exclusiveUnder (s : Safety rules height payload read) (w : WriteOnce rules.parent read)
    (common : ∃ t, Path rules.parent t (payload c) ∧ Path rules.parent t (payload d))
    (positive : Accept rules height pin n (.delivered i) c b e)
    (negative : Accept rules height pin m (.empty i) d b' e') : False := by
  obtain ⟨t, tc, td⟩ := common
  obtain ⟨pub, _, delivered⟩ := s.exact positive
  obtain ⟨gap, _, empty⟩ := s.exact negative
  obtain ⟨f, whereFilled, onTime, marked⟩ := w.delivery _ _ _ delivered
  obtain ⟨late, absent⟩ := w.gap _ _ _ empty
  have located : Path rules.parent b f := by
    rcases whereFilled with rfl | h
    · exact .nil
    · exact .cons h .nil
  rcases Path.comparable s.ancestry ((tc.trans pub).trans located) (td.trans gap) with h | h
  · exact Nat.not_le_of_lt late (h.preserve (fun x => w.time x ≤ w.expiry i)
      (fun a z ok edge => Nat.le_trans (w.clock a z edge) ok) onTime)
  · exact (h.preserve (fun x => ¬ w.marked x i)
      (fun a z none edge set => none (w.persists a z i edge set)) absent) marked

theorem exclusive (s : Safety rules height payload read) (w : WriteOnce rules.parent read)
    (single : Single rules.certify)
    (positive : Accept rules height pin n (.delivered i) c b e)
    (negative : Accept rules height pin m (.empty i) d b' e') : False :=
  exclusiveUnder s w (s.commonHistory single positive.1 negative.1) positive negative

/- Control. Time equals height. A broken vault marks at expiry 10, then
clears at 11. Even a single ordered chain with exact reads admits both. -/
private def clearedMarker (a : Nat) : Bool := decide (a = 10)

private def clearedRead (a : Nat) : Question Unit → Option Bool
  | .delivered _ => if clearedMarker a then some true else none
  | .empty _ => if 10 < a ∧ clearedMarker a = false then some false else none

private def cleared : Rules Nat Nat (Question Unit) Bool where
  certify a b := b = a + 1
  openFinal a b := b = a
  parent a b := a = b + 1
  check a q e := clearedRead a q = some e

theorem erasure :
    Safety cleared id id clearedRead ∧ Single cleared.certify ∧
    clearedMarker 10 = true ∧ clearedMarker 11 = false ∧
    Accept cleared id 10 10 (.delivered ()) 11 10 true ∧
    Accept cleared id 10 11 (.empty ()) 11 11 false := by
  have step : Path cleared.certify 10 11 := .cons rfl .nil
  refine ⟨?_, fun _ _ _ h k => h.trans k.symm, rfl, rfl,
    ⟨step, 11, rfl, .cons rfl .nil, rfl, rfl⟩, ⟨step, 11, rfl, .nil, rfl, rfl⟩⟩
  exact ⟨fun _ _ h => .cons h .nil, fun _ _ h => h,
    fun _ _ _ h k => Nat.succ.inj (h.symm.trans k),
    fun _ b h => Nat.lt_of_lt_of_eq (Nat.lt_succ_self b) h.symm, fun _ _ _ h => h⟩

end Intent

/-! Conditional liveness. R t describes which checks the receiver has
performed and retained by time t. Time-limited certificates must be admitted
while fresh. No assumption here makes a late signature timely. -/

def Eventually (p : Nat → Prop) := ∃ k, ∀ t, k ≤ t → p t

theorem Path.eventually {edge : Nat → A → A → Prop}
    (h : Path (fun a b => Eventually (fun t => edge t a b)) x y) :
    Eventually fun t => Path (edge t) x y := by
  induction h with
  | nil => exact ⟨0, fun _ _ => .nil⟩
  | cons h _ ih =>
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := ih
    exact ⟨max k j, fun t ht => .cons (hk t (by omega)) (hj t (by omega))⟩

/-- Individual pieces may arrive in any order. Progress needs a finite
route with eventual certification at every authority change, an opening,
every intervening parent link and evidence for this particular request. -/
theorem eventualAnswer (ready : Nat → Rules C B Q E) (tip : B)
    (updates : Path (fun a b => Eventually fun t => (ready t).certify a b) pin c)
    (opening : Eventually fun t => (ready t).openFinal c tip)
    (links : Path (fun a b => Eventually fun t => (ready t).parent a b) tip b)
    (atHeight : height b = n)
    (evidence : Eventually fun t => (ready t).check b q e) :
    Eventually fun t => Accept (ready t) height pin n q c b e := by
  obtain ⟨i, hi⟩ := Path.eventually (edge := fun t => (ready t).certify) updates
  obtain ⟨j, hj⟩ := opening
  obtain ⟨k, hk⟩ := Path.eventually (edge := fun t => (ready t).parent) links
  obtain ⟨l, hl⟩ := evidence
  exact ⟨max (max i j) (max k l), fun t ht =>
    ⟨hi t (by omega), tip, hj t (by omega), hk t (by omega), atHeight, hl t (by omega)⟩⟩

/-! Two forks at the same execution height. Even with a fixed domain, a
real update, a valid opening and valid evidence, dropping the equality
between the certified checkpoint and the opened one changes the answer. -/
namespace Detached

def forks : Rules (Option Bool) Bool Unit Bool where
  certify x y := x = none ∧ y = some false
  openFinal c b := c = some b
  parent _ _ := False
  check b _ e := b = e

theorem wrongFork :
    Path forks.certify none (some false) ∧ forks.openFinal (some true) true ∧
    forks.check true () true ∧
    Accept forks (fun _ => 10) none 10 () (some false) false false ∧
    ¬ Accept forks (fun _ => 10) none 10 () (some false) true true := by
  have step : Path forks.certify none (some false) := .cons ⟨rfl, rfl⟩ .nil
  refine ⟨step, rfl, rfl, ⟨step, false, rfl, .nil, rfl, rfl⟩, ?_⟩
  rintro ⟨_, t, opened, path, _, _⟩
  have eq : false = t := Option.some.inj opened
  subst t
  cases path with
  | cons h _ => exact h

end Detached
end FinalityCut
