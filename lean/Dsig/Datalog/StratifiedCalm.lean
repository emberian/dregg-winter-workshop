import Dsig.Tooth

/-! Finite ground Datalog. A fact is a relation number and a tuple of natural-valued columns. Each rule is a ground instance. Relations in one stratum can recurse
mutually. A test names a strictly earlier table (index zero is the most recent).
The initial table is the public EDB. -/
namespace Dsig.Datalog

attribute [local instance high] instBEqOfDecidableEq

abbrev Fact := Nat × List Nat
abbrev Table := List Fact
abbrev History := List Table

private def before (a b : Fact) :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
private instance (a b : Fact) : Decidable (before a b) := by unfold before; infer_instance

private theorem before_asymm {a b : Fact} (h : before a b) (h' : before b a) : False := by
  rcases h with h | ⟨e,h⟩ <;> rcases h' with h' | ⟨e',h'⟩
  · omega
  · omega
  · omega
  · exact List.lex_asymm Nat.lt_asymm h h'

def Sorted (t : Table) := t.Pairwise before
instance (t : Table) : Decidable (Sorted t) := by unfold Sorted; infer_instance

/-- Stop at the first strictly larger key, including the exterior gaps. -/
def gap (key : Fact) : Table → Bool
  | [] => true
  | a :: as => if before key a then true else if key = a then false else gap key as

theorem gap_exact {key : Fact} (hs : Sorted t) : gap key t = true ↔ key ∉ t := by
  induction t with
  | nil => simp [gap]
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    by_cases h : before key a
    · have hn : key ≠ a := by intro he; subst key; exact before_asymm h h
      have hm : key ∉ as := fun hm => before_asymm h (ha key hm)
      simp [gap, h, hn, hm]
    · by_cases e : key = a
      · subst key; simp [gap, h]
      · simp [gap, h, e, ih ht]

def values (r : Nat) (t : Table) : List (List Nat) :=
  (t.filter fun f => decide (f.1 = r)).map Prod.snd

theorem values_mem : x ∈ values r t ↔ (r,x) ∈ t := by
  simp only [values, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hm,rfl⟩,rfl⟩
    exact hm
  · exact fun hm => ⟨(r,x), ⟨hm,rfl⟩, rfl⟩

/-- Projection fails if a matching row lacks the named column. The empty
relation projects to the empty list and has sum zero. -/
def projectColumn (r col : Nat) (t : Table) : Option (List Nat) :=
  (values r t).mapM (fun row => row[col]?)

inductive Test where
  | present (key : Fact)
  | absent (key : Fact)
  | countEq (relation count : Nat)
  | sumLe (relation column budget : Nat)
  deriving DecidableEq, Repr

def Test.Holds (t : Table) : Test → Prop
  | .present f => f ∈ t
  | .absent f => f ∉ t
  | .countEq r n => (values r t).length = n
  | .sumLe r col b => ∃ xs, projectColumn r col t = some xs ∧ xs.sum ≤ b

def Test.check (t : Table) : Test → Bool
  | .present f => decide (f ∈ t)
  | .absent f => gap f t
  | .countEq r n => decide ((values r t).length = n)
  | .sumLe r col b => (projectColumn r col t).any (fun xs => decide (xs.sum ≤ b))

private theorem test_exact (hs : Sorted t) (q : Test) : q.check t = true ↔ q.Holds t := by
  cases q with
  | present | countEq => exact decide_eq_true_iff
  | absent => exact gap_exact hs
  | sumLe r col b =>
    cases h : projectColumn r col t <;> simp [Test.check, Test.Holds, h]

structure Rule where
  head : Fact
  body : List Fact
  lower : List (Nat × Test) := []
  deriving Repr, DecidableEq

def Enabled (db : History) (r : Rule) : Prop :=
  ∀ g ∈ r.lower, ∃ t, db[g.1]? = some t ∧ g.2.Holds t

private def enabled (db : History) (r : Rule) : Bool :=
  r.lower.all fun (i,q) => db[i]?.any q.check

private theorem enabled_exact (hs : ∀ t ∈ db, Sorted t) :
    enabled db r = true ↔ Enabled db r := by
  simp only [enabled, List.all_eq_true, Enabled]
  constructor
  · intro h g hg
    cases he : db[g.1]? with
    | none => have := h g hg; simp [he] at this
    | some t =>
      exact ⟨t, rfl, (test_exact (hs _ (List.mem_of_getElem? he)) _).mp
        (by simpa [he] using h g hg)⟩
  · intro h g hg
    obtain ⟨t,he,ht⟩ := h g hg
    simpa [he] using (test_exact (hs _ (List.mem_of_getElem? he)) _).mpr ht

structure Stratum where
  seeds : Table
  rules : List Rule
  deriving Repr

/-! Variable-bearing clauses are grounded over a supplied finite domain. Every
substitution is enumerated by the program, including substitutions whose heads
are absent from the certificate. Constants need no membership witness. -/
inductive Term (n : Nat) where
  | const (value : Nat)
  | var (index : Fin n)
  deriving Repr

def Term.eval (env : Fin n → Nat) : Term n → Nat
  | .const value => value
  | .var i => env i

structure Atom (n : Nat) where
  relation : Nat
  terms : List (Term n)
  deriving Repr

def Atom.ground (env : Fin n → Nat) (atom : Atom n) : Fact :=
  (atom.relation, atom.terms.map (Term.eval env))

inductive Condition (n : Nat) where
  | present (atom : Atom n)
  | absent (atom : Atom n)
  | countEq (relation : Nat) (count : Term n)
  | sumLe (relation column : Nat) (budget : Term n)
  deriving Repr

def Condition.ground (env : Fin n → Nat) : Condition n → Test
  | .present a => .present (a.ground env)
  | .absent a => .absent (a.ground env)
  | .countEq r k => .countEq r (k.eval env)
  | .sumLe r c b => .sumLe r c (b.eval env)

structure Clause (n : Nat) where
  head : Atom n
  body : List (Atom n)
  lower : List (Nat × Condition n) := []
  deriving Repr

def Clause.ground (c : Clause n) (env : Fin n → Nat) : Rule :=
  ⟨c.head.ground env, c.body.map (Atom.ground env),
    c.lower.map (fun (i,g) => (i,g.ground env))⟩

def assignments (domain : List Nat) : (n : Nat) → List (Fin n → Nat)
  | 0 => [Fin.elim0]
  | n+1 => domain.flatMap fun v => (assignments domain n).map (Fin.cases v)

theorem assignments_exact (env : Fin n → Nat) :
    env ∈ assignments dom n ↔ ∀ i, env i ∈ dom := by
  induction n with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ => List.mem_singleton.mpr (funext (fun i => i.elim0))⟩
  | succ n ih =>
    simp only [assignments, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨v,hv,tail,ht,rfl⟩
      exact Fin.cases hv (ih tail |>.mp ht)
    · intro he
      exact ⟨env 0,he 0,fun i => env i.succ,(ih _).mpr (fun i => he i.succ),
        funext (fun i => Fin.cases (by rfl) (fun _ => rfl) i)⟩

def groundStratum (domain : List Nat) (seeds : Table) (clauses : List ((n : Nat) × Clause n)) :
    Stratum :=
  ⟨seeds, clauses.flatMap (fun ⟨n,c⟩ => (assignments domain n).map c.ground)⟩

theorem groundStratum_exact (rule : Rule) :
    rule ∈ (groundStratum dom edb clauses).rules ↔
      ∃ c ∈ clauses, ∃ env : Fin c.1 → Nat, (∀ i, env i ∈ dom) ∧ c.2.ground env = rule := by
  simp only [groundStratum, List.mem_flatMap, List.mem_map, assignments_exact]

/-- Finite proof trees give the least positive closure after lower tests have
been interpreted in the completed lower strata. -/
inductive Derives (s : Stratum) (db : History) : Fact → Prop where
  | seed : f ∈ s.seeds → Derives s db f
  | fire : r ∈ s.rules → Enabled db r → (∀ f ∈ r.body, Derives s db f) → Derives s db r.head

private def fires (db : History) (known : Table) (r : Rule) : Bool :=
  enabled db r && r.body.all fun f => decide (f ∈ known)

/-- A linearization of proof trees. Reusing a previously produced fact is allowed. -/
private def replay (s : Stratum) (db : History) (known : Table) : List Rule → Option Table
  | [] => some known
  | r :: rs => if r ∈ s.rules ∧ fires db known r = true
    then replay s db (r.head :: known) rs else none

private theorem replay_sound (hs : ∀ t ∈ db, Sorted t) (trace : List Rule)
    (hk : ∀ f ∈ known, Derives s db f) (h : replay s db known trace = some out) :
    ∀ f ∈ out, Derives s db f := by
  induction trace generalizing known with
  | nil => cases h; exact hk
  | cons r rs ih =>
    unfold replay at h
    split at h
    · rename_i hr
      apply ih _ h
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · obtain ⟨hr, hb⟩ := hr
        simp only [fires, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
        exact .fire hr ((enabled_exact hs).mp hb.1) (fun v hv => hk v (hb.2 v hv))
      · exact hk f hf
    · contradiction

structure Certificate where
  table : Table
  trace : List Rule
  deriving Repr

def checkStratumClosed (s : Stratum) (db : History) (c : Certificate) : Bool :=
  decide (Sorted c.table) &&
  s.seeds.all (fun f => decide (f ∈ c.table)) &&
  s.rules.all (fun r => !fires db c.table r || decide (r.head ∈ c.table)) &&
  (replay s db s.seeds c.trace).any (fun out => c.table.all (fun f => decide (f ∈ out)))

theorem stratum_exact (hs : ∀ t ∈ db, Sorted t) (ok : checkStratumClosed s db c = true) :
    Sorted c.table ∧ ∀ f, f ∈ c.table ↔ Derives s db f := by
  simp only [checkStratumClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨hsort,hseed⟩,hclosed⟩,hproof⟩ := ok
  refine ⟨hsort, fun f => ⟨?_,?_⟩⟩
  · intro hf
    cases he : replay s db s.seeds c.trace with
    | none => simp [he] at hproof
    | some out =>
      have hall : ∀ v ∈ c.table, v ∈ out := by simpa [he, List.all_eq_true] using hproof
      exact replay_sound hs _ (fun _ => Derives.seed) he _ (hall f hf)
  · intro hd
    induction hd with
    | seed h => exact hseed _ h
    | @fire r hr he _ ih =>
      have hf : fires db c.table r = true := by
        simp only [fires, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact ⟨(enabled_exact hs).mpr he, ih⟩
      simpa [hf] using hclosed r hr

/-- The semantic perfect model is built bottom-up. A table denotes exactly
the finite derivation trees at that stratum. No witness schedule occurs here. -/
inductive PerfectModel : History → List Stratum → History → Prop where
  | done : PerfectModel db [] db
  | step : Sorted t → (∀ f, f ∈ t ↔ Derives s db f) →
      PerfectModel (t :: db) ss out → PerfectModel db (s :: ss) out

def checkStrata (db : History) : List Stratum → List Certificate → Option History
  | [], [] => some db
  | s :: ss, c :: cs => if checkStratumClosed s db c then checkStrata (c.table :: db) ss cs else none
  | _, _ => none

def checkStratified (edb : Table) (prog : List Stratum) (cert : List Certificate) :=
  if Sorted edb then checkStrata [edb] prog cert else none

theorem stratifiedCert_exact_model (ok : checkStratified edb prog cert = some out) :
    PerfectModel [edb] prog out := by
  unfold checkStratified at ok
  split at ok
  · rename_i he
    have go (ss : List Stratum) (db : History) (cs : List Certificate)
        (hs : ∀ t ∈ db, Sorted t) (h : checkStrata db ss cs = some out) : PerfectModel db ss out := by
      induction ss generalizing db cs with
      | nil => cases cs <;> cases h; exact .done
      | cons s ss ih =>
        cases cs with
        | nil => contradiction
        | cons c cs =>
          unfold checkStrata at h
          split at h
          · rename_i hc
            obtain ⟨ht,hex⟩ := stratum_exact hs hc
            exact .step ht hex (ih _ _ (by intro t hm; rcases List.mem_cons.mp hm with rfl | hm
                                           exact ht
                                           exact hs _ hm) h)
          · contradiction
    exact go _ _ _ (by simpa using he) ok
  · contradiction

private theorem sorted_sublist [DecidableEq α] {lt : α → α → Prop}
    (asymm : ∀ {x y}, lt x y → lt y x → False)
    {xs ys : List α} (hx : xs.Pairwise lt) (hy : ys.Pairwise lt)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons x xs => exact False.elim (List.not_mem_nil (sub x List.mem_cons_self))
  | cons y ys ih =>
    obtain ⟨ay,sy⟩ := List.pairwise_cons.mp hy
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      obtain ⟨ax,sx⟩ := List.pairwise_cons.mp hx
      by_cases e : x = y
      · subst y
        apply List.Sublist.cons_cons _ (ih sx sy _)
        intro z hz
        rcases List.mem_cons.mp (sub z (List.mem_cons_of_mem _ hz)) with rfl | hm
        · exact False.elim (asymm (ax _ hz) (ax _ hz))
        · exact hm
      · apply List.Sublist.cons _ (ih hx sy _)
        intro z hz
        rcases List.mem_cons.mp (sub z hz) with rfl | hm
        · have hxy := (List.mem_cons.mp (sub x List.mem_cons_self)).resolve_left e
          have hyx := (List.mem_cons.mp hz).resolve_left (Ne.symm e)
          exact False.elim (asymm (ax _ hyx) (ay _ hxy))
        · exact hm

private theorem sorted_unique (hx : Sorted xs) (hy : Sorted ys)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  exact (sorted_sublist before_asymm hx hy (fun a => (h a).mp)).eq_of_length_le
    (sorted_sublist before_asymm hy hx (fun a => (h a).mpr)).length_le

/-- Consequently any two accepted certificates describe the same ordered
history, even if their positive derivations fire in different orders. -/
theorem perfectModel_unique (h : PerfectModel db prog a) (h' : PerfectModel db prog b) : a = b := by
  induction h with
  | done => cases h'; rfl
  | step hs hex _ ih =>
    cases h' with
    | step ht hex' tail =>
      cases sorted_unique hs ht (fun f => (hex f).trans (hex' f).symm)
      exact ih tail

private theorem values_sorted (hs : Sorted t) : (values r t).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (hs.filter _)
  intro a b ha hb hab
  have ea := of_decide_eq_true (List.mem_filter.mp ha).2
  have eb := of_decide_eq_true (List.mem_filter.mp hb).2
  exact hab.resolve_left (by omega) |>.2

/-- Distinct sorted witnesses with positive derivation trees prove a lower
bound on cardinality. Closure is required for the converse inclusion. -/
theorem derivations_count_lower_bound (witness : List (List Nat)) (distinct : witness.Pairwise (· < ·))
    (trees : ∀ x ∈ witness, Derives s db (r,x)) (sorted : Sorted t)
    (model : ∀ f, Derives s db f → f ∈ t) : witness.length ≤ (values r t).length :=
  (sorted_sublist (lt := (· < ·)) (fun h => List.lex_asymm Nat.lt_asymm h) distinct (values_sorted sorted)
    (fun x hx => values_mem.mpr (model _ (trees x hx)))).length_le

theorem count_zero_exact (hs : ∀ t ∈ db, Sorted t) (ok : checkStratumClosed s db c = true) :
    (values r c.table).length = 0 ↔ ∀ x, ¬ Derives s db (r,x) := by
  have hex := (stratum_exact hs ok).2
  constructor
  · intro hz x hx
    have hm := values_mem.mpr ((hex _).mpr hx)
    rw [List.length_eq_zero_iff.mp hz] at hm
    contradiction
  · intro h
    cases he : values r c.table with
    | nil => rfl
    | cons a as =>
      have hm : a ∈ values r c.table := he ▸ List.mem_cons_self
      exact False.elim (h a ((hex _).mp (values_mem.mp hm)))

/-- Positive local rules preserve all derivations when their extensional
seeds grow. More generally lower strata can grow whenever every lower test
used by a derivation is preserved. -/
theorem append_of_enabled (incl : ∀ f ∈ e, f ∈ e') (pres : ∀ r ∈ rs, Enabled db r → Enabled db' r)
    (h : Derives ⟨e,rs⟩ db f) : Derives ⟨e',rs⟩ db' f := by
  induction h with
  | seed h => exact .seed (incl _ h)
  | fire hr he _ ih => exact .fire hr (pres _ hr he) ih

theorem monotoneRules_append_monotone (incl : ∀ f ∈ e, f ∈ e')
    (pos : ∀ r ∈ rs, ∀ g ∈ r.lower, ∃ f, g.2 = .present f)
    (appendDB : ∀ (i : Nat) (t : Table), db[i]? = some t → ∃ u, db'[i]? = some u ∧ ∀ f ∈ t, f ∈ u)
    (h : Derives ⟨e,rs⟩ db f) : Derives ⟨e',rs⟩ db' f := by
  apply append_of_enabled incl _ h
  intro r hr he g hg
  obtain ⟨key,hkey⟩ := pos r hr g hg
  obtain ⟨t,ht,hm⟩ := he g hg
  obtain ⟨u,hu,inc⟩ := appendDB _ _ ht
  rw [hkey] at hm ⊢
  exact ⟨u,hu,inc _ hm⟩

private def revoked : Fact := (1,[9,4])
private def permit : Fact := (2,[9,4])
private def grant : Rule := ⟨permit,[],[(0,.absent revoked)]⟩

#tooth tooth_partial_edb_fakes_negation :
    gap revoked [] = true ∧ gap revoked [revoked] = false ∧
    checkStratumClosed ⟨[revoked],[]⟩ [] ⟨[],[]⟩ = false := by decide

#tooth tooth_negation_retracts_on_append :
    Derives ⟨[],[grant]⟩ [[]] permit ∧ ¬ Derives ⟨[],[grant]⟩ [[revoked]] permit := by
  constructor
  · apply Derives.fire (r := grant) (by decide)
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨[],rfl,List.not_mem_nil⟩
    · simp [grant]
  · intro hd
    have exactEmpty := stratum_exact (s := ⟨[],[grant]⟩) (db := [[revoked]]) (c := ⟨[],[]⟩)
      (by intro t ht; obtain rfl := List.mem_singleton.mp ht; decide) (by decide)
    exact List.not_mem_nil ((exactEmpty.2 permit).mpr hd)

#guard
  let base : Stratum := ⟨[],[grant]⟩
  let budget : Rule := ⟨(3,[9,4]),[],[(0,.countEq 2 1),(0,.sumLe 2 1 4),(0,.countEq 7 0)]⟩
  (checkStratified [] [base,⟨[],[budget]⟩] [⟨[permit],[grant]⟩,⟨[(3,[9,4])],[budget]⟩]).isSome

/- A join with a shared variable is checked against all eight assignments. -/
#guard
  let chain : Clause 3 := ⟨⟨0,[.var 0,.var 2]⟩,
    [⟨0,[.var 0,.var 1]⟩,⟨0,[.var 1,.var 2]⟩],[]⟩
  let s := groundStratum [0,1] [(0,[0,1]),(0,[1,0])] [⟨3,chain⟩]
  let c : Certificate := ⟨[(0,[0,0]),(0,[0,1]),(0,[1,0]),(0,[1,1])],
    [chain.ground (fun i => if i = 1 then 1 else 0),
     chain.ground (fun i => if i = 1 then 0 else 1)]⟩
  checkStratumClosed s [] c && !checkStratumClosed s [] ⟨s.seeds,[]⟩

end Dsig.Datalog
