import Core

/-!
Counterfactual evaluation is an observation right. Each offer is a
fair choice between two distinct outcomes. One offer may be committed.
A preview host permits inspecting the replies of the uncommitted branches.
The laws below range over finite coin lists with multiplicity.

Compile activities/Core.lean to Core.olean first. See branch-rights.md.
-/
namespace BranchRights
set_option autoImplicit false

abbrev Offer (V : Type) := V × V
abbrev Draw (V C : Type) := C → Offer V → V

variable {V C : Type} [DecidableEq V]
variable (offers : List (Offer V)) (coins : List C) (draw : Draw V C)

def Incident (v : V) (e : Offer V) := v = e.1 ∨ v = e.2
def Active (v : V) := ∃ e ∈ offers, Incident v e

def hit (p : V → Bool) (e : Offer V) (c : C) := p (draw c e)
def seen (p : V → Bool) (c : C) := offers.any (fun e => hit draw p e c)
def target (v : V) (x : V) := decide (x = v)

structure Fair : Prop where
  live : coins ≠ []
  proper : ∀ e ∈ offers, e.1 ≠ e.2
  legal : ∀ c ∈ coins, ∀ e ∈ offers, Incident (draw c e) e
  half : ∀ e ∈ offers, ∀ v, Incident v e →
    2 * coins.countP (hit draw (target v) e) = coins.length

def SingleSafe : Prop :=
  ∀ v, 2 * coins.countP (seen offers draw (target v)) ≤ coins.length

-- For each preference choose one offer BEFORE seeing the seed.
def Safe : Prop :=
  ∀ p : V → Bool, ∃ e ∈ offers,
    coins.countP (seen offers draw p) ≤ coins.countP (hit draw p e)

def Proper (colour : V → Bool) :=
  ∀ e ∈ offers, colour e.1 ≠ colour e.2

def Complete (colour : V → Bool) :=
  Proper offers colour ∧
  ∀ a b, Active offers a → Active offers b → colour a ≠ colour b →
      ∃ e ∈ offers, Incident a e ∧ Incident b e

private theorem saturate (p q : C → Bool) (cs : List C)
    (sub : ∀ c ∈ cs, p c = true → q c = true) :
    cs.countP p ≤ cs.countP q ∧
    (cs.countP q ≤ cs.countP p → ∀ c ∈ cs, q c = true → p c = true) := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨le, same⟩ := ih (fun c hc => sub c (by simp [hc]))
    have ha := sub a (by simp)
    rw [List.countP_cons, List.countP_cons]
    constructor
    · cases hp : p a <;> cases hq : q a <;> simp_all <;> omega
    · intro bound c hc yes
      rcases List.mem_cons.mp hc with rfl|mem
      · simp [yes] at bound
        split at bound <;> first | assumption | omega
      · apply same _ c mem yes
        cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at bound ha <;> omega

omit [DecidableEq V] in
theorem safe_iff :
    Safe offers coins draw ↔
    ∀ p : V → Bool, ∃ e ∈ offers, ∀ c ∈ coins,
      seen offers draw p c = true → hit draw p e c = true := by
  constructor
  · intro safe p
    obtain ⟨e, mem, le⟩ := safe p
    exact ⟨e,mem,(saturate _ _ coins
      (fun c _ yes => List.any_eq_true.mpr ⟨e,mem,yes⟩)).2 le⟩
  · intro point p
    obtain ⟨e,mem,h⟩ := point p
    exact ⟨e,mem,(saturate _ _ coins h).1⟩

def chosen (c : C) (v : V) := seen offers draw (target v) c

theorem uniform_on_incident (fair : Fair offers coins draw) (safe : SingleSafe offers coins draw)
    (c : C) (hc : c ∈ coins) (e : Offer V) (he : e ∈ offers) {v : V} (hv : Incident v e) :
    chosen offers draw c v = true ↔ draw c e = v := by
  have sat := saturate (hit draw (target v) e) (seen offers draw (target v)) coins
    (fun _ _ yes => List.any_eq_true.mpr ⟨e,he,yes⟩)
  constructor
  · intro yes
    have eq := fair.half e he v hv
    have le := safe v
    simpa [hit,target] using sat.2 (by omega) c hc yes
  · intro eq
    exact List.any_eq_true.mpr ⟨e,he,by simp [hit,target,eq]⟩

theorem colour_of_safe (fair : Fair offers coins draw) (safe : SingleSafe offers coins draw)
    (c : C) (hc : c ∈ coins) : Proper offers (chosen offers draw c) := by
  intro e he same
  have a := uniform_on_incident offers coins draw fair safe c hc e he (v:=e.1) (.inl rfl)
  have b := uniform_on_incident offers coins draw fair safe c hc e he (v:=e.2) (.inr rfl)
  rw [same] at a
  rcases fair.legal c hc e he with h|h
  · exact fair.proper e he (h.symm.trans (b.mp (a.mpr h)))
  · exact fair.proper e he ((a.mp (b.mpr h)).symm.trans h)

-- One common fair coin selects the winning colour for this world.
def byColour (f : V → Bool) (c : Bool) (e : Offer V) :=
  if f e.1 = c then e.1 else e.2

theorem colour_fair (f : V → Bool) (h : Proper offers f) :
    Fair offers [false,true] (byColour f) := by
  constructor
  · decide
  · intro e he eq; exact h e he (congrArg f eq)
  · intro c _ e _; unfold byColour; split <;> simp [Incident]
  · intro e he v hv
    have ne : e.1 ≠ e.2 := fun eq => h e he (congrArg f eq)
    rcases hv with rfl|rfl <;> cases a : f e.1 <;>
      simp [hit,target,byColour,a,ne,Ne.symm ne]

omit [DecidableEq V] in
theorem colour_wins (f : V → Bool) (h : Proper offers f) (c : Bool)
    (e : Offer V) (he : e ∈ offers) : f (byColour f c e) = c := by
  have := h e he
  unfold byColour
  cases c <;> cases a : f e.1 <;> cases b : f e.2 <;> simp_all

theorem colour_safe (f : V → Bool) (h : Proper offers f) :
    SingleSafe offers [false,true] (byColour f) := by
  intro v
  have only : ∀ c, seen offers (byColour f) (target v) c = true → f v = c := by
    intro c yes
    obtain ⟨e,he,eq⟩ := List.any_eq_true.mp yes
    simp only [hit,target,decide_eq_true_eq] at eq
    rw [← eq]; exact colour_wins offers f h c e he
  simp only [List.countP_cons,List.countP_nil,List.length_cons,List.length_nil]
  split <;> split <;> first | decide | grind

theorem single_necessary :
    (∃ cs : List C, ∃ d : Draw V C, Fair offers cs d ∧ SingleSafe offers cs d) →
    ∃ f, Proper offers f := by
  rintro ⟨cs,d,valid,safe⟩
  cases cs with
  | nil => exact False.elim (valid.live rfl)
  | cons c cs => exact ⟨_,colour_of_safe offers _ d valid safe c (by simp)⟩

theorem single_iff :
    (∃ (Seed : Type) (cs : List Seed), ∃ d : Draw V Seed, Fair offers cs d ∧ SingleSafe offers cs d) ↔
    ∃ f, Proper offers f := by
  constructor
  · rintro ⟨Seed, h⟩
    exact single_necessary (C := Seed) offers h
  · rintro ⟨f,ok⟩
    exact ⟨Bool,_,_,colour_fair offers f ok,colour_safe offers f ok⟩

-- A set of acceptable outcomes containing no whole offer can be hit
-- at most half the time by a choice made before the coin is known.
theorem independent (fair : Fair offers coins draw) (safe : Safe offers coins draw)
    (p : V → Bool) (one : ∀ e ∈ offers, ¬(p e.1 = true ∧ p e.2 = true)) :
    2 * coins.countP (seen offers draw p) ≤ coins.length := by
  obtain ⟨e,he,bound⟩ := safe p
  have sub : ∃ v, Incident v e ∧ ∀ c ∈ coins,
      hit draw p e c = true → hit draw (target v) e c = true := by
    by_cases h : p e.1 = true
    · refine ⟨e.1,.inl rfl, ?_⟩
      intro c hc yes
      rcases fair.legal c hc e he with eq|eq
      · simp [hit,target,eq]
      · exact (one e he ⟨h,by simpa [hit,eq] using yes⟩).elim
    · refine ⟨e.2,.inr rfl, ?_⟩
      intro c hc yes
      rcases fair.legal c hc e he with eq|eq
      · exact (h (by simpa [hit,eq] using yes)).elim
      · simp [hit,target,eq]
  obtain ⟨v,hv,sub⟩ := sub
  have := (saturate _ _ coins sub).1
  have := fair.half e he v hv
  omega

theorem complete_of_safe (fair : Fair offers coins draw) (safe : Safe offers coins draw)
    (c : C) (hc : c ∈ coins) : Complete offers (chosen offers draw c) := by
  have s : SingleSafe offers coins draw := by
    intro v
    apply independent offers coins draw fair safe
    rintro e he ⟨h,k⟩
    simp only [target,decide_eq_true_eq] at h k
    exact fair.proper e he (h.trans k.symm)
  refine ⟨colour_of_safe offers coins draw fair s c hc, ?_⟩
  intro a b ha hb diff
  apply Classical.byContradiction
  intro missing
  let p := fun x => decide (x = a ∨ x = b)
  have bound : 2 * coins.countP (seen offers draw p) ≤ coins.length := by
    apply independent offers coins draw fair safe
    rintro e he ⟨h,k⟩
    simp only [p,decide_eq_true_eq] at h k
    rcases h with l|l <;> rcases k with r|r
    · exact fair.proper e he (l.trans r.symm)
    · exact missing ⟨e,he,.inl l.symm,.inr r.symm⟩
    · exact missing ⟨e,he,.inr r.symm,.inl l.symm⟩
    · exact fair.proper e he (l.trans r.symm)
  have same : ∀ x, Active offers x → p x = true →
        chosen offers draw c x = seen offers draw p c := by
    rintro x ⟨e,he,hx⟩ px
    have sat := saturate (hit draw (target x) e) (seen offers draw p) coins (by
      intro j _ yes
      simp only [hit,target,decide_eq_true_eq] at yes
      exact List.any_eq_true.mpr ⟨e,he,by simp [hit,yes,px]⟩)
    have half := fair.half e he x hx
    apply Bool.eq_iff_iff.mpr
    rw [uniform_on_incident offers coins draw fair s c hc e he hx]
    constructor
    · exact fun eq => List.any_eq_true.mpr ⟨e,he,by simp [hit,eq,px]⟩
    · intro yes
      simpa [hit,target] using sat.2 (by omega) c hc yes
  exact diff ((same a ha (by simp [p])).trans (same b hb (by simp [p])).symm)

theorem complete_safe (nonempty : offers ≠ []) (f : V → Bool) (ok : Complete offers f) :
    Safe offers [false,true] (byColour f) := by
  apply (safe_iff _ _ _).mpr
  intro p
  obtain ⟨base,hb⟩ : ∃ e, e ∈ offers := by
    cases offers with
    | nil => contradiction
    | cons e es => exact ⟨e,by simp⟩
  have best : ∀ c, ∃ v, Active offers v ∧ f v = c ∧
      (seen offers (byColour f) p c = true → p v = true) := by
    intro c
    obtain ⟨e,he,yes⟩ : ∃ e ∈ offers, seen offers (byColour f) p c = true →
        hit (byColour f) p e c = true := by
      by_cases win : seen offers (byColour f) p c = true
      · obtain ⟨e,he,h⟩ := List.any_eq_true.mp win
        exact ⟨e,he,fun _ => h⟩
      · exact ⟨base,hb,fun h => (win h).elim⟩
    exact ⟨_,⟨e,he,(colour_fair offers f ok.1).legal c (by cases c <;> simp) e he⟩,
      colour_wins offers f ok.1 c e he,yes⟩
  obtain ⟨a,ha,ca,va⟩ := best false
  obtain ⟨b,hb,cb,vb⟩ := best true
  obtain ⟨e,he,h₁,h₂⟩ := ok.2 a b ha hb (by simp [ca,cb])
  have select : ∀ v, Incident v e → byColour f (f v) e = v := by
    intro v hv
    rcases hv with rfl|rfl <;> simp [byColour, ok.1 e he]
  have ea := select a h₁
  have eb := select b h₂
  rw [ca] at ea
  rw [cb] at eb
  refine ⟨e,he,?_⟩
  intro c _ yes
  cases c
  · simpa [hit,ea] using va yes
  · simpa [hit,eb] using vb yes

theorem all_iff (nonempty : offers ≠ []) :
    (∃ (Seed : Type) (cs : List Seed), ∃ d : Draw V Seed, Fair offers cs d ∧ Safe offers cs d) ↔
    ∃ f, Complete offers f := by
  constructor
  · rintro ⟨Seed,cs,d,valid,safe⟩
    cases cs with
    | nil => exact False.elim (valid.live rfl)
    | cons c cs => exact ⟨_,complete_of_safe offers _ d valid safe c (by simp)⟩
  · rintro ⟨f,ok⟩
    exact ⟨Bool,_,_,colour_fair offers f ok.1,complete_safe offers nonempty f ok⟩

/-! Quantitative versions. A colouring assigns each colour an independent
set. Giving each vertex b out of m colours costs m/b. We use counts to avoid
rounding or any need to compute the optimum in Lean. -/

def Indep (bag : V → Bool) := ∀ e ∈ offers, ¬ (bag e.1 = true ∧ bag e.2 = true)

def missed (c : C) (v : V) := !chosen offers draw c v

theorem missed_indep (fair : Fair offers coins draw) (c : C) (hc : c ∈ coins) :
    Indep offers (missed offers draw c) := by
  rintro e he ⟨a,b⟩
  have picked : chosen offers draw c (draw c e) = true :=
    List.any_eq_true.mpr ⟨e,he,by simp [hit,target]⟩
  rcases fair.legal c hc e he with l|r
  · rw [l] at picked; simp [missed,picked] at a
  · rw [r] at picked; simp [missed,picked] at b

private theorem complement (cs : List C) (p : C → Bool) :
    cs.countP p + cs.countP (fun c => !p c) = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.countP_cons,List.length_cons]
    cases h : p c <;> simp <;> omega

theorem lower (fair : Fair offers coins draw) (k : Nat)
    (bound : ∀ v, coins.countP (seen offers draw (target v)) ≤ k) :
    (∀ c ∈ coins, Indep offers (missed offers draw c)) ∧
    ∀ v, coins.length - k ≤ coins.countP (fun c => missed offers draw c v) := by
  refine ⟨missed_indep offers coins draw fair, ?_⟩
  intro v
  have := complement coins (seen offers draw (target v))
  have := bound v
  unfold missed chosen
  omega

variable (bag : C → V → Bool)

def twice (cs : List C) := cs.flatMap fun c => [(c,false),(c,true)]

def serve (s : C × Bool) (e : Offer V) :=
  if bag s.1 e.1 then e.2 else if bag s.1 e.2 then e.1 else if s.2 then e.2 else e.1

omit [DecidableEq V] in
theorem size_twice : (twice coins).length = 2 * coins.length := by
  induction coins with
  | nil => rfl
  | cons c cs ih =>
    change ([(c,false),(c,true)] ++ twice cs).length = _
    rw [List.length_append,ih,List.length_cons]; simp; omega

private theorem endpoint_counts (e : Offer V) (ne : e.1 ≠ e.2)
    (avoid : ∀ c ∈ coins, ¬ (bag c e.1 = true ∧ bag c e.2 = true)) :
    (twice coins).countP (hit (serve bag) (target e.1) e) +
      coins.countP (fun c => bag c e.1) = coins.length + coins.countP (fun c => bag c e.2) ∧
    (twice coins).countP (hit (serve bag) (target e.2) e) +
      coins.countP (fun c => bag c e.2) = coins.length + coins.countP (fun c => bag c e.1) := by
  induction coins with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have hx := avoid c (by simp)
    obtain ⟨a,b⟩ := ih (fun j hj => avoid j (by simp [hj]))
    rw [show twice (c::cs) = (c,false)::(c,true)::twice cs from rfl]
    simp only [List.countP_cons,List.length_cons]
    cases h : bag c e.1 <;> cases k : bag c e.2 <;>
      simp [hit,target,serve,h,k,ne,Ne.symm ne] at a b hx ⊢ <;> omega

theorem upper (live : coins ≠ []) (proper : ∀ e ∈ offers, e.1 ≠ e.2)
    (ind : ∀ c ∈ coins, Indep offers (bag c)) (b : Nat)
    (regular : ∀ v, coins.countP (fun c => bag c v) = b) :
    Fair offers (twice coins) (serve bag) ∧
    ∀ v, (twice coins).countP (seen offers (serve bag) (target v)) + 2*b ≤
      (twice coins).length := by
  constructor
  · refine ⟨?_,proper,?_,?_⟩
    · cases coins <;> simp_all [twice]
    · intro s _ e _
      unfold Incident serve
      cases h : bag s.1 e.1 <;> cases k : bag s.1 e.2 <;> cases b : s.2 <;> simp
    · intro e he v hv
      obtain ⟨a,d⟩ := endpoint_counts coins bag e (proper e he) (fun c hc => ind c hc e he)
      rw [regular,regular] at a d
      rw [size_twice]
      rcases hv with rfl|rfl <;> omega
  · intro v
    have disjoint : ∀ s ∈ twice coins, seen offers (serve bag) (target v) s = true →
        (!(bag s.1 v)) = true := by
      intro s hs win
      obtain ⟨c,hc,eq⟩ := List.mem_flatMap.mp hs
      have same : s.1 = c := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
        rcases eq with rfl|rfl <;> rfl
      obtain ⟨e,he,out⟩ := List.any_eq_true.mp win
      have h := ind c hc e he
      simp only [hit,target,decide_eq_true_eq] at out
      rw [← out]
      unfold serve
      rw [same]
      split <;> grind
    have le := (saturate _ _ _ disjoint).1
    have cmp := complement (twice coins) (fun s => bag s.1 v)
    have dup : (twice coins).countP (fun s => bag s.1 v) =
        2 * coins.countP (fun c => bag c v) := by
      clear disjoint le cmp live regular ind
      induction coins with
      | nil => rfl
      | cons c cs ih =>
        rw [show twice (c::cs) = (c,false)::(c,true)::twice cs from rfl]
        simp only [List.countP_cons]; omega
    rw [regular] at dup
    omega

/-! Two contexts for the existing workshop compiler. A single try consumes
its local permission on either answer. Running alternatives from the same
snapshot with externally visible answers is a different interface. -/
def answer (p : V → Bool) (s : Option C) (e : Offer V) : Bool × Option C :=
  match s with
  | none => (false,none)
  | some c => (hit draw p e c,none)

def tryOffer (e : Offer V) : Activity.Program (Offer V) :=
  .step e .done .refuse

def preview (p : V → Bool) (c : C) (e : Offer V) : Bool :=
  match Activity.exec (answer draw p) (Activity.compile (tryOffer e)) (some c) with
  | some (_,true,_) => true
  | _ => false

theorem preview_eq (p : V → Bool) (c : C) (e : Offer V) :
    preview draw p c e = hit draw p e c := by
  unfold preview
  rw [Activity.compile_correct]
  by_cases h : hit draw p e c = true <;> simp [tryOffer,Activity.run,answer,h]

theorem fork_law (p : V → Bool) (c : C) :
    offers.any (preview draw p c) = seen offers draw p c := by
  have eq : preview draw p c = fun e => hit draw p e c :=
    funext (fun e => preview_eq draw p c e)
  rw [eq]; rfl

theorem used_once (p : V → Bool) (s : Option C) (e : Offer V) :
    Activity.exec (answer draw p) (Activity.compile (tryOffer e)) s =
      some ([(e,(answer draw p s e).1)], (answer draw p s e).1, none) := by
  rw [Activity.compile_correct]
  cases s with
  | none => rfl
  | some c =>
    by_cases h : hit draw p e c = true <;> simp [tryOffer,Activity.run,answer,h]

-- An outer statement accepting an unchanged inner object cannot remove
-- alternatives among its old witnesses. Abstract, without security claims.
theorem same_payload {Payload Witness Stamp : Type}
    (accept : Payload → Witness → Prop) (archive : Stamp → Payload → Prop)
    (s : Stamp) (x : Payload) (ok : archive s x) :
    (fun w => archive s x ∧ accept x w) = accept x := by
  funext w; exact propext (and_iff_right ok)


namespace Examples

-- In every triangle world at least two distinct targets can be selected.
def triangle : List (Offer Nat) := [(0,1),(1,2),(2,0)]

theorem triangle_bound (cs : List C) (d : Draw Nat C) (fair : Fair triangle cs d) :
    ∃ i : Fin 3, 2 * cs.length ≤ 3 * cs.countP (seen triangle d (target i.val)) := by
  have total : ∀ xs : List C, (∀ c ∈ xs, c ∈ cs) →
      2 * xs.length ≤ xs.countP (seen triangle d (target 0)) +
        xs.countP (seen triangle d (target 1)) + xs.countP (seen triangle d (target 2)) := by
    intro xs
    induction xs with
    | nil => intros; exact Nat.le_refl 0
    | cons c xs ih =>
      intro sub
      have h := missed_indep triangle cs d fair c (sub c (by simp))
      have h0 := h (0,1) (by decide)
      have h1 := h (1,2) (by decide)
      have h2 := h (2,0) (by decide)
      simp only [missed,chosen,Bool.not_eq_true'] at h0 h1 h2
      have := ih (fun j hj => sub j (by simp [hj]))
      simp only [List.countP_cons,List.length_cons]
      split <;> split <;> split <;> first | omega | grind
  have h := total cs (fun _ mem => mem)
  by_cases a : 2 * cs.length ≤ 3 * cs.countP (seen triangle d (target 0))
  · exact ⟨0,a⟩
  by_cases b : 2 * cs.length ≤ 3 * cs.countP (seen triangle d (target 1))
  · exact ⟨1,b⟩
  exact ⟨2, show 2 * cs.length ≤ 3 * cs.countP (seen triangle d (target 2)) by omega⟩

def line : List (Offer Nat) := [(0,1),(1,2),(2,3)]
def even (x : Nat) := decide (x % 2 = 0)
def ends (x : Nat) := decide (x = 0 ∨ x = 3)

-- The ordinary compiler is unchanged. It is the joint host interface that changed.
theorem path_endpoints :
    (line.map (fun e => [false,true].countP (fun c => preview (byColour even) ends c e))) =
      [1,0,1] ∧
    [false,true].countP (fun c => line.any (preview (byColour even) ends c)) = 2 := by
  simp only [preview_eq]
  decide

end Examples
-- Keep at most the first quota(v) memberships in each column.
-- A repeated coin value can become two different trimmed colours.
def trim (bag : C → V → Bool) : List C → (V → Nat) → List (V → Bool)
  | [], _ => []
  | c::cs, q => (fun v => bag c v && decide (0 < q v)) ::
      trim bag cs (fun v => if bag c v then q v - 1 else q v)

omit [DecidableEq V] in
theorem trim_law (q : V → Nat) (valid : ∀ c ∈ coins, Indep offers (bag c)) :
    (trim bag coins q).length = coins.length ∧
    (∀ f ∈ trim bag coins q, Indep offers f) ∧
    (∀ v, (trim bag coins q).countP (fun f => f v) =
      min (q v) (coins.countP (fun c => bag c v))) := by
  induction coins generalizing q with
  | nil => simp [trim]
  | cons c cs ih =>
    have ind := valid c (by simp)
    let next := fun v => if bag c v then q v - 1 else q v
    obtain ⟨len, sub, count⟩ := ih next (fun j hj => valid j (by simp [hj]))
    rw [trim]
    refine ⟨congrArg Nat.succ len, ?_, ?_⟩
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | more
      · rintro e he ⟨l,r⟩
        exact ind e he ⟨(Bool.and_eq_true _ _).mp l |>.1, (Bool.and_eq_true _ _).mp r |>.1⟩
      · exact sub f more
    · intro v
      rw [List.countP_cons, count v, List.countP_cons]
      cases h : bag c v <;> simp [next,h] <;> split <;> omega

-- From any preview budget k at m coins, produce a multiple colouring
-- giving every vertex exactly m-k colours. 'upper' compiles it back.
theorem extract (fair : Fair offers coins draw) (k : Nat)
    (bound : ∀ v, coins.countP (seen offers draw (target v)) ≤ k) :
    ∃ bags : List (V → Bool), bags.length = coins.length ∧
    (∀ s ∈ bags, Indep offers s) ∧
    ∀ v, bags.countP (fun s => s v) = coins.length - k := by
  obtain ⟨ind, freq⟩ := lower offers coins draw fair k bound
  obtain ⟨len,sub,cnt⟩ := trim_law offers coins (missed offers draw)
    (fun _ => coins.length - k) ind
  exact ⟨_,len,sub,fun v => (cnt v).trans (Nat.min_eq_left (freq v))⟩

end BranchRights
