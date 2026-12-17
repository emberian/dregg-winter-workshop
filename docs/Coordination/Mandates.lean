import Coordination.Advance
import PrefixNet
import MeetingRights
import PanZk.Bushel.Authmesh

/-!
A portfolio left behind by a meeting.

A mandate says which JOINT exercise vectors are permitted. Each desk can
exercise once, or is independently metered up to its granted slice. A
common branch is selected once for the entire portfolio. In particular
re-selecting a branch separately at each desk is outside this model.

Theorems below count effective branch values. These may be private
witnesses, public assignments, or prearranged joint states. This count is
neither the length of a program describing them nor a public leakage bound.
All arithmetic up to minting Authmesh slices is in natural numbers.
-/
namespace Coordination.Mandates
set_option autoImplicit false
open PrefixNet

/-! An arbitrary (possibly overlapping) family of observations. -/
section Projection
variable {Actor X View : Type} (observe : Actor → X → View) (legal : X → Prop)

/-- Smallest independent permission admitting every legal whole outcome. -/
def projections (x : X) :=
  ∀ i, ∃ y, legal y ∧ observe i x = observe i y

theorem independent_iff :
    (∃ permit : Actor → View → Prop,
      ∀ x, legal x ↔ ∀ i, permit i (observe i x)) ↔
    ∀ x, projections observe legal x → legal x := by
  constructor
  · rintro ⟨permit, exact⟩ x hx
    apply (exact x).mpr
    intro i
    obtain ⟨y, good, same⟩ := hx i
    rw [same]
    exact (exact y).mp good i
  · intro glue
    refine ⟨fun i v => ∃ y, legal y ∧ v = observe i y, ?_⟩
    exact fun x => ⟨fun good _ => ⟨x, good, rfl⟩, glue x⟩

/-- A forbidden joint plan must be distinguishable by one local desk
from EVERY legal plan, if there is no source of shared agreement. -/
theorem local_veto_iff :
    (∀ x, projections observe legal x → legal x) ↔
    ∀ x, ¬legal x → ∃ i, ∀ y, legal y → observe i x ≠ observe i y := by
  constructor
  · intro glue x bad
    apply Classical.byContradiction
    intro miss
    apply bad
    apply glue
    intro i
    apply Classical.byContradiction
    exact fun cannot => miss ⟨i, fun y hy eq => cannot ⟨y, hy, eq⟩⟩
  · intro veto x hx
    apply Classical.byContradiction
    intro bad
    obtain ⟨i, no⟩ := veto x bad
    obtain ⟨y, good, same⟩ := hx i
    exact no _ good same
end Projection

variable {I Tag : Type}

/-- Every authorized partial draw is optional down to zero. This premise
excludes mandatory kits and cross-funded steps with minimum fills. -/
def Optional (M : Plan I → Prop) : Prop :=
  ∀ x y, M y → Below x y → M x

def Maximal (M : Plan I → Prop) (x : Plan I) : Prop :=
  M x ∧ ∀ y, M y → Below x y → y = x

abbrev Frontier (M : Plan I → Prop) := {x : Plan I // Maximal M x}

/-- Desks see a common branch t and their own quantity. The local tests
are arbitrary. No assumption that they are intervals, monotone or finite. -/
abbrev Permits (I Tag : Type) := Tag → I → Nat → Prop
def Together (p : Permits I Tag) (t : Tag) (x : Plan I) := ∀ i, p t i (x i)
def Realizes (M : Plan I → Prop) (p : Permits I Tag) : Prop :=
  ∀ x, M x ↔ ∃ t, Together p t x

def mass (roster : List I) (x : Plan I) := (roster.map x).sum

theorem mass_mono (roster : List I) {x y : Plan I} (le : Below x y) :
    mass roster x ≤ mass roster y := by
  induction roster with
  | nil => simp [mass]
  | cons i _ ih => simpa [mass] using Nat.add_le_add (le i) ih

/-- Every admissible vector of bounded mass can be extended to some
maximal vector. This existence proof does not implement search. -/
theorem extend {M : Plan I → Prop} (roster : List I) (all : ∀ i, i ∈ roster)
    (B : Nat) (bounded : ∀ x, M x → mass roster x ≤ B)
    (x : Plan I) (legal : M x) : ∃ f : Frontier M, Below x f.val := by
  classical
  suffices ∀ n y, M y → B - mass roster y ≤ n → ∃ f : Frontier M, Below y f.val by
    exact this _ x legal (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y good room
    by_cases top : ∀ z, M z → Below y z → z = y
    · exact ⟨⟨y,good,top⟩, fun _ => Nat.le_refl _⟩
    obtain ⟨z, denied⟩ := Classical.not_forall.mp top
    have ok : M z := Classical.byContradiction (fun h => denied (fun g => False.elim (h g)))
    have le : Below y z := Classical.byContradiction (fun h => denied (fun _ g => False.elim (h g)))
    have different : ¬∀ i, z i = y i := fun h => denied (fun _ _ => funext h)
    obtain ⟨i, hi⟩ := Classical.not_forall.mp different
    have more : mass roster y < mass roster z :=
      strict_mass roster z y le i (all i) (Nat.lt_of_le_of_ne (le i) (Ne.symm hi))
    have limit := bounded z ok
    obtain ⟨f, hf⟩ := ih (B - mass roster z) (by omega) z ok (Nat.le_refl _)
    exact ⟨f,fun j => Nat.le_trans (le j) (hf j)⟩

/-- A shared tag must admit the coordinatewise combination of all the
quantities it permits separately. This is the source of the lower bound. -/
theorem together_max {p : Permits I Tag} {t : Tag} {x y : Plan I}
    (hx : Together p t x) (hy : Together p t y) :
    Together p t (fun i => max (x i) (y i)) := by
  intro i
  rcases Nat.le_total (x i) (y i) with h|h
  · simpa [Nat.max_eq_right h] using hy i
  · simpa [Nat.max_eq_left h] using hx i

theorem unique_maximal {M : Plan I → Prop} {p : Permits I Tag}
    (sound : ∀ t x, Together p t x → M x)
    {t : Tag} {x y : Frontier M} (hx : Together p t x.val) (hy : Together p t y.val) :
    x = y := by
  have ok := sound t _ (together_max hx hy)
  have left := x.property.2 _ ok (fun _ => Nat.le_max_left ..)
  have right := y.property.2 _ ok (fun _ => Nat.le_max_right ..)
  exact Subtype.ext (left.symm.trans right)

/-- Any exact scheme needs at least as many distinct branch values as
there are maximal plans. The bound needs neither optionality nor finiteness. -/
theorem branches_needed {M : Plan I → Prop} {p : Permits I Tag}
    (h : Realizes M p) : ∃ code : Frontier M → Tag, Function.Injective code := by
  let can (x : Frontier M) := (h x.val).mp x.property.1
  let code := fun x => Classical.choose (can x)
  have ok (x : Frontier M) : Together p (code x) x.val := Classical.choose_spec (can x)
  refine ⟨code, ?_⟩
  intro x y same
  have hx := ok x
  rw [same] at hx
  exact unique_maximal (p:=p) (fun t z g => (h z).mpr ⟨t,g⟩) hx (ok y)

/-- A branch value grants each desk a quota. Unused codes grant nothing. -/
def quotas {M : Plan I → Prop} (code : Frontier M → Tag) : Permits I Tag :=
  fun t i amount => ∃ f, code f = t ∧ amount ≤ f.val i

/-- Exact branch-complexity theorem for any bounded optional portfolio. -/
theorem compile_iff {M : Plan I → Prop} (roster : List I) (all : ∀ i, i ∈ roster)
    (desk : I) (B : Nat) (bounded : ∀ x, M x → mass roster x ≤ B)
    (down : Optional M) :
    (∃ p : Permits I Tag, Realizes M p) ↔
    ∃ code : Frontier M → Tag, Function.Injective code := by
  constructor
  · rintro ⟨p,h⟩
    exact branches_needed h
  · rintro ⟨code, unique⟩
    refine ⟨quotas code,fun x => ⟨?_,?_⟩⟩
    · intro good
      obtain ⟨f,hf⟩ := extend roster all B bounded x good
      exact ⟨code f, fun i => ⟨f,rfl,hf i⟩⟩
    · rintro ⟨t,ok⟩
      obtain ⟨f,hf,_⟩ := ok desk
      apply down x f.val f.property.1
      intro i
      obtain ⟨g,hg,qty⟩ := ok i
      rwa [unique (hg.trans hf.symm)] at qty

/-! When may all signers leave? Refine by the information available to
the agent choosing the COMMON branch, before each desk exercises locally.
A world specifies requests to be honored simultaneously. A branch that
honors them here must tolerate the entire independent box underneath it. -/
section Offline
variable {W V : Type} [DecidableEq V] (see : W → V) (request : W → Plan I)

/-- The smallest advance quotas that meet every reachable request
indistinguishable from the branch selector's point of view. -/
def peak (v : V) : List W → Plan I
  | [] => fun _ => 0
  | w :: ws => fun i => if see w = v then
      max (request w i) (peak v ws i) else peak v ws i

theorem peak_le (v : V) (ws : List W) (y : Plan I) :
    Below (peak see request v ws) y ↔
    ∀ w ∈ ws, see w = v → Below (request w) y := by
  induction ws with
  | nil => simp [Below, peak]
  | cons w ws ih =>
    by_cases here : see w = v
    · simp only [List.forall_mem_cons, here, forall_const, ← ih]
      simp [Below, peak, here, Nat.max_le, forall_and]
    · simpa [Below, peak, here] using ih

def Offline (M : Plan I → Prop) (ws : List W) : Prop :=
  ∃ reserve : V → Plan I, (∀ v, M (reserve v)) ∧
    ∀ w ∈ ws, Below (request w) (reserve (see w))

theorem offline_iff {M : Plan I → Prop} (down : Optional M) (ws : List W) :
    Offline see request M ws ↔ ∀ v, M (peak see request v ws) := by
  constructor
  · rintro ⟨reserve,good,pays⟩ v
    apply down _ _ (good v)
    refine (peak_le see request v ws _).mpr ?_
    rintro w mem rfl
    exact pays w mem
  · intro good
    refine ⟨fun v => peak see request v ws, good, fun w mem => ?_⟩
    exact (peak_le see request (see w) ws _).mp (fun _ => Nat.le_refl _) w mem rfl

omit [DecidableEq V] in
/-- Moving from the applicant's specific quotas to the compact description
by maximal vectors costs no additional legal permissions. -/
theorem offline_maximal {M : Plan I → Prop} (roster : List I) (all : ∀ i, i ∈ roster)
    (B : Nat) (bounded : ∀ x, M x → mass roster x ≤ B) (ws : List W) :
    Offline see request M ws ↔
    ∃ select : V → Frontier M, ∀ w ∈ ws, Below (request w) (select (see w)).val := by
  constructor
  · rintro ⟨reserve,good,pays⟩
    have ex (v : V) := extend roster all B bounded (reserve v) (good v)
    refine ⟨fun v => Classical.choose (ex v), fun w mem i => ?_⟩
    exact Nat.le_trans (pays w mem i) (Classical.choose_spec (ex (see w)) i)
  · rintro ⟨select,pays⟩
    exact ⟨fun v => (select v).val,fun v => (select v).property.1,pays⟩

/-- When the directions might conflict, any adaptive conversation
certifying one quota must distinguish a world it could not serve. -/
theorem need_contact {Q A : Type} (M : Plan I → Prop) (x y : W)
    (conflict : ∀ z, M z → Below (request x) z → ¬ Below (request y) z)
    (read : W → Q → A) (owns : Q → Prop)
    (same : ∀ q, ¬owns q → read x q = read y q)
    (quota : Plan I) (funded : M quota) (p : MeetingRights.Plan Q A)
    (sound : ∀ w, MeetingRights.run read w p = true → Below (request w) quota)
    (ok : MeetingRights.run read x p = true) :
    ∃ q ∈ MeetingRights.asked read x p, owns q := by
  exact MeetingRights.must_ask read (fun w => Below (request w) quota)
    x y owns p sound ok (conflict _ funded (sound x ok)) same
end Offline

section Budget
variable [DecidableEq I]

def Budget (roster : List I) (B : Nat) (x : Plan I) := mass roster x ≤ B

omit [DecidableEq I] in
theorem budget_optional (roster : List I) (B : Nat) : Optional (Budget roster B) :=
  fun _ _ good le => Nat.le_trans (mass_mono roster le) good

/-- All B units may be claimed at any one of the desks. -/
def oneAt (B : Nat) (w : I) : Plan I := fun i => if i = w then B else 0

private theorem one_absent (B : Nat) (w : I) (roster : List I) (h : w ∉ roster) :
    mass roster (oneAt B w) = 0 := by
  induction roster with
  | nil => rfl
  | cons i is ih =>
    simp at h
    simpa [mass, oneAt, Ne.symm h.1] using ih h.2

theorem one_present (B : Nat) (w : I) (roster : List I)
    (nodup : roster.Nodup) (h : w ∈ roster) : mass roster (oneAt B w) = B := by
  induction roster with
  | nil => simp at h
  | cons i is ih =>
    simp only [List.nodup_cons] at nodup
    change oneAt B w i + mass is (oneAt B w) = B
    by_cases e : w = i
    · subst w
      simp [oneAt, one_absent B i is nodup.1]
    · rw [ih nodup.2 ((List.mem_cons.mp h).resolve_left e)]
      simp [oneAt, Ne.symm e]

omit [DecidableEq I] in
private theorem constant_mass (roster : List I) (B : Nat) :
    mass roster (fun _ => B) = roster.length * B := by
  induction roster with
  | nil => simp [mass]
  | cons i is ih =>
    simpa [mass,Nat.succ_mul,Nat.add_comm] using congrArg (fun t => B+t) ih

/-- The precise independent reserve requirement multiplies by the number
of desks when the selector cannot see WHICH single desk needs B. -/
theorem blind_cost (roster : List I) (all : ∀ i, i ∈ roster) (B C : Nat) :
    Offline (fun _ => ()) (oneAt B) (Budget roster C) roster ↔
      roster.length * B ≤ C := by
  constructor
  · rintro ⟨r,good,pays⟩
    have lower : Below (fun _ : I => B) (r ()) := by
      intro i
      simpa [oneAt] using pays i (all i) i
    rw [← constant_mass roster B]
    exact Nat.le_trans (mass_mono roster lower) (good ())
  · intro h
    refine ⟨fun _ _ => B,?_,?_⟩
    · simpa [Budget,constant_mass] using h
    · intro w _ i
      change oneAt B w i ≤ B; unfold oneAt; split <;> omega

/-- Observing the destination before issuing the quotas suffices with B. -/
theorem adaptive (roster : List I) (all : ∀ i, i ∈ roster)
    (nodup : roster.Nodup) (B : Nat) :
    Offline id (oneAt B) (Budget roster B) roster := by
  refine ⟨oneAt B,?_,fun _ _ _ => Nat.le_refl _⟩
  intro w
  exact Nat.le_of_eq (one_present B w roster nodup (all w))

/-- With a single budget, maximal vectors are precisely the full splits. -/
theorem full_iff (roster : List I) (all : ∀ i, i ∈ roster) (nodup : roster.Nodup)
    (desk : I) (B : Nat) (x : Plan I) :
    Maximal (Budget roster B) x ↔ mass roster x = B := by
  constructor
  · rintro ⟨good,top⟩
    unfold Budget at good
    refine Nat.le_antisymm good (Nat.le_of_not_gt ?_)
    intro slack
    let y : Plan I := fun i => x i + oneAt 1 desk i
    have plus (xs : List I) : mass xs y = mass xs x + mass xs (oneAt 1 desk) := by
      induction xs with
      | nil => rfl
      | cons i is ih =>
        change y i + mass is y = (x i + mass is x) + (_ + mass is _)
        rw [ih]
        dsimp [y]
        omega
    have safe : Budget roster B y := by
      rw [Budget,plus,one_present 1 desk roster nodup (all desk)]
      omega
    have eq := congrFun (top y safe (fun i => Nat.le_add_right _ _)) desk
    simp [y,oneAt] at eq
  · intro eq
    refine ⟨Nat.le_of_eq eq,fun y good hy => funext fun i => ?_⟩
    have upper := hy i
    apply Classical.byContradiction; intro diff
    have more : mass roster x < mass roster y :=
      strict_mass roster y x hy i (all i) (by omega)
    unfold Budget at good
    omega
end Budget

/-! Realization of one selected branch as actual Bushel grant statements.

The parent must be earmarked for this portfolio. All policy fields other
than holder and slice are inherited verbatim. In particular an outstanding
caveat still has to be discharged. Theorems are about grant statements,
not signatures, possession, one-shot consumption or settlement finality.
Only issue ONE allocation per parent. Disjointness is checked jointly
within that allocation, never across speculative alternatives. -/
namespace Slices
open PanZk.Bushel

abbrev Assignment := PrincipalId × Nat

def label (g : AuthGrant) : Assignment := (g.holder,g.cap.toNat)

def wants (roster : List I) (owner : I → PrincipalId) (q : Plan I) :=
  roster.map (fun i => (owner i,q i))

structure Realized (parent : AuthGrant) (roster : List I) (owner : I → PrincipalId)
    (q : Plan I) (kids : List AuthGrant) : Prop where
  layout : kids.map label = wants roster owner q
  attenuates : ∀ k ∈ kids, Attenuates k parent
  disjoint : slicesDisjoint kids

variable (parent : AuthGrant) (roster : List I) (owner : I → PrincipalId) (q : Plan I)

private def piece (i : I) (start : Nat) : AuthGrant :=
  { parent with holder := owner i, offset := BitVec.ofNat 64 start, cap := BitVec.ofNat 64 (q i) }

private def pack : List I → Nat → List AuthGrant
  | [], _ => []
  | i :: rest, start =>
    piece parent owner q i start :: pack rest (start + q i)

private theorem packed (nowrap : parent.sliceHi < 2^64) (start : Nat)
    (bottom : parent.sliceLo ≤ start) (top : start + mass roster q ≤ parent.sliceHi) :
    Realized parent roster owner q (pack parent owner q roster start) ∧
    ∀ k ∈ pack parent owner q roster start, start ≤ k.sliceLo := by
  induction roster generalizing start with
  | nil => exact ⟨⟨rfl,by simp [pack],trivial⟩,by simp [pack]⟩
  | cons i rest ih =>
    change start + (q i + mass rest q) ≤ parent.sliceHi at top
    have within : start + q i ≤ parent.sliceHi := by omega
    have off : (piece parent owner q i start).sliceLo = start := by
      unfold piece AuthGrant.sliceLo
      exact Nat.mod_eq_of_lt (by omega)
    have len : (piece parent owner q i start).cap.toNat = q i := by
      unfold piece
      exact Nat.mod_eq_of_lt (by omega)
    have endAt : (piece parent owner q i start).sliceHi = start + q i := by
      change (piece parent owner q i start).sliceLo + _ = _
      rw [off,len]
    have child : Attenuates (piece parent owner q i start) parent := by
      refine ⟨rfl,GrantScope.narrows_refl _,BitVec.and_self,?_,?_,Nat.le_refl _,fun _ h => h⟩
      · rwa [off]
      · rwa [endAt]
    obtain ⟨tail,upper⟩ := ih (start + q i) (by omega) (by omega)
    simp only [pack]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rw [List.map_cons,tail.layout]
      change (owner i,(piece parent owner q i start).cap.toNat) :: _ = _
      rw [len]
      rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · exact child
      · exact tail.attenuates k mem
    · refine ⟨fun k hk => .inl ?_,tail.disjoint⟩
      rw [endAt]
      exact upper k hk
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · exact Nat.le_of_eq off.symm
      · exact Nat.le_trans (Nat.le_add_right ..) (upper k mem)

/-- A total, executable allocator. Both arithmetic tests precede narrowing
to the fixed-width fields. -/
def issue : Option (List AuthGrant) :=
  if parent.sliceHi < 2^64 ∧ mass roster q ≤ parent.cap.toNat then
    some (pack parent owner q roster parent.sliceLo)
  else none

theorem issue_sound {kids : List AuthGrant}
    (h : issue parent roster owner q = some kids) :
    parent.sliceHi < 2^64 ∧ Realized parent roster owner q kids := by
  unfold issue at h
  split at h
  · next fit =>
    cases h
    refine ⟨fit.1,(packed parent roster owner q fit.1 _ (Nat.le_refl _) ?_).1⟩
    change parent.sliceLo + _ ≤ parent.sliceLo + parent.cap.toNat
    exact Nat.add_le_add_left fit.2 _
  · contradiction

private theorem capSum_eq (kids : List AuthGrant) :
    capSum kids = ((kids.map label).map Prod.snd).sum := by
  induction kids with
  | nil => rfl
  | cons k ks ih => simp [label, capSum, ih]

/-- Necessity uses the workshop's disjoint-slice theorem, so this
direction applies even if a third party produced the child list. -/
theorem cost {kids : List AuthGrant} (h : Realized parent roster owner q kids) :
    mass roster q ≤ parent.cap.toNat := by
  have le := disjoint_child_slices_sum_le_parent parent kids h.attenuates h.disjoint
  rw [capSum_eq, h.layout] at le
  simpa [mass,wants,Function.comp_def] using le

theorem issue_exact (nowrap : parent.sliceHi < 2^64) :
    (∃ kids, Realized parent roster owner q kids) ↔
    ∃ kids, issue parent roster owner q = some kids := by
  constructor
  · rintro ⟨kids,h⟩
    exact ⟨_,ite_eq_left (And.intro nowrap (cost parent roster owner q h))⟩
  · rintro ⟨kids,h⟩
    exact ⟨kids,(issue_sound parent roster owner q h).2⟩

/-- For a single budget, allocating against each view's peak is complete
among all disjoint-slice implementations, including those leaving unused
slack. Hence no hindsight or private state beyond the selector's view has
to enter this construction. Listing every possible world may be expensive. -/
theorem leave_behind {W V : Type} [DecidableEq V] (see : W → V)
    (request : W → Plan I) (ws : List W) (nowrap : parent.sliceHi < 2^64) :
    (∃ reserve : V → Plan I, (∀ v, ∃ gs, Realized parent roster owner (reserve v) gs) ∧
      ∀ w ∈ ws, Below (request w) (reserve (see w))) ↔
    ∀ v, ∃ gs, issue parent roster owner (peak see request v ws) = some gs := by
  constructor
  · rintro ⟨reserve,real,pays⟩ v
    have bound (u : V) : Budget roster parent.cap.toNat (reserve u) := by
      obtain ⟨gs,h⟩ := real u
      exact cost parent roster owner _ h
    have enough := (offline_iff see request (budget_optional roster parent.cap.toNat) ws).mp
      ⟨reserve,bound,pays⟩ v
    exact ⟨_,ite_eq_left (And.intro nowrap enough)⟩
  · intro h
    refine ⟨fun v => peak see request v ws,fun v =>
      (issue_exact parent roster owner _ nowrap).mpr (h v), ?_⟩
    intro w hw
    exact (peak_le see request (see w) ws _).mp (fun _ => Nat.le_refl _) w hw rfl

end Slices

/-! The selector may learn a destination class. This is an exact resource
law, independent of the class assignment or frequency of each request.
Only an observer who actually sees the class gets the support bound. -/
section Routing
variable {V : Type} [DecidableEq I] [DecidableEq V]

private theorem peak_one (B : Nat) (see : I → V) (v : V) (ws : List I) (i : I) :
    peak see (oneAt B) v ws i = if i ∈ ws ∧ see i = v then B else 0 := by
  induction ws with
  | nil => simp [peak]
  | cons w ws ih =>
    by_cases e : i = w
    · subst w
      by_cases here : see i = v <;> simp [peak,oneAt,here] at ih ⊢
      · rw [ih]; split <;> omega
      · exact ih
    · by_cases here : see w = v <;> simp [peak,oneAt,e,here] at ih ⊢ <;> exact ih

theorem group_price (roster : List I) (all : ∀ i, i ∈ roster)
    (B : Nat) (see : I → V) (v : V) :
    mass roster (peak see (oneAt B) v roster) =
      (roster.filter (fun i => decide (see i = v))).length * B := by
  suffices ∀ desks : List I, mass desks (peak see (oneAt B) v roster) =
      (desks.filter (fun i => decide (see i = v))).length * B from this _
  intro desks
  induction desks with
  | nil => simp [mass]
  | cons i is ih =>
    change peak see (oneAt B) v roster i + mass is (peak see (oneAt B) v roster) = _
    rw [ih,peak_one]
    by_cases h : see i = v <;> simp [all, h, Nat.succ_mul] <;> omega

theorem class_bound (roster : List I) (all : ∀ i, i ∈ roster)
    (B C : Nat) (see : I → V) :
    Offline see (oneAt B) (Budget roster C) roster ↔
      ∀ v, (roster.filter (fun i => decide (see i = v))).length * B ≤ C := by
  rw [offline_iff see (oneAt B) (budget_optional roster C) roster]
  simp only [Budget, group_price roster all]

theorem capacity_times_labels (roster : List I) (all : ∀ i, i ∈ roster)
    (B C : Nat) (see : I → V) (labels : List V) (complete : ∀ i, see i ∈ labels)
    (serve : Offline see (oneAt B) (Budget roster C) roster) :
    roster.length * B ≤ labels.length * C := by
  let price := fun (ds : List I) (v : V) =>
    (ds.filter (fun i => decide (see i = v))).length * B
  have append (i : I) (ds : List I) (vs : List V) :
      (vs.map (price ds)).sum + (if see i ∈ vs then B else 0) ≤
      (vs.map (price (i::ds))).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hv : see i = v
      · have step : price (i::ds) v = price ds v + B := by
          simp [price,hv,Nat.succ_mul]
        rw [step]
        split at ih <;> split <;> omega
      · have step : price (i::ds) v = price ds v := by
          simp [price,hv]
        simp [hv,step]
        split at ih <;> split <;> simp_all <;> omega
  have low (ds : List I) : ds.length * B ≤ (labels.map (price ds)).sum := by
    induction ds with
    | nil => simp
    | cons i is ih =>
      have h := append i is labels
      simp only [complete, ite_true] at h
      rw [List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right ih _) h
  have upper := (class_bound roster all B C see).mp serve
  rw [← constant_mass labels C]
  exact Nat.le_trans (low roster) (mass_mono labels upper)
end Routing

namespace Noon
open PanZk.Bushel

/-- Illustrative grant statements for a ten-unit parent beginning at 19.
The existing root, operation mask, expiry, scope and caveat are inherited. -/
def parent : AuthGrant :=
  { AuthGrant.self 10 with
    cap := 10, offset := 19, opsMask := 1, expiryEra := 100,
    scope := .object 2 99, caveats := [⟨52,37⟩] }

def holders (i : Fin 3) : PrincipalId := BitVec.ofNat 64 (i.val + 11)
def claims (i : Fin 3) := if i = 0 then 7 else if i = 1 then 2 else 1
def children := Slices.issue parent [0,1,2] holders claims

theorem allocated : children.map (fun gs => gs.map
    (fun g => (g.holder.toNat,g.sliceLo,g.sliceHi))) = some [(11,19,26),(12,26,28),(13,28,29)] := by
  decide

theorem inherits : ∃ gs, children = some gs ∧
    Slices.Realized parent [0,1,2] holders claims gs := by
  unfold children
  refine ⟨_,rfl,(Slices.issue_sound parent [0,1,2] holders claims rfl).2⟩
end Noon

/-! Application to the three-owner, two-asset book. There is a separate
earmarked parent for each asset. No conversion across assets. -/
namespace Book
open Coordination.Circuit Coordination.Application PanZk.Bushel

def desks : List Owner := [0,1,2]

def due (o : Order) (a : Asset) : Plan Owner := fun i => payment o i a

theorem filled (o : Order) (a : Asset) :
    mass desks (due o a) = total (lock o) a := by
  rw [← Application.settlement o a]
  simp [desks,due,mass,total,Nat.add_assoc]

/-- End-to-end semantic bridge from a satisfying emitted settlement tape
to exact, attenuated per-owner grant statements. Bind the tape openings,
owners and parent to their signed, funded objects in the host. The split
is computed on the semantic openings and could itself require private
evaluation. -/
theorem issue_from_tape (o : Order) (a : Asset) (r : Masked) (pins : Pins)
    (valid : Dsig.DarkCoord.evalR1csTape (Circuit.compile o.terms.legs r pins) o.w = true)
    (parent : AuthGrant) (owner : Owner → PrincipalId)
    (nowrap : parent.sliceHi < 2^64) (funded : total (lock o) a = parent.cap.toNat) :
    ∃ gs, Slices.issue parent desks owner (fun i => recover r o.w i a) = some gs ∧
      Slices.Realized parent desks owner (due o a) gs ∧ capSum gs = parent.cap.toNat := by
  have eq : (fun i => recover r o.w i a) = due o a :=
    funext fun i => Circuit.sound _ r pins o.w o.terms.shape.2 valid i a
  rw [eq]
  have full := (filled o a).trans funded
  have existsKids : ∃ gs, Slices.issue parent desks owner (due o a) = some gs :=
    ⟨_,ite_eq_left (And.intro nowrap (Nat.le_of_eq full))⟩
  obtain ⟨gs,h⟩ := existsKids
  have legal := (Slices.issue_sound _ _ _ _ h).2
  refine ⟨gs,h,legal,?_⟩
  rw [Slices.capSum_eq,legal.layout]
  simpa [mass,Slices.wants,Function.comp_def] using full

/-- With no overcollateralization, changing ANY owner's payout forces
the party or secure computation deciding the slices to distinguish the
worlds. Uniform independent authorization survives exactly the variations
in the hidden book that preserve all three payouts on this asset. -/
theorem tight_iff {W V : Type} [DecidableEq V] (books : W → Order)
    (ws : List W) (see : W → V) (a : Asset) (parent : AuthGrant)
    (owner : Owner → PrincipalId) (nowrap : parent.sliceHi < 2^64)
    (full : ∀ w ∈ ws, total (lock (books w)) a = parent.cap.toNat) :
    (∃ reserve : V → Plan Owner,
      (∀ v, ∃ gs, Slices.Realized parent desks owner (reserve v) gs) ∧
      ∀ w ∈ ws, Below (due (books w) a) (reserve (see w))) ↔
    ∀ x ∈ ws, ∀ y ∈ ws, see x = see y → due (books x) a = due (books y) a := by
  constructor
  · rintro ⟨reserve,real,pays⟩
    have fixed (x : W) (mem : x ∈ ws) : reserve (see x) = due (books x) a := by
      obtain ⟨gs,ok⟩ := real (see x)
      have top := (full_iff desks (by decide) (by decide) 0 _
        (due (books x) a)).mpr ((filled _ _).trans (full x mem))
      exact top.2 _ (Slices.cost _ _ _ _ ok) (pays x mem)
    intro x hx y hy e
    rw [← fixed x hx,← fixed y hy,e]
  · intro stable
    let request := fun w => due (books w) a
    apply (Slices.leave_behind parent desks owner see request ws nowrap).mpr
    intro v
    have enough : mass desks (peak see request v ws) ≤ parent.cap.toNat := by
      by_cases h : ∃ x ∈ ws, see x = v
      · obtain ⟨x,hx,rfl⟩ := h
        have le : Below (peak see request (see x) ws) (due (books x) a) := by
          apply (peak_le ..).mpr
          intro y hy e i
          exact Nat.le_of_eq (congrFun (stable y hy x hx e) i)
        exact Nat.le_trans (mass_mono desks le) (Nat.le_of_eq ((filled _ _).trans (full x hx)))
      · have le : Below (peak see request v ws) (fun _ => 0) :=
          (peak_le ..).mpr fun x hx e => False.elim (h ⟨x,hx,e⟩)
        exact Nat.le_trans (mass_mono desks le) (by simp [desks,mass])
    exact ⟨_,ite_eq_left (And.intro nowrap enough)⟩

end Book

/-! Quantifying what it costs to coarsen the selector's view. -/
namespace Price
open Coordination.Application Coordination.Circuit PanZk.Bushel

def amounts (x : Accounts) (a : Asset) : Plan Owner := fun i => x i a

def ceiling (x y : Accounts) : Accounts := fun i a => max (x i a) (y i a)

/-- One set of slices must suffice for either of two unresolved books. -/
def common (p : AuthGrant) (who : Owner → PrincipalId) (x y : Accounts) (a : Asset) :=
  ∃ q gs, Slices.Realized p Book.desks who q gs ∧
    Below (amounts x a) q ∧ Below (amounts y a) q

theorem mass_amounts (x : Accounts) (a : Asset) :
    mass Book.desks (amounts x a) = total x a := by
  simp [Book.desks,amounts,mass,total,Nat.add_assoc]

theorem common_iff (p : AuthGrant) (who : Owner → PrincipalId) (x y : Accounts) (a : Asset)
    (nowrap : p.sliceHi < 2^64) :
    common p who x y a ↔ total (ceiling x y) a ≤ p.cap.toNat := by
  constructor
  · rintro ⟨q, gs, legal, left, right⟩
    rw [← mass_amounts]
    apply Nat.le_trans _ (Slices.cost _ _ _ _ legal)
    exact mass_mono _ (fun i => Nat.max_le.mpr ⟨left i,right i⟩)
  · intro enough
    rw [← mass_amounts] at enough
    have ok : ∃ gs, Slices.issue p Book.desks who (amounts (ceiling x y) a) = some gs :=
      ⟨_,ite_eq_left (And.intro nowrap enough)⟩
    obtain ⟨gs,hgs⟩ := ok
    exact ⟨_,gs,(Slices.issue_sound _ _ _ _ hgs).2,fun _ => Nat.le_max_left ..,fun _ => Nat.le_max_right ..⟩

theorem price_eq (x y : Accounts) (a : Asset) :
    total (ceiling x y) a = total x a + Advance.gap y x a := by
  have split : ceiling x y = plus x (minus y x) := by
    funext i b
    simpa [ceiling,plus,Nat.max_comm] using (Advance.owner_right x y i b).symm
  rw [split,plus_total]
  rfl

/-- Sum of absolute differences in each owner's entitlement. -/
def distance (x y : Accounts) (a : Asset) :=
  total (minus x y) a + total (minus y x) a

/-- If the same total is split differently, the slack needed to make one
independent authorization work for either split is exactly half the total
absolute displacement. Equivalently this is the advance premium for paying
one of the outcome vectors as a floor when the other outcome occurs. -/
theorem pair (p : AuthGrant) (who : Owner → PrincipalId) (x y : Accounts) (a : Asset)
    (extra : Nat) (nowrap : p.sliceHi < 2^64)
    (same : total x a = total y a) (budget : p.cap.toNat = total x a + extra) :
    (common p who x y a ↔ distance x y a ≤ 2 * extra) ∧
    distance x y a = 2 * Advance.gap y x a := by
  have gap := Advance.cash x y a
  rw [common_iff p who x y a nowrap,price_eq]
  unfold distance
  unfold Advance.gap at *
  omega

/-- For a fixed table of quotas covering timeout and all payment outcomes,
the activation premium for announcing those quotas as irrevocable floors
is exactly the excess of the independent escrow over the locked assets.
This uses Advance's quote, including the timeout branch. -/
theorem preallocate {n : Nat} (p : Circuit.Book n) (f : Accounts) (a : Asset) (r : Nat)
    (timeout : ∀ i, reserve p i a ≤ f i a)
    (paid : ∀ w i, amount p w i a ≤ f i a) :
    Advance.quote p f a r ↔ total f a ≤ total (reserve p) a + r := by
  have fixed (x : Accounts) (h : ∀ i, x i a ≤ f i a) :
      Advance.funded p f x a r ↔ total f a ≤ total (reserve p) a + r := by
    have none : total (minus x f) a = 0 := by
      simp only [total, minus, Nat.sub_eq_zero_of_le (h _), Nat.add_zero]
    rw [Advance.funded,none,Nat.add_zero]
  rw [Advance.exact,fixed _ timeout]
  exact ⟨And.left,fun h => ⟨h,fun w => (fixed _ (paid w)).mpr h⟩⟩

/-- Pairwise slack is insufficient for a whole portfolio. When B can
move to any one of the three desks, every pair of outcomes fits under
2*B, while a single common authorization needs exactly 3*B. -/
theorem three (B C : Nat) :
    (∀ i j : Owner, ∃ q, Budget Book.desks (2 * B) q ∧
      Below (oneAt B i) q ∧ Below (oneAt B j) q) ∧
    (Offline (fun _ => ()) (oneAt B) (Budget Book.desks C) Book.desks ↔ 3 * B ≤ C) := by
  refine ⟨?_,blind_cost Book.desks (by decide) B C⟩
  intro i j
  refine ⟨fun k => oneAt B i k + oneAt B j k,?_,
    fun _ => Nat.le_add_right ..,fun _ => Nat.le_add_left ..⟩
  have aux (k : Owner) := one_present B k Book.desks (by decide) ((by decide : ∀ k, k ∈ Book.desks) k)
  have hi := aux i
  have hj := aux j
  simp only [Budget, mass, Book.desks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hi hj ⊢
  omega

end Price
end Coordination.Mandates
