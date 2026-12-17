import Coordination.Circuit
import MeetingRights

/-!
Application contract for prefix_market::authority. The semantic state carries
the opening of each roster as ghost data. Verifying a signature on a scoped
message and extracting the admission openings from a posted proof are external
assumptions. The runtime does not receive the ghost openings. Time is supplied
by one monotone ledger. All amounts are in integral units of one of two assets.
-/
namespace Coordination.Application
open Coordination.Circuit
set_option autoImplicit false

abbrev Accounts := Owner → Asset → Nat
abbrev Roster := Owner → Nat

structure Terms where
  domain : Nat
  serial : Nat
  deadline : Nat
  maturity : Nat
  n : Nat
  legs : Book n
  shape : 0 < n ∧ n ≤ 6
  timing : deadline ≤ maturity

/-- The domain includes the issuer, owner keys and asset mapping. A natural
    number stands for an authenticated identifier, not a collision theorem. -/
structure Approval where
  terms : Terms
  signer : Owner
  own : Nat
  frozen : Option Roster

def permits (a : Approval) (t : Terms) (i : Owner) (r : Roster) : Prop :=
  a.terms = t ∧ a.signer = i ∧ a.own = r i ∧ ∀ v, a.frozen = some v → v = r

/-- What must a signer have checked before accepting any later co-signers?
    This quantification concerns the complete independently variable roster.
    A narrower authenticated admission universe can instead be used as a subtype. -/
theorem standing_iff (t : Terms) (i : Owner) (own : Nat) (law : Roster → Prop) :
    (∀ r, permits ⟨t,i,own,none⟩ t i r → law r) ↔
    ∀ r, r i = own → law r := by
  simp [permits, eq_comm]

theorem joint_iff (t : Terms) (i : Owner) (r : Roster) (law : Roster → Prop) :
    (∀ u, permits ⟨t,i,r i,some r⟩ t i u → law u) ↔ law r := by
  constructor
  · exact fun h => h r ⟨rfl,rfl,rfl,by simp⟩
  · intro h u hu
    rw [← hu.2.2.2 r rfl]
    exact h

/-- A single conditional signer can require the entire meeting's roster.
    All other parties can leave standing authority over their own rows. -/
theorem fixes_roster (t : Terms) (a : Owner → Approval) (i : Owner) (r u v : Roster)
    (pin : (a i).frozen = some r) (left : ∀ j, permits (a j) t j u)
    (right : ∀ j, permits (a j) t j v) : u = v :=
  ((left i).2.2.2 r pin).symm.trans ((right i).2.2.2 r pin)

structure Order where
  terms : Terms
  roster : Roster
  approval : Owner → Approval
  permission : ∀ i, permits (approval i) terms i roster
  w : Witness

def lock (x : Order) : Accounts := Circuit.reserve x.terms.legs
def payment (x : Order) : Accounts := Circuit.amount x.terms.legs x.w

def total (b : Accounts) (a : Asset) := b 0 a + b 1 a + b 2 a

theorem settlement (x : Order) (a : Asset) :
    total (payment x) a = total (lock x) a :=
  Circuit.conserve x.terms.legs x.w a

def plus (b c : Accounts) : Accounts := fun i a => b i a + c i a
def minus (b c : Accounts) : Accounts := fun i a => b i a - c i a
def covers (b c : Accounts) := ∀ i a, c i a ≤ b i a

theorem plus_total (b c : Accounts) (a : Asset) :
    total (plus b c) a = total b a + total c a := by
  simp only [total, plus]
  omega

theorem debit_total {b c : Accounts} (h : covers b c) (a : Asset) :
    total (minus b c) a + total c a = total b a := by
  have h0 := h 0 a
  have h1 := h 1 a
  have h2 := h 2 a
  simp only [total, minus]
  omega

/-- A posted vector may be collected in any order. The flag indicates
    collection, even when the actual due amount is zero. -/
inductive Phase where
  | reserved
  | posted (paid : Owner → Bool)
  | expired

structure Entry where
  order : Order
  phase : Phase

def liability : Entry → Accounts
  | ⟨o, .reserved⟩ => lock o
  | ⟨o, .posted paid⟩ => fun i a => if paid i then 0 else payment o i a
  | ⟨_, .expired⟩ => fun _ _ => 0

def award (o : Order) (i : Owner) : Accounts :=
  fun j a => if j = i then payment o i a else 0

def mark (paid : Owner → Bool) (i : Owner) : Owner → Bool :=
  fun j => if j = i then true else paid j

theorem split (o : Order) (paid : Owner → Bool) (i : Owner) (fresh : paid i = false) :
    plus (award o i) (liability ⟨o,.posted (mark paid i)⟩) =
      liability ⟨o,.posted paid⟩ := by
  funext j a
  by_cases h : j = i
  · subst j; simp [plus,award,liability,mark,fresh]
  · simp [plus,award,liability,mark,h]

/-- Post is the boundary at which a verified receipt turns the unique
    semantic outcome of these inputs into claim rights. A release before
    post must be a full refund at the deadline. Neither needs a new vote. -/
inductive Apply (now : Nat) : Entry → Accounts → Entry → Prop
  | post (o : Order) (ontime : now < o.terms.deadline) :
    Apply now ⟨o,.reserved⟩ (fun _ _ => 0) ⟨o,.posted (fun _ => false)⟩
  | expire (o : Order) (late : o.terms.deadline ≤ now) :
    Apply now ⟨o,.reserved⟩ (lock o) ⟨o,.expired⟩
  | collect (o : Order) (paid : Owner → Bool) (i : Owner)
      (mature : o.terms.maturity ≤ now) (fresh : paid i = false) :
    Apply now ⟨o,.posted paid⟩ (award o i) ⟨o,.posted (mark paid i)⟩

theorem local_conservation {t : Nat} {e f : Entry} {p : Accounts} (h : Apply t e p f)
    (a : Asset) :
    total p a + total (liability f) a = total (liability e) a := by
  cases h with
  | post o _ =>
    simpa [liability,total] using settlement o a
  | expire => simp [liability,total]
  | collect o paid i _ fresh =>
    rw [← plus_total, split o paid i fresh]

def held (entries : List Entry) (a : Asset) :=
  (entries.map (fun e => total (liability e) a)).sum

structure State where
  now : Nat
  free : Accounts
  entries : List Entry

def pool (s : State) (a : Asset) := total s.free a + held s.entries a

/-- The index in the list is the book serial. It is never recycled.
    A transition acts on a single indexed book, even with many open. -/
inductive Step (domain : Nat) : State → State → Prop
  | admit (s : State) (o : Order) (t : Nat) (clock : s.now ≤ t)
      (scope : o.terms.domain = domain) (serial : o.terms.serial = s.entries.length)
      (ontime : t < o.terms.deadline) (funds : covers s.free (lock o)) :
    Step domain s ⟨t,minus s.free (lock o),s.entries ++ [⟨o,.reserved⟩]⟩
  | applyAt (t u : Nat) (b p : Accounts) (before after : List Entry) (e f : Entry)
      (clock : t ≤ u) (atId : e.order.terms.serial = before.length) (h : Apply u e p f) :
    Step domain ⟨t,b,before ++ e :: after⟩ ⟨u,plus b p,before ++ f :: after⟩

theorem step_total {d : Nat} {s u : State} (h : Step d s u) (a : Asset) :
    pool u a = pool s a := by
  cases h with
  | admit s o t _ _ _ _ funds =>
    have h := debit_total funds a
    simp [pool,held,liability]
    omega
  | applyAt t u b p before after e f _ _ applied =>
    have h := local_conservation applied a
    simp only [pool, held, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, plus_total]
    omega

inductive Reach (d : Nat) (s : State) : State → Prop
  | start : Reach d s s
  | next {u v : State} (path : Reach d s u) (h : Step d u v) : Reach d s v

theorem global_conservation {d : Nat} {s u : State} (path : Reach d s u) (a : Asset) :
    pool u a = pool s a := by
  induction path with
  | start => rfl
  | next _ h ih => exact (step_total h a).trans ih

theorem individual (b : Accounts) (i : Owner) (a : Asset) : b i a ≤ total b a := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases hi with rfl|rfl|rfl <;> unfold total <;> omega

/-- Supply is checked ONCE over the enrolled accounts, not separately per
    escrow. This bounds balances after arbitrary cross-book collections. -/
theorem word_bound {d : Nat} {s u : State} (path : Reach d s u)
    (initial : ∀ a, pool s a ≤ 2^64-1) (i : Owner) (a : Asset) :
    u.free i a ≤ 2^64-1 := by
  exact Nat.le_trans (individual u.free i a) (Nat.le_trans (Nat.le_add_right _ _)
    (show pool u a ≤ 2^64-1 from (global_conservation path a).symm ▸ initial a))

end Coordination.Application
