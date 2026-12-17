import NoonDelivery
import MeetingRights

/-!
# What can several issuers release without waiting for the holders?

One fungible asset and one execution domain. A book lists obligations and
irrevocable dated credits. A credit is usable before the first claim on
its date, even if all issuers have gone offline. This is a semantic
hypothesis, not something a quote or signed allowance supplies. Pooling
requires authority and disjoint funding. A receipt whose funds are already
in the starting balance must not be counted again. This model computes
*additional* initial liquidity; separately encumbered capital remains a cost.

The compiler sees only dates, quantities and the side of each flow.
Its result covers arbitrary splits, ownership changes and exercise orders.
The holder's execution budget is accounted for separately via NoonDelivery.
No result here attests a ledger, guarantees transaction inclusion, or
establishes confidentiality of the inputs to the calculation.
-/
namespace Coordination.Reserve
set_option autoImplicit false

structure Lot where
  due : Nat
  amount : Nat
  owner : Nat
  deriving Repr, DecidableEq

structure Book where
  claims : List Lot
  credits : List Lot
  deriving Repr, DecidableEq

/-- Total exercise available through a given time. -/
def through (t : Nat) : List Lot → Nat
  | [] => 0
  | x :: xs => (if x.due ≤ t then x.amount else 0) + through t xs

theorem through_mono {t u : Nat} (le : t ≤ u) (xs : List Lot) :
    through t xs ≤ through u xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [through]
    split <;> split <;> omega

@[simp] theorem through_append (t : Nat) (xs ys : List Lot) :
    through t (xs ++ ys) = through t xs + through t ys := by
  induction xs with
  | nil => simp [through]
  | cons x xs ih => simp [through, ih, Nat.add_assoc]

/-- If any claim can be collected there is a last change in the demand
profile no later than the given time, even when the input is unsorted. -/
private theorem change_point (t : Nat) (xs : List Lot) :
    through t xs = 0 ∨ ∃ x ∈ xs, x.due ≤ t ∧ through x.due xs = through t xs := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    by_cases h : x.due ≤ t
    · right
      rcases ih with hz | ⟨y, hy, ht, he⟩
      · have hm := through_mono h xs
        exact ⟨x, by simp, h, by simp [through,h]; omega⟩
      · by_cases later : x.due ≤ y.due
        · exact ⟨y, by simp [hy], ht, by simp [through,h,later,he]⟩
        · have hm := through_mono h xs
          have hn := through_mono (show y.due ≤ x.due by omega) xs
          exact ⟨x, by simp, h, by simp [through,h]; omega⟩
    · rcases ih with hz | ⟨y, hy, ht, he⟩
      · exact .inl (by simp [through,h,hz])
      · exact .inr ⟨y, by simp [hy], ht, by
          simp [through,h,show ¬ x.due ≤ y.due by omega,he]⟩

def Book.due (b : Book) (t : Nat) := through t b.claims
def Book.income (b : Book) (t : Nat) := through t b.credits
def deficit (b : Book) (t : Nat) := b.due t - b.income t

def peak (b : Book) : List Lot → Nat
  | [] => 0
  | x :: xs => max (deficit b x.due) (peak b xs)

/-- Executable reference version. It only examines dates of claims.
The cut characterization below also applies to a sorted sweep. -/
def required (b : Book) := peak b b.claims

private theorem below_peak (b : Book) {x : Lot} {xs : List Lot} (hx : x ∈ xs) :
    deficit b x.due ≤ peak b xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem at_peak (b : Book) (xs : List Lot) :
    peak b xs = 0 ∨ ∃ t, b.due t = peak b xs + b.income t := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [peak]
    by_cases h : deficit b x.due ≤ peak b xs
    · rw [Nat.max_eq_right h]; exact ih
    · right
      exact ⟨x.due, by unfold deficit at *; omega⟩

theorem covers (b : Book) (t : Nat) : b.due t ≤ required b + b.income t := by
  rcases change_point t b.claims with h | ⟨x, hx, ht, he⟩
  · simp [Book.due,h]
  · have hp := below_peak b hx
    have hi := through_mono ht b.credits
    unfold deficit Book.due Book.income at hp
    unfold required Book.due Book.income
    omega

theorem cuts (b : Book) (cash : Nat) :
    required b ≤ cash ↔ ∀ t, b.due t ≤ cash + b.income t := by
  constructor
  · intro h t
    have := covers b t
    omega
  · intro h
    unfold required
    rcases at_peak b b.claims with h0 | ⟨t,ht⟩
    · omega
    · specialize h t; omega

/-! ## Executable rights under all tender sequences -/

/-- Requests before checking the cash constraint. Ownership may be
reshaped adversarially while preserving all due amounts. This is an
overapproximation for capital planning and grants no trading permission. -/
inductive Tender (b : Book) : Nat → List Lot → Nat → Prop
  | start (t : Nat) : Tender b t b.claims 0
  | wait {t u xs spent} (h : Tender b t xs spent) (later : t ≤ u) :
      Tender b u xs spent
  | reshape {t xs ys spent} (h : Tender b t xs spent)
      (same : ∀ u, through u xs = through u ys) : Tender b t ys spent
  | take {t x xs spent} (h : Tender b t (x :: xs) spent) (due : x.due ≤ t) :
      Tender b t xs (spent + x.amount)

/-- A payment to another principal can be split from a claim before
its maturity, including when the issuer takes no action. -/
theorem split {b : Book} {t spent : Nat} {x : Lot} {xs : List Lot}
    (h : Tender b t (x :: xs) spent) (recipient n : Nat) (ok : n ≤ x.amount) :
    Tender b t (⟨x.due,n,recipient⟩ :: {x with amount := x.amount - n} :: xs) spent := by
  apply Tender.reshape h
  intro u
  simp only [through]; split <;> omega

theorem outstanding {b : Book} {t spent : Nat} {xs : List Lot}
    (h : Tender b t xs spent) (u : Nat) (later : t ≤ u) :
    spent + through u xs = b.due u := by
  induction h with
  | start => simp [Book.due]
  | wait _ le ih => exact ih (Nat.le_trans le later)
  | reshape _ same ih => rw [← same]; exact ih later
  | take _ due ih =>
    specialize ih later
    rw [through, ite_eq_left (Nat.le_trans due later)] at ih
    omega

private theorem collect_due {b : Book} {t : Nat} (todo rest : List Lot)
    (spent : Nat) (h : Tender b t (todo ++ rest) spent) :
    ∃ left, Tender b t left (spent + through t todo) := by
  induction todo generalizing rest spent with
  | nil => exact ⟨rest,h⟩
  | cons x xs ih =>
    by_cases due : x.due ≤ t
    · rw [through, ite_eq_left due, ← Nat.add_assoc]
      exact ih rest _ (.take h due)
    · rw [through, ite_eq_right due,Nat.zero_add]
      exact ih (x::rest) spent (.reshape h (by
        intro u; simp only [List.cons_append, through_append,through]; omega))

def Solvent (b : Book) (cash : Nat) : Prop :=
  ∀ t xs spent, Tender b t xs spent → spent ≤ cash + b.income t

/-- The reserve is necessary and sufficient for every exercise order,
including voluntary delays, arbitrary transfers, and broken-up payments. -/
theorem solvency (b : Book) (cash : Nat) : Solvent b cash ↔ required b ≤ cash := by
  rw [cuts]
  constructor
  · intro safe t
    obtain ⟨left,h⟩ := collect_due (b:=b) (t:=t) b.claims [] 0
      (by simpa using Tender.start (b:=b) t)
    simpa [Book.due] using safe _ _ _ h
  · intro enough t xs spent h
    have ho := outstanding h t (Nat.le_refl _)
    specialize enough t
    omega

/-! ## Pooling disjointly funded issuer books -/

def merge (a b : Book) : Book := ⟨a.claims ++ b.claims, a.credits ++ b.credits⟩

@[simp] theorem due_merge (a b : Book) (t : Nat) :
    (merge a b).due t = a.due t + b.due t := by simp [Book.due,merge]

@[simp] theorem income_merge (a b : Book) (t : Nat) :
    (merge a b).income t = a.income t + b.income t := by simp [Book.income,merge]

def pool : List Book → Book
  | [] => ⟨[],[]⟩
  | b :: bs => merge b (pool bs)

def separate (bs : List Book) := (bs.map required).sum

@[simp] theorem separate_cons (b : Book) (bs : List Book) :
    separate (b :: bs) = required b + separate bs := by simp [separate]

/-- Unused capital after a given cut under separate minimum funding.
The empty cut precedes all time-zero credits and claims. -/
def free (b : Book) : Option Nat → Nat
  | none => required b
  | some t => required b + b.income t - b.due t

def slack (bs : List Book) (cut : Option Nat) := (bs.map (fun b => free b cut)).sum

theorem balance (bs : List Book) (t : Nat) :
    (pool bs).due t + slack bs (some t) = separate bs + (pool bs).income t := by
  induction bs with
  | nil => simp [pool,separate,slack,Book.due,Book.income,through]
  | cons b bs ih =>
    have h := covers b t
    rw [pool,due_merge,income_merge,separate_cons]
    simp only [slack,List.map_cons,List.sum_cons,free] at *
    omega

theorem subadditive (bs : List Book) : required (pool bs) ≤ separate bs := by
  apply (cuts ..).mpr
  intro t
  have := balance bs t
  omega

/-- The exact maximum release of initial liquid collateral. -/
def release (bs : List Book) := separate bs - required (pool bs)

theorem critical (b : Book) : ∃ cut, free b cut = 0 := by
  rcases at_peak b b.claims with hz | ⟨t,ht⟩
  · exact ⟨none,hz⟩
  · exact ⟨some t, by simp only [free,required]; omega⟩

theorem slack_eq (bs : List Book) (cut : Option Nat) :
    slack bs cut = release bs + free (pool bs) cut := by
  have h := subadditive bs
  cases cut with
  | none => change separate bs = release bs + required (pool bs)
            unfold release; omega
  | some t =>
    have ht := balance bs t
    have hc := covers (pool bs) t
    unfold release
    rw [free]
    omega

/-- A certificate of maximal release has a lower bound at all dates
and one matching upper bound. The latter can be a single date. -/
theorem minimum_slack (bs : List Book) :
    (∀ cut, release bs ≤ slack bs cut) ∧ (∃ cut, release bs = slack bs cut) := by
  constructor
  · intro cut; rw [slack_eq]; omega
  · obtain ⟨cut,h⟩ := critical (pool bs)
    exact ⟨cut,by rw [slack_eq,h,Nat.add_zero]⟩

private theorem no_slack (bs : List Book) (cut : Option Nat) :
    slack bs cut = 0 ↔ ∀ b ∈ bs, free b cut = 0 := by
  induction bs with
  | nil => simp [slack]
  | cons b bs ih =>
    change free b cut + slack bs cut = 0 ↔ _
    simp [ih]

/-- No gain from pooling exactly when all issuer books are fully drawn
at a common cut. A zero initial requirement alone need not be tight
after time zero, since that issuer may have a strictly positive surplus. -/
theorem common_peak (bs : List Book) :
    release bs = 0 ↔ ∃ cut, ∀ b ∈ bs, free b cut = 0 := by
  obtain ⟨lower,cut,attain⟩ := minimum_slack bs
  constructor
  · intro h
    exact ⟨cut,(no_slack ..).mp (attain.symm.trans h)⟩
  · rintro ⟨c,all⟩
    have zero := (no_slack ..).mpr all
    specialize lower c
    omega

theorem maximal (bs : List Book) (r : Nat) :
    (r ≤ separate bs ∧ Solvent (pool bs) (separate bs - r)) ↔ r ≤ release bs := by
  rw [solvency]
  have := subadditive bs
  unfold release
  omega

/-! ## Exact information required by future issuers

The observable is the *minimum pooled reserve*. No position-level queries,
raw credit levels, or holder addresses are part of this observation.
A possible future issuer needs at most B units of additional initial cash.
This restriction does not limit its existing funded credits.
-/

/-- Maximum shortfall at t after a counterparty draws B there. -/
def boundary (B : Nat) (a : Book) (t : Nat) := a.due t + B - a.income t

def Equivalent (B : Nat) (a b : Book) : Prop :=
  ∀ c, required c ≤ B → required (merge a c) = required (merge b c)

/-- Transform the boundary directly through a future book. The budget B
is consumed in this query, so the output is its ordinary deficit. -/
theorem read_boundary (a c : Book) (B : Nat) (hc : required c ≤ B) (t : Nat) :
    deficit (merge a c) t = boundary B a t - (B + c.income t - c.due t) := by
  have ht := (cuts ..).mp hc t
  simp only [deficit, due_merge, income_merge, boundary]
  omega

theorem sufficient {a b : Book} {B : Nat} (same : boundary B a = boundary B b) :
    Equivalent B a b := by
  intro c hc
  have eq (t) : deficit (merge a c) t = deficit (merge b c) t := by
    rw [read_boundary a c B hc,read_boundary b c B hc,same]
  apply Nat.le_antisymm
  · apply (cuts ..).mpr
    intro t
    have := covers (merge b c) t
    specialize eq t
    unfold deficit at eq
    omega
  · apply (cuts ..).mpr
    intro t
    have := covers (merge a c) t
    specialize eq t
    unfold deficit at eq
    omega

/-- An issuer with C irrevocable units available now, a payout of C+B
at t, and C+B irrevocable units one tick later. Credits are distinct.
This family need not be economically cheap even for small B. -/
def probe (B C t : Nat) : Book :=
  ⟨[⟨t,C+B,0⟩], [⟨0,C,0⟩,⟨t+1,C+B,0⟩]⟩

theorem probe_budget (B C t : Nat) : required (probe B C t) = B := by
  simp [required, peak, deficit, Book.due, Book.income, through, probe, show ¬t+1 ≤ t by omega]

theorem probe_reads (a : Book) (B C t : Nat) (cover : required a ≤ C) :
    required (merge a (probe B C t)) = boundary B a t := by
  apply Nat.le_antisymm
  · apply (cuts ..).mpr
    intro u
    have hu := (cuts ..).mp cover u
    rw [due_merge,income_merge]
    change a.due u + ((if t ≤ u then C + B else 0) + 0) ≤
      boundary B a t + (a.income u + ((if 0 ≤ u then C else 0) +
        ((if t+1 ≤ u then C+B else 0) + 0)))
    rw [ite_eq_left (Nat.zero_le u)]
    by_cases same : t = u
    · subst u
      unfold boundary
      simp; omega
    · split <;> split <;> omega
  · have h := covers (merge a (probe B C t)) t
    rw [due_merge,income_merge] at h
    have hd : (probe B C t).due t = C+B := by simp [probe, Book.due,through]
    have hi : (probe B C t).income t = C := by simp [probe, Book.income,through, show ¬t+1 ≤ t by omega]
    rw [hd,hi] at h
    unfold boundary
    omega

/-- Coarsest exact deterministic label for all bounded future reserve
queries, in the sense of equality of indistinguishability classes. -/
theorem bounded_continuations (a b : Book) (B : Nat) :
    Equivalent B a b ↔ boundary B a = boundary B b := by
  refine ⟨?_,sufficient⟩
  intro h
  funext t
  let C := max (required a) (required b)
  have q := h (probe B C t) (by simp [probe_budget])
  rw [probe_reads a B C t (Nat.le_max_left ..),
      probe_reads b B C t (Nat.le_max_right ..)] at q
  exact q

theorem unbounded_continuations (a b : Book) :
    (∀ B, Equivalent B a b) ↔ ∀ t, a.due t + b.income t = b.due t + a.income t := by
  simp only [bounded_continuations]
  constructor
  · intro h t
    have eq := congrFun (h (a.income t + b.income t)) t
    unfold boundary at eq
    omega
  · intro h B
    funext t
    specialize h t
    unfold boundary
    omega

/-- Compile two already reduced profiles without opening either issuer
book. A and B are the declared upper bounds on each issuer's own need.
The output retains R units of headroom for further counterparties. -/
def combine (R A B : Nat) (left right : Nat → Nat) (t : Nat) :=
  left t + right t - (R + A + B)

theorem compose (a b : Book) (R A B : Nat) (ha : required a ≤ A) (hb : required b ≤ B) :
    boundary R (merge a b) = combine R A B (boundary (R+B) a) (boundary (R+A) b) := by
  funext t
  have x := (cuts ..).mp ha t
  have y := (cuts ..).mp hb t
  simp only [boundary, combine, due_merge, income_merge]
  omega

/-! ## When the counterparty must fund its probes

The previous separation argument may use arbitrarily large funded flows.
Now charge G for *all* dated credits. The maturity horizon need not be
bounded. B + G bounds the face value of all counterparty obligations.
-/

def Admissible (B G : Nat) (c : Book) : Prop :=
  required c ≤ B ∧ ∀ u, c.income u ≤ G

theorem gross_bound {B G : Nat} {c : Book} (h : Admissible B G c) (t : Nat) :
    c.due t ≤ B + G := by
  have := (cuts ..).mp h.1 t
  have := h.2 t
  omega

/-- The single demand matures at t. Credit k is available from the
start. The rest arrives one tick after the demand. -/
def funded (B G k t : Nat) : Book :=
  ⟨[⟨t,B+k,0⟩], [⟨0,k,0⟩, ⟨t+1,G-k,0⟩]⟩

theorem funded_admissible (B G k t : Nat) (limit : k ≤ G) :
    Admissible B G (funded B G k t) := by
  constructor
  · apply (cuts ..).mpr
    intro u
    simp only [Book.due, Book.income, funded, through]
    split <;> split <;> split <;> omega
  · intro u
    simp only [Book.income, funded, through]
    split <;> split <;> omega

/-- At any selected cut the probe replaces the future issuer's net draw
by B. At every other cut the increase is at most this same increment. -/
theorem dominates (b c : Book) {B G : Nat} (h : Admissible B G c) (t : Nat) :
    required (merge b (funded B G (c.income t) t)) ≤
      required (merge b c) + (B + c.income t - c.due t) := by
  apply (cuts ..).mpr
  intro u
  have upper := covers (merge b c) u
  rw [due_merge,income_merge] at upper
  have ht := (cuts ..).mp h.1 t
  have hg := h.2 t
  have hu := h.2 u
  rw [due_merge,income_merge]
  let k := c.income t
  have hd : (funded B G k t).due u = if t ≤ u then B+k else 0 := by
    simp [Book.due, funded, through]
  have hi : (funded B G k t).income u = k + (if t+1 ≤ u then G-k else 0) := by
    simp [Book.income, funded, through]
  rw [hd,hi]
  dsimp [k]
  by_cases late : t+1 ≤ u
  · have hm : c.due t ≤ c.due u := through_mono (by omega) _
    rw [ite_eq_left late,ite_eq_left (show t ≤ u by omega)]
    omega
  · have hm : c.income u ≤ c.income t := through_mono (by omega) _
    rw [ite_eq_right late]
    split
    · have : t = u := by omega
      subst u
      omega
    · omega

def FundedComparison (a b : Book) (B G : Nat) :=
  ∀ (t k : Nat), k ≤ G →
    required (merge a (funded B G k t)) ≤ required (merge b (funded B G k t))

/-- The three-flow family is complete even for directional refinement.
The first implication supplies the operational certificate. -/
theorem funded_order (a b : Book) (B G : Nat) :
    FundedComparison a b B G ↔
    ∀ c, Admissible B G c → required (merge a c) ≤ required (merge b c) := by
  constructor
  · intro cmp c hc
    apply (cuts ..).mpr
    intro t
    have hi := dominates b c hc t
    have mid := cmp t (c.income t) (hc.2 t)
    have lower := covers (merge a (funded B G (c.income t) t)) t
    have ht := (cuts ..).mp hc.1 t
    have hd : (funded B G (c.income t) t).due t = B + c.income t := by
      simp [Book.due,funded,through]
    have hg : (funded B G (c.income t) t).income t = c.income t := by
      simp [Book.income,funded,through,show ¬t+1 ≤ t by omega]
    rw [due_merge,income_merge,hd,hg] at lower
    rw [due_merge,income_merge]
    omega
  · intro h t k lim
    exact h _ (funded_admissible _ _ _ _ lim)

theorem funded_continuations (a b : Book) (B G : Nat) :
    (∀ c, Admissible B G c → required (merge a c) = required (merge b c)) ↔
    ∀ t k, k ≤ G → required (merge a (funded B G k t)) = required (merge b (funded B G k t)) := by
  constructor
  · intro h t k lim
    exact h _ (funded_admissible _ _ _ _ lim)
  · intro h c hc
    apply Nat.le_antisymm
    · exact (funded_order a b B G).mp (fun t k lim => Nat.le_of_eq (h t k lim)) c hc
    · exact (funded_order b a B G).mp (fun t k lim => Nat.le_of_eq (h t k lim).symm) c hc

/-! ## Independent redemption and the noon measurements -/

open RecoveryRights

/-- Cash for every tender path and capacity for an arbitrary first
redeemer. Assume each entry is a separately funded role with one
action budget. Additional actions require their own capacity. -/
def Service (b : Book) (cash : Nat) (ids : List Nat) (base cap : Funds)
    (surcharge : Nat) (ctx : Context) :=
  Solvent b cash ∧ NoonDelivery.independent ids base cap surcharge ctx

theorem service_exact (b : Book) (cash : Nat) (ids : List Nat) (base cap : Funds)
    (surcharge : Nat) (ctx : Context) :
    Service b cash ids base cap surcharge ctx ↔
      required b ≤ cash ∧ ∀ i ∈ ids, base i + surcharge ≤ cap i := by
  rw [Service,solvency,NoonDelivery.exact]

theorem release_and_serve (bs : List Book) (r : Nat) (ids : List Nat) (base cap : Funds)
    (surcharge : Nat) (ctx : Context) :
    (r ≤ separate bs ∧ Service (pool bs) (separate bs - r) ids base cap surcharge ctx) ↔
      r ≤ release bs ∧ ∀ i ∈ ids, base i + surcharge ≤ cap i := by
  rw [Service,← and_assoc,maximal,NoonDelivery.exact]

/-- Keep the whole per-wallet acceptance set when changing the backing.
For the same roster and jointly funded books this is equivalent to a
per-role comparison, even though the extra work is performed only once. -/
theorem preserve_all_budgets (old new : Book) (before after : Nat) (ids : List Nat)
    (a b : Funds) (da db : Nat) (ctx : Context)
    (ho : required old ≤ before) (hn : required new ≤ after) :
    (∀ cap, Service old before ids a cap da ctx → Service new after ids b cap db ctx) ↔
    ∀ i ∈ ids, b i + db ≤ a i + da := by
  simp only [service_exact,ho,hn,true_and]
  constructor
  · intro h
    exact h (fun i => a i + da) (fun _ _ => Nat.le_refl _)
  · intro h cap run i member
    exact Nat.le_trans (h i member) (run i member)

/-- X only. Dates 0,1,2 stand for right now, the earlier deadline, and
noon. The offer for 24 Y is deliberately absent until 6 X has actually
been supplied. A replacement credit remains funded elsewhere, so 4+6 X
is still ten. No claim of a six-unit aggregate capital gain follows. -/
def noon (credits : List Lot) : Book :=
  ⟨[⟨2,7,0⟩, ⟨2,2,1⟩, ⟨2,1,2⟩],credits⟩

def direct := noon []
def assigned := noon [⟨1,6,3⟩]
def extended := noon [⟨0,6,3⟩]

example (ctx : Context) :
    let payable b cash extra :=
      Service b cash [0,1,2] (fun _ => 48178) (fun _ => 55000) extra ctx
    payable direct 10 0 ∧ payable extended 4 0 ∧
      Solvent assigned 4 ∧ ¬payable assigned 4 (66056-48178) := by
  dsimp only
  simp only [service_exact,solvency]
  decide

/-- A pooled book can release six out of sixteen otherwise independent
cash units when a second issuer has a surplus before its own late payout.
Both dates and independent funding matter. -/
def secondIssuer : Book := ⟨[⟨4,12,3⟩],[⟨1,6,3⟩]⟩

/-- A relay between two deadlines. Issuer A needs 10 until time 2,
then a committed 6 arrives at time 3. Issuer B's 6 arrives at time 1
and B needs 12 at time 4. The twelve units of external credits are
held fixed across both schedules. -/
def firstIssuer : Book := noon [⟨3,6,4⟩]

example :
    separate [firstIssuer,secondIssuer] = 16 ∧
    required (pool [firstIssuer,secondIssuer]) = 10 ∧
    release [firstIssuer,secondIssuer] = 6 := by decide

/-- A deployment may authorize release of six only after distinguishing
a live, funded supplier from a still-optional one. The distinguishing
reply can come from a ledger if funding was recorded while both were
online. The claim is conditional on the authenticated observation model. -/
theorem funding_contact {Q R : Type} (read : Book → Q → R) (p : MeetingRights.Plan Q R)
    (fromSupplier : Q → Prop) (same : ∀ q, ¬fromSupplier q → read extended q = read direct q)
    (safe : ∀ w, MeetingRights.run read w p = true → Solvent w 4)
    (ok : MeetingRights.run read extended p = true) :
    ∃ q ∈ MeetingRights.asked read extended p, fromSupplier q := by
  apply MeetingRights.must_ask read (fun w => Solvent w 4) extended direct fromSupplier p safe ok _ same
  rw [solvency]
  decide

/-! ## Executable clearance decision

The caller supplies the authenticated books, charge model and capacity
bounds. Derive the recovery roster from the entire pool. This one-action
version uses a separate budget ID for every claim. Splitting again
requires a refreshed roster and allocations, or a uniform guarantee
for all future claimants. The arithmetic does not authenticate the
input books, check residual ownership or allocate the released balance.
-/

def roster (bs : List Book) := (pool bs).claims.map Lot.owner

def approve (bs : List Book) (r : Nat) (base cap : Funds) (extra : Nat) : Bool :=
  decide (roster bs).Nodup && decide (r ≤ release bs) &&
  (roster bs).all (fun i => decide (base i + extra ≤ cap i))

theorem approve_iff (bs : List Book) (r : Nat) (base cap : Funds) (extra : Nat)
    (ctx : Context) :
    approve bs r base cap extra = true ↔
      (roster bs).Nodup ∧ r ≤ separate bs ∧
        Service (pool bs) (separate bs - r) (roster bs) base cap extra ctx := by
  rw [release_and_serve]
  simp [approve, List.all_eq_true, and_assoc]

/-- Align the second issuer's payout with the first one's peak instead.
The second issuer's individual minimum is unchanged. -/
def simultaneous : Book := ⟨[⟨2,12,3⟩],[⟨1,6,3⟩]⟩

/-- A grant to release six units distinguishes two private maturity
profiles even when the individual reserve reports agree. The worked
staggered case assumes authority to pay those six now to the issuer
who would otherwise own the six-unit terminal residual. Its 4 and the
other issuer's 6 supply the new pool. The two prepaid credits still
count separately. The 55,000 limit uses the noon fixture as an input
for all four holders, not a measurement of this hypothetical merger. -/
example :
    let test := fun c => approve [firstIssuer,c] 6 (fun _ => 48178) (fun _ => 55000) 0
    required secondIssuer = required simultaneous ∧
    required (pool [firstIssuer,simultaneous]) = 16 ∧
    test secondIssuer = true ∧ test simultaneous = false ∧
    ∀ other, other = secondIssuer ∨ other = simultaneous →
      (test other = true ↔ other = secondIssuer) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro other (rfl | rfl) <;> decide

end Coordination.Reserve
