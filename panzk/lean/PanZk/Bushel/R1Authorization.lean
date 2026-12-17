import PanZk.Bushel.ResultCharge

/-!
# The private R1 buyer's group authorization

`paid_service/r1_group` uses the observation branch of the Bushel resume
rule. `AuthorizedCharge.take` requires a positive membrane debit and is
therefore the wrong operation here. The buyer authorizes one external
D12 increment after sealing 24 observations.

This models the projection of a successful commit and subsequent recovery
of *that same decision*. A restart need not replay the private rows. The
host must authenticate the mandate (request, prior image, next tick),
select one immutable image, restore the corresponding log and root, and
recheck live funding and terminal delivery. It must supply faithful
receipt views, a fresh VerifiedPayment from the sketch/decryption path,
authentic query and owner tags, writable cells and the native hash
functions. No injectivity, arithmetic correctness, cross-fork exclusion
or successful PayWord transfer follows from this file.
-/
namespace PanZk.Bushel.AgentContinuation.R1Authorization
set_option autoImplicit false

/-- X represents opaque identifiers and digests in the buyer's view.
D is the separate Bushel digest type. -/
structure Order (X : Type) where
  leaf : X
  worker : X
  pq : X
  capacity : Nat
  unitPrice : Nat

structure Query (X : Type) where
  leaf : X
  model : Nat
  seq : Nat
  queryRoot : X
  pq : X
  deriving DecidableEq

structure Receipt (X : Type) where
  query : Query X
  worker : X
  matrix : Nat
  rows : Nat
  fee : Nat
  yRoot : X
  bStarRoot : X
  digest : X

structure Payment (X : Type) where
  receiptDigest : X
  decrypted : X
  observedSlot : Nat

structure Row (X E : Type) where
  queryRoot : X
  evidence : E
  payment : Payment X

structure Host (D X E : Type) where
  genesis : D
  membrane : D
  viewReceipt : E → Receipt X
  attested : E → Bool
  workerSigned : E → Bool
  checkedPayment : Payment X → Bool
  formDigest : Form D (Query X) Unit → D
  response : X → X → Nat → D
  write : Query X → D → Nat × Nat → D → D
  seed : Order X → Nat → X
  mix : X → X → X → Nat → X

variable {D X E : Type} [DecidableEq D] [DecidableEq X]
  (H : Host D X E) (o : Order X)

/-- The primary reserves a fifth, unusable tick. A replacement starts at
local tick one but preserves the absolute matrix index. -/
def first (paid : Nat) : Nat :=
  ((if o.capacity = 5 then 0 else 4 - o.capacity) + paid) * 24

def query (paid i : Nat) (x : Row X E) : Query X :=
  ⟨o.leaf, 1, first o paid + i + 1, x.queryRoot, o.pq⟩

/-- Specialize the generic write to this turn's spec, as the native
result_leaf commits to both spec and output. No action is installed. -/
def world (q : Query X) : World D (Query X) E Unit Unit where
  formDigest := H.formDigest
  toolVerifies := fun s _ e => decide ((H.viewReceipt e).query = s) && H.attested e
  output := fun e =>
    let r := H.viewReceipt e
    H.response r.yRoot r.bStarRoot r.fee
  write := H.write q
  fillVerifies := fun _ _ _ => false
  invoke := fun _ _ _ _ => none

def form (q : Query X) (heap : D) (i : Nat) : Form D (Query X) Unit :=
  ⟨1, H.membrane, heap, q, (5, i), none, none, none⟩

structure State (D X : Type) where
  heap : D
  group : X
  spent : Nat
  deriving DecidableEq

def initial (paid : Nat) : State D X :=
  ⟨H.genesis, H.seed o (first o paid), 0⟩

/-- GroupEvidence.push and the buyer's private validation of the token. -/
def check (paid i : Nat) (x : Row X E) : Bool :=
  let r := H.viewReceipt x.evidence
  decide (r.worker = o.worker ∧ r.matrix = first o paid + i ∧ r.rows = 1 ∧
    r.fee = 0 ∧ r.digest = x.payment.receiptDigest) &&
    H.workerSigned x.evidence && H.checkedPayment x.payment

def observe (paid i : Nat) (s : State D X) (x : Row X E) : Option (Outcome D) :=
  let q := query o paid i x
  resume (world H q) (form H q s.heap i) x.evidence none 1

def run (paid i : Nat) (s : State D X) : List (Row X E) → Option (State D X)
  | [] => some s
  | x :: xs =>
    if check H o paid i x then do
      let out ← observe H o paid i s x
      let digest := H.mix s.group (H.viewReceipt x.evidence).digest
        x.payment.decrypted x.payment.observedSlot
      run paid (i+1) ⟨out.heap, digest, s.spent + out.debit⟩ xs
    else none

/-- Independent description of the two ordered commitments. The Bushel
cell receives the response digest. The buyer commits the decrypted result
and observation slot together with the payment's receipt identity. -/
def replay (paid i : Nat) (s : State D X) : List (Row X E) → State D X
  | [] => s
  | x :: xs =>
    let r := H.viewReceipt x.evidence
    let heap := H.write (query o paid i x) s.heap (5, i) (H.response r.yRoot r.bStarRoot 0)
    let digest := H.mix s.group x.payment.receiptDigest x.payment.decrypted x.payment.observedSlot
    replay paid (i+1) ⟨heap, digest, s.spent⟩ xs

def Bound (paid i : Nat) (x : Row X E) : Prop :=
  let r := H.viewReceipt x.evidence
  r.query = query o paid i x ∧ r.worker = o.worker ∧ r.matrix = first o paid + i ∧
  r.rows = 1 ∧ r.fee = 0 ∧ r.digest = x.payment.receiptDigest ∧
  H.attested x.evidence = true ∧ H.workerSigned x.evidence = true ∧
  H.checkedPayment x.payment = true

theorem observation_sound {paid i : Nat} {s : State D X} {x : Row X E} {out : Outcome D}
    (checked : check H o paid i x = true)
    (ok : observe H o paid i s x = some out) :
    Bound H o paid i x ∧ out.debit = 0 ∧ out.asset = none ∧ out.cMembrane = H.membrane ∧
    out.heap = H.write (query o paid i x) s.heap (5, i)
      (H.response (H.viewReceipt x.evidence).yRoot (H.viewReceipt x.evidence).bStarRoot 0) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨worker, matrix, rows, fee, same⟩, signed⟩, token⟩ := checked
  unfold observe at ok
  have tool := resume_tool_verified _ _ ok
  simp only [world, Bool.and_eq_true, decide_eq_true_eq, form] at tool
  obtain ⟨zero, asset⟩ := resume_no_action_moves_nothing _ _ ok
  obtain ⟨fixed, written⟩ := resume_boundary_determined _ _ ok
  refine ⟨⟨tool.1, worker, matrix, rows, fee, same, tool.2, signed, token⟩,
    zero, asset, fixed, ?_⟩
  simpa only [world, form, fee] using written

theorem run_sound {paid i : Nat} {s final : State D X} {xs : List (Row X E)}
    (ok : run H o paid i s xs = some final) :
    final = replay H o paid i s xs ∧ final.spent = s.spent ∧
      ∀ j x, xs[j]? = some x → Bound H o paid (i+j) x := by
  induction xs generalizing i s with
  | nil =>
    simp [run] at ok
    subst final
    simp [replay]
  | cons x xs ih =>
    cases hc : check H o paid i x with
    | false => simp [run, hc] at ok
    | true =>
      cases ha : observe H o paid i s x with
      | none => simp [run, hc, ha] at ok
      | some out =>
        simp [run, hc, ha] at ok
        obtain ⟨bound, zero, _, _, written⟩ := observation_sound H o hc ha
        have same := bound.2.2.2.2.2.1
        rw [zero, Nat.add_zero, written, same] at ok
        obtain ⟨roots, spent, more⟩ := ih ok
        refine ⟨roots, spent, ?_⟩
        intro j y atIndex
        cases j with
        | zero =>
          simp at atIndex
          subst y
          exact bound
        | succ j =>
          rw [show i + j.succ = (i+1) + j by omega]
          exact more j y (by simpa using atIndex)

structure Decision (D X : Type) where
  state : State D X
  delivery : Option X

structure Release (X : Type) where
  leaf : X
  tick : Nat
  increment : Nat

def expectedDelivery (paid : Nat) (terminal : X) : Option X :=
  if first o paid + 24 = 96 then some terminal else none

/-- The projection includes the private rows from commit and the
authenticated winner from recovery. `terminal` is the host's independently
checked delivery digest. `none` represents the nonterminal zero marker. -/
def authorize (paid tick : Nat) (xs : List (Row X E)) (winner : Decision D X)
    (terminal : X) : Option (Release X) :=
  match run H o paid 0 (initial H o paid) xs with
  | none => none
  | some s =>
    if (o.capacity = 5 ∨ (1 ≤ o.capacity ∧ o.capacity ≤ 3)) ∧
        o.unitPrice = 2 ∧ tick = paid + 1 ∧ first o paid < 96 ∧
        xs.length = 24 ∧ winner.state = s ∧
        winner.delivery = expectedDelivery o paid terminal
    then some ⟨o.leaf, tick, o.unitPrice⟩
    else none

/-- One increment at the fixed price, even though a cumulative voucher
names the whole prefix. The primary cannot use the spare fifth tick.
Every row is bound in absolute decode order and both commitments include
all 24 rows. The result store incurs no local charge. -/
theorem authorize_sound {paid tick : Nat} {xs : List (Row X E)}
    {winner : Decision D X} {terminal : X} {r : Release X}
    (ok : authorize H o paid tick xs winner terminal = some r) :
    r.leaf = o.leaf ∧ r.tick = paid + 1 ∧ r.tick ≤ o.capacity ∧ r.tick ≤ 4 ∧
    r.increment = 2 ∧ r.tick * o.unitPrice = paid * o.unitPrice + r.increment ∧
    first o paid + 24 ≤ 96 ∧ xs.length = 24 ∧
    (∀ j x, xs[j]? = some x → Bound H o paid j x) ∧
    winner.state = replay H o paid 0 (initial H o paid) xs ∧
    winner.state.spent = 0 ∧
    winner.delivery = (if first o paid + 24 = 96 then some terminal else none) := by
  unfold authorize at ok
  split at ok
  · contradiction
  · rename_i s ran
    split at ok
    · rename_i accepted
      obtain ⟨capacity, price, next, live, count, selected, delivery⟩ := accepted
      have limits : tick ≤ o.capacity ∧ tick ≤ 4 ∧ first o paid + 24 ≤ 96 := by
        unfold first at live ⊢
        by_cases primary : o.capacity = 5
        · rw [ite_eq_left primary] at live ⊢
          omega
        · rw [ite_eq_right primary] at live ⊢
          omega
      obtain ⟨roots, spent, ordered⟩ := run_sound H o ran
      cases Option.some.inj ok
      refine ⟨rfl, next, limits.1, limits.2.1, price, ?_, limits.2.2, count, ?_,
        selected.trans roots, (congrArg State.spent selected).trans spent, delivery⟩
      · change tick * o.unitPrice = paid * o.unitPrice + o.unitPrice
        rw [next, Nat.add_mul, Nat.one_mul]
      · simpa only [Nat.zero_add] using ordered
    · contradiction

/-- A later invocation on the advanced cursor cannot authorize this tick,
even with different evidence and a different selected image. -/
theorem no_repeat {paid tick : Nat} {xs : List (Row X E)}
    {winner : Decision D X} {terminal : X} {r : Release X}
    (ok : authorize H o paid tick xs winner terminal = some r)
    {later : Nat} (advanced : paid < later)
    (ys : List (Row X E)) (other : Decision D X) (answer : X) :
    authorize H o later r.tick ys other answer = none := by
  unfold authorize
  split
  · rfl
  · split
    · rename_i accepted
      have next := (authorize_sound H o ok).2.1
      have eq := accepted.2.2.1
      omega
    · rfl

/-- The obligations of Dreggference.R1Session.Policy.advance in the
schedule's coordinates, including a concrete row witness at each index. -/
theorem for_advance {paid tick base : Nat} {xs : List (Row X E)}
    {winner : Decision D X} {terminal : X} {r : Release X}
    (ok : authorize H o paid tick xs winner terminal = some r)
    (terms : o.capacity = if base = 0 then 5 else 4 - base) :
    base + (paid + 1) ≤ 4 ∧ first o paid = 24 * (base + (paid + 1) - 1) ∧
    (∀ i : Fin 24, ∃ x, xs[i.val]? = some x ∧ Bound H o paid i.val x) ∧
    (base + (paid + 1) = 4 → winner.delivery = some terminal) := by
  obtain ⟨_, next, fits, _, _, _, live, count, ordered, _, _, delivery⟩ :=
    authorize_sound H o ok
  have align : first o paid = 24 * (base + (paid + 1) - 1) := by
    unfold first
    split at terms <;> split <;> omega
  refine ⟨by omega, align, ?_, ?_⟩
  · intro i
    have inside : i.val < xs.length := by rw [count]; exact i.isLt
    exact ⟨xs[i.val], List.getElem?_eq_getElem inside,
      ordered _ _ (List.getElem?_eq_getElem inside)⟩
  · intro last
    rw [delivery, ite_eq_left (by omega)]

#assert_std_axioms observation_sound run_sound authorize_sound no_repeat for_advance

end PanZk.Bushel.AgentContinuation.R1Authorization
