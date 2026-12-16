/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/EpochInclusion.lean

One epoch at one pinned predecessor. As in FinalityCut.Relay, use the old
authority table, authenticated signers and a fixed fault budget over the
whole epoch, including recovery. Count a slot once per phase. Signatures
bind the domain, venue, predecessor, epoch, phase and exact canonical bytes.
X is a complete encrypted request including its authorization and nonce.
A row carries a PREPARE certificate. A separate STORE receipt promises that
the validated row is durably in a member's journal before that member
freezes it. A receipt binds X independently of the PREPARE signer subset.

A close must bind a quorum of complete signed frozen journals. Require
agreement on the exact selected vector, including Byzantine variants,
before releasing any plaintext or ordering randomness. Missing or truncated
journals contribute no weight. Retrieval of all selected bytes and proofs
is a precondition to computing this batch. An unavailable agreed vector
stalls processing. Never silently replace it with a locally available set.
The network, signature checks, consensus and data retention are premises.

No clock synchrony. Times are event ranks in any linear extension of a
finite execution prefix. Use a sentinel beyond all queried cuts for a
member that has yet to freeze. Only local causal edges are assumed.
Signature times are ghost data, never trusted client timestamps.
-/
namespace EpochInclusion
set_option autoImplicit false

variable {V X : Type}

structure Committee (V : Type) where
  roster : List V
  distinct : roster.Nodup
  weight : V → Nat
  bad : V → Bool

def tally (weight : V → Nat) (vote : V → Bool) : List V → Nat
  | [] => 0
  | v :: vs => (if vote v then weight v else 0) + tally weight vote vs

def Committee.power (c : Committee V) (vote : V → Bool) :=
  tally c.weight vote c.roster

def Committee.total (c : Committee V) := c.power (fun _ => true)

def Committee.quorum (c : Committee V) (vote : V → Bool) : Bool :=
  decide (2 * c.total < 3 * c.power vote)

private theorem bound (w : V → Nat) (a b bad : V → Bool) (vs : List V)
    (h : ∀ v ∈ vs, a v → b v → bad v) :
    tally w a vs + tally w b vs ≤ tally w (fun _ => true) vs + tally w bad vs := by
  induction vs with
  | nil => simp [tally]
  | cons v vs ih =>
    specialize ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    specialize h v (by simp)
    cases ha : a v <;> cases hb : b v <;> cases hf : bad v <;>
      simp [tally, ha, hb, hf] at h ⊢ <;> omega

theorem intersect {c : Committee V} {a b : V → Bool}
    (faults : 3 * c.power c.bad < c.total)
    (qa : c.quorum a) (qb : c.quorum b) :
    ∃ v ∈ c.roster, c.bad v = false ∧ a v ∧ b v := by
  apply Classical.byContradiction
  intro miss
  have h : c.power a + c.power b ≤ c.total + c.power c.bad := by
    apply bound
    intro v hv av bv
    cases hvf : c.bad v with
    | true => rfl
    | false => exact False.elim (miss ⟨v, hv, hvf, av, bv⟩)
  simp only [Committee.quorum, decide_eq_true_eq] at qa qb
  omega

structure Row (V X : Type) where
  request : X
  prepared : V → Option Nat

/-- Selected journals only. STORE votes range over the entire execution,
including receipts whose aggregate was never published. -/
structure Epoch (V X : Type) where
  committee : Committee V
  check : X → Bool
  freeze : V → Nat
  stored : X → V → Option Nat
  journal : V → Option (List (Row V X))

variable (e : Epoch V X)

def eligible (row : Row V X) : Bool :=
  e.check row.request && e.committee.quorum (fun v => (row.prepared v).isSome)

def rows (v : V) := (e.journal v).getD []

def selected (v : V) : Bool := (e.journal v).isSome

def closed : Prop := e.committee.quorum (selected e)

def promised (x : X) : Prop :=
  e.committee.quorum (fun v => (e.stored x v).isSome)

/-- Successful check means canonical, authorized, bounded, valid against
the fixed predecessor and carrying the required encrypted payload and proof.
Any undecodable row fails this check or is skipped under authenticated
framing. An unparseable journal cannot count toward closure. -/
structure Discipline : Prop where
  faults : 3 * e.committee.power e.committee.bad < e.committee.total
  prepare : ∀ owner ∈ e.committee.roster, ∀ r ∈ rows e owner,
    ∀ v ∈ e.committee.roster, e.committee.bad v = false →
      ∀ t, r.prepared v = some t → t < e.freeze v
  store : ∀ v ∈ e.committee.roster, e.committee.bad v = false →
    ∀ x t, e.stored x v = some t → t < e.freeze v ∧
      (selected e v → ∃ r ∈ rows e v, eligible e r ∧ r.request = x)

variable [DecidableEq X]

/-- Validate before deduplicating. A bad copy cannot shadow a valid one.
The output represents a set. List order grants no trading priority. -/
def batch : List X :=
  (((e.committee.roster.flatMap (rows e)).filter (eligible e)).map Row.request).eraseDups

private theorem nodup (xs : List X) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup _⟩
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem batch_nodup : (batch e).Nodup := nodup _

theorem mem_batch {x : X} :
    x ∈ batch e ↔ ∃ v ∈ e.committee.roster, ∃ r ∈ rows e v,
      eligible e r ∧ r.request = x := by
  simp only [batch, List.mem_eraseDups, List.mem_map, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨r, ⟨⟨v, hv, hr⟩, ok⟩, eq⟩
    exact ⟨v, hv, r, hr, ok, eq⟩
  · rintro ⟨v, hv, r, hr, ok, eq⟩
    exact ⟨r, ⟨⟨v, hv, hr⟩, ok⟩, eq⟩

theorem checked {x : X} (member : x ∈ batch e) : e.check x := by
  obtain ⟨_, _, _, _, valid, rfl⟩ := (mem_batch e).mp member
  exact (Bool.and_eq_true_iff.mp valid).1

/-- No need to submit a client-held aggregate receipt to the closer. -/
theorem included (h : Discipline e) (close : closed e) {x : X}
    (receipt : promised e x) : x ∈ batch e := by
  obtain ⟨v, hv, good, vote, chosen⟩ := intersect h.faults receipt close
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp vote
  exact (mem_batch e).mpr ⟨v, hv, (h.store v hv good x t ht).2 chosen⟩

/-- Every quorum contains an honest signer of the PREPARE ticket who
signed before its own freeze. Taking q = selected e and using closed e
puts this local event in the causal past of closure, even if the only
selected journal containing the row came from a faulty member. -/
theorem prepared_in_quorum (h : Discipline e) {x : X} (member : x ∈ batch e)
    {q : V → Bool} (hq : e.committee.quorum q) :
    ∃ owner ∈ e.committee.roster, ∃ r ∈ rows e owner, r.request = x ∧
      ∃ v ∈ e.committee.roster, e.committee.bad v = false ∧ q v ∧
        ∃ t < e.freeze v, r.prepared v = some t := by
  obtain ⟨owner, ho, r, hr, valid, rfl⟩ := (mem_batch e).mp member
  obtain ⟨_, pre⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨v, hv, good, vote, chosen⟩ := intersect h.faults pre hq
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp vote
  exact ⟨owner, ho, r, hr, rfl, v, hv, good, chosen, t,
    h.prepare owner ho r hr v hv good t ht, ht⟩

/-- In any execution prefix where a quorum already froze, a batch member
must already have been prepared by at least one honest signer. -/
theorem prepared_before (h : Discipline e) {x : X} (member : x ∈ batch e)
    (cut : Nat) (frozen : e.committee.quorum (fun v => decide (e.freeze v ≤ cut))) :
    e.check x ∧ ∃ owner ∈ e.committee.roster, ∃ r ∈ rows e owner, r.request = x ∧
      ∃ v ∈ e.committee.roster, e.committee.bad v = false ∧
        ∃ t < cut, r.prepared v = some t := by
  obtain ⟨owner, ho, r, hr, eq, v, hv, good, early, t, lt, ht⟩ :=
    prepared_in_quorum e h member frozen
  exact ⟨checked e member, owner, ho, r, hr, eq, v, hv, good, t,
    Nat.lt_of_lt_of_le lt (of_decide_eq_true early), ht⟩

/-!
This does not order competing nonces, give a fill or prevent selective
publication of an already prepared but under-receipted order. A request
first reaching honest signers after a quorum froze needs another epoch.
So may a timely request lacking STORE weight. To obtain the guarantee
without Byzantine help, allow time and capacity for both rounds at an
online honest quorum before local freeze, including dissemination of
the PREPARE certificate. Closure further needs delivery of complete
journals, agreement and capacity to process their entire union. A cap
that truncates that union would invalidate the guarantee.
-/
namespace Four

def table : Committee Nat :=
  ⟨[0, 1, 2, 3], by decide, fun _ => 1, fun v => v == 1⟩

def ticket (x : Nat) : Row Nat Nat :=
  ⟨x, fun v => if v < 3 then some 1 else none⟩

-- Slot 1 lies about storage and sends a bad copy plus a malformed order.
-- Slot 0 really stored 7 but its journal need not be in the chosen quorum.
def run (third alternate : Bool) : Epoch Nat Nat where
  committee := table
  check x := x == 7
  freeze _ := 3
  stored x v := if x == 7 && (v < 2 || (third && v == 2)) then some 2 else none
  journal
    | 0 => if alternate then some [ticket 7] else none
    | 1 => some [⟨7, fun _ => none⟩, ticket 8]
    | 2 => some (if third then [ticket 7, ticket 7] else [])
    | _ => if alternate then none else some []

theorem disciplined (third alternate : Bool) : Discipline (run third alternate) where
  faults := by decide +revert
  prepare := by
    cases third <;> cases alternate <;>
      simp [rows, run, table, ticket] <;> grind
  store := by
    cases third <;> cases alternate <;>
      simp [selected, rows, run, table, eligible, ticket, Committee.quorum,
        Committee.total, Committee.power, tally] <;> grind

-- Two receipts. Both views close legally. One omits the request.
example :
    table.power (fun v => ((run false false).stored 7 v).isSome) = 2 ∧
    closed (run false false) ∧ closed (run false true) ∧
    batch (run false false) = [] ∧ batch (run false true) = [7] := by
  unfold closed
  decide

-- Three receipts. Even the view omitting slot 0 includes 7 exactly once.
example : promised (run true false) 7 ∧ closed (run true false) ∧
    batch (run true false) = [7] := by
  unfold promised closed
  decide

end Four
end EpochInclusion
