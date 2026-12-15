import PanZk.Authmesh.PrefixParity

/-!
# A fixed-denomination payment from an authenticated prefix

The ledger contains commitments, including spent entries, in immutable order.
A public cohort exposes up to 64 consecutive entries starting at an aligned
64-bit index. The spender selects a row privately. Only the six low index
bits are selected. Each of the 384 commitment bits uses the same selector.

These theorems start at the Boolean equations and an authenticated public
snapshot. They do not implement authentication, prove the Rust lowering,
or instantiate a hash. Commitment and nullifier functions below are fixed for
one scope and denomination, with separate domains. The nullifier includes the
absolute position and excludes the mutable prefix length.
-/

namespace PanZk.Authmesh.CohortPayment

open PrefixParity

abbrev Commitment := Fin 384 → Bool
abbrev Table := List Commitment

/-- A public column is always 64 bits, including padding. -/
def column (f : Nat → Bool) : List Bool := (List.range 64).map f

/-- The padded commitment rows are zero. Occupancy has a separate equation
so the all-zero commitment is not reserved. -/
def bitAt (rows : Table) (b : Fin 384) (i : Nat) : Bool :=
  (rows[i]?.getD (fun _ => false)) b

/-- Boolean equations on a candidate opening. `slot` is a private six-bit word. -/
structure Selects (rows : Table) (es : List Bool) (slot : Fin 64) (c : Commitment) : Prop where
  width : es.length = 64
  parity : checks false es
  occupied : dot es (column fun i => rows[i]?.isSome) = true
  index : ∀ j : Fin 6, dot es (column fun i => i.testBit j.val) = slot.val.testBit j.val
  bits : ∀ b, dot es (column (bitAt rows b)) = c b

private theorem projects {es : List Bool} (h : checks false es) (len : es.length = 64) :
    ∃ i : Fin 64, ∀ f : Nat → Bool, dot es (column f) = f i.val := by
  obtain ⟨i, hi, all⟩ := selects_row h
  have lt : i < 64 := len ▸ (List.getElem?_eq_some_iff.mp hi).choose
  refine ⟨⟨i, lt⟩, fun f => ?_⟩
  have col := all (column f) (by simp [column, len])
  simpa [column, List.getElem?_map, List.getElem?_range lt] using col.symm

/-- Six low bits suffice because the selected row and the witness are both in range. -/
private theorem low_eq {i j : Fin 64}
    (h : ∀ b : Fin 6, i.val.testBit b = j.val.testBit b) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 6
  · exact h ⟨k, hk⟩
  · have hpow : 64 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt hpow)]

variable {rows ledger : Table} {es : List Bool} {slot : Fin 64} {c : Commitment}

theorem Selects.projects_slot (s : Selects rows es slot c) :
    ∀ f : Nat → Bool, dot es (column f) = f slot.val := by
  obtain ⟨i, hi⟩ := projects s.parity s.width
  have eq : i = slot := low_eq fun b => (hi (fun x => x.testBit b.val)).symm.trans (s.index b)
  exact eq ▸ hi

/-- The selected index is occupied and its full commitment equals the claimed one. -/
theorem Selects.member (s : Selects rows es slot c) : rows[slot.val]? = some c := by
  have occ := s.occupied
  rw [s.projects_slot] at occ
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp occ
  have eq : v = c := by
    funext b
    have hb := s.bits b
    rw [s.projects_slot] at hb
    simpa [bitAt, hv] using hb
  exact eq ▸ hv

/-- A concrete 64-bit witness for an occupied row. -/
def selector (i : Fin 64) : List Bool :=
  List.replicate i.val false ++ (true :: List.replicate (63 - i.val) false)

private theorem selector_dot (i : Fin 64) (f : Nat → Bool) :
    dot (selector i) (column f) = f i.val := by
  have zero (n : Nat) (cs : List Bool) : dot (List.replicate n false) cs = false := by
    induction n generalizing cs with
    | zero => rfl
    | succ n ih => cases cs <;> simp [List.replicate_succ, dot, ih]
  have project (n : Nat) (cs : List Bool) (v : Bool) (hv : cs[n]? = some v) :
      dot (List.replicate n false ++ (true :: List.replicate (63 - i.val) false)) cs = v := by
    induction n generalizing cs with
    | zero =>
      cases cs with
      | nil => simp at hv
      | cons c cs => simp at hv; simp [dot, zero, hv]
    | succ n ih =>
      cases cs with
      | nil => simp at hv
      | cons c cs =>
        simp only [List.getElem?_cons_succ] at hv
        simp [List.replicate_succ, dot, ih cs hv]
  exact project i.val (column f) (f i.val)
    (by rw [column, List.getElem?_map, List.getElem?_range i.isLt]; rfl)

/-- Exact membership, including partially filled groups. There is no minimum
number of funded neighbors required for a witness. -/
theorem selectable_iff :
    (∃ bits, Selects rows bits slot c) ↔ rows[slot.val]? = some c := by
  constructor
  · rintro ⟨_, h⟩
    exact h.member
  · intro h
    refine ⟨selector slot, ?_, ?_, ?_, fun j => ?_, fun b => ?_⟩
    · simp [selector]
      omega
    · simp [one_hot_iff, selector, List.count_replicate]
    · simp [selector_dot, h]
    · exact selector_dot slot _
    · simp [selector_dot, bitAt, h]

private theorem append_keeps {i : Nat} (h : rows[i]? = some c) (tail : Table) :
    (rows ++ tail)[i]? = some c := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

/-- An old selector still opens the same commitment and index as the group grows.
The transcript may need to be reproved against the new public columns. -/
theorem Selects.extend (s : Selects rows es slot c) (tail : Table) :
    Selects (rows ++ tail) es slot c := by
  have kept := append_keeps s.member tail
  refine ⟨s.width, s.parity, ?_, s.index, fun b => ?_⟩
  · rw [s.projects_slot]
    simp [kept]
  · rw [s.projects_slot]
    simp [bitAt, kept]

/-- Assumption discharged by a verifier accepting an authentic historical prefix
of this same ledger. This specifies the content of an authentic snapshot.
Publication or on-chain availability is a separate requirement. -/
structure Authenticated (ledger : Table) (first : Nat) (rows : Table) : Prop where
  aligned : first % 64 = 0
  fits : first + 64 ≤ 2^64
  size : rows.length ≤ 64
  registered : rows <+: ledger.drop first

variable {first : Nat}

theorem Authenticated.member (a : Authenticated ledger first rows)
    (s : Selects rows es slot c) :
    ledger[first + slot.val]? = some c ∧ first + slot.val < 2^64 := by
  obtain ⟨tail, htail⟩ := a.registered
  constructor
  · rw [← List.getElem?_drop, ← htail]
    exact append_keeps s.member tail
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left slot.isLt first) a.fits

/-- The public aligned high bits and private low bits compose the ledger index
without a carry into the high bits. -/
theorem Authenticated.absolute (a : Authenticated ledger first rows) (i : Fin 64) :
    first ||| i.val = first + i.val := by
  have aligned := a.aligned
  have eq : first = 2^6 * (first / 64) := by omega
  have lt : i.val < 2^6 := i.isLt
  conv => lhs; lhs; rw [eq]
  conv => rhs; lhs; rw [eq]
  exact (Nat.two_pow_add_eq_or_of_lt lt (first / 64)).symm

theorem Authenticated.extend (a : Authenticated ledger first rows) (tail : Table) :
    Authenticated (ledger ++ tail) first rows := by
  refine ⟨a.aligned, a.fits, a.size, ?_⟩
  rw [List.drop_append]
  exact a.registered.trans (List.prefix_append _ _)

variable {Secret Tag : Type}

/-- Witness relation for a live input and room for a single replacement note.
The state update consumes the nullifier and appends one output atomically.
The transaction proof must also bind that particular output. -/
structure Spend (commit : Secret → Commitment) (nullifier : Secret → Nat → Tag)
    (ledger : Table) (spent : List Tag) (key : Secret) (pos : Nat) : Prop where
  opens : ∃ first rows es slot, Authenticated ledger first rows ∧
    Selects rows es slot (commit key) ∧ pos = first ||| slot.val
  fresh : nullifier key pos ∉ spent
  room : ledger.length < 2^64

variable {commit : Secret → Commitment} {nullifier : Secret → Nat → Tag}
    {spent : List Tag} {key key' : Secret} {pos pos' : Nat}

theorem Spend.funded (h : Spend commit nullifier ledger spent key pos) :
    ledger[pos]? = some (commit key) ∧ pos < 2^64 := by
  obtain ⟨start, xs, bits, i, a, s, rfl⟩ := h.opens
  rw [a.absolute]
  exact a.member s

/-- If the latest prefix is available, a funded position with a fresh tag and
room for its replacement admits a witness. This includes a group of one.
The converse uses the registered prefix even if it is historical. -/
theorem spend_iff :
    Spend commit nullifier ledger spent key pos ↔
      ledger[pos]? = some (commit key) ∧ nullifier key pos ∉ spent ∧ ledger.length < 2^64 := by
  constructor
  · intro h
    exact ⟨h.funded.1, h.fresh, h.room⟩
  · rintro ⟨funded, fresh, room⟩
    let start := 64 * (pos / 64)
    let i : Fin 64 := ⟨pos % 64, by omega⟩
    let xs := (ledger.drop start).take 64
    have lt := (List.getElem?_eq_some_iff.mp funded).choose
    have eq : start + i.val = pos := by
      rw [Nat.add_comm]
      exact Nat.mod_add_div pos 64
    have a : Authenticated ledger start xs :=
      ⟨by unfold start; omega, by unfold start; omega,
        List.length_take_le _ _, List.take_prefix _ _⟩
    have row : xs[i.val]? = some (commit key) := by
      unfold xs
      rw [List.getElem?_take_of_lt i.isLt, List.getElem?_drop, eq, funded]
    obtain ⟨bits, s⟩ := selectable_iff.mpr row
    exact ⟨⟨start, xs, bits, i, a, s, eq.symm.trans (a.absolute i).symm⟩, fresh, room⟩

/-- A debit at an already consumed position, even with a different selector
or a later published prefix, exhibits *two distinct openings* of one commitment.
The spent set must retain the original tag. No hash injectivity axiom is used. -/
theorem Spend.replay_gives_collision
    (h : Spend commit nullifier ledger spent key pos)
    {tail : Table} {later : List Tag} (retained : nullifier key pos ∈ later)
    (h' : Spend commit nullifier (ledger ++ tail) later key' pos) :
    key ≠ key' ∧ commit key = commit key' := by
  constructor
  · intro eq
    exact h'.fresh (eq ▸ retained)
  · exact Option.some.inj ((append_keeps h.funded.1 tail).symm.trans h'.funded.1)

/-- Even if commitments and secrets coincide, a second position remains
spendable after the first debit provided their nullifiers differ and room
remains. This is conditional on tag separation for the actual pair. -/
theorem Spend.other_survives
    (h : Spend commit nullifier ledger spent key pos)
    (h' : Spend commit nullifier ledger spent key' pos')
    (sep : nullifier key' pos' ≠ nullifier key pos)
    (space : ledger.length + 1 < 2^64) (output : Commitment) :
    let after := ledger ++ [output]
    let debits := nullifier key pos :: spent
    (∀ k, Spend commit nullifier after debits k pos → key ≠ k ∧ commit key = commit k) ∧
    Spend commit nullifier after debits key' pos' := by
  refine ⟨fun _ again => h.replay_gives_collision (List.mem_cons_self ..) again, ?_⟩
  obtain ⟨start, xs, bits, i, a, s, eq⟩ := h'.opens
  exact ⟨⟨start, xs, bits, i, a.extend _, s, eq⟩,
    by simp [sep, h'.fresh], by simpa using space⟩

/-- Conservation counts issued slots minus distinct debits for a single
denomination. This excludes external deposits, exits, fees and asset conversion. -/
theorem Spend.conserves (h : Spend commit nullifier ledger spent key pos)
    (unique : spent.Nodup) (bounded : spent.length ≤ ledger.length) (output : Commitment) :
    let after := ledger ++ [output]
    let debits := nullifier key pos :: spent
    debits.Nodup ∧ debits.length ≤ after.length ∧ after.length ≤ 2^64 ∧
      after.length - debits.length = ledger.length - spent.length := by
  have room := h.room
  simp only [List.length_append, List.length_cons, List.length_nil, List.nodup_cons]
  exact ⟨⟨h.fresh, unique⟩, by omega, by omega, by omega⟩

end PanZk.Authmesh.CohortPayment
