import RecursiveContinuity

/-!
# Exact compression of the four-word increment relation

Run from the workshop root with a temporary import directory:

    d=$(mktemp -d)
    lean -j2 -o "$d/RecursiveContinuity.olean" docs/notes/RecursiveContinuity.lean
    LEAN_PATH="$d" lean -j2 docs/notes/CounterContinuity.lean

`counterStepSrc` in `panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean`
adds one to the first 64-bit word, traps on zero, and preserves the other
three words. This arithmetic admits a closed form. The exact endpoint test
below implies an actual run of the guarded word operation, and conversely.
The predecessor in `Unroll` is constructed from the boundary and count.

Evidence in this model is the public claim itself. A relying party fixes
the scope, mode, count and endpoints independently. This proves a property
of the counter relation. Execution of an emitted book, authentication of
its endpoints, PCS soundness, and knowledge of a prior cryptographic proof
are separate questions.
-/

namespace CounterContinuity
open RecursiveContinuity

abbrev Word := BitVec 64

structure State where
  x : Word
  tail : Word × Word × Word
  deriving DecidableEq

/-- The pins may include book identities, profile and policy. The caller
selects the limit as part of the same scope. DagPcd caps headroom at 32. -/
structure Scope (Pins : Type) where
  pins : Pins
  limit : Nat
  bounded : limit ≤ 2^32

variable {Pins : Type}

/-- The single transition, including the trap on a wrapping increment. -/
def Step (a c : State) : Prop :=
  c.x = a.x + 1#64 ∧ c.x ≠ 0#64 ∧ c.tail = a.tail

/-- Exact arithmetic specification. Since c.x is a word, this forces the
entire path to fit in the word range. -/
def Advances (n : Nat) (a c : State) : Prop :=
  c.x.toNat = a.x.toNat + n ∧ c.tail = a.tail

/-- One word addition, one unsigned comparison and equality of the tail.
The count bound comes from the scope check. -/
def WordCheck (n : Nat) (a c : State) : Prop :=
  c.x = a.x + BitVec.ofNat 64 n ∧ a.x < c.x ∧ c.tail = a.tail

theorem step_exact (a c : State) : Step a c ↔ Advances 1 a c := by
  have ha := a.x.isLt
  have hc := c.x.isLt
  unfold Step Advances
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_one (by decide),
      Ne, BitVec.toNat_eq, BitVec.toNat_zero]
  by_cases h : a.x.toNat + 1 < 2^64
  · rw [Nat.mod_eq_of_lt h]
    constructor
    · rintro ⟨eq, _, same⟩
      exact ⟨eq, same⟩
    · rintro ⟨eq, same⟩
      exact ⟨eq, by omega, same⟩
  · have e : a.x.toNat + 1 = 2^64 := by omega
    rw [e, Nat.mod_self]
    omega

theorem word_exact {n : Nat} (hn : n < 2^64) (a c : State) :
    WordCheck n a c ↔ 0 < n ∧ Advances n a c := by
  have ha := a.x.isLt
  have hc := c.x.isLt
  unfold WordCheck Advances
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      BitVec.lt_def]
  by_cases h : a.x.toNat + n < 2^64
  · rw [Nat.mod_eq_of_lt h]
    constructor
    · rintro ⟨eq, lt, same⟩
      exact ⟨by omega, eq, same⟩
    · rintro ⟨pos, eq, same⟩
      exact ⟨eq, by omega, same⟩
  · rw [Nat.mod_eq_sub_mod (by omega : a.x.toNat + n ≥ 2^64),
        Nat.mod_eq_of_lt (by omega : a.x.toNat + n - 2^64 < 2^64)]
    omega

theorem unique_endpoint {n : Nat} {a b c : State}
    (hb : Advances n a b) (hc : Advances n a c) : b = c := by
  have hx := BitVec.eq_of_toNat_eq (hb.1.trans hc.1.symm)
  have ht := hb.2.trans hc.2.symm
  cases b; cases c
  simp_all

theorem advances_compose {m n : Nat} {a b c : State}
    (ab : Advances m a b) (bc : Advances n b c) : Advances (m+n) a c := by
  exact ⟨by rw [bc.1, ab.1, Nat.add_assoc], bc.2.trans ab.2⟩

/-- Construct a cut at any intermediate prefix, even with no stored path. -/
def boundary (a : State) (m : Nat) : State :=
  ⟨BitVec.ofNat 64 (a.x.toNat + m), a.tail⟩

theorem split {m n : Nat} {a c : State} (ac : Advances (m+n) a c) :
    Advances m a (boundary a m) ∧ Advances n (boundary a m) c := by
  have hc := c.x.isLt
  have e := ac.1
  have bound : a.x.toNat + m < 2^64 := by omega
  have mid : (boundary a m).x.toNat = a.x.toNat + m := by
    simp [boundary, Nat.mod_eq_of_lt bound]
  exact ⟨⟨mid, rfl⟩, ⟨by rw [mid, e, Nat.add_assoc], ac.2⟩⟩

abbrev Public (Pins : Type) := Claim (Scope Pins) State

/-- Model the raw public statement after scope and endpoint authentication.
No history, witnesses or proof bytes are retained in Public. -/
def Accept (expected evidence : Public Pins) : Prop :=
  evidence = expected ∧ expected.mode = .sequential ∧
  fits expected.scope.limit expected.count ∧ WordCheck expected.count expected.first expected.last

def counter (Pins : Type) : Interface (Scope Pins) State Unit (Public Pins) where
  step _ := Step
  limit d := d.limit
  leaf _ a b _ := Step a b
  verify := Accept

theorem accept_exact {d : Scope Pins} {n : Nat} {a c : State} {r : Public Pins} :
    Accept (seqClaim d n a c) r ↔
      r = seqClaim d n a c ∧ fits d.limit n ∧ 0 < n ∧ Advances n a c := by
  change (r = seqClaim d n a c ∧ Mode.sequential = .sequential ∧
    fits d.limit n ∧ WordCheck n a c) ↔ _
  have bound (cap : fits d.limit n) : n < 2^64 := by
    have h := d.bounded
    unfold fits at cap
    omega
  constructor
  · rintro ⟨pin, _, cap, ok⟩
    exact ⟨pin, cap, (word_exact (bound cap) a c).mp ok⟩
  · rintro ⟨pin, cap, ok⟩
    exact ⟨pin, rfl, cap, (word_exact (bound cap) a c).mpr ok⟩

theorem localSound : LocalSound (counter Pins) where
  leafSound ok := ok
  openRoot := by
    intro d n a c r ok
    obtain ⟨_, cap, pos, ac⟩ := accept_exact.mp ok
    refine ⟨cap, ?_⟩
    match n with
    | 0 => omega
    | 1 => exact ⟨(), (step_exact a c).mpr ac⟩
    | k + 2 =>
      obtain ⟨ab, bc⟩ := split (m := k + 1) (n := 1) ac
      have small : fits d.limit (k+1) := by unfold fits at *; omega
      exact ⟨boundary a (k+1), seqClaim d (k+1) a (boundary a (k+1)), (),
        accept_exact.mpr ⟨rfl, small, by omega, ab⟩, (step_exact _ _).mpr bc⟩

def builder : Builder (counter Pins) where
  seed d a b _ := seqClaim d 1 a b
  append d n a _ c _ _ := seqClaim d (n+1) a c
  produceLeaf h := ⟨(), h⟩
  base cap h := accept_exact.mpr ⟨rfl, cap, by decide, (step_exact _ _).mp h⟩
  next := by
    intro d n a b c old l cap prev fresh
    have ab := (accept_exact.mp prev).2.2.2
    exact accept_exact.mpr ⟨rfl, cap, by omega, advances_compose ab ((step_exact _ _).mp fresh)⟩

/-- Direct verification has exactly the same truth value as opening one
layer with a predecessor of the same scope and one fresh transition. -/
theorem unroll_exact (d : Scope Pins) (n : Nat) (a c : State) :
    Accept (seqClaim d n a c) (seqClaim d n a c) ↔
      fits d.limit n ∧ Unroll (counter Pins) d a c n := by
  constructor
  · exact fun ok => (localSound (Pins := Pins)).openRoot ok
  · rintro ⟨cap, unroll⟩
    match n with
    | 0 => exact False.elim unroll
    | 1 =>
      obtain ⟨l, h⟩ := unroll
      exact (builder (Pins := Pins)).base cap h
    | k + 2 =>
      obtain ⟨b, old, l, prev, fresh⟩ := unroll
      exact (builder (Pins := Pins)).next cap prev fresh

/-- This instantiates both directions of the generic continuity theorem
without hypotheses about intermediate hosts or a supplied execution path. -/
theorem history_exact (d : Scope Pins) (n : Nat) (a c : State) :
    Accept (seqClaim d n a c) (seqClaim d n a c) ↔
      fits d.limit n ∧ Run Step n a c := by
  refine Iff.trans ?_ (exactClosure (counter Pins) localSound builder d n a c)
  constructor
  · exact fun ok => ⟨_, ok⟩
  · rintro ⟨r, ok⟩
    have eq := (accept_exact.mp ok).1
    subst r
    exact ok

end CounterContinuity

namespace CounterContinuity.Sheetpan
open RecursiveContinuity

abbrev Digest := BitVec 400

/-- Every receipt advances the unsigned 400-bit nullifier. The list
contains the received nullifiers. The floor precedes the first slot. -/
inductive Ascends : Digest → List Digest → Digest → Prop where
  | nil {a} : Ascends a [] a
  | cons {a b c rest} : a.toNat < b.toNat → Ascends b rest c → Ascends a (b :: rest) c

variable {a b c : Digest} {xs ys : List Digest}

theorem Ascends.join (ab : Ascends a xs b) (bc : Ascends b ys c) :
    Ascends a (xs ++ ys) c := by
  induction ab with
  | nil => exact bc
  | cons lt _ ih => exact .cons lt (ih bc)

theorem Ascends.lower (walk : Ascends a xs c) :
    a.toNat + xs.length ≤ c.toNat := by
  induction walk with
  | nil => simp
  | cons lt _ ih => rw [List.length_cons]; omega

/-- If the final ordinal saturates the lower bound, every slot has unit
gap. The index into xs is zero-based. -/
theorem Ascends.saturated (walk : Ascends a xs c)
    (tight : c.toNat = a.toNat + xs.length) :
    ∀ i (hi : i < xs.length), xs[i].toNat = a.toNat + (i+1) := by
  induction walk with
  | nil => simp
  | cons lt rest ih =>
    have lo := rest.lower
    rw [List.length_cons] at tight
    have tail := ih (by omega)
    intro i hi
    cases i with
    | zero => rw [List.getElem_cons_zero]; omega
    | succ i =>
      rw [List.length_cons] at hi
      rw [List.getElem_cons_succ, tail]
      omega

/-- The packed representation uses low limb for ordinal, followed by the
four initial words, then 80 zero bits, in little-endian order. -/
def top (s : State) : Nat :=
  s.x.toNat + 2^64 * (s.tail.1.toNat + 2^64 * (s.tail.2.1.toNat + 2^64 * s.tail.2.2.toNat))

def packed (s : State) (i : Nat) : Digest :=
  BitVec.ofNat 400 (i + 2^64 * top s)

theorem packed_exact (s : State) {i : Nat} (hi : i < 2^64) :
    (packed s i).toNat = i + 2^64 * top s := by
  have h0 := s.x.isLt
  have h1 := s.tail.1.isLt
  have h2 := s.tail.2.1.isLt
  have h3 := s.tail.2.2.isLt
  rw [packed, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold top
  omega

def limb (t : Nat) : Word := BitVec.ofNat 64 t

def initial (d : Digest) : State :=
  let a := d.toNat / 2^64
  let b := a / 2^64
  let c := b / 2^64
  ⟨limb a, limb b, limb c, limb (c / 2^64)⟩

def ordinal (d : Digest) : Nat := d.toNat % 2^64

private theorem limb_pair (x : Word) (y : Nat) :
    limb (x.toNat + 2^64 * y) = x := by
  rw [BitVec.toNat_eq, limb, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private theorem upper_pair (x : Word) (y : Nat) :
    (x.toNat + 2^64 * y) / 2^64 = y := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem unpack (s : State) {i : Nat} (hi : i < 2^64) :
    initial (packed s i) = s ∧ ordinal (packed s i) = i := by
  unfold initial ordinal
  rw [packed_exact s hi, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hi,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  simp only [top, limb_pair, upper_pair, and_true]
  have last : limb s.tail.2.2.toNat = s.tail.2.2 := by
    rw [BitVec.toNat_eq, limb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.tail.2.2.isLt]
  rw [last]

/-- We expose the state at each complete block. Word overflow must be
excluded independently by the endpoint check. -/
def project (d : Digest) : State := boundary (initial d) (ordinal d / 64)

structure Trajectory (s : State) (n : Nat) (slots : List Digest) : Prop where
  positive : 0 < n
  cap : n ≤ 2^20
  size : slots.length = 64*n
  asc : Ascends (packed s 0) slots (packed s (64*n))

variable {s t : State} {n : Nat} {slots : List Digest}

theorem Trajectory.at_slot (tr : Trajectory s n slots) (k : Nat) (hk : k ≤ 64*n) :
    (packed s 0 :: slots)[k]'(by rw [List.length_cons, tr.size]; omega) = packed s k := by
  cases k with
  | zero => rfl
  | succ k =>
    have cap := tr.cap
    have tight : (packed s (64*n)).toNat = (packed s 0).toNat + slots.length := by
      rw [tr.size, packed_exact s (by omega : 64*n < 2^64), packed_exact s (by decide : 0 < 2^64)]
      omega
    rw [List.getElem_cons_succ, BitVec.toNat_eq, tr.asc.saturated tight,
        packed_exact s (by decide : 0 < 2^64), packed_exact s (by omega : k+1 < 2^64)]
    omega

theorem Trajectory.at_block (tr : Trajectory s n slots) (safe : s.x.toNat + n < 2^64)
    (i : Nat) (hi : i ≤ n) :
    let d := (packed s 0 :: slots)[64*i]'(by rw [List.length_cons, tr.size]; omega)
    initial d = s ∧ ordinal d = 64*i ∧ Advances i s (project d) := by
  have cap := tr.cap
  obtain ⟨ini, ord⟩ := unpack s (by omega : 64*i < 2^64)
  dsimp only
  rw [tr.at_slot _ (by omega)]
  refine ⟨ini, ord, ?_⟩
  unfold project
  rw [ini, ord, Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨by simp [boundary, Nat.mod_eq_of_lt (by omega : s.x.toNat + i < 2^64)], rfl⟩

/-- Checked host addition fixes the public endpoint. The extracted list
forces the same endpoint and every intermediate block boundary. The
two-units-per-step cap in RecursiveContinuity is just an accounting
conversion here. The cryptographic budget of Sheetpan is a separate issue. -/
theorem Trajectory.history (tr : Trajectory s n slots) (safe : s.x.toNat + n < 2^64)
    (endpin : project (packed s (64*n)) = t) :
    Run Step n s t := by
  have cap := tr.cap
  have final := (tr.at_block safe n (Nat.le_refl n)).2.2
  rw [tr.at_slot _ (Nat.le_refl _), endpin] at final
  let d : Scope Unit := ⟨(), 2 * 2^20, by decide⟩
  have fits' : fits d.limit n := Nat.mul_le_mul_left 2 cap
  exact ((history_exact d n s t).mp
    (accept_exact.mpr ⟨rfl, fits', tr.positive, final⟩)).2

end CounterContinuity.Sheetpan
