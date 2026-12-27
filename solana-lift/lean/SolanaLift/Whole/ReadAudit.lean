-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.InstalledRoots
import SolanaLift.LastProof.GenLogic

/-!
# Defined reads in the last proof

Execute the emitted operations without any proof bytes or field arithmetic.
A bit records a known 24-byte heap element or an 8-byte query point. A
write invalidates both kinds of overlapping entry. The input can have
unaligned elements, so keep its canonicalized spans separately. Bound
the sibling cursor even when no multiproof opens.
-/

namespace SolanaLift.LastProof.ReadAudit

open SolanaLift.Asm Dsig.LastProof.Ext

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

def origin : Nat := heap + 128

def fits (d n : Nat) : Bool :=
  decide (origin ≤ d ∧ (d - origin) % 24 = 0 ∧ d + n ≤ input)

def span (start count : Nat) : Nat := ((1 <<< count) - 1) <<< start

def remove (bits start count : Nat) : Nat :=
  bits ^^^ (bits &&& span start count)

structure Marks where
  elements : Nat := 0
  points : Nat := 0
  ranges : List (Nat × Nat) := []
  lo : Nat := 0
  hi : Nat := 2 ^ 64

def inside (a : Nat) (r : Nat × Nat) : Bool :=
  decide (r.1 ≤ a ∧ a < r.1 + 24 * r.2 ∧ (a - r.1) % 24 = 0)

def Marks.has (s : Marks) (a : Nat) : Bool :=
  if input ≤ a then s.ranges.any (inside a)
  else decide (origin ≤ a ∧ (a - origin) % 24 = 0) && s.elements.testBit ((a - origin) / 24)

def Marks.word (s : Marks) (a : Nat) : Bool :=
  decide (origin ≤ a ∧ (a - origin) % 8 = 0) && s.points.testBit ((a - origin) / 8)

def Marks.erase (s : Marks) (d n : Nat) : Marks :=
  { s with
    elements := remove s.elements ((d - origin) / 24) ((n + 23) / 24)
    points := remove s.points ((d - origin) / 8) ((n + 7) / 8) }

def Marks.put (s : Marks) (d count : Nat) : Marks :=
  let t := s.erase d (24 * count)
  { t with elements := t.elements ||| span ((d - origin) / 24) count }

def Marks.putWords (s : Marks) (d count : Nat) : Marks :=
  let t := s.erase d (8 * count)
  { t with points := t.points ||| span ((d - origin) / 8) count }

def Marks.query (s : Marks) (p : Plan) (i : Nat) (w : Places) (second : Option Second) : Marks :=
  let r := p.rounds[i]!
  let t := { s with hi := s.hi + 32 * (r.m * r.t + p.fixed.m * r.t) }
  let u := (t.erase w.drawn (8 * r.t)).erase w.nodes (40 * (r.t + 1))
  let v := match second with
    | some f => u.erase f.nodes (40 * (r.t + 1))
    | none => u
  (v.put w.values r.t).putWords w.points r.t

def write (p : Plan) (s : Marks) : Step → Marks
  | .op _ d .. | .round _ _ d .. | .word d .. | .number d .. | .copy d ..
  | .challenge d | .dot d .. | .eqPowers d .. => s.put d 1
  | .shift _ d .. => (s.put d 1).put (d + 24) 1
  | .eqTable d _ n | .monomials d _ n => s.put d (2 ^ n)
  | .canon a n => { s with ranges := (a, n) :: s.ranges }
  | .setPool v => { s with lo := v, hi := v }
  | .queries _ i _ _ _ w second => s.query p i w second
  | _ => s

def every (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

def rooms (n : Nat) (w : Places) (second : Option Second) : List (Nat × Nat) :=
  [(w.values, 24 * n), (w.points, 8 * n), (w.drawn, 8 * n), (w.nodes, 40 * (n + 1))] ++
    match second with | some f => [(f.nodes, 40 * (n + 1))] | none => []

def queryCheck (p : Plan) (s : Marks) (i cap at_ final : Nat) (w : Places)
    (second : Option Second) : Bool :=
  let r := p.rounds[i]!
  let mine := rooms r.t w second
  decide (1 ≤ r.t ∧ r.t < 255 ∧ 1 ≤ r.D ∧ r.D ≤ 27 ∧
    mine.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1)) &&
  (mine.all fun x => fits x.1 x.2) &&
  (every (2 ^ r.k) fun b =>
    let a := w.table + 24 * b
    s.has a && mine.all fun x => decide (SepN a x.1 ∧ (a + 24 ≤ x.1 ∨ x.1 + x.2 ≤ a))) &&
  (decide (i + 1 ≠ p.rounds.length) || every (2 ^ p.fin) fun j =>
    let a := final + 24 * j
    s.has a && mine.all fun x => decide (a + 24 ≤ x.1 ∨ x.1 + x.2 ≤ a)) &&
  decide (input ≤ at_ ∧ input ≤ cap ∧ input ≤ s.lo ∧ at_ + 2 ^ 40 ≤ 2 ^ 63 ∧
    cap + 2 ^ 40 ≤ 2 ^ 63 ∧ s.hi + 2 ^ 40 ≤ 2 ^ 63) &&
  (match second with
   | some f => decide (f.cap + 32 * 2 ^ p.fixed.cap ≤ 0x200000000 ∧
                       i = 0 ∧ p.fixed.cap + p.fixed.m ≤ r.D)
   | none => true) &&
  decide (r.k ≤ 26 ∧ r.cap + r.m ≤ r.D ∧ (i = 0 → r.k = 6) ∧
    (i + 1 = p.rounds.length → 2 ≤ 2 ^ p.fin ∧ 2 ^ p.fin < 2 ^ 31))

def check (E : Env) (s : Marks) : Step → Bool
  | .op o d a b => fits d 24 && s.has a && s.has b && (decide (o ≠ .mulAdd) || s.has d) &&
      decide ((a = d ∨ SepN a d) ∧ (((o = .add ∨ o = .sub) ∧ b = d) ∨ SepN b d))
  | .round _ deg d cs z => fits d 24 && s.has d && s.has z &&
      decide (2 ≤ deg ∧ 24 * deg < 2 ^ 31 ∧ z ≠ d ∧ SepN z d) &&
      every deg fun j =>
        let a := cs + 24 * j
        s.has a && decide (SepN a d ∧ (a = z ∨ SepN a z))
  | .word d a powers => fits d 24 && decide (input ≤ a ∧ a + 8 ≤ 2 ^ 64) &&
      every 64 fun j => s.has (powers + 24 * j)
  | .number d v => fits d 24 && decide (v < prime)
  | .copy d a => fits d 24 && s.has a && decide (a = d ∨ SepN a d)
  | .same a b => s.has a && s.has b
  | .take a len => decide (input ≤ a ∧ a + len ≤ 2 ^ 64 ∧ len < 2 ^ 32)
  | .canon a count => decide (input ≤ a ∧ 1 ≤ count ∧ count < 2 ^ 32 ∧ a + 24 * count ≤ 2 ^ 64)
  | .challenge d => fits d 24
  | .eqTable t x count | .monomials t x count =>
      fits t (24 * 2 ^ count) && decide (1 ≤ count ∧ count < 32 ∧ (t + 24 * 2 ^ count ≤ x ∨ x + 24 * count ≤ t)) &&
      every count fun j => s.has (x + 24 * j)
  | .dot d a b count => fits d 24 && decide (1 ≤ count ∧ count < 2 ^ 31) &&
      every count fun j => s.has (a + 24 * j) && s.has (b + 24 * j) &&
        decide (SepN d (a + 24 * j) ∧ SepN d (b + 24 * j))
  | .shift _ d t amount count => fits d 48 && decide (1 ≤ count ∧ count < 64 ∧ amount < 2 ^ 31) &&
      s.has d && s.has (d + 24) && every (3 * count) fun j =>
        s.has (t + 24 * j) && decide (SepN d (t + 24 * j) ∧ SepN (d + 24) (t + 24 * j))
  | .eqPowers d a rem xb cubes => fits d 24 && s.word a &&
      decide (rem < 2 ^ 31 ∧ cubes + 192 ≤ E.ends ∧ (E.ends - cubes) % 192 = 0 ∧ E.ends < 2 ^ 63) &&
      (every (2 * rem) fun j => s.has (xb + 24 * j) && decide (SepN d (xb + 24 * j))) &&
      every (8 * ((E.ends - cubes) / 192)) fun j =>
        s.has (cubes + 24 * j) && decide (SepN d (cubes + 24 * j))
  | .setPool v => decide (v < 2 ^ 64)
  | .name ws => decide (ws.length = 4)
  | .grind g => decide (g < 64)
  | .queries _ i cap at_ final w second => queryCheck E.p s i cap at_ final w second
  | .part .. => false
  | .next | .poolEnd | .mark => true

def audit (E : Env) : Marks → List Step → Bool
  | _, [] => true
  | s, op :: ops => check E s op && audit E (write E.p s op) ops


private theorem span_bit {a n i : Nat} :
    (span a n).testBit i = true ↔ a ≤ i ∧ i < a + n := by
  simp only [span, Nat.one_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem remove_bit {m a n i : Nat} (h : (remove m a n).testBit i = true) :
    m.testBit i = true ∧ (i < a ∨ a + n ≤ i) := by
  rw [remove, Nat.testBit_xor, Nat.testBit_and] at h
  cases e : m.testBit i <;> cases f : (span a n).testBit i <;> simp [e, f] at h
  have : ¬ (a ≤ i ∧ i < a + n) := fun c => Bool.false_ne_true (f.symm.trans (span_bit.mpr c))
  exact ⟨rfl, by omega⟩

private theorem fits_room {a n : Nat} (h : fits a n = true) : Room a n := by
  obtain ⟨lo, _, hi⟩ := of_decide_eq_true h
  exact ⟨lo, hi⟩

private theorem every_true {n : Nat} {f : Nat → Bool} :
    every n f = true ↔ ∀ i, i < n → f i = true := by
  simp only [every, List.all_eq_true, List.mem_range]

/-- One-sided invariant. No constraint on an element whose bit is clear. -/
structure Tracks (s : Marks) (σ : VSt) : Prop where
  ok : σ.ok
  elems : ∀ i, s.elements.testBit i = true → σ.has (origin + 24 * i)
  points : ∀ i, s.points.testBit i = true →
    (σ.wds (origin + 8 * i)).isSome ∧ (σ.wds (origin + 8 * i)).getD 0 < prime
  canon : ∀ x, input ≤ x → s.ranges.any (inside x) = true → σ.has x
  lower : s.lo ≤ σ.pool
  upper : σ.pool ≤ s.hi

namespace Tracks

variable {s : Marks} {σ : VSt} {d n : Nat}

theorem has (h : Tracks s σ) {a : Nat} (e : s.has a = true) : σ.has a := by
  unfold Marks.has at e
  split at e
  · exact h.canon a (by assumption) e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  have := h.elems _ e.2
  rwa [show origin + 24 * ((a - origin) / 24) = a by omega] at this

theorem word (h : Tracks s σ) {a : Nat} (e : s.word a = true) :
    (σ.wds a).isSome ∧ (σ.wds a).getD 0 < prime := by
  simp only [Marks.word, Bool.and_eq_true, decide_eq_true_eq] at e
  have := h.points _ e.2
  rwa [show origin + 8 * ((a - origin) / 8) = a by omega] at this

private theorem need (h : Tracks s σ) {p : Prop} (hp : p) : Tracks s (σ.need p) :=
  ⟨⟨h.ok, hp⟩, h.elems, h.points, h.canon, h.lower, h.upper⟩

private theorem erase (h : Tracks s σ) (fit : fits d n = true) {τ : VSt}
    (ok : τ.ok) (same : τ.pool = σ.pool)
    (elt : ∀ x, x + 24 ≤ d ∨ d + n ≤ x → τ.elts x = σ.elts x)
    (wd : ∀ x, x + 8 ≤ d ∨ d + n ≤ x → τ.wds x = σ.wds x) :
    Tracks (s.erase d n) τ := by
  simp only [fits, decide_eq_true_eq] at fit
  refine ⟨ok, ?_, ?_, ?_, same.symm ▸ h.lower, same.symm ▸ h.upper⟩
  · intro i hi
    obtain ⟨b, sep⟩ := remove_bit hi
    unfold VSt.has
    rw [elt _ (by omega)]
    exact h.elems i b
  · intro i hi
    obtain ⟨b, sep⟩ := remove_bit hi
    rw [wd _ (by omega)]
    exact h.points i b
  · intro x hx e
    unfold VSt.has
    rw [elt _ (by omega)]
    exact h.canon x hx e

private theorem add (h : Tracks (s.erase d (24 * n)) σ) (fit : fits d (24 * n) = true)
    (new : ∀ x, d ≤ x → x < d + 24 * n → (x - d) % 24 = 0 → σ.has x) :
    Tracks (s.put d n) σ := by
  simp only [fits, decide_eq_true_eq] at fit
  refine ⟨h.ok, ?_, h.points, h.canon, h.lower, h.upper⟩
  intro i hi
  simp only [Marks.put, Nat.testBit_or, Bool.or_eq_true, span_bit] at hi
  rcases hi with old | added
  · exact h.elems i old
  · apply new <;> omega

private theorem put (h : Tracks s σ) (fit : fits d 24 = true) (v : Ext) :
    Tracks (s.put d 1) (σ.put d v) := by
  apply add (n := 1) _ fit
  · intro x lo hi aligned
    rw [show x = d by omega]
    exact VSt.has_of _ (VSt.put_self _ _ _)
  · refine h.erase (τ := σ.put d v) fit h.ok rfl ?_ ?_
    · exact fun _ sep => VSt.put_far _ _ sep
    · intro x sep
      simp only [VSt.put, ite_eq_left sep]

private theorem many (h : Tracks s σ) (fit : fits d (24 * n) = true) (f : Nat → Ext) :
    Tracks (s.put d n) (σ.putMany d n f) := by
  apply add _ fit
  · intro x lo hi aligned
    simp [VSt.has, VSt.putMany, lo, hi, aligned]
  · refine h.erase (τ := σ.putMany d n f) fit h.ok rfl ?_ ?_
    · intro x sep
      simp only [VSt.putMany, ite_eq_right (by omega : ¬ (d ≤ x ∧ x < d + 24 * n ∧ (x - d) % 24 = 0)),
        ite_eq_left sep]
    · intro x sep
      simp only [VSt.putMany, ite_eq_left sep]

private theorem clear (h : Tracks s σ) (fit : fits d n = true) :
    Tracks (s.erase d n) (σ.clear d n) := by
  refine h.erase (τ := σ.clear d n) fit h.ok rfl ?_ ?_ <;> intro x sep <;> simp only [VSt.clear, ite_eq_left sep]

private theorem words (h : Tracks s σ) (fit : fits d (8 * n) = true) (f : Nat → Nat)
    (small : ∀ j, f j < prime) : Tracks (s.putWords d n) (σ.putWords d n f) := by
  have prev : Tracks (s.erase d (8 * n)) (σ.putWords d n f) := by
    refine h.erase (τ := σ.putWords d n f) fit h.ok rfl ?_ ?_
    · intro x sep
      simp only [VSt.putWords, VSt.clear, ite_eq_left sep]
    · intro x sep
      simp only [VSt.putWords, ite_eq_right (by omega : ¬ (d ≤ x ∧ x < d + 8 * n ∧ (x - d) % 8 = 0)), ite_eq_left sep]
  refine ⟨prev.ok, prev.elems, ?_, prev.canon, prev.lower, prev.upper⟩
  intro i hi
  simp only [Marks.putWords, Nat.testBit_or, Bool.or_eq_true, span_bit] at hi
  rcases hi with old | added
  · exact prev.points i old
  · simp only [fits, decide_eq_true_eq] at fit
    have range : d ≤ origin + 8 * i ∧ origin + 8 * i < d + 8 * n ∧
        (origin + 8 * i - d) % 8 = 0 := by omega
    simp only [VSt.putWords, ite_eq_left range, Option.isSome_some, Option.getD_some]
    exact ⟨trivial, small _⟩

private theorem learn (h : Tracks s σ) (I : Bytes) (d n : Nat) :
    Tracks { s with ranges := (d, n) :: s.ranges } (σ.known I d n) := by
  have keep (x : Nat) (old : σ.has x) : (σ.known I d n).has x := by
    simp only [VSt.has, VSt.known]
    split
    · rfl
    · exact old
  refine ⟨h.ok, fun i e => keep _ (h.elems i e), h.points, ?_, h.lower, h.upper⟩
  intro x hx e
  simp only [List.any_cons, Bool.or_eq_true, inside, decide_eq_true_eq] at e
  rcases e with fresh | old
  · exact VSt.has_of _ (VSt.known_in _ _ _ _ _ fresh.1 fresh.2.1 fresh.2.2)
  · exact keep x (h.canon x hx old)


private theorem siblings (p : Plan) (i cap at_ : Nat) (second : Option Second) (V : Bytes) :
    let r := p.rounds[i]!
    let u := usedOf p i cap at_ second V
    u.1 + u.2 ≤ r.m * r.t + p.fixed.m * r.t := by
  dsimp only [usedOf]
  split
  · rename_i exists_
    obtain ⟨first, other⟩ := Classical.choose_spec exists_
    apply Nat.add_le_add
    · simpa only [chunks, rowsOf, List.length_map, List.length_range] using opened_rows first
    · cases second with
      | none =>
        change (Classical.choose exists_).2 = 0 at other
        rw [other]
        exact Nat.zero_le _
      | some f =>
        simpa only [chunks, rowsOf, List.length_map, List.length_range] using opened_rows other
  · exact Nat.zero_le _

private theorem point (V : Bytes) (D x : Nat) : rootPowN V D x < prime := by
  unfold rootPowN
  generalize List.range D = l
  have small : 1 < prime := by decide
  generalize (1 : Nat) = a at small ⊢
  induction l generalizing a with
  | nil => exact small
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact Nat.mod_lt _ (by decide)
    · exact small

private theorem clear_zero (h : Tracks s σ) : Tracks s (σ.clear 0 0) := by
  have eq : σ.clear 0 0 = σ := by simp [VSt.clear]
  rwa [eq]

set_option maxRecDepth 3000 in
private theorem query (h : Tracks s σ) {I : Bytes} (roots : LoadedRoots I)
    {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    (e : queryCheck p s i cap at_ final w second = true) :
    Tracks (s.query p i w second) (queriesVal p i cap at_ final w second I σ) := by
  simp only [queryCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, every_true,
    List.all_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨ht, ht', hd, hd', apart⟩, space⟩, table⟩, coeff⟩,
    ⟨loA, loC, lo, hiA, hiC, hi⟩⟩, fixed⟩, width, depth, first, last⟩ := e
  have needs : QueriesNeed p i cap at_ final w second I σ := by
    refine ⟨ht, ht', hd, hd', apart, fun x hx => fits_room (space x hx),
      fun b hb => ⟨h.has (table b hb).1, (table b hb).2⟩, ?_, loA, loC, Nat.le_trans lo h.lower,
      hiA, hiC, Nat.le_trans (Nat.add_le_add_right h.upper _) hi, ?_, ?_, width, depth, ?_, first, last⟩
    · intro end_ j hj
      have r := coeff.resolve_left (fun ne => ne end_) j hj
      exact ⟨h.has r.1, r.2⟩
    · intro j hj
      rw [roots j hj]
      exact rootWord_lt j
    · cases second with
      | none => trivial
      | some f => exact (of_decide_eq_true fixed).1
    · rintro f rfl
      exact (of_decide_eq_true fixed).2
  have places := space
  simp only [rooms, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at places
  obtain ⟨values, points, drawn, nodes, other⟩ := places
  simp only [Marks.query, queriesVal]
  refine words ?_ points _ (fun _ => point _ _ _)
  apply many _ values
  have upper := Nat.add_le_add h.upper (Nat.mul_le_mul_left 32 (siblings p i cap at_ second (viewMem I σ)))
  cases second
  case' none => apply clear_zero
  case' some f =>
    have fit : fits f.nodes (40 * ((p.rounds[i]!).t + 1)) = true :=
      other (f.nodes, 40 * ((p.rounds[i]!).t + 1)) (by simp)
    apply clear _ fit
  all_goals
    apply clear _ nodes
    apply clear _ drawn
    exact ⟨⟨h.ok, needs⟩, h.elems, h.points, h.canon, Nat.le_trans h.lower (Nat.le_add_right _ _), upper⟩


set_option maxHeartbeats 1200000 in
private theorem step (h : Tracks s σ) {I : Bytes} (roots : LoadedRoots I) {E : Env} {st : Step}
    (e : check E s st = true) : Tracks (write E.p s st) (Step.val1 E I st σ) := by
  cases st <;> simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, every_true] at e <;>
    simp only [write, Step.val1]
  case op =>
    obtain ⟨⟨⟨⟨f, a⟩, b⟩, dest⟩, sep⟩ := e
    apply put _ f
    exact h.need ⟨fits_room f, h.has a, h.has b, fun eq => h.has (dest.resolve_left (fun ne => ne eq)), sep⟩
  case round =>
    obtain ⟨⟨⟨⟨f, d⟩, z⟩, ⟨le, hi, ne, sep⟩⟩, coeff⟩ := e
    apply put _ f
    exact h.need ⟨le, hi, fits_room f, h.has d, h.has z, ne, sep,
      fun j hj => ⟨h.has (coeff j hj).1, (coeff j hj).2⟩⟩
  case word =>
    obtain ⟨⟨f, lo, hi⟩, powers⟩ := e
    apply put _ f
    exact h.need ⟨fits_room f, lo, hi, fun j hj => h.has (powers j hj)⟩
  case number =>
    apply put _ e.1
    exact h.need ⟨fits_room e.1, e.2⟩
  case copy =>
    apply put _ e.1.1
    exact h.need ⟨fits_room e.1.1, h.has e.1.2, e.2⟩
  case same =>
    exact ⟨⟨h.ok, h.has e.1, h.has e.2⟩, h.elems, h.points, h.canon, h.lower, h.upper⟩
  case canon => exact (h.need e).learn I _ _
  case challenge =>
    apply put _ e
    exact h.need (fits_room e)
  case dot =>
    obtain ⟨⟨f, lo, hi⟩, ab⟩ := e
    apply put _ f
    exact h.need ⟨fits_room f, lo, hi, fun j hj =>
      ⟨h.has (ab j hj).1.1, h.has (ab j hj).1.2, (ab j hj).2⟩⟩
  case shift _ d _ _ _ =>
    obtain ⟨⟨⟨⟨f, lo, hi, amount⟩, a⟩, b⟩, parts⟩ := e
    have both : fits d 24 = true ∧ fits (d + 24) 24 = true := by
      simp only [fits, decide_eq_true_eq] at f ⊢
      omega
    apply put _ both.2
    apply put _ both.1
    exact h.need ⟨fits_room f, lo, hi, amount, h.has a, h.has b,
      fun j hj => ⟨h.has (parts j hj).1, (parts j hj).2⟩⟩
  case eqPowers =>
    obtain ⟨⟨⟨⟨f, a⟩, rem, cubes, div, ends⟩, pairs⟩, table⟩ := e
    apply put _ f
    exact h.need ⟨fits_room f, (h.word a).1, (h.word a).2, rem, cubes, div, ends,
      fun j hj => ⟨h.has (pairs j hj).1, (pairs j hj).2⟩,
      fun j hj => ⟨h.has (table j hj).1, (table j hj).2⟩⟩
  case setPool =>
    exact ⟨⟨h.ok, e⟩, h.elems, h.points, h.canon, Nat.le_refl _, Nat.le_refl _⟩
  case queries => exact h.query roots e
  case part => contradiction
  all_goals first
    | exact ⟨h.ok, h.elems, h.points, h.canon, h.lower, h.upper⟩
    | exact ⟨⟨h.ok, e⟩, h.elems, h.points, h.canon, h.lower, h.upper⟩
    | (obtain ⟨⟨f, lo, hi, sep⟩, inputs⟩ := e
       apply many _ f
       exact h.need ⟨fits_room f, lo, hi, sep, fun j hj => h.has (inputs j hj)⟩)

private theorem reach (h : Tracks s σ) {I : Bytes} (roots : LoadedRoots I) {E : Env}
    {before rest : List Step} {op : Step} (e : audit E s (before ++ op :: rest) = true) :
    let t := before.foldl (fun v st => Step.val1 E I st v) σ
    (Step.val1 E I op { t with ok := True }).ok := by
  induction before generalizing s σ with
  | nil =>
    rw [List.nil_append, audit, Bool.and_eq_true] at e
    have reset : Tracks s { σ with ok := True } :=
      ⟨True.intro, h.elems, h.points, h.canon, h.lower, h.upper⟩
    exact (reset.step roots e.1).ok
  | cons st before ih =>
    rw [List.cons_append, audit, Bool.and_eq_true] at e
    exact ih (h.step roots e.1) e.2

end Tracks

/-- Feed the primitive-step interface of `KnownInputs.of_instructions`.
The flag at entry to the instruction may be reset independently. -/
theorem sound {E : Env} {I : Bytes} {before rest : List Step} {op : Step}
    (roots : LoadedRoots I) (e : audit E {} (before ++ op :: rest) = true) :
    let t := before.foldl (fun v st => Step.val1 E I st v) (initV I)
    (Step.val1 E I op { t with ok := True }).ok := by
  have init : Tracks {} (initV I) := by
    refine ⟨True.intro, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
    · simp
    · simp
    · simp
    · exact Nat.le_of_lt (UInt64.toNat_lt _)
  exact init.reach roots e

#assert_std_axioms sound

end SolanaLift.LastProof.ReadAudit
