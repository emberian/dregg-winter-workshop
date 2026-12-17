-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std
import Dreggference.Finality.Core

/-!
Execution ancestry for dreggference-wire/src/solana_fill/evidence/history.rs
and the fill adapter's opcodes 7/8. A page is the list of raw, canonical
Osaka header encodings after framing or delta expansion. A target is the
raw header in field 2 of the fill or absence bundle. The same bytes enter
both Keccak and the field decoder.

The receiver supplies the finalized execution hash, scope and reader.
The SBF adapter must authenticate ownership, the starting checkpoint
address, the cursor account and unchanged serialization across calls.
Raw framing, delta decoding, RLP, Keccak and full receipt/storage checks
are external. A height is an execution height. No beacon slot is used as
an execution height or an execution timestamp.
-/
namespace Dreggference.Finality.History
set_option autoImplicit false

abbrev Raw := List UInt8
abbrev Page := List Raw

structure Scope where
  spine : Nat
  chain : Nat
  vault : Nat
  code : Nat
  deriving DecidableEq, Repr

structure Header where
  parent : Nat
  height : Nat
  stamp : Nat
  deriving DecidableEq, Repr

/-- `fields` must reject noncanonical RLP, trailing data, wrong Osaka
    arity, malformed parent and noncanonical or oversized u64 values.
    Accepted field positions are 0 (parent), 8 (number) and 11 (time). -/
structure Reader where
  keccak : Raw → Nat
  fields : Raw → Option Header

structure Cursor where
  scope : Scope
  pin : Nat
  height : Nat
  before : Nat
  links : Nat
  deriving DecidableEq, Repr

def start (scope : Scope) (head : Head) : Cursor :=
  ⟨scope, head.block, 0, 0, 0⟩

def Ordered (c : Cursor) (h : Header) : Prop :=
  c.links = 0 ∨ (h.height = c.height ∧ h.stamp < c.before)

instance (c : Cursor) (h : Header) : Decidable (Ordered c h) := by
  unfold Ordered
  infer_instance

def Auth (r : Reader) (pin : Nat) (raw : Raw) (h : Header) : Prop :=
  raw.length ≤ 4096 ∧ r.keccak raw = pin ∧ r.fields raw = some h

def readAt (r : Reader) (c : Cursor) (raw : Raw) : Option Header :=
  if raw.length > 4096 || r.keccak raw != c.pin then none
  else (r.fields raw).bind fun h => if Ordered c h then some h else none

def moved (c : Cursor) (h : Header) : Cursor :=
  ⟨c.scope, h.parent, h.height - 1, h.stamp, c.links + 1⟩

def step (r : Reader) (c : Cursor) (raw : Raw) : Option Cursor :=
  if c.links < 64 then
    (readAt r c raw).bind fun h => if 0 < h.height then some (moved c h) else none
  else none

/-- Empty internal suffix succeeds. Empty external page fails. -/
def walk (r : Reader) (c : Cursor) : Page → Option Cursor
  | [] => some c
  | x :: xs => (step r c x).bind fun next => walk r next xs

def advance (r : Reader) (c : Cursor) (page : Page) : Option Cursor :=
  if page.isEmpty then none else walk r c page

def runPages (r : Reader) (c : Cursor) : List Page → Option Cursor
  | [] => some c
  | p :: ps => (advance r c p).bind fun next => runPages r next ps

/-- Target verification does not consume a link. Height zero is permitted
    here, though it cannot be a child in a traversal. -/
def checkTarget (r : Reader) (c : Cursor) (target : Raw) : Option Header :=
  if c.links = 0 then none else readAt r c target

def verify (r : Reader) (scope : Scope) (head : Head)
    (pages : List Page) (target : Raw) : Option Header :=
  (runPages r (start scope head) pages).bind fun c => checkTarget r c target

variable {r : Reader} {c d : Cursor} {x y : Raw} {xs ys : Page}
  {ps qs : List Page} {h g : Header} {scope : Scope} {head : Head}

theorem read_exact : readAt r c x = some h ↔ Auth r c.pin x h ∧ Ordered c h := by
  unfold readAt Auth
  cases e : r.fields x with
  | none => simp
  | some v =>
    by_cases length : x.length ≤ 4096
    · by_cases pin : r.keccak x = c.pin
      · by_cases ordered : Ordered c v
        · simp [pin, ordered, Nat.not_lt.mpr length, length]
          rintro rfl
          exact ordered
        · simp [pin, ordered, Nat.not_lt.mpr length, length]
          rintro rfl
          exact ordered
      · simp [pin]
    · simp [Nat.lt_of_not_le length, length]

theorem step_exact : step r c x = some d ↔
    c.links < 64 ∧ ∃ v, Auth r c.pin x v ∧ Ordered c v ∧ 0 < v.height ∧ moved c v = d := by
  simp [step, Option.bind_eq_some_iff, read_exact, and_assoc]

theorem walk_append (r : Reader) (c : Cursor) (xs ys : Page) :
    walk r c (xs ++ ys) = (walk r c xs).bind fun mid => walk r mid ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [walk, ih, Option.bind_assoc]

theorem pages_append (r : Reader) (c : Cursor) (ps qs : List Page) :
    runPages r c (ps ++ qs) = (runPages r c ps).bind fun mid => runPages r mid qs := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => simp [runPages, ih, Option.bind_assoc]

theorem pages_exact : runPages r c ps = some d ↔
    (∀ p ∈ ps, p ≠ []) ∧ walk r c ps.flatten = some d := by
  induction ps generalizing c with
  | nil => simp [runPages, walk]
  | cons p ps ih =>
    cases p with
    | nil => simp [runPages, advance]
    | cons x xs =>
      simp only [runPages, advance, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.flatten_cons, walk_append]
      cases walk r c (x :: xs) with
      | none => simp
      | some mid => simp [ih]

theorem walk_progress (ok : walk r c xs = some d) (budget : c.links ≤ 64) :
    d.scope = c.scope ∧ d.links = c.links + xs.length ∧ d.links ≤ 64 := by
  induction xs generalizing c with
  | nil => simp [walk] at ok; subst d; simp [budget]
  | cons x xs ih =>
    simp only [walk, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, stepOK, tail⟩ := ok
    obtain ⟨bound, v, _, _, _, rfl⟩ := step_exact.mp stepOK
    obtain ⟨scopeOK, count, lim⟩ := ih tail (by simp [moved]; omega)
    exact ⟨scopeOK, by simp [moved] at count; simp; omega, lim⟩

/-- A specification path includes the target header as its last element.
    Links count children consumed, excluding the checked target. -/
inductive Chain (r : Reader) : Nat → Page → Header → Raw → Header → Prop where
  | here {pin raw v} (auth : Auth r pin raw v) : Chain r pin [] v raw v
  | parent {pin raw v rest older target t}
      (auth : Auth r pin raw v) (chain : Chain r v.parent rest older target t)
      (height : v.height = older.height + 1) (stamp : older.stamp < v.stamp) :
      Chain r pin (raw :: rest) v target t

variable {pin : Nat} {tip tip' : Header} {target : Raw}

theorem Chain.distance (ok : Chain r pin xs tip target h) :
    tip.height = h.height + xs.length := by
  induction ok with
  | here => simp
  | parent _ _ eq _ ih => simp; omega

theorem Chain.older (ok : Chain r pin xs tip target h) (positive : 0 < xs.length) :
    h.stamp < tip.stamp := by
  induction ok with
  | here => simp at positive
  | @parent _ _ _ rest _ _ _ _ tail _ lt ih =>
    cases rest with
    | nil => cases tail; exact lt
    | cons => exact Nat.lt_trans (ih (by simp)) lt

/-- Reconstruct the ghost path from the streaming checker. In particular,
    every edge links the hash of the exact next header and decrements
    height by one, even across a page boundary. -/
theorem walk_chain (ok : walk r c xs = some d) (last : checkTarget r d target = some h) :
    ∃ v, Chain r c.pin xs v target h ∧ Ordered c v := by
  induction xs generalizing c with
  | nil =>
    simp [walk] at ok
    subst d
    unfold checkTarget at last
    split at last
    · contradiction
    · obtain ⟨auth, ordered⟩ := read_exact.mp last
      exact ⟨h, .here auth, ordered⟩
  | cons x xs ih =>
    simp only [walk, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, stepOK, tail⟩ := ok
    obtain ⟨_, v, auth, ordered, positive, rfl⟩ := step_exact.mp stepOK
    obtain ⟨older, chain, order⟩ := ih tail
    simp [Ordered, moved] at order
    exact ⟨v, .parent auth chain (by omega) order.2, ordered⟩

theorem verify_sound (ok : verify r scope head ps target = some h) :
    (∀ p ∈ ps, p ≠ []) ∧
    1 ≤ ps.flatten.length ∧ ps.flatten.length ≤ 64 ∧
    ∃ v, Chain r head.block ps.flatten v target h ∧
      v.height = h.height + ps.flatten.length ∧ h.stamp < v.stamp := by
  unfold verify at ok
  obtain ⟨last, run, targetOK⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pages, walked⟩ := pages_exact.mp run
  obtain ⟨_, count, limit⟩ := walk_progress walked (by simp [start])
  obtain ⟨v, chain, _⟩ := walk_chain walked targetOK
  have used : last.links ≠ 0 := by
    intro zero
    simp [checkTarget, zero] at targetOK
  simp only [start, Nat.zero_add] at count
  have positive : 0 < ps.flatten.length := by omega
  exact ⟨pages, positive, by omega, v, chain, chain.distance, chain.older positive⟩

/-- Only the pair of supplied paths needs collision binding. A collision
    statement for all possible byte strings would be false for Keccak. -/
def Binds (r : Reader) (a b : Page) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, r.keccak x = r.keccak y → x = y

private theorem same_open {a b : Raw} {p : Nat}
    (left : Auth r p a h) (right : Auth r p b g)
    (bind : r.keccak a = r.keccak b → a = b) : a = b ∧ h = g := by
  have eq := bind (left.2.1.trans right.2.1.symm)
  subst b
  exact ⟨rfl, Option.some.inj (left.2.2.symm.trans right.2.2)⟩

theorem Chain.unique (a : Chain r pin xs tip x h) (b : Chain r pin ys tip' y g)
    (same : h.height = g.height)
    (bind : Binds r (xs ++ [x]) (ys ++ [y])) :
    xs = ys ∧ x = y ∧ h = g := by
  induction a generalizing ys tip' with
  | here left =>
    cases b with
    | here right =>
      exact ⟨rfl, same_open left right (bind _ (by simp) _ (by simp))⟩
    | parent right tail eq _ =>
      have equal := (same_open left right (bind _ (by simp) _ (by simp))).2
      have dist := tail.distance
      subst_vars
      omega
  | parent left tail eq _ ih =>
    cases b with
    | here right =>
      have equal := (same_open left right (bind _ (by simp) _ (by simp))).2
      have dist := tail.distance
      subst_vars
      omega
    | parent right rest _ _ =>
      obtain ⟨rfl, rfl⟩ := same_open left right (bind _ (by simp) _ (by simp))
      obtain ⟨rfl, rfl, rfl⟩ := ih rest same (by
        intro u hu v hv
        exact bind _ (List.mem_cons_of_mem _ hu) _ (List.mem_cons_of_mem _ hv))
      exact ⟨rfl, rfl, rfl⟩

/-- At a common height under a single retained execution hash, even two
    differently framed successful walks agree on every header byte. -/
theorem unique_target (a : verify r scope head ps x = some h)
    (b : verify r scope head qs y = some g) (same : h.height = g.height)
    (bind : Binds r (ps.flatten ++ [x]) (qs.flatten ++ [y])) :
    ps.flatten = qs.flatten ∧ x = y ∧ h = g := by
  obtain ⟨_, _, _, _, p, _⟩ := verify_sound a
  obtain ⟨_, _, _, _, q, _⟩ := verify_sound b
  exact p.unique q same bind

/-- Completeness of the streaming checker, including the genesis edge. -/
theorem Chain.walk (path : Chain r pin xs tip target h) (cursor : Cursor)
    (bind : cursor.pin = pin) (bound : cursor.links + xs.length ≤ 64)
    (nonempty : 0 < cursor.links + xs.length) (ordered : Ordered cursor tip) :
    ∃ last, History.walk r cursor xs = some last ∧ checkTarget r last target = some h := by
  induction path generalizing cursor with
  | here auth =>
    refine ⟨cursor, rfl, ?_⟩
    have pos : cursor.links ≠ 0 := by simp at nonempty; omega
    rw [checkTarget, ite_eq_right pos, read_exact, bind]
    exact ⟨auth, ordered⟩
  | @parent p raw v rest older _ _ auth _ ht ts ih =>
    rw [List.length_cons] at bound
    have first : step r cursor raw = some (moved cursor v) :=
      step_exact.mpr ⟨by omega, v, by rw [bind]; exact auth, ordered, by omega, rfl⟩
    obtain ⟨last, ok, done⟩ := ih (moved cursor v) rfl
      (by simp only [moved]; omega) (by simp only [moved]; omega)
      (.inr ⟨by simp only [moved]; omega, ts⟩)
    exact ⟨last, by simp [History.walk, first, ok], done⟩

theorem verify_exact :
    verify r scope head ps target = some h ↔
    (∀ p ∈ ps, p ≠ []) ∧ 1 ≤ ps.flatten.length ∧ ps.flatten.length ≤ 64 ∧
    ∃ v, Chain r head.block ps.flatten v target h := by
  constructor
  · intro ok
    obtain ⟨pages, positive, bound, tip, path, _⟩ := verify_sound ok
    exact ⟨pages, positive, bound, tip, path⟩
  · rintro ⟨pages, positive, bound, v, path⟩
    obtain ⟨last, walked, done⟩ := path.walk (start scope head) rfl
      (by simpa only [start, Nat.zero_add] using bound)
      (by simp only [start, Nat.zero_add]; omega) (.inl rfl)
    exact Option.bind_eq_some_iff.mpr ⟨last, pages_exact.mpr ⟨pages, walked⟩, done⟩

theorem repage (hp : ∀ p ∈ ps, p ≠ []) (hq : ∀ q ∈ qs, q ≠ [])
    (same : ps.flatten = qs.flatten) :
    verify r scope head ps target = verify r scope head qs target := by
  have eq (v : Header) :
      verify r scope head ps target = some v ↔ verify r scope head qs target = some v := by
    rw [verify_exact, verify_exact, same]
    exact ⟨fun x => ⟨hq, x.2⟩, fun y => ⟨hp, y.2⟩⟩
  cases left : verify r scope head ps target with
  | some v => exact ((eq v).mp left).symm
  | none =>
    cases right : verify r scope head qs target with
    | none => rfl
    | some v => cases left.symm.trans ((eq v).mpr right)

/-- Authorization of a canonical execution hash closes under the
    *actual* parent relation. On a given walk this premise requires
    canonical decoding of the raw bytes, binding to the admitted block,
    and validity of its execution ancestry. It stands for the execution
    chain's validity: a canonical header's parent hash names a canonical
    block. A receiver cannot check this from a walk; it is part of the
    consensus assumption that a finalized block's ancestry is canonical,
    as `Fork.Consensus` is, and nothing here discharges it. -/
def ParentSound (r : Reader) (canonical : Nat → Prop) (headers : Page) :=
  ∀ p raw v, raw ∈ headers → canonical p → Auth r p raw v → 0 < v.height → canonical v.parent

theorem Chain.canonical_target {canonical : Nat → Prop}
    (valid : ParentSound r canonical xs) (path : Chain r pin xs tip target h)
    (trusted : canonical pin) : canonical (r.keccak target) := by
  induction path with
  | here a => rwa [a.2.1]
  | parent a _ ht _ ih =>
    apply ih _ (valid _ _ _ List.mem_cons_self trusted a (by omega))
    intro p raw v mem
    exact valid p raw v (List.mem_cons_of_mem _ mem)

theorem descend {canonical : Nat → Prop} (valid : ParentSound r canonical ps.flatten)
    (trusted : canonical head.block)
    (ok : verify r scope head ps target = some h) : canonical (r.keccak target) := by
  obtain ⟨_, _, _, _, path, _⟩ := verify_sound ok
  exact path.canonical_target valid trusted

/-- Join the forward consensus path to the reverse execution walk.
    The host fixes program, network and genesis in the lane relation.
    It must justify step validity, opening validity and parent validity
    for the same scope throughout. -/
theorem finalized_target {auth : Authority} {prior : Head}
    (admitted : Head → Prop) (canonical : Nat → Prop)
    (anchor : admitted prior)
    (successor : ∀ a b, admitted a → Step auth a b → admitted b)
    (projection : ∀ a, admitted a → canonical a.block)
    (valid : ParentSound r canonical ps.flatten)
    (update : Dreggference.Finality.Chain auth prior head)
    (query : verify r scope head ps target = some h) :
    admitted head ∧ canonical (r.keccak target) := by
  have accepted : admitted head := by
    clear query
    induction update with
    | refl => exact anchor
    | snoc _ step ih => exact successor _ _ ih step
  exact ⟨accepted, descend valid (projection _ accepted) query⟩

theorem Chain.first (path : Chain r pin xs tip target h) :
    ∃ raw ∈ xs ++ [target], Auth r pin raw tip := by
  cases path with
  | here a => exact ⟨_, by simp, a⟩
  | parent a _ _ _ => exact ⟨_, by simp, a⟩

theorem Chain.target_fields (path : Chain r pin xs tip target h) :
    r.fields target = some h := by
  induction path with
  | here a => exact a.2.2
  | parent _ _ _ _ ih => exact ih

/-- A semantic ancestry path may exceed a single adapter's budget.
    Its endpoints must nevertheless identify exactly the same header. -/
theorem Chain.trans {pivot : Header} {bridge : Raw}
    (above : Chain r pin xs tip bridge pivot)
    (below : Chain r (r.keccak bridge) ys pivot target h) :
    Chain r pin (xs ++ ys) tip target h := by
  induction above with
  | here auth =>
    rw [auth.2.1] at below
    exact below
  | parent auth _ ht ts ih => exact .parent auth (ih below) ht ts

/-- An extending finalized tip cannot revise an old answer at the same
    execution height. The bridge is a consensus-side ancestry obligation.
    The adapter only checks its individual bounded walks. -/
theorem advancing_tip {newer : Head} {path : Page} {bridge : Raw} {mid : Header}
    (extension : Chain r newer.block path tip bridge mid)
    (boundary : r.keccak bridge = head.block)
    (old : verify r scope head ps x = some h)
    (recent : verify r scope newer qs y = some g)
    (same : h.height = g.height)
    (join : Binds r [bridge] (ps.flatten ++ [x]))
    (bind : Binds r ((path ++ ps.flatten) ++ [x]) (qs.flatten ++ [y])) :
    path ++ ps.flatten = qs.flatten ∧ x = y ∧ h = g := by
  obtain ⟨_, _, _, oldTip, a⟩ := verify_exact.mp old
  obtain ⟨_, _, _, _, b⟩ := verify_exact.mp recent
  obtain ⟨first, mem, auth⟩ := a.first
  have eq := join bridge (by simp) first mem (boundary.trans auth.2.1.symm)
  rw [← eq] at auth
  have pivot := Option.some.inj (extension.target_fields.symm.trans auth.2.2)
  subst oldTip
  rw [← boundary] at a
  exact (extension.trans a).unique b same bind

/-- A fact checker must interpret the same order under the same scoped
    header. Distinct valid openings need not be byte-identical, and a
    unique checked fact does not confer a right to spend it twice. -/
theorem unique_fact {Question Answer : Type}
    (meaning : Scope → Raw → Question → Option Answer)
    {q : Question} {left right : Answer}
    (a : verify r scope head ps x = some h)
    (b : verify r scope head qs y = some g)
    (same : h.height = g.height)
    (bind : Binds r (ps.flatten ++ [x]) (qs.flatten ++ [y]))
    (ra : meaning scope x q = some left) (rb : meaning scope y q = some right) :
    left = right := by
  obtain ⟨_, rfl, _⟩ := unique_target a b same bind
  exact Option.some.inj (ra.symm.trans rb)

end Dreggference.Finality.History
