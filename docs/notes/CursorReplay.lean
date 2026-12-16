-- SPDX-License-Identifier: Apache-2.0 OR MIT
import HistoryQuery

/-!
Decoded semantics of solana_fill/evidence/history.rs and the confirmed
Walk::resume branch. Inputs are decoded canonical headers, with the hash
computed over the actual encoded bytes. The conformance runner checks this
boundary on a fixture. Finality, canonical RLP and Keccak correctness,
transport decoding, authenticated account observation, and payment effects
are separate obligations. Numerals stand for decoded unsigned fields.
-/
namespace CursorReplay
set_option autoImplicit false

abbrev Hash := Nat
structure Policy where
  spine : Nat
  chain : Nat
  vault : Nat
  code : Nat
  deriving DecidableEq, Repr

structure Cursor where
  policy : Policy
  pin : Hash
  height : Nat
  before : Nat
  links : Nat
  deriving DecidableEq, Repr

structure Header where
  hash : Hash
  parent : Hash
  height : Nat
  time : Nat
  size : Nat
  deriving DecidableEq, Repr

def start (p : Policy) (tip : Hash) : Cursor := ⟨p,tip,0,0,0⟩

def step (s : Cursor) (h : Header) : Option Cursor :=
  if s.links < 64 ∧ h.size ≤ 4096 ∧ h.hash = s.pin ∧
      (s.links = 0 ∨ (h.height = s.height ∧ h.time < s.before)) ∧
      0 < h.height then
    some ⟨s.policy,h.parent,h.height - 1,h.time,s.links + 1⟩
  else none

def run (s : Cursor) : List Header → Option Cursor
  | [] => some s
  | h :: hs => (step s h).bind fun c => run c hs

-- An empty packet fails. No remaining packets is successful completion.
def pages (s : Cursor) : List (List Header) → Option Cursor
  | [] => some s
  | [] :: _ => none
  | (h :: hs) :: rest => (run s (h :: hs)).bind fun c => pages c rest

def target (s : Cursor) (h : Header) : Bool :=
  decide (s.links ≠ 0 ∧ h.size ≤ 4096 ∧ h.hash = s.pin ∧
    h.height = s.height ∧ h.time < s.before)

theorem run_append (s : Cursor) (a b : List Header) :
    run s (a ++ b) = (run s a).bind (fun c => run c b) := by
  induction a generalizing s with
  | nil => rfl
  | cons h a ih =>
    cases hs : step s h <;> simp [run, hs, ih]

theorem pages_flat (s : Cursor) (ps : List (List Header))
    (valid : [] ∉ ps) : pages s ps = run s ps.flatten := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | nil => simp at valid
    | cons h hs =>
      rw [List.flatten_cons, run_append, pages]
      exact congrArg (fun f => Option.bind (run s (h :: hs)) f)
        (funext fun c => ih c (by simp_all))

/-- The observed triple comes from one bank read. The expected cursor
must come from independently retained state. Compare every decoded field. -/
def resume (key owner : Nat) (expected : Cursor) (obs : Nat × Nat × Cursor)
    (ps : List (List Header)) : Option Cursor :=
  if obs = (key,owner,expected) ∧ 0 < expected.links ∧ expected.links ≤ 64 then
    pages obs.2.2 ps else none

theorem resume_iff {s c d : Cursor} {a : List Header} {ps : List (List Header)}
    {k o : Nat} {obs : Nat × Nat × Cursor}
    (prior : run s a = some c) (live : 0 < c.links ∧ c.links ≤ 64)
    (valid : [] ∉ ps) :
    resume k o c obs ps = some d ↔
      obs = (k,o,c) ∧ run s (a ++ ps.flatten) = some d := by
  rw [run_append, prior, Option.bind_some]
  by_cases same : obs = (k,o,c)
  · subst obs
    simp [resume, live.1, live.2, pages_flat c ps valid]
  · simp [resume,same]

theorem run_count {s c : Cursor} {hs : List Header} (ok : run s hs = some c)
    (bounded : s.links ≤ 64) :
    c.policy = s.policy ∧ c.links = s.links + hs.length ∧ c.links ≤ 64 := by
  induction hs generalizing s with
  | nil => simp [run] at ok; subst c; simp [bounded]
  | cons h hs ih =>
    simp only [run, step] at ok
    split at ok
    · rename_i g
      obtain ⟨hp,hl,hb⟩ := ih ok (by simp; omega)
      simp only [List.length_cons] at *
      exact ⟨hp, by omega, hb⟩
    · simp at ok

/-- The last step does not consume the query header. In particular, a
height-zero target is legal but advancing through genesis is impossible. -/
theorem final_edge {s c : Cursor} {h q : Header}
    (ok : step s h = some c) :
    target c q = true ↔ q.size ≤ 4096 ∧ q.hash = h.parent ∧
      q.height + 1 = h.height ∧ q.time < h.time := by
  unfold step at ok
  split at ok
  · rename_i guard
    cases ok
    simp [target]
    omega
  · contradiction

def predecessor (lookup : Hash → Option Header) (key : Hash) : Option Hash :=
  (lookup key).map Header.parent

/-- Hash binding restricted to the actual submitted headers. The
accepted tip and the authenticated lookup must refer to the same network. -/
def Bound (lookup : Hash → Option Header) (hs : List Header) :=
  ∀ h ∈ hs, lookup h.hash = some h

theorem projects {s c : Cursor} {hs : List Header} {lookup : Hash → Option Header}
    (ok : run s hs = some c) (auth : Bound lookup hs) :
    HistoryQuery.walk (predecessor lookup) hs.length s.pin = some c.pin := by
  induction hs generalizing s with
  | nil => simp [run] at ok; subst c; rfl
  | cons h hs ih =>
    simp only [run, step] at ok
    split at ok
    · rename_i g
      have found : lookup s.pin = some h := g.2.2.1 ▸ auth h (by simp)
      simp only [List.length_cons, HistoryQuery.walk, predecessor, found, Option.map_some,
        Option.bind_some]
      exact ih ok (fun x hx => auth x (List.mem_cons_of_mem _ hx))
    · simp at ok

/-- Even if the earlier pages are gone, a successful resume and final
header check identify the same queried header as the fresh abstract walk.
The downstream checker can refuse. Matching the header gives no verdict
about a receipt, a payment or permission to discharge it. -/
theorem query_after_resume {s c d : Cursor} {a : List Header} {ps : List (List Header)}
    {k o : Nat} {obs : Nat × Nat × Cursor} {q : Header} {lookup : Hash → Option Header}
    (prior : run s a = some c) (live : 0 < c.links ∧ c.links ≤ 64)
    (valid : [] ∉ ps) (ok : resume k o c obs ps = some d)
    (edge : target d q = true) (auth : Bound lookup (a ++ ps.flatten ++ [q]))
    (tip : s.links = 0) :
    obs = (k,o,c) ∧ d.policy = s.policy ∧ d.links = a.length + ps.flatten.length ∧
    d.links ≤ 64 ∧
    (HistoryQuery.walk (predecessor lookup) d.links s.pin).bind lookup = some q := by
  obtain ⟨same, whole⟩ := (resume_iff prior live valid).mp ok
  obtain ⟨policy, count, cap⟩ := run_count whole (by omega)
  rw [tip, Nat.zero_add] at count
  refine ⟨same, policy, by simpa using count, cap, ?_⟩
  have walked := projects (lookup := lookup) whole
    (fun x hx => auth x (List.mem_append_left _ hx))
  rw [count, walked, Option.bind_some]
  have eq : q.hash = d.pin := (of_decide_eq_true edge).2.2.1
  rw [← eq]
  exact auth q (by simp)

/-- For every successful suffix the SDK's requested distance is exact.
The query may be the current header (empty suffix), which consumes no
additional links. The age bound is on consecutive timestamps, not slots. -/
theorem suffix_distance {s d : Cursor} {hs : List Header} {q : Header}
    (live : s.links ≠ 0) (ok : run s hs = some d) (accepted : target d q = true) :
    s.height = q.height + hs.length ∧ q.time < s.before := by
  induction hs generalizing s with
  | nil =>
    simp only [run, Option.some.injEq] at ok
    subst s
    obtain ⟨_, _, _, ht, tm⟩ := of_decide_eq_true accepted
    exact ⟨by simpa using ht.symm, tm⟩
  | cons h hs ih =>
    simp only [run, step] at ok
    split at ok
    · rename_i g
      obtain ⟨same,older⟩ := g.2.2.2.1.resolve_left live
      obtain ⟨ht,tm⟩ := ih (s := ⟨s.policy,h.parent,h.height - 1,h.time,s.links+1⟩)
        (by simp) ok
      simp only [List.length_cons] at *
      exact ⟨by omega, Nat.lt_trans tm older⟩
    · simp at ok

/-- The one retained hash authenticates the first height. It is not
provided by a storage oracle or accepted just because a relay says so. -/
theorem tip_distance {p : Policy} {pin : Hash} {h q : Header} {hs : List Header}
    {d : Cursor} (ok : run (start p pin) (h :: hs) = some d)
    (accepted : target d q = true) :
    h.hash = pin ∧ h.height = q.height + (h :: hs).length ∧ q.time < h.time := by
  simp only [run, step, start] at ok
  split at ok
  · rename_i g
    obtain ⟨ht,tm⟩ := suffix_distance (s := ⟨p,h.parent,h.height - 1,h.time,1⟩)
      (by simp) ok accepted
    simp only [List.length_cons] at *
    exact ⟨g.2.2.1, by omega, tm⟩
  · simp at ok

end CursorReplay
