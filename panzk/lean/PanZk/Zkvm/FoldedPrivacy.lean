import PanZk.Zkvm.GuestPrivacy

/-!
# Adaptive joint observations of a fold DAG

Each scheduled issuance has its own uniform coin block. Later steps may
select any earlier observation repeatedly, stop, or retry using fresh
coins. Dependencies *between* steps use the observed history and fixed
private inputs in each world. A second opening of a shared mask belongs
in the original joint measurement. It is not a fresh issuance.

The model in `GuestPrivacy` fixes public tapes externally. In particular
this theorem does not infer a joint law for Fiat–Shamir outputs or hiding
of the transparent SFQ1 proof. Any coordinate bits must first be included
in the protected joint observation or derived from it.
-/
namespace PanZk.Zkvm.FoldedPrivacy
open PanZk.Zkvm.GuestPrivacy
set_option autoImplicit false

variable {n s k m l h : Nat}

/-- Nested products keep one coordinate per issuance, even under fan-out.
    Coins of skipped slots are unused so the sample space stays fixed. -/
def Tape (A : Type) : Nat → Type
  | 0 => Unit
  | h + 1 => Tape A h × A

abbrev Coins (s k n : Nat) := Fields s k × BitVec n
abbrev Row (s k m l : Nat) := Fields s k × Offset m l
abbrev History (s k m l h : Nat) := Tape (Option (Row s k m l)) h

/-- Zero denotes the latest slot. Duplicates use the same observation. -/
def read {A : Type} : ∀ {h}, Tape A h → Fin h → A
  | 0, _, i => Fin.elim0 i
  | _ + 1, x, i => Fin.cases x.2 (fun j => read x.1 j) i

def gather {A : Type} (past : Tape A h) (parents : List (Fin h)) :=
  parents.map (read past)

theorem repeated {A : Type} (past : Tape A h) (i : Fin h) :
    gather past [i,i] = [read past i, read past i] := rfl

/-- A public policy decides whether to create this slot. Both the mask
    map and the two world-specific recorders may adapt to prior views. -/
structure Rule (s k n m l h : Nat) where
  enabled : History s k m l h → Bool
  maps : History s k m l h → Fields s k → Shared n m l
  node : Bool → History s k m l h → Node s k m l

def Rule.emit (r : Rule s k n m l h) (world : Bool) (past : History s k m l h)
    (c : Coins s k n) : Option (Row s k m l) :=
  if r.enabled past then some (Node.view (r.maps past) (r.node world past) c) else none

inductive Plan (s k n m l : Nat) : Nat → Type
  | start : Plan s k n m l 0
  | add {h : Nat} (p : Plan s k n m l h) (r : Rule s k n m l h) : Plan s k n m l (h + 1)

namespace Plan

def run : ∀ {h}, Plan s k n m l h → Bool → Tape (Coins s k n) h → History s k m l h
  | _, .start, _, _ => ()
  | _, .add p r, w, c =>
    let old := run p w c.1
    (old, r.emit w old c.2)

/-- Only left-reachable histories require a check. A translation may
    depend on that history and on the current recorder's public output. -/
def Covered : ∀ {h}, Plan s k n m l h → Prop
  | _, .start => True
  | _, .add p r => Covered p ∧ ∀ x, r.enabled (run p false x) = true →
      Node.Covers (r.maps (run p false x)) (r.node false (run p false x))
        (r.node true (run p false x))

theorem coupling (p : Plan s k n m l h) (ok : p.Covered) :
    Nonempty (Match (p.run false) (p.run true)) := by
  induction p with
  | start =>
    exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  | add p r ih =>
    obtain ⟨old⟩ := ih ok.1
    refine ⟨old.append (f := fun x => r.emit false (p.run false x))
      (g := fun y => r.emit true (p.run true y)) ?_⟩
    intro x
    rw [old.same]
    by_cases live : r.enabled (p.run false x) = true
    · unfold Rule.emit
      simpa only [Function.comp_def, live, ite_true] using
        (Node.pair _ _ _ (ok.2 x live)).post some
    · exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => by simp [Rule.emit, live]⟩

/-- Support inclusion already forces the entire joint condition. Fix a
    reachable prefix and prescribe the next recorder output by inversion.
    Equality of histories forces the other world into that very fiber. -/
theorem necessary (p : Plan s k n m l h)
    (included : ∀ x, ∃ y, p.run false x = p.run true y) : p.Covered := by
  induction p with
  | start => trivial
  | add p r ih =>
    let z : Coins s k n := ((0,0,0,0),0)
    constructor
    · apply ih
      intro x
      obtain ⟨⟨y,_⟩,e⟩ := included (x,z)
      exact ⟨y,congrArg Prod.fst e⟩
    · intro x live o
      let f := r.node false (p.run false x)
      obtain ⟨⟨y,c⟩,e⟩ := included (x,(f.recorder.explain o,0))
      have old : p.run false x = p.run true y := congrArg Prod.fst e
      have fresh : r.emit false (p.run false x) (f.recorder.explain o,0) =
          r.emit true (p.run true y) c := congrArg Prod.snd e
      rw [← old] at fresh
      simp only [Rule.emit, live, ite_true, Option.some.injEq, Node.view, f,
        Recorder.show_explain, Prod.mk.injEq] at fresh
      obtain ⟨out,rest⟩ := fresh
      rw [← out] at rest
      exact Shared.of_equal _ _ _ rest

theorem exact_iff (p : Plan s k n m l h) (xs : List (Tape (Coins s k n) h))
    (distinct : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (xs.map (p.run false)).Perm (xs.map (p.run true)) ↔ p.Covered := by
  constructor
  · intro hp
    apply p.necessary
    intro x
    obtain ⟨y,_,e⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_map.mpr ⟨x,full _,rfl⟩))
    exact ⟨y,e.symm⟩
  · intro ok
    obtain ⟨pair⟩ := p.coupling ok
    exact pair.exact id xs distinct full

end Plan

/-- SFQ1 sends 207 elements of 320 bits in registered order. This type
    models their width. The correction and weight are receiver outputs. -/
abbrev Coordinates := Fin 207 → BitVec 320
abbrev Response := BitVec 320 × BitVec 320

/-- The receiver can retain arbitrary metadata and observations of the
    prior DAG, including retry timing and repeated parent identities. -/
def projected {H V : Type} (disclose : H → V) (query : H → Coordinates)
    (evaluate : V → Coordinates → Option Response) (x : H) :=
  let v := disclose x
  let q := query x
  (v,q,evaluate v q)

/-- Filter on any public event (including success after a bounded number
    of retries). This proves equality with multiplicities before dividing
    by the acceptance mass, so the zero-acceptance case is covered too.
    The same receiver and query functions must be used in both worlds. -/
theorem selected {V : Type} (p : Plan s k n m l h) (ok : p.Covered)
    (xs : List (Tape (Coins s k n) h)) (distinct : xs.Nodup) (full : ∀ x, x ∈ xs)
    (disclose : History s k m l h → V) (query : History s k m l h → Coordinates)
    (evaluate : V → Coordinates → Option Response)
    (accept : V × Coordinates × Option Response → Bool) :
    let observe := projected disclose query evaluate
    ((xs.map (observe ∘ p.run false)).filter accept).Perm
      ((xs.map (observe ∘ p.run true)).filter accept) := by
  obtain ⟨pair⟩ := p.coupling ok
  exact (pair.exact (projected disclose query evaluate) xs distinct full).filter accept

namespace Example

/-- A model of one pad used for two rows, embedded in the existing joint
    criterion. Toggle both offsets together to preserve the joint law. -/
def node (a b : BitVec 1) : Node 0 0 1 1 where
  recorder := ⟨0, fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  offset _ := (a,b)

def common (_ : Fields 0 0) : Shared 1 1 1 :=
  ⟨id,id,fun _ _ => rfl,fun _ _ => rfl⟩

theorem paired (a b : BitVec 1) :
    Node.Covers common (node 0 0) (node a b) ↔ a = b := by
  constructor
  · intro h
    have r := (reuse (0,0) (a,b)).mp (h (0,0,0,0))
    simpa using r
  · intro e _
    apply (reuse (0,0) (a,b)).mpr
    rw [e]

/-- The two worlds may choose different shifts at every enabled node.
    A shared shift within a node suffices even when the policy looks at
    any combination of previously disclosed slots. -/
theorem next (p : Plan 0 0 1 1 1 h) (ok : p.Covered)
    (live : History 0 0 1 1 h → Bool) (shift : History 0 0 1 1 h → BitVec 1) :
    (p.add ⟨live, fun _ => common, fun w past =>
       if w then node (shift past) (shift past) else node 0 0⟩).Covered := by
  exact ⟨ok, fun x _ => (paired _ _).mpr rfl⟩

/-- Reopen a mask with a different offset in just the second row.
    The branch may be harmless on unreachable histories. As soon as a
    single reachable history triggers it the full view changes law. -/
theorem reopen_iff (p : Plan 0 0 1 1 1 h) (live : History 0 0 1 1 h → Bool)
    (xs : List (Tape (Coins 0 0 1) (h+1))) (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    let q := p.add ⟨live, fun _ => common, fun w _ =>
        if w then node 0 1 else node 0 0⟩
    (xs.map (q.run false)).Perm (xs.map (q.run true)) ↔
      p.Covered ∧ ∀ x, live (p.run false x) ≠ true := by
  intro q
  rw [Plan.exact_iff q xs nd all]
  constructor
  · intro ok
    refine ⟨ok.1, fun x e => ?_⟩
    exact (by decide : (0 : BitVec 1) ≠ 1) ((paired 0 1).mp (ok.2 x e))
  · rintro ⟨ok,never⟩
    exact ⟨ok, fun x e => (never x e).elim⟩

/-- Two branches independently issue from a shared child. The join
    reads both branches and the original child again. It can choose a
    shift from the entire selected view. This is an algebraic fixture. -/
def fork (p : Plan 0 0 1 1 1 h) (parents : List (Fin h)) :
    Plan 0 0 1 1 1 (h+1) :=
  p.add ⟨fun _ => true, fun _ => common, fun w past =>
    let bits := (gather past parents).foldl
      (fun acc row => acc ^^^ ((row.map fun v => v.2.1).getD 1)) (1 : BitVec 1)
    if w then node bits bits else node 0 0⟩

theorem fork_covered (p : Plan 0 0 1 1 1 h) (ok : p.Covered)
    (parents : List (Fin h)) : (fork p parents).Covered :=
  ⟨ok, fun _ _ => (paired _ _).mpr rfl⟩

theorem diamond :
    (fork (fork (fork (fork .start []) [0]) [1]) [0,1,2,2]).Covered :=
  fork_covered _ (fork_covered _ (fork_covered _ (fork_covered .start trivial []) [0]) [1]) [0,1,2,2]

/-- A bit in the proof and one in the first coordinate use the same
    mask. This is a distribution counterexample, not an SFQ1 witness. -/
def exposed (secret pad : Bool) : Bool × Coordinates :=
  (pad, fun i => if i.val = 0 && xor secret pad then 1 else 0)

def recover (v : Bool × Coordinates) : Bool := xor v.1 (v.2 0 == 1)

set_option exponentiation.threshold 320 in
theorem reads_secret (secret pad : Bool) : recover (exposed secret pad) = secret := by
  cases secret <;> cases pad <;> decide

/-- Individually the proof bit and even the full coordinate vector have
    equal distributions, but the joint supports are disjoint. -/
theorem marginal_trap :
    ([false,true].map (Prod.fst ∘ exposed false) =
      [false,true].map (Prod.fst ∘ exposed true)) ∧
    ([false,true].map (Prod.snd ∘ exposed false)).Perm
      ([false,true].map (Prod.snd ∘ exposed true)) ∧
    (∀ x y, exposed false x ≠ exposed true y) := by
  refine ⟨rfl, List.Perm.swap _ _ [], ?_⟩
  intro x y e
  have h := congrArg recover e
  rw [reads_secret,reads_secret] at h
  contradiction

end Example

#assert_std_axioms repeated Plan.coupling Plan.necessary Plan.exact_iff selected
  Example.paired Example.next Example.reopen_iff Example.fork_covered Example.diamond
  Example.reads_secret Example.marginal_trap
end PanZk.Zkvm.FoldedPrivacy
