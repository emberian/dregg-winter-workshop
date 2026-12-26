import TransitionPacking

/-! A receiver knows the previous root and history and the new invocations
and proposed roots. Its only proof input is the last recursive receipt.
The three hash ports are those installed by EndpointIvc::register. -/
namespace TransitionSheetpan.Endpoint

open RecursiveContinuity PanZk.Zkvm PanZk.Zkvm.StraightlineIvcReduction
open PanZk.Zkvm.SheetpanStepSound Dsig.Spine
set_option autoImplicit false

structure Frontier where
  root : State
  history : State

def commit (f : Frontier) := hashPair f.root f.history
structure Request where
  op : State
  root : State

def advance (f : Frontier) (r : Request) : Frontier :=
  ⟨r.root, hashPair (commit f) r.op⟩

abbrev Legal := State → State → State → Prop
abbrev Port (p : Program) := Fin 4 → Fin p.circuit.numWords

/-- Registration obligations for the three extra hash ports. The local
refinement obligation only concerns the original application's selected
entry, pre and post. It need not reason about histories or recursion. -/
structure Registration (p : Program) (legal : Legal) where
  pre : Port p
  post : Port p
  history : Port p
  op : Port p
  next : Port p
  incoming : ⟨pre,history,p.inputs⟩ ∈ p.hashes
  request : ⟨p.inputs,op,next⟩ ∈ p.hashes
  outgoing : ⟨post,next,p.outputs⟩ ∈ p.hashes
  application : ∀ w, LaneSat p w → legal (read p op w) (read p pre w) (read p post w)

variable {p : Program} {legal : Legal}

/-- Nonnegative number of applications, so one can recover the empty
prefix as well as advance from a previously accepted checkpoint. -/
inductive Trace (p : Program) : Nat → State → State → Prop
  | nil {a} : Trace p 0 a a
  | push {n a b c} : Trace p n a b → Step p b c → Trace p (n+1) a c

theorem asTrace {n : Nat} {a b : State} (h : Run (Step p) n a b) :
    Trace p n a b := by
  induction h with
  | first e => exact .push .nil e
  | more _ e ih => exact .push ih e

def Clash (a b c d : State) := (a,b) ≠ (c,d) ∧ hashPair a b = hashPair c d

/-- Both conflicting inputs are specified. One comes from a satisfying
lane ending at this requested boundary, the other from the receiver. -/
def Mismatch (reg : Registration p legal) (f : Frontier) (r : Request) : Prop :=
  ∃ w, LaneSat p w ∧ read p p.outputs w = commit (advance f r) ∧
    (Clash (read p reg.post w) (read p reg.next w) r.root (hashPair (commit f) r.op) ∨
     Clash (read p p.inputs w) (read p reg.op w) (commit f) r.op ∨
     Clash (read p reg.pre w) (read p reg.history w) f.root f.history)

def Located (reg : Registration p legal) (f : Frontier) (xs : List Request) : Prop :=
  ∃ front r rest, xs = front ++ r :: rest ∧ Mismatch reg (front.foldl advance f) r

private theorem unique {a b c d} (eq : hashPair a b = hashPair c d) :
    (a = c ∧ b = d) ∨ Clash a b c d := by
  by_cases h : (a,b) = (c,d)
  · exact .inl (Prod.mk.inj h)
  · exact .inr ⟨h,eq⟩

theorem peel (reg : Registration p legal)
    {f : Frontier} {r : Request} {prior : State}
    (edge : Step p prior (commit (advance f r))) :
    (prior = commit f ∧ legal r.op f.root r.root) ∨ Mismatch reg f r := by
  obtain ⟨w, sat, rfl, endEq⟩ := edge
  have hi := sat.2 _ reg.incoming
  have hr := sat.2 _ reg.request
  have ho := sat.2 _ reg.outgoing
  change read p p.outputs w = hashPair r.root (hashPair (commit f) r.op) at endEq
  rcases unique (ho.symm.trans endEq) with out | clash
  · rcases unique (hr.symm.trans out.2) with req | clash
    · rcases unique (hi.symm.trans req.1) with inp | clash
      · exact .inl ⟨req.1, by simpa only [req.2,inp.1,out.1] using reg.application w sat⟩
      · exact .inr ⟨w,sat,endEq,.inr (.inr clash)⟩
    · exact .inr ⟨w,sat,endEq,.inr (.inl clash)⟩
  · exact .inr ⟨w,sat,endEq,.inl clash⟩

inductive Path (legal : Legal) (start : State) : List Request → State → Prop
  | nil : Path legal start [] start
  | push {xs mid r} : Path legal start xs mid → legal r.op mid r.root →
      Path legal start (xs ++ [r]) r.root

/-- Recover the exact retained prefix and requested suffix, at any
depth. No determinism of application transitions is assumed. -/
theorem suffix (reg : Registration p legal) {g : State} {n : Nat}
    (f : Frontier) (xs : List Request)
    (h : Trace p (n + xs.length) g (commit (xs.foldl advance f))) :
    (Trace p n g (commit f) ∧ Path legal f.root xs (xs.foldl advance f).root) ∨ Located reg f xs := by
  generalize eq : xs.reverse = ys
  have eq' : xs = ys.reverse := by rw [← eq, List.reverse_reverse]
  clear eq
  subst xs
  induction ys with
  | nil => exact .inl ⟨h,.nil⟩
  | cons r ys ih =>
    rw [List.reverse_cons] at h ⊢
    let xs := ys.reverse
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
    cases h with
    | push prev last =>
      rcases peel reg last with ⟨same,ok⟩ | clash
      · rw [same] at prev
        rcases ih prev with ⟨earlier,path⟩ | ⟨front,e,rest,eq,bad⟩
        · exact .inl ⟨earlier,.push path ok⟩
        · exact .inr ⟨front,e,rest ++ [r],by simp [eq],bad⟩
      · exact .inr ⟨xs,r,[],rfl,clash⟩

open Classical in
theorem accepted_suffix {D : Type} [DecidableEq D]
    {pcs : ScopedSheetpan.Pcs State D} {log : ScopedSheetpan.Log State D}
    {coin : SheetpanCoin} {vk root : D} {base height n total : Nat}
    (reg : Registration p legal) (g : State) (f : Frontier) (xs : List Request)
    (Xof : List Nat → D) (consistent : LogConsistentWithXof Xof log)
    (lower : Lowering p pcs log coin vk g base)
    (pins : Counts p (n+xs.length) height total)
    (ok : ScopedSheetpan.Accepts pcs coin vk g (commit (xs.foldl advance f)) height root) :
    (Trace p n g (commit f) ∧ Path legal f.root xs (xs.foldl advance f).root) ∨
    Located reg f xs ∨ Nonempty (FramedXofCollision Xof (loggedInputs log)) ∨
    ∃ j c r, j ≤ height ∧ ScopedSheetpan.Bad pcs (fun _ _ _ => False) log coin vk g j c r := by
  rcases knowledge_sound p Xof consistent lower pins ok with ⟨_,run⟩ | failure
  · exact (suffix reg f xs (asTrace run)).imp_right Or.inl
  · exact .inr (.inr failure)

#assert_std_axioms peel suffix accepted_suffix
end TransitionSheetpan.Endpoint
