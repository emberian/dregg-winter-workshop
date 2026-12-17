import PanZk.Bushel.Cell
import PanZk.Bushel.ClassKit

/-!
# A class of the kit in the recursive cycle

`Class` is everything the cycle needs of a class written with the kit
(`PanZk.Bushel.ClassKit`): its two sides (`Shape`), its table of operations
and of program arms, how calls, states and results are words, and the four
facts a class proves about its own program: the table computes the step
(`run`, from `dispatch_run`), it passes the compiler's check (`ok`), every
path takes at most three ticks (`ticks`), and the layout equations.

From those, once for every class:

* `circuit`, `ports`: what the cycle registers, the program padded to the
  small bucket under the cell ports (`Cell.classPorts`);
* `relation_step`: the registered relation relates only steps of the class
  (`Step`): whatever the word trace, the state before is a state of the
  class, the published words are a call, a header and that call's result
  words, and the state after is the step's;
* `history`: `CycleSound.reaches` at that relation;
* `run_inv`: a property of states that every step keeps holds of the state
  a history without Joins reaches;
* `vacant`, `cells_vacant`: the state of all zero words, the constant start
  of a registration that serves every cell of the class.

A class file is then its step, its program, one `Class` value and the
theorems about its step.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- A class of the kit with calls `C`, states `S`, results `R` and reasons
    `Y`, as the cycle registers it. The first `k` cells are the state, and
    each turn publishes `hdr` header words no program reads. -/
structure Class (C S R Y : Type) where
  K : Shape C S R Y
  k : Nat
  hdr : Nat
  parms : List (PArm Y)
  arms : List (W × Arm C S R Y)
  words : C → List W
  ofWords : (Nat → W) → C
  cells : S → List W
  ofCells : (Nat → W) → S
  results : R → List W
  after : R → S
  words_of : ∀ g, words (ofWords g) = (List.range K.sg.nargs).map g
  cells_of : ∀ g, cells (ofCells g) = (List.range k).map g
  cells_len : ∀ s, (cells s).length = k
  cells_inj : ∀ s t, cells s = cells t → s = t
  env_eq : ∀ c s, K.env c s = opEnv (words c) (cells s ++ List.replicate (K.sg.ncells - k) 0#64)
  cells_eq : ∀ r, K.cells r = cells (after r) ++ results r
  run : ∀ c s, ((dispatch K parms).run K.sg (K.env c s)).1 =
    (step K.tag K.refuse arms c s).map K.cells
  ok : (dispatch K parms).ok K.sg = true
  ticks : (dispatch K parms).maxTicks ≤ 3
  k_le : k ≤ K.sg.ncells
  hdr_le : hdr ≤ K.sg.ncells + 1

/-- The turns a history published: the words of every Step of the tree. -/
def pubs : Log → List (List W)
  | .leaf _ => []
  | .step p x _ => x :: pubs p
  | .join l r _ _ => pubs l ++ pubs r

namespace Class

variable {C S R Y : Type} (cl : Class C S R Y)

/-- The class's program. -/
def prog : BushelProg := dispatch cl.K cl.parms

/-- The program padded to the small bucket: the form that is compiled. -/
def padded : BushelProg := padProg .small cl.prog

/-- The compiled circuit of the class. -/
def circuit : WordCircuit := progCircuit cl.K.sg cl.padded

/-- The ports the cycle registers for it. -/
def ports : Ports := Cell.classPorts cl.K.sg cl.padded cl.hdr cl.k 4#64

/-- The class's step. -/
def stepOf (c : C) (s : S) : Option R := step cl.K.tag cl.K.refuse cl.arms c s

/-- One turn of a cell of the class as a step records it: from the cells of
    a state, publishing a call, a header and the call's result words, to
    the cells of the state the step leaves. -/
def Step (s x t : List W) : Prop :=
  ∃ (c : C) (st : S) (r : R) (header : List W), header.length = cl.hdr ∧
    s = cl.cells st ∧ cl.stepOf c st = some r ∧
    x = cl.words c ++ header ++ cl.results r ∧ t = cl.cells (cl.after r)

theorem padded_run (e : List W) :
    cl.padded.run cl.K.sg e = ((cl.prog.run cl.K.sg e).1, (cl.prog.run cl.K.sg e).2.1, 3) :=
  BushelProg.padTo_run cl.K.sg cl.prog 3 e cl.ticks

theorem padded_ok : cl.padded.ok cl.K.sg = true := padProg_ok _ _ _ cl.ok

/-- Every run fits the fuel of the small bucket. -/
theorem padded_ticks (e : List W) :
    1 + (cl.padded.run cl.K.sg e).2.2 ≤ (4#64 : BitVec 64).toNat := by
  rw [cl.padded_run]
  show 1 + 3 ≤ 4
  decide

private theorem list_eq_range (l : List W) (n : Nat) (h : l.length = n) :
    l = (List.range n).map fun i => l.getD i 0 := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- A turn of the compiled class from `k` state words is a step of the
    class. -/
theorem turn_step {s x t : List W} (h : Cell.Turn cl.K.sg cl.padded cl.hdr cl.k s x t)
    (len : s.length = cl.k) : cl.Step s x t := by
  obtain ⟨args, header, cells, alen, hlen, run, rfl, rfl⟩ := h
  have ea : args = cl.words (cl.ofWords fun i => args.getD i 0) := by
    rw [cl.words_of]
    exact list_eq_range args _ alen
  have es : s = cl.cells (cl.ofCells fun i => s.getD i 0) := by
    rw [cl.cells_of]
    exact list_eq_range s _ len
  generalize cl.ofWords (fun i => args.getD i 0) = c at ea
  generalize cl.ofCells (fun i => s.getD i 0) = st at es
  subst ea es
  rw [cl.padded_run, ← cl.env_eq] at run
  have run' : ((dispatch cl.K cl.parms).run cl.K.sg (cl.K.env c st)).1 = some cells := run
  rw [cl.run] at run'
  cases hs : step cl.K.tag cl.K.refuse cl.arms c st with
  | none => rw [hs] at run'; cases run'
  | some r =>
    rw [hs] at run'
    have e : cl.K.cells r = cells := Option.some.inj run'
    rw [cl.cells_eq] at e
    subst e
    refine ⟨c, st, r, header, hlen, rfl, hs, ?_, ?_⟩
    · rw [List.drop_left' (cl.cells_len _)]
    · rw [List.take_left' (cl.cells_len _)]

/-- **The registered relation of a class's circuit relates only steps of the
    class**, for every state, published words and successor. No assumption
    is made about how the trace was produced. -/
theorem relation_step {s x t : List W} (h : Relation cl.circuit cl.ports s x t) :
    cl.Step s x t := by
  have len : s.length = cl.k := by
    obtain ⟨w, -, -, rfl, -, -⟩ := h
    simp [ports, Cell.classPorts, Cell.ports]
  have tmp : cl.hdr ≤ progTmp cl.K.sg cl.padded := by
    have := cl.hdr_le
    unfold progTmp
    omega
  exact cl.turn_step
    (Cell.relation_turn cl.K.sg cl.padded cl.padded_ok cl.hdr cl.k cl.k_le tmp 4#64
      cl.padded_ticks h) len

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : Keys ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}
  {J : List W → List W → List W → List W → Prop}

/-- **The history of a cell of the class.** Outside the failure event, an
    accepted receipt of size `n` under a registration of the class's circuit
    is the root of a tree with `n` inner nodes: every leaf at a start the
    registration admits, every Step a step of the class, every Join an
    application of the registered join relation, and the tree digest is the
    receipt's.

    Undischarged premise: `Residual` (its docstring names who discharges
    each field). -/
theorem history
    (res : Residual (Relation cl.circuit cl.ports) J L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Relation cl.circuit cl.ports) J L H G keys play κ count coins) :
    ∃ log : Log, log.size = PanZk.Zkvm.CycleCounter.value count ∧
      Run cl.Step J (e.start a) log f.state ∧ log.digest L H G = f.digest := by
  obtain ⟨log, n, run, d⟩ := reaches res accepted clean
  exact ⟨log, n, run.mono (fun _ _ _ r => cl.relation_step r) (fun _ _ _ _ j => j), d⟩

/-! ## Histories without Joins -/

/-- The state of all zero words. -/
def vacant : S := cl.ofCells fun _ => 0

/-- The vacant state is `k` zero words: the constant start of a
    registration that serves every cell of the class. -/
theorem cells_vacant : cl.cells cl.vacant = List.replicate cl.k 0#64 := by
  rw [vacant, cl.cells_of]
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp

/-- **A property every step keeps holds along a history without Joins.**
    `P log st`: the property of a history's published words and the state
    it reaches. If it holds of every leaf the registration admits and every
    step of the class extends it, it holds of the state any history without
    Joins reaches, which is a state of the class. -/
theorem run_inv {start : List W → Prop} (P : Log → S → Prop)
    (init : ∀ s, start s → ∃ st, s = cl.cells st ∧ P (.leaf s) st)
    (keep : ∀ (p : Log) (c : C) (st : S) (r : R) (header : List W), header.length = cl.hdr →
      P p st → cl.stepOf c st = some r →
      P (.step p (cl.words c ++ header ++ cl.results r) (cl.cells (cl.after r))) (cl.after r))
    {log : Log} {t : List W} (h : Run cl.Step (fun _ _ _ _ => False) start log t) :
    ∃ st, t = cl.cells st ∧ P log st := by
  induction h with
  | leaf hs => exact init _ hs
  | step _ rel ih =>
    obtain ⟨st, rfl, p⟩ := ih
    obtain ⟨c, st', r, header, hlen, same, run, rfl, rfl⟩ := rel
    obtain rfl := cl.cells_inj _ _ same
    exact ⟨cl.after r, rfl, keep _ c st r header hlen p run⟩
  | join _ _ rel => exact rel.elim

end Class

#assert_std_axioms Class.turn_step Class.relation_step Class.history Class.run_inv

end PanZk.Bushel.Kit
