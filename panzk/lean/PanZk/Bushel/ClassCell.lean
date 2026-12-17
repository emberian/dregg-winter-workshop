import PanZk.Bushel.Cell
import PanZk.Bushel.ClassKit
import PanZk.Zkvm.CycleLanes

/-!
# A class of the kit in the recursive cycle

`Class` is everything the cycle needs of a class written with the kit
(`PanZk.Bushel.ClassKit`): its two sides (`Shape`), its table of operations
and of program arms, how calls, states and results are words, and the four
facts a class proves about its own program: the table computes the step
(`run`, from `dispatch_run`), it passes the compiler's check (`ok`), every
path takes at most three ticks (`ticks`), and the layout equations.

From those, once for every class:

* `circuit`, `ports`, `hashPorts`: what the cycle registers, the program
  padded to the small bucket under the cell ports (`Cell.classPorts`), and
  the class's hash ports (`hashes`) at the words of those ports;
* `relation_step`: the registered relation relates only steps of the class
  (`Step h`): whatever the word trace, the state before is a state of the
  class, the published words are a call, a header and that call's result
  words, the state after is the step's, and every hash port of the class
  holds of the call's words and the state's (`Ported`), for the image `h`
  the registration computes (`CycleWork.portHash perm` for a registration
  of the cycle). `relation_step_nil` is its instance for a class with no
  hash port at the relation without hashes;
* `history`: `CycleSound.reaches` at that relation;
* `run_inv`: a property of states that every step keeps holds of the state
  a history without Joins reaches;
* `vacant`, `cells_vacant`: the state of all zero words, the constant start
  of a registration that serves every cell of the class.

A class file is then its step, its program, one `Class` value and the
theorems about its step.

Hash ports. The program of a class computes no hash. A class that needs one
declares a port (`Port`): some argument words of every call are the first
words of the image of some argument and state words. The caller computes
them off the circuit, the registration states them as an equation on every
step (`CycleLanes.Hashed`), and an arm that needs the claim compares its own
words with them in a guard. The port holds on every call of every operation,
so its Keccak instances are paid on every step.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound
open PanZk.Zkvm.CycleLanes (HashPort Hashed)
open PanZk.Compile.Proc (encodeP nPortsP)

set_option autoImplicit false

/-! ## Hash ports of a class -/

/-- A word a hash port of a class reads: argument word `i` of the call, or
    word `j` of the state before it. -/
inductive Src where
  | arg (i : Nat)
  | cell (j : Nat)
  deriving DecidableEq, Repr

/-- The word is an argument word of `nargs` or a state word of `k`. -/
def Src.fits (nargs k : Nat) : Src → Bool
  | .arg i => decide (i < nargs)
  | .cell j => decide (j < k)

/-- The word in a call's argument words `args` and a state's cells `cells`. -/
def Src.read (args cells : List W) : Src → W
  | .arg i => args.getD i 0
  | .cell j => cells.getD j 0

/-- The word's index in a trace under the cell ports (`Cell.ports`):
    argument `i` is word `i`, state word `j` is word `nargs + tmp + j`. -/
def Src.index (nargs tmp : Nat) : Src → Nat
  | .arg i => i
  | .cell j => nargs + tmp + j

/-- A hash port of a class: on every call, the argument words at `output`
    are the first words of the image of the words at `input`. -/
structure Port where
  input : List Src
  output : List Nat
  deriving DecidableEq, Repr

/-- The port reads argument and state words of a class with `nargs`
    argument words and `k` state words, and states argument words. -/
def Port.fits (nargs k : Nat) (q : Port) : Bool :=
  q.input.all (Src.fits nargs k) && q.output.all fun i => decide (i < nargs)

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
  hashes : List Port := []
  hashes_fit : ∀ q ∈ hashes, q.fits K.sg.nargs k = true := by decide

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

/-- The hash ports the cycle registers for it: the class's `hashes` at the
    trace words of `ports`. -/
def hashPorts : List HashPort :=
  cl.hashes.map fun q => ⟨q.input.map (Src.index cl.K.sg.nargs (progTmp cl.K.sg cl.padded)), q.output⟩

/-- The class's step. -/
def stepOf (c : C) (s : S) : Option R := step cl.K.tag cl.K.refuse cl.arms c s

/-- Every hash port of the class holds of call `c` on state `st`, for the
    image `h`: its output words of the call are the first words of `h` of
    its input words. -/
def Ported (h : List W → List W) (c : C) (st : S) : Prop :=
  ∀ q ∈ cl.hashes, q.output.map (fun i => (cl.words c).getD i 0) =
    (h (q.input.map (Src.read (cl.words c) (cl.cells st)))).take q.output.length

/-- One turn of a cell of the class as a step records it, for the image `h`
    of its hash ports: from the cells of a state, publishing a call, a
    header and the call's result words, to the cells of the state the step
    leaves; and the call's words meet every hash port of the class. -/
def Step (h : List W → List W) (s x t : List W) : Prop :=
  ∃ (c : C) (st : S) (r : R) (header : List W), header.length = cl.hdr ∧
    s = cl.cells st ∧ cl.stepOf c st = some r ∧
    x = cl.words c ++ header ++ cl.results r ∧ t = cl.cells (cl.after r) ∧ cl.Ported h c st

/-- A class with no hash port meets its ports for every image. -/
theorem ported_nil (none : cl.hashes = []) (h : List W → List W) (c : C) (st : S) :
    cl.Ported h c st := by
  intro q mem
  rw [none] at mem
  cases mem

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
    class whose call has `nargs` words, its hash ports aside. -/
private theorem turn_of {s x t : List W} (h : Cell.Turn cl.K.sg cl.padded cl.hdr cl.k s x t)
    (len : s.length = cl.k) :
    ∃ (c : C) (st : S) (r : R) (header : List W), header.length = cl.hdr ∧
      s = cl.cells st ∧ cl.stepOf c st = some r ∧
      x = cl.words c ++ header ++ cl.results r ∧ t = cl.cells (cl.after r) ∧
      (cl.words c).length = cl.K.sg.nargs := by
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
    refine ⟨c, st, r, header, hlen, rfl, hs, ?_, ?_, alen⟩
    · rw [List.drop_left' (cl.cells_len _)]
    · rw [List.take_left' (cl.cells_len _)]

/-- **The registered relation of a class's circuit relates only steps of the
    class**, for every state, published words and successor, and for every
    image `h` of the hash ports: a trace that satisfies the circuit, its
    fixed words and its hash ports is a step whose call meets every port of
    the class at `h`. No assumption is made about how the trace was
    produced. -/
theorem relation_step {h : List W → List W} {s x t : List W}
    (hr : Hashed.Relation h cl.circuit cl.ports cl.hashPorts s x t) : cl.Step h s x t := by
  obtain ⟨w, ⟨sat, fixed, hp⟩, hs, hx, ht⟩ := hr
  have len : s.length = cl.k := by
    rw [← hs]
    simp [ports, Cell.classPorts, Cell.ports]
  have tmp : cl.hdr ≤ progTmp cl.K.sg cl.padded := by
    have := cl.hdr_le
    unfold progTmp
    omega
  obtain ⟨c, st, r, header, hlen, es, run, ex, et, wlen⟩ := cl.turn_of
    (Cell.relation_turn cl.K.sg cl.padded cl.padded_ok cl.hdr cl.k cl.k_le tmp 4#64
      cl.padded_ticks ⟨w, sat, fixed, hs, hx, ht⟩) len
  refine ⟨c, st, r, header, hlen, es, run, ex, et, ?_⟩
  have arg : ∀ i, i < cl.K.sg.nargs → (cl.words c).getD i 0 = w i := by
    intro i hi
    have e1 : x.getD i 0 = (cl.words c).getD i 0 := by
      rw [ex, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    have pi : cl.ports.pub[i]? = some i := by
      show (List.range cl.K.sg.nargs ++ _ ++ _)[i]? = some i
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp [hi]
    have e2 : x.getD i 0 = w i := by
      rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_map, pi]
      rfl
    rw [← e1, e2]
  have cell : ∀ j, j < cl.k →
      (cl.cells st).getD j 0 = w (cl.K.sg.nargs + progTmp cl.K.sg cl.padded + j) := by
    intro j hj
    rw [← es, ← hs]
    simp [ports, Cell.classPorts, Cell.ports, List.getD_eq_getElem?_getD, hj]
  intro q mem
  have fit := cl.hashes_fit q mem
  simp only [Port.fits, Bool.and_eq_true, List.all_eq_true] at fit
  have hq := hp _ (List.mem_map_of_mem (f := fun q : Port =>
    (⟨q.input.map (Src.index cl.K.sg.nargs (progTmp cl.K.sg cl.padded)), q.output⟩ : HashPort)) mem)
  have o : q.output.map (fun i => (cl.words c).getD i 0) = q.output.map w :=
    List.map_congr_left fun i hi => arg i (of_decide_eq_true (fit.2 i hi))
  have ins : q.input.map (Src.read (cl.words c) (cl.cells st)) =
      (q.input.map (Src.index cl.K.sg.nargs (progTmp cl.K.sg cl.padded))).map w := by
    rw [List.map_map]
    apply List.map_congr_left
    intro y hy
    have fy := fit.1 y hy
    cases y with
    | arg i => exact arg i (of_decide_eq_true fy)
    | cell j => exact cell j (of_decide_eq_true fy)
  rw [o, ins]
  exact hq

/-- **A class with no hash port**: the registered relation without hashes
    relates only steps of the class, at every image. The instance of
    `relation_step` by `Hashed.relation_nil`. -/
theorem relation_step_nil (none : cl.hashes = []) (h : List W → List W) {s x t : List W}
    (hr : Relation cl.circuit cl.ports s x t) : cl.Step h s x t := by
  apply cl.relation_step
  rw [hashPorts, none]
  exact (Hashed.relation_nil h _ _ s x t).2 hr

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}
  {J : List W → List W → List W → List W → Prop}

/-- **The history of a cell of the class.** Outside the failure event, an
    accepted receipt of size `n` under a registration of the class's circuit
    and hash ports is the root of a tree with `n` inner nodes: every leaf at
    a start the registration admits, every Step a step of the class whose
    call meets the class's hash ports at `h`, every Join an application of
    the registered join relation, and the tree digest is the receipt's.

    Undischarged premise: `Residual` (its docstring names who discharges
    each field; its Step field at `h := CycleWork.portHash perm` is
    `CycleStep.step_field`, whose own premise is the Keccak coprocessor
    computing `perm`). -/
theorem history {h : List W → List W}
    (res : Residual (Hashed.Relation h cl.circuit cl.ports cl.hashPorts) J L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h cl.circuit cl.ports cl.hashPorts) J L H G keys play κ
      count coins) :
    ∃ log : Log, log.size = PanZk.Zkvm.CycleCounter.value count ∧
      Run (cl.Step h) J (e.start a) log f.state ∧ log.digest L H G = f.digest := by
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
theorem run_inv {h : List W → List W} {start : List W → Prop} (P : Log → S → Prop)
    (init : ∀ s, start s → ∃ st, s = cl.cells st ∧ P (.leaf s) st)
    (keep : ∀ (p : Log) (c : C) (st : S) (r : R) (header : List W), header.length = cl.hdr →
      P p st → cl.stepOf c st = some r →
      P (.step p (cl.words c ++ header ++ cl.results r) (cl.cells (cl.after r))) (cl.after r))
    {log : Log} {t : List W} (hr : Run (cl.Step h) (fun _ _ _ _ => False) start log t) :
    ∃ st, t = cl.cells st ∧ P log st := by
  induction hr with
  | leaf hs => exact init _ hs
  | step _ rel ih =>
    obtain ⟨st, rfl, p⟩ := ih
    obtain ⟨c, st', r, header, hlen, same, run, rfl, rfl, -⟩ := rel
    obtain rfl := cl.cells_inj _ _ same
    exact ⟨cl.after r, rfl, keep _ c st r header hlen p run⟩
  | join _ _ rel => exact rel.elim

/-- **The circuit fits the `WPRG` format** once `progWordCost`, one number read off the syntax of
its word region, fits 32 bits. -/
theorem circuit_fits (h : progWordCost cl.K.sg cl.padded < 2 ^ 32) : cl.circuit.FitsU32 :=
  compileBushelProg_fitsU32 _ _ cl.padded_ok (progCircuit_countsFit _ _ h)

/-- **Soundness for the emitted bytes.** Any circuit decoded from the `WPRG` bytes of the circuit
is the circuit, so its satisfying traces carry the run of the padded program on their output
ports (`compileBushelProg_bytes_sound`). -/
theorem bytes_sound (h : progWordCost cl.K.sg cl.padded < 2 ^ 32) (C : WordCircuit)
    (hdec : decodeWordCircuitWprg (encodeWordCircuitWprg cl.circuit) = .ok C)
    (args cells tmp : List W) (clock : W)
    (hargs : args.length = (cl.K.sg).nargs) (hcells : cells.length = (cl.K.sg).ncells)
    (htmp : tmp.length = progTmp cl.K.sg cl.padded)
    (hcl : 1 + (cl.padded.run cl.K.sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : C.Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout cl.K.sg cl.padded)),
      (w i.val).toNat = encodeP (progLayout cl.K.sg cl.padded) (progIn args cells tmp clock) i) :
    ∀ j : Fin (nPortsP (progLayout cl.K.sg cl.padded)),
      (w (C.outputOffset + j.val)).toNat =
        encodeP (progLayout cl.K.sg cl.padded)
          (progOut cl.K.sg cl.padded args cells tmp clock) j :=
  compileBushelProg_bytes_sound _ _ cl.padded_ok (progCircuit_countsFit _ _ h) C hdec args cells tmp
    clock hargs hcells htmp hcl w hsat hin

end Class

/-! ## Joins of a class -/

/-- The Joins of a class as the cycle registers them (`Cycle::register_tree`):
    a table of kinds on the class's states and the program that computes it
    (`joinProg`). The Join program has one argument word, the kind, and
    `2 * k` cells: the left child's state then the right child's. It writes
    the joined state over the right child's, and publishes its one word. -/
structure Join {C S R Y : Type} (cl : Class C S R Y) where
  parms : List JArm
  arms : List (W × JoinArm S)
  run : ∀ (tag : W) (l r : S),
    ((joinProg parms).run ⟨1, 2 * cl.k, 8192#64⟩ (opEnv [tag] (cl.cells l ++ cl.cells r))).1 =
      (joinStep arms tag l r).map fun t => cl.cells l ++ cl.cells t
  ok : (joinProg parms).ok ⟨1, 2 * cl.k, 8192#64⟩ = true
  ticks : (joinProg parms).maxTicks ≤ 3

namespace Join

variable {C S R Y : Type} {cl : Class C S R Y} (j : Join cl)

/-- One argument word and `2 * k` cells. -/
def sg (_ : Join cl) : ProgSig := ⟨1, 2 * cl.k, 8192#64⟩

/-- The Join program padded to the small bucket: the form that is compiled. -/
def padded : BushelProg := padProg .small (joinProg j.parms)

/-- The compiled circuit of the class's Joins. -/
def circuit : WordCircuit := progCircuit j.sg j.padded

/-- The ports the cycle registers for it: state in, the two children's
    states; state out, the cells of the right child's after the call. -/
def ports : Ports := Cell.joinClassPorts j.sg j.padded 0 cl.k 4#64

/-- One Join as a node records it: the two children's states together are a
    left and a right state of the class that the kind `tag` joins; the node
    publishes `tag` and continues with the state that kind leaves. -/
def Rel (l r x t : List W) : Prop :=
  ∃ (tag : W) (a b c : S), l ++ r = cl.cells a ++ cl.cells b ∧ joinStep j.arms tag a b = some c ∧
    x = [tag] ∧ t = cl.cells c

theorem padded_run (e : List W) :
    j.padded.run j.sg e =
      (((joinProg j.parms).run j.sg e).1, ((joinProg j.parms).run j.sg e).2.1, 3) :=
  BushelProg.padTo_run j.sg (joinProg j.parms) 3 e j.ticks

theorem padded_ok : j.padded.ok j.sg = true := padProg_ok _ _ _ j.ok

theorem padded_ticks (e : List W) : 1 + (j.padded.run j.sg e).2.2 ≤ (4#64 : BitVec 64).toNat := by
  rw [j.padded_run]
  show 1 + 3 ≤ 4
  decide

/-- A list of `2 * k` words is its first `k` followed by its last `k`. -/
private theorem list_halves (m : List W) (k : Nat) (h : m.length = 2 * k) :
    m = ((List.range k).map fun i => m.getD i 0) ++ (List.range k).map fun i => m.getD (k + i) 0 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < m.length by omega)]
  · by_cases hi2 : i < 2 * k
    · rw [List.getElem?_append_right (by simp; omega)]
      have small : i - k < k := by omega
      simp [small, List.getD_eq_getElem?_getD, show k + (i - k) = i by omega,
        List.getElem?_eq_getElem (show i < m.length by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- **The registered Join relation of a class's Join circuit relates only
    Joins of the class** (`Rel`), for every two child states, published
    words and joined state. No assumption is made about how the trace was
    produced. -/
theorem relation_join {l r x t : List W} (h : JoinRelation j.circuit j.ports l r x t) :
    j.Rel l r x t := by
  have len : (l ++ r).length = 2 * cl.k := by
    obtain ⟨w, -, -, e, -, -⟩ := h
    rw [← e]
    simp [ports, Cell.joinClassPorts, Cell.joinPorts, Cell.ports]
  obtain ⟨args, header, cells, alen, hlen, run, rfl, rfl⟩ :=
    Cell.relation_join j.sg j.padded j.padded_ok 0 cl.k (Nat.le_refl _) (Nat.zero_le _) 4#64
      j.padded_ticks h
  obtain ⟨tag, rfl⟩ : ∃ tag, args = [tag] := by
    match args, alen with
    | [tag], _ => exact ⟨tag, rfl⟩
  obtain rfl : header = [] := List.eq_nil_of_length_eq_zero hlen
  have split : l ++ r = cl.cells (cl.ofCells fun i => (l ++ r).getD i 0) ++
      cl.cells (cl.ofCells fun i => (l ++ r).getD (cl.k + i) 0) := by
    rw [cl.cells_of, cl.cells_of]
    exact list_halves (l ++ r) cl.k len
  generalize cl.ofCells (fun i => (l ++ r).getD i 0) = a at split
  generalize cl.ofCells (fun i => (l ++ r).getD (cl.k + i) 0) = b at split
  rw [j.padded_run] at run
  have run' : ((joinProg j.parms).run j.sg (opEnv [tag] (l ++ r ++
      List.replicate (j.sg.ncells - 2 * cl.k) 0#64))).1 = some cells := run
  have z : j.sg.ncells - 2 * cl.k = 0 := Nat.sub_self _
  rw [z, List.replicate_zero, List.append_nil, split] at run'
  have run'' := (j.run tag a b).symm.trans run'
  cases hs : joinStep j.arms tag a b with
  | none => rw [hs] at run''; cases run''
  | some c =>
    rw [hs] at run''
    obtain rfl : cl.cells a ++ cl.cells c = cells := Option.some.inj run''
    refine ⟨tag, a, b, c, split, hs, ?_, ?_⟩
    · rw [List.drop_of_length_le (by simp [cl.cells_len]; omega)]
      rfl
    · rw [List.drop_left' (cl.cells_len _), List.take_of_length_le (by rw [cl.cells_len]; exact Nat.le_refl _)]

/-- A Join whose left child's state is a state of the class joins that state
    with a state of the class. -/
theorem Rel.at {j : Join cl} {l r x t : List W} (h : j.Rel l r x t) {a : S} (hl : l = cl.cells a) :
    ∃ (tag : W) (b c : S), r = cl.cells b ∧ joinStep j.arms tag a b = some c ∧ x = [tag] ∧
      t = cl.cells c := by
  obtain ⟨tag, a', b, c, e, js, rfl, rfl⟩ := h
  subst hl
  obtain ⟨ea, eb⟩ := List.append_inj e (by rw [cl.cells_len, cl.cells_len])
  obtain rfl := cl.cells_inj _ _ ea
  exact ⟨tag, b, c, eb, js, rfl, rfl⟩

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **A property every step and every Join keeps holds along a history.**
    `P log st`: a property of a history's published words and the state it
    reaches. If it holds of every leaf the registration admits, every step
    of the class extends it, and every Join of the class combines it, then
    it holds of the state any history of the registered relations reaches,
    which is a state of the class. The history is one of the compiled
    circuits' relations, the Steps' with the class's hash ports at any
    image `h`: nothing is assumed about its Steps and Joins. -/
theorem tree_inv {h : List W → List W} {start : List W → Prop} (P : Log → S → Prop)
    (init : ∀ s, start s → ∃ st, s = cl.cells st ∧ P (.leaf s) st)
    (keep : ∀ (p : Log) (c : C) (st : S) (r : R) (header : List W), header.length = cl.hdr →
      P p st → cl.stepOf c st = some r →
      P (.step p (cl.words c ++ header ++ cl.results r) (cl.cells (cl.after r))) (cl.after r))
    (joined : ∀ (pl pr : Log) (tag : W) (l r t : S), P pl l → P pr r →
      joinStep j.arms tag l r = some t → P (.join pl pr [tag] (cl.cells t)) t)
    {log : Log} {t : List W}
    (hr : Run (Hashed.Relation h cl.circuit cl.ports cl.hashPorts) (JoinRelation j.circuit j.ports)
      start log t) :
    ∃ st, t = cl.cells st ∧ P log st := by
  induction hr with
  | leaf hs => exact init _ hs
  | step _ rel ih =>
    obtain ⟨st, rfl, p⟩ := ih
    obtain ⟨c, st', r, header, hlen, same, run, rfl, rfl, -⟩ := cl.relation_step rel
    obtain rfl := cl.cells_inj _ _ same
    exact ⟨cl.after r, rfl, keep _ c st r header hlen p run⟩
  | join _ _ rel ihl ihr =>
    obtain ⟨a, rfl, pa⟩ := ihl
    obtain ⟨b, rfl, pb⟩ := ihr
    obtain ⟨tag, b', c, eb, js, rfl, rfl⟩ := (j.relation_join rel).at rfl
    obtain rfl := cl.cells_inj _ _ eb
    exact ⟨c, rfl, joined _ _ tag a b c pa pb js⟩

/-- **The history of a cell of a class with Joins.** Outside the failure
    event, an accepted receipt of size `n` under a registration of the
    class's circuit and its Join circuit is the root of a tree with `n`
    inner nodes over the registered relations, and `tree_inv` applies to it.

    Undischarged premise: `Residual` (its docstring names who discharges
    each field; `CycleJoin`'s last example fills `base`, `step`, `join` and
    `shared` for a tree registration). -/
theorem history {h : List W → List W}
    (res : Residual (Hashed.Relation h cl.circuit cl.ports cl.hashPorts)
      (JoinRelation j.circuit j.ports) L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h cl.circuit cl.ports cl.hashPorts)
      (JoinRelation j.circuit j.ports) L H G keys play κ count coins) :
    ∃ log : Log, log.size = PanZk.Zkvm.CycleCounter.value count ∧
      Run (Hashed.Relation h cl.circuit cl.ports cl.hashPorts) (JoinRelation j.circuit j.ports)
        (e.start a) log f.state ∧ log.digest L H G = f.digest :=
  reaches res accepted clean

/-- **The circuit fits the `WPRG` format** once `progWordCost`, one number read off the syntax of
its word region, fits 32 bits. -/
theorem circuit_fits (h : progWordCost j.sg j.padded < 2 ^ 32) : j.circuit.FitsU32 :=
  compileBushelProg_fitsU32 _ _ j.padded_ok (progCircuit_countsFit _ _ h)

/-- **Soundness for the emitted bytes.** Any circuit decoded from the `WPRG` bytes of the circuit
is the circuit, so its satisfying traces carry the run of the padded program on their output
ports (`compileBushelProg_bytes_sound`). -/
theorem bytes_sound (h : progWordCost j.sg j.padded < 2 ^ 32) (C : WordCircuit)
    (hdec : decodeWordCircuitWprg (encodeWordCircuitWprg j.circuit) = .ok C)
    (args cells tmp : List W) (clock : W)
    (hargs : args.length = (j.sg).nargs) (hcells : cells.length = (j.sg).ncells)
    (htmp : tmp.length = progTmp j.sg j.padded)
    (hcl : 1 + (j.padded.run j.sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : C.Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout j.sg j.padded)),
      (w i.val).toNat = encodeP (progLayout j.sg j.padded) (progIn args cells tmp clock) i) :
    ∀ q : Fin (nPortsP (progLayout j.sg j.padded)),
      (w (C.outputOffset + q.val)).toNat =
        encodeP (progLayout j.sg j.padded) (progOut j.sg j.padded args cells tmp clock) q :=
  compileBushelProg_bytes_sound _ _ j.padded_ok (progCircuit_countsFit _ _ h) C hdec args cells tmp
    clock hargs hcells htmp hcl w hsat hin

end Join

#assert_std_axioms Class.ported_nil Class.relation_step Class.relation_step_nil Class.history
  Class.run_inv
#assert_std_axioms Join.relation_join Join.Rel.at Join.tree_inv Join.history
#assert_std_axioms Class.circuit_fits Class.bytes_sound Join.circuit_fits Join.bytes_sound

/-! ## Where a cell's sequence number and name are -/

/-- Where a class keeps, among its state words, the sequence number (`0` in
    a vacant cell) and the seven words of the name its opening call gave the
    cell. A runtime that keeps cells at addresses (an account's key, an
    ordering domain's key) reads these words to bind an open cell to its
    address: the class writes the name from the opening call's operands and
    never changes it, and the runtime compares it with the address. -/
structure Named {C S R Y : Type} (cl : Class C S R Y) where
  seq : S → W
  name : S → Name
  seqAt : Nat
  nameAt : Nat
  seq_at : ∀ s, (cl.cells s).getD seqAt 0 = seq s
  name_at : ∀ s, ((cl.cells s).drop nameAt).take 7 = (name s).words

/-- The vacant cell has sequence number `0`. -/
theorem Named.seq_vacant {C S R Y : Type} {cl : Class C S R Y} (n : Named cl) :
    n.seq cl.vacant = 0 := by
  rw [← n.seq_at, cl.cells_vacant, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

#assert_std_axioms Named.seq_vacant

end PanZk.Bushel.Kit
