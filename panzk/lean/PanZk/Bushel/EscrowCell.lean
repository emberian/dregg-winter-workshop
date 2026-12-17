import PanZk.Bushel.Cell
import PanZk.Bushel.EscrowProg

/-!
# The escrow class in the recursive cycle

`circuit` is the compiled circuit of the escrow class (`Escrow.padded`) and
`ports` its registration: the fifty-one state words are the cell's state;
each turn publishes the twenty-five words of its call, seven header words
(the 50-byte digest of the signed call, which no program reads) and the
four result words.

`relation_step`: the registered relation relates only steps of the escrow
(`Step`), for every word trace: whatever the trace, the state before is an
escrow state, the published words are a call, a header and that call's
result words, and the state after is `Escrow.step`'s.

`history` is `CycleSound.reaches` at this relation: outside the failure
event an accepted receipt of size `n` is a tree of `n` nodes whose every
Step is a `Step` of the escrow.

`receipt_conserves` is what the semantics gives a receiver of a receipt with
no Join: from vacant starts, the cell the receipt publishes carries the name
its leaf stated, and holds in escrow exactly the net of the units its turns
published as moved.

Not established here. That a principal authorized a call: the context words
of a call are published, and a receiver compares them with the context it
verified for the call whose digest the header carries. The hash claims of
`Escrow` (`VoucherClaim`, `PinClaim`, `ActivateClaim`). `CycleSound.Residual`.
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel
open PanZk.Bushel.Kit (W)
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- The header of a turn: the 50-byte digest of the signed call, as seven
    words. -/
def hdr : Nat := 7

/-- The compiled circuit of the escrow class. -/
def circuit : WordCircuit := progCircuit sg padded

/-- The ports the cycle registers for it. -/
def ports : Ports := Cell.classPorts sg padded hdr 51 4#64

/-- One turn of an escrow cell as a step records it: from the cells of a
    state, publishing a call, a header and the call's result words, to the
    cells of the state `Escrow.step` leaves. -/
def Step (s x t : List W) : Prop :=
  ∃ (c : Call) (st : St) (r : Result) (header : List W), header.length = hdr ∧
    s = st.cells ∧ step c st = some r ∧ x = c.words ++ header ++ r.results ∧ t = r.st.cells

private theorem list_eq_range (l : List W) (n : Nat) (h : l.length = n) :
    l = (List.range n).map fun i => l.getD i 0 := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- A turn of the compiled class from fifty-one state words is a step of the
    escrow. -/
theorem turn_step {s x t : List W} (h : Cell.Turn sg padded hdr 51 s x t) (len : s.length = 51) :
    Step s x t := by
  obtain ⟨args, header, cells, alen, hlen, run, rfl, rfl⟩ := h
  have ea : args = (Call.ofFn fun i => args.getD i 0).words := by
    rw [Call.words_ofFn]
    exact list_eq_range args 25 alen
  have es : s = (St.ofFn fun i => s.getD i 0).cells := by
    rw [St.cells_ofFn]
    exact list_eq_range s 51 len
  generalize Call.ofFn (fun i => args.getD i 0) = c at ea
  generalize St.ofFn (fun i => s.getD i 0) = st at es
  subst ea es
  rw [padded_run] at run
  have run' : (escrowProg.run sg (env c st)).1 = some cells := run
  rw [run_words] at run'
  cases hs : step c st with
  | none => rw [hs] at run'; cases run'
  | some r =>
    rw [hs] at run'
    obtain rfl : r.cells = cells := Option.some.inj run'
    exact ⟨c, st, r, header, hlen, rfl, hs, rfl, rfl⟩

/-- **The registered relation of the escrow's circuit relates only steps of
    the escrow**, for every state, published words and successor. No
    assumption is made about how the trace was produced. -/
theorem relation_step {s x t : List W} (h : Relation circuit ports s x t) : Step s x t := by
  have len : s.length = 51 := by
    obtain ⟨w, -, -, rfl, -, -⟩ := h
    simp [ports, Cell.classPorts, Cell.ports]
  exact turn_step
    (Cell.relation_turn sg padded padded_ok hdr 51 (by decide) (by rw [padded_tmp]; decide) 4#64
      padded_ticks h) len

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : Keys ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}
  {J : List W → List W → List W → List W → Prop}

/-- **The history of an escrow cell.** Outside the failure event, an
    accepted receipt of size `n` under a registration of the escrow's
    circuit is the root of a tree with `n` inner nodes: every leaf at a
    start the registration admits, every Step a step of the escrow, every
    Join an application of the registered join relation, and the tree
    digest is the receipt's.

    Undischarged premise: `Residual` (its docstring names who discharges
    each field). -/
theorem history
    (res : Residual (Relation circuit ports) J L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Relation circuit ports) J L H G keys play κ count coins) :
    ∃ log : Log, log.size = PanZk.Zkvm.CycleCounter.value count ∧
      Run Step J (e.start a) log f.state ∧ log.digest L H G = f.digest := by
  obtain ⟨log, n, run, d⟩ := reaches res accepted clean
  exact ⟨log, n, run.mono (fun _ _ _ r => relation_step r) (fun _ _ _ _ j => j), d⟩

/-! ## What a history without Joins conserves -/

/-- The units one turn published as moved: the amount word of its delta
    when it emitted one. -/
def netOf (x : List W) : Int :=
  if x.getD (25 + hdr + 3) 0 = 1 then (x.getD (25 + hdr + 1) 0).toInt else 0

/-- The net of the units the Steps of a log published as moved. -/
def moved : Log → Int
  | .leaf _ => 0
  | .step p x _ => moved p + netOf x
  | .join l r _ _ => moved l + moved r

/-- The start a log's first leaf stated. -/
def origin : Log → List W
  | .leaf s => s
  | .step p _ _ => origin p
  | .join l _ _ _ => origin l

private theorem getD_after (a b : List W) (j : Nat) :
    (a ++ b).getD (a.length + j) 0 = b.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem netOf_step (c : Call) (r : Result) (header : List W) (h : header.length = hdr) :
    netOf (c.words ++ header ++ r.results) = net r := by
  have len : (c.words ++ header).length = 32 := by
    rw [List.length_append, h]
    rfl
  have at3 := getD_after (c.words ++ header) r.results 3
  have at1 := getD_after (c.words ++ header) r.results 1
  rw [len] at at3 at1
  unfold netOf net
  rw [show 25 + hdr + 3 = 32 + 3 from rfl, show 25 + hdr + 1 = 32 + 1 from rfl, at3, at1]
  rfl

/-- **A history without Joins conserves the escrowed units.** If every leaf
    is a vacant cell, the state a history of escrow steps reaches is an
    escrow state that meets `Inv`, carries the name the leaf stated, and
    holds in escrow exactly the net of the units its turns published as
    moved: the budget an opening took in, less everything paid out since.

    `vacant` is a fact about the starts a registration admits; the
    registration's start predicate discharges it. -/
theorem run_conserves {start : List W → Prop}
    (vacant : ∀ s, start s → ∃ st : St, s = st.cells ∧ st.seq = 0)
    {log : Log} {t : List W} (h : Run Step (fun _ _ _ _ => False) start log t) :
    ∃ st st0 : St, t = st.cells ∧ origin log = st0.cells ∧ st0.seq = 0 ∧ st.self = st0.self ∧
      Inv st ∧ (escrowed st : Int) = moved log := by
  induction h with
  | leaf hs =>
    obtain ⟨st, rfl, z⟩ := vacant _ hs
    refine ⟨st, st, rfl, rfl, z, rfl, fun nz => absurd z nz, ?_⟩
    rw [escrowed_vacant st z]
    rfl
  | step _ rel ih =>
    obtain ⟨st, st0, rfl, o, z, self, inv, sum⟩ := ih
    obtain ⟨c, st', r, header, hlen, same, run, rfl, rfl⟩ := rel
    obtain rfl := St.cells_inj same
    obtain ⟨inv', sum'⟩ := step_conserves run inv
    refine ⟨r.st, st0, rfl, o, z, (step_self run).trans self, inv', ?_⟩
    show _ = moved _ + netOf _
    rw [netOf_step c r header hlen, sum', sum]
  | join _ _ rel => exact rel.elim

/-- **What a receipt of an escrow cell says.** Under a registration of the
    escrow's circuit with no Join key whose starts are vacant cells, outside
    the failure event: an accepted receipt of size `n` has a history of `n`
    steps of the escrow whose digest is the receipt's, the state it
    publishes is an escrow state with the name its leaf stated, and the
    units that state holds in escrow are the net of the units the `n` turns
    published as moved.

    Undischarged premises: `Residual`, and `vacant` (the registration's
    start predicate). -/
theorem receipt_conserves
    (res : Residual (Relation circuit ports) (fun _ _ _ _ => False) L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Relation circuit ports) (fun _ _ _ _ => False) L H G keys play κ
      count coins)
    (vacant : ∀ s, e.start a s → ∃ st : St, s = st.cells ∧ st.seq = 0) :
    ∃ (log : Log) (st st0 : St), log.size = PanZk.Zkvm.CycleCounter.value count ∧
      log.digest L H G = f.digest ∧ f.state = st.cells ∧ origin log = st0.cells ∧
      st.self = st0.self ∧ Inv st ∧ (escrowed st : Int) = moved log := by
  obtain ⟨log, n, run, d⟩ := history res accepted clean
  obtain ⟨st, st0, eq, o, _, self, inv, sum⟩ := run_conserves vacant run
  exact ⟨log, st, st0, n, d, eq, o, self, inv, sum⟩

#assert_std_axioms turn_step relation_step history run_conserves receipt_conserves

end PanZk.Bushel.Escrow
