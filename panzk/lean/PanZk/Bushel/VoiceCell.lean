import PanZk.Bushel.ClassCell
import PanZk.Bushel.Voice

/-!
# The voice class in the recursive cycle: the latch and the stream as a cell history

`cls` is the voice (`PanZk.Bushel.Voice`) as the cycle registers it
(`Kit.Class`): nine state words; each turn publishes the fifteen words of
its call, seven header words and the refusal code. One registration at the
constant start of nine zero words serves every voice: a cell is named by its
`open`.

`said log` is the statements a history made: for each accepted `say`, the
sequence number it was signed at and its seven words, oldest first.

* `run_latch`: along any history without Joins from the vacant start, the
  sequence numbers of `said` strictly increase and stay below the cell's
  next one. So a history holds at most one statement at each sequence
  number (`said_once`): this is the latch.
* `receipt_latch`: the same of an accepted receipt, whose digest is the
  digest of that history.
* `digest_said`: two histories with one digest made the same statements, or
  exhibit a collision of the digest. Two receipts of one voice that differ
  in a statement therefore have different digests: each is a history the
  voice's principal made call by call (`Voice.accepted_voice`), and the
  pair shows two statements in one place.

The Rust `BeltLatch` (`panzk-zkvm/src/lair.rs`) and `EventStream`
(`soonvar.rs`) each keep a hash chain a receiver replays entry by entry;
here the order and the one-per-number property are what the receipt states.
`PanZk.Bushel.Lair.BeltLatch` is a list model of the former.

Not established here: that the caller word of a call is a principal whose
signature was verified (the receiver's check on each published call, as for
the escrow), and `CycleSound.Residual`.
-/

namespace PanZk.Bushel.Voice

open PanZk.Bushel
open PanZk.Bushel.Kit (W Name)
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound
open PanZk.Zkvm.CycleLanes (Hashed)

set_option autoImplicit false

/-- The voice as the cycle registers it. -/
def cls : Kit.Class Call St Result Why where
  K := shape
  k := 9
  hdr := 7
  parms := parms
  arms := arms
  words := Call.words
  ofWords := Call.ofFn
  cells := St.cells
  ofCells := St.ofFn
  results := Result.results
  after := Result.st
  words_of := Call.words_ofFn
  cells_of := St.cells_ofFn
  cells_len := fun _ => rfl
  cells_inj := fun _ _ => St.cells_inj
  env_eq := fun _ _ => rfl
  cells_eq := fun _ => rfl
  run := run_words
  ok := by decide +kernel
  ticks := by decide +kernel
  k_le := by decide
  hdr_le := by decide

/-- The statements a history made: the sequence number and the seven words
    of each accepted `say`, oldest first. -/
def said : Log → List (W × Name)
  | .leaf _ => []
  | .step p x _ =>
    if x.getD 0 0 = 1 ∧ x.getD 22 0 = 0 then
      said p ++ [(x.getD 6 0, Name.ofFn fun i => x.getD (8 + i) 0)]
    else said p
  | .join l _ _ _ => said l

private theorem len7 (l : List W) (h : l.length = 7) : ∃ a b c d e f g, l = [a, b, c, d, e, f, g] := by
  match l, h with
  | [a, b, c, d, e, f, g], _ => exact ⟨a, b, c, d, e, f, g, rfl⟩

theorem said_step (p : Log) (c : Call) (r : Result) (header t : List W) (h : header.length = 7) :
    said (.step p (c.words ++ header ++ r.results) t) =
      if c.tag = 1 ∧ r.why = 0 then said p ++ [(c.seq, c.name)] else said p := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := len7 header h
  rfl

/-- The property a history of a voice keeps: every statement was made at a
    sequence number below the cell's next one, and the statements' sequence
    numbers strictly increase. -/
def Latch (log : Log) (st : St) : Prop :=
  (∀ e ∈ said log, e.1.toNat < st.seq.toNat) ∧
    (said log).Pairwise fun a b => a.1.toNat < b.1.toNat

theorem latch_step (p : Log) (c : Call) (st : St) (r : Result) (header : List W)
    (hlen : header.length = 7) (inv : Latch p st) (run : step c st = some r) :
    Latch (.step p (c.words ++ header ++ r.results) r.st.cells) r.st := by
  obtain ⟨below, incr⟩ := inv
  unfold Latch
  rw [said_step p c r header _ hlen]
  by_cases code : r.why = 0
  · obtain ⟨sq, nx⟩ := accepted_seq ⟨run, code⟩
    by_cases one : c.tag = 1
    · rw [ite_eq_left ⟨one, code⟩]
      refine ⟨fun e he => ?_, ?_⟩
      · rcases List.mem_append.mp he with old | new
        · have := below e old
          omega
        · obtain rfl : e = (c.seq, c.name) := by simpa using new
          show c.seq.toNat < _
          rw [sq]
          omega
      · refine List.pairwise_append.mpr ⟨incr, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        obtain rfl : b = (c.seq, c.name) := by simpa using hb
        show a.1.toNat < c.seq.toNat
        rw [sq]
        exact below a ha
    · rw [ite_eq_right fun h => one h.1]
      exact ⟨fun e he => by have := below e he; omega, incr⟩
  · rw [ite_eq_right fun h => code h.2, step_refused run code]
    exact ⟨below, incr⟩

theorem latch_leaf (s : List W) (st : St) : Latch (.leaf s) st := by
  simp [Latch, said]

variable {start : List W → Prop} {h : List W → List W}

/-- **The latch.** Along a history without Joins of a voice from the vacant
    start, the state reached is a voice state, every statement was made at a
    sequence number below the cell's next one, and the statements' sequence
    numbers strictly increase. -/
theorem run_latch (zeros : ∀ s, start s → s = List.replicate 9 0#64) {log : Log} {t : List W}
    (hr : Run (cls.Step h) (fun _ _ _ _ => False) start log t) :
    ∃ st : St, t = st.cells ∧ Latch log st :=
  cls.run_inv Latch
    (fun s hs => ⟨cls.vacant, (zeros s hs).trans cls.cells_vacant.symm, latch_leaf s _⟩)
    (fun p c st r header hlen inv run => latch_step p c st r header hlen inv run) hr

/-- In a list whose keys strictly increase, two entries with one key are one
    entry. -/
private theorem key_inj {α : Type} (l : List (W × α))
    (incr : l.Pairwise fun a b => a.1.toNat < b.1.toNat) {a b : W × α} (ha : a ∈ l) (hb : b ∈ l)
    (same : a.1 = b.1) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp incr
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := first b hb'
      rw [same] at this
      omega
    · have := first a ha'
      rw [same] at this
      omega
    · exact ih rest ha' hb'

/-- **One statement per sequence number.** Two statements of one history of
    a voice at one sequence number are one statement. -/
theorem said_once (zeros : ∀ s, start s → s = List.replicate 9 0#64) {log : Log} {t : List W}
    (hr : Run (cls.Step h) (fun _ _ _ _ => False) start log t) {a b : W × Name}
    (ha : a ∈ said log) (hb : b ∈ said log) (same : a.1 = b.1) : a = b := by
  obtain ⟨_, _, _, incr⟩ := run_latch zeros hr
  exact key_inj _ incr ha hb same

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **What a receipt of a voice says.** Under a registration of the voice's
    circuit (it has no hash port; `h` is any image) with no Join key at the constant start of nine zero words,
    outside the failure event: an accepted receipt of size `n` has a history
    of `n` steps of the voice whose digest is the receipt's; the state it
    publishes is a voice state; and the statements of that history are in
    strictly increasing sequence numbers below the cell's next one.

    Undischarged premises: `Residual`, and `zeros`, which
    `CycleBase.base_constant` proves for the Base key of a registration at
    `Start::Constant` of nine zero words. -/
theorem receipt_latch
    (res : Residual (Hashed.Relation h cls.circuit cls.ports cls.hashPorts) (fun _ _ _ _ => False)
      L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h cls.circuit cls.ports cls.hashPorts)
      (fun _ _ _ _ => False) L H G keys play κ count coins)
    (zeros : ∀ s, e.start a s → s = List.replicate 9 0#64) :
    ∃ (log : Log) (st : St), log.size = PanZk.Zkvm.CycleCounter.value count ∧
      log.digest L H G = f.digest ∧ f.state = st.cells ∧ Latch log st := by
  obtain ⟨log, n, run, d⟩ := cls.history res accepted clean
  obtain ⟨st, eq, latch⟩ := run_latch zeros run
  exact ⟨log, st, n, d, eq, latch⟩

/-- **A digest names its statements.** Two histories with one digest made
    the same statements, or two of the digest inputs evaluated for them collide. -/
theorem digest_said {u v : Log} (eq : u.digest L H G = v.digest L H G) :
    said u = said v ∨ Dsig.CollisionIn (Node.eval L H G) (u.nodes L H G ++ v.nodes L H G) := by
  rcases Log.inj L H G u v eq with rfl | c
  · exact .inl rfl
  · exact .inr c

#assert_std_axioms said_step latch_step run_latch said_once receipt_latch digest_said


/-- The counters of the class's circuit fit 32 bits: one number read off its entry statement. -/
theorem circuit_cost : progWordCost cls.K.sg cls.padded < 2 ^ 32 := by decide +kernel

/-- The class's circuit fits the `WPRG` format, so its emitted bytes decode to it. -/
theorem circuit_fits : cls.circuit.FitsU32 := cls.circuit_fits circuit_cost

#assert_std_axioms circuit_fits

/-- A voice's sequence number is state word `0` and its name words `2 .. 8`. -/
def named : Kit.Named cls := ⟨St.seq, St.self, 0, 2, fun _ => rfl, fun _ => rfl⟩

end PanZk.Bushel.Voice
