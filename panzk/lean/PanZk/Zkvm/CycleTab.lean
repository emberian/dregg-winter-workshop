import PanZk.Zkvm.CycleSound
import PanZk.Zkvm.CycleLanes
import PanZk.Bushel.TabStepEmit

/-!
# The Bushel tab escrow step as a cycle program

`circuit` is `opCircuit tabStepSrc tabStepBody`, the circuit whose `WPRG`
bytes `tabStepWprg` are `panzk-zkvm/artifacts/tab_step.wprog`
(`circuit_decode`). `ports` are the ports the cycle registers for it.
`CycleTabEmit` writes them as `artifacts/tab_step.ports`, and
`word_ivc::cycle::tab_step` builds its registration from those two files.

`tabStep_sound` holds for every word trace: a trace that satisfies the
circuit and meets the fixed words is one call of `tabStep`. The seven
argument words are not assumed to encode a call. The returned word is
fixed to `1`, so a tag that names no operation has no trace
(`run_no_op`), and the two argument shapes no context produces, a slice
end below its start and an operand on tag `2`, act as the shapes a
context does produce (`run_ceil`, `run_expire`). For the words a context
does produce, the step is `tab_step_prog_step`, the fact
`tab_step_circuit_refines` rests on.

`tabs` is the instance of `CycleSound.reaches_chain` at the relation of
this circuit: outside the failure event an accepted receipt of size `n`
has a history of `n` calls from the registered start with the receipt's
rolling digest. `Call.refused` and `Calls.conserved` are what the
semantics gives along such a history. `tabs` inherits the undischarged
`CycleSound.Residual`.

What the step does not establish: that any principal authorized a call.
The caller, the principal acted for, the slice and the era are published
words chosen by whoever makes the step. `wordCtx` is the `AuthCtx` those
words spell, and `Call.at_context` moves a call to any context with the
same argument words. Checking that such a context was verified is the
receiver's. Completeness (every call has a satisfying trace) is
`bushel_wprg_complete` for encoded calls and is not restated here.
-/

namespace PanZk.Zkvm.CycleTab

open PanZk.Bushel PanZk.Bushel.Examples
open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## Calls as words -/

/-- The operation the first two argument words name. Tag `2` ignores its
    operand, and no other tag is an operation. -/
def opOf (tag operand : BitVec 64) : Option TabOp :=
  if tag = 0#64 then some (.settle operand)
  else if tag = 1#64 then some (.roll operand)
  else if tag = 2#64 then some .expire
  else none

/-- The end of the slice the step uses: `ceil`, or `floor` when the two
    words are out of order. A slice that ends before it starts holds no
    unit, and neither does the slice from `floor` to `floor`. -/
def ceilOf (floor ceil : BitVec 64) : BitVec 64 :=
  if floor.toNat ≤ ceil.toNat then ceil else floor

theorem ceilOf_ge (floor ceil : BitVec 64) : floor.toNat ≤ (ceilOf floor ceil).toNat := by
  unfold ceilOf
  split <;> omega

/-- The call context whose argument words are the given five: `caller`
    holds a grant of `actor` over every object and operation, on the units
    from `floor` to `ceilOf floor ceil`, at era `era`. It is a value of
    `AuthCtx` built from words. Nothing here says a grant was checked. -/
def wordCtx (caller actor floor ceil era : BitVec 64) : AuthCtx where
  caller := caller
  grant := ⟨actor, caller, .any, 18446744073709551615#64, floor, ceilOf floor ceil - floor,
    18446744073709551615#64, []⟩
  target := ⟨0, 0⟩
  verifiedEra := era
  amplifier := none
  discharges := []
  holder_eq := rfl
  live := by
    have h := era.isLt
    show era.toNat ≤ 18446744073709551615
    omega
  no_wrap := by
    have ge := ceilOf_ge floor ceil
    have lt := (ceilOf floor ceil).isLt
    show floor.toNat + (ceilOf floor ceil - floor).toNat < 2 ^ 64
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr ge)]
    omega
  companion_ok := fun _ h => by cases h
  discharges_live := fun _ h => by cases h

theorem wordCtx_actsFor (caller actor floor ceil era : BitVec 64) (bit : Nat) (h : bit < 3) :
    (wordCtx caller actor floor ceil era).actsFor bit = actor := by
  have hd : (wordCtx caller actor floor ceil era).direct
      (wordCtx caller actor floor ceil era).target bit = true := by
    have : bit = 0 ∨ bit = 1 ∨ bit = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [AuthCtx.direct, AuthCtx.applies, GrantScope.covers, AuthGrant.discharged,
        AuthGrant.permits, wordCtx]
  unfold AuthCtx.actsFor AuthCtx.actsForOn
  rw [hd]
  rfl

theorem wordCtx_sliceEnd (caller actor floor ceil era : BitVec 64) :
    (wordCtx caller actor floor ceil era).sliceEnd = ceilOf floor ceil := by
  show floor + (ceilOf floor ceil - floor) = ceilOf floor ceil
  bv_omega

/-- The argument words of `wordCtx` are the words it was built from, with
    the slice end in order. -/
theorem tabArgs_wordCtx (caller actor floor ceil era : BitVec 64) (o : TabOp) :
    tabArgs (wordCtx caller actor floor ceil era) o =
      match o with
      | .settle tick => [0#64, tick, caller, actor, floor, ceilOf floor ceil, era]
      | .roll e => [1#64, e, caller, actor, floor, ceilOf floor ceil, era]
      | .expire => [2#64, 0#64, caller, actor, floor, ceilOf floor ceil, era] := by
  cases o <;>
    simp only [tabArgs, wordCtx_sliceEnd, wordCtx_actsFor _ _ _ _ _ 0 (by decide),
      wordCtx_actsFor _ _ _ _ _ 1 (by decide), wordCtx_actsFor _ _ _ _ _ 2 (by decide)] <;> rfl

/-! ## The program on argument words -/

private theorem ite_fst {α β : Type} (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).1 = if c then a.1 else b.1 := by
  split <;> rfl

/-- Evaluate `tabStepProg` on symbolic words. -/
macro "tab_words" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [tabStepProg, tabRefuse, tabWhy, tabStepSg, opEnv, BushelProg.run, BBody.run,
      BExp.eval, cellsOf, wordCmp, PanZk.Pancake.boolWord, binopW, tabCells,
      List.range_succ, tabStepMem, ite_fst, -BitVec.toNat_sub, $ls,*])

/-- A tag other than `0`, `1`, `2` is rejected. -/
theorem run_no_op (t x ca ac f ce e : BitVec 64) (s : TabState)
    (h0 : t ≠ 0#64) (h1 : t ≠ 1#64) (h2 : t ≠ 2#64) :
    (tabStepProg.run tabStepSg (opEnv [t, x, ca, ac, f, ce, e] (tabStepMem (s, 0#64)))).1 =
      none := by
  tab_words [h0, h1, h2]

/-- The slice end is read only by a settlement that draws from the slice,
    so an end before the start acts as an end at the start. -/
theorem run_ceil (t x ca ac f ce e : BitVec 64) (s : TabState) :
    (tabStepProg.run tabStepSg (opEnv [t, x, ca, ac, f, ce, e] (tabStepMem (s, 0#64)))).1 =
      (tabStepProg.run tabStepSg
        (opEnv [t, x, ca, ac, f, ceilOf f ce, e] (tabStepMem (s, 0#64)))).1 := by
  unfold ceilOf
  split
  · rfl
  · rename_i lt
    obtain ⟨asset, budget, grace, expiry, settled, closed, payer, payee⟩ := s
    by_cases h4 : settled.toNat < x.toNat
    · by_cases h6 : f.toNat ≤ settled.toNat
      · have a : ¬ x.toNat ≤ ce.toNat := by omega
        have b : ¬ x.toNat ≤ f.toNat := by omega
        tab_words [h4, h6, a, b, Nat.not_lt.mpr h6, Nat.lt_of_not_le a, Nat.lt_of_not_le b]
      · tab_words [h4, h6, Nat.lt_of_not_le h6]
    · tab_words [h4]

/-- Tag `2` does not read its operand. -/
theorem run_expire (x ca ac f ce e : BitVec 64) (s : TabState) :
    (tabStepProg.run tabStepSg (opEnv [2#64, x, ca, ac, f, ce, e] (tabStepMem (s, 0#64)))).1 =
      (tabStepProg.run tabStepSg
        (opEnv [2#64, 0#64, ca, ac, f, ce, e] (tabStepMem (s, 0#64)))).1 := by
  tab_words []

/-! ## What a call leaves and publishes -/

abbrev Outcome := StepOutcome TabRefusal (TabState × DeltaVec)

/-- The escrow after a call: the new state when the call is accepted, the
    same state when it is refused. -/
def stateAfter (s : TabState) : Outcome → TabState
  | .accepted (s', _) => s'
  | .refused _ => s

/-- The four result words of a call: the asset and amount of its delta,
    the code of its refusal (`0` when accepted), and its number of deltas. -/
def resultWords : Outcome → List (BitVec 64)
  | .accepted (_, ds) => deltaPort ds ++ [0#64, BitVec.ofNat 64 ds.length]
  | .refused r => [0#64, 0#64, tabWhy r, 0#64]

theorem resultWords_four (r : Outcome) : ∃ a b c d, resultWords r = [a, b, c, d] := by
  match r with
  | .refused _ => exact ⟨_, _, _, _, rfl⟩
  | .accepted (_, []) => exact ⟨_, _, _, _, rfl⟩
  | .accepted (_, [_]) => exact ⟨_, _, _, _, rfl⟩
  | .accepted (_, _ :: _ :: _) => exact ⟨_, _, _, _, rfl⟩

/-- The twelve cells of the total step are the state after the call and
    its result words. -/
theorem total_cells (c : AuthCtx) (q : TabParams) (s : TabState) (o : TabOp) :
    (TabStepTotal.step? c q (s, 0#64) o).map tabStepOut =
      some (tabCells (stateAfter s (tabStep c s o)) ++ resultWords (tabStep c s o)) := by
  show (StepOutcome.toOption (tabTotalStep c q (s, 0#64) o)).map tabStepOut = _
  unfold tabTotalStep
  cases tabStep c s o with
  | accepted v =>
    simp [StepOutcome.toOption, tabStepOut, stateAfter, resultWords]
  | refused r =>
    simp [StepOutcome.toOption, tabStepOut, stateAfter, resultWords, deltaPort]

private def anyParams : TabParams := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, by decide⟩

/-- **The program on any seven argument words.** It accepts exactly the
    words that name an operation, and then commits the state after
    `tabStep` at the context those words spell, with its result words. -/
theorem run_words (t x ca ac f ce e : BitVec 64) (s : TabState) :
    (tabStepProg.run tabStepSg (opEnv [t, x, ca, ac, f, ce, e] (tabStepMem (s, 0#64)))).1 =
      (opOf t x).map fun o =>
        tabCells (stateAfter s (tabStep (wordCtx ca ac f ce e) s o)) ++
          resultWords (tabStep (wordCtx ca ac f ce e) s o) := by
  rw [run_ceil]
  have step := fun o => tab_step_prog_step (wordCtx ca ac f ce e) anyParams (s, 0#64) o
  simp only [tabArgs_wordCtx, total_cells] at step
  unfold opOf
  by_cases h0 : t = 0#64
  · subst h0
    simpa using step (.settle x)
  by_cases h1 : t = 1#64
  · subst h1
    simpa using step (.roll x)
  by_cases h2 : t = 2#64
  · subst h2
    rw [run_expire]
    simpa using step .expire
  · rw [run_no_op _ _ _ _ _ _ _ _ h0 h1 h2]
    simp [h0, h1, h2]

/-- `tabStep` reads a context only through its argument words. -/
theorem tabStep_of_args {c c' : AuthCtx} {o : TabOp} (h : tabArgs c o = tabArgs c' o)
    (s : TabState) : tabStep c s o = tabStep c' s o := by
  have a := tab_step_prog_step c anyParams (s, 0#64) o
  have b := tab_step_prog_step c' anyParams (s, 0#64) o
  rw [h] at a
  obtain ⟨r, hr⟩ := tabTotalStep_accepted c anyParams (s, 0#64) o
  obtain ⟨r', hr'⟩ := tabTotalStep_accepted c' anyParams (s, 0#64) o
  rw [TabStepTotal.step?_eq_some.mpr hr] at a
  rw [TabStepTotal.step?_eq_some.mpr hr', a] at b
  have same : tabStepOut r = tabStepOut r' := Option.some.inj b
  have d := tab_step_decode c anyParams (s, 0#64) o r hr
  have d' := tab_step_decode c' anyParams (s, 0#64) o r' hr'
  rw [same, d'] at d
  exact (Option.some.inj d).symm

#assert_std_axioms run_words
#assert_std_axioms tabStep_of_args

/-! ## The emitted circuit under the registered ports -/

/-- The circuit whose `WPRG` bytes are `tabStepWprg`, the file
    `panzk-zkvm/artifacts/tab_step.wprog`. -/
def circuit : WordCircuit := opCircuit tabStepSrc tabStepBody

theorem circuit_decode : decodeWordCircuitWprg tabStepWprg = .ok circuit :=
  decodeWordCircuitWprg_encode _ tab_step_fits

/-- The ports of a tab step whose output ports start at word `out`.
    Words `0 .. 39` are the input ports: seven arguments, fifteen scratch
    slots, twelve cells, the clock, the `ok` flag, and the return flag,
    returned word, break and continue flags. Words `out .. out + 39` are
    the same ports after the call.

    State: the eight escrow cells. Published: the seven argument words,
    then the four result cells after the call. Fixed: the scratch slots
    and the four result cells before the call at zero, the clock at the
    fuel of the small bucket, the entry flags, and the returned word after
    the call at `1`. -/
def portsAt (out : Nat) : Ports where
  stateIn := [22, 23, 24, 25, 26, 27, 28, 29]
  stateOut := [out + 22, out + 23, out + 24, out + 25, out + 26, out + 27, out + 28, out + 29]
  pub := [0, 1, 2, 3, 4, 5, 6, out + 30, out + 31, out + 32, out + 33]
  fixed := [(7, 0#64), (8, 0#64), (9, 0#64), (10, 0#64), (11, 0#64), (12, 0#64), (13, 0#64),
    (14, 0#64), (15, 0#64), (16, 0#64), (17, 0#64), (18, 0#64), (19, 0#64), (20, 0#64),
    (21, 0#64), (30, 0#64), (31, 0#64), (32, 0#64), (33, 0#64), (34, 4#64), (35, 1#64),
    (36, 0#64), (37, 0#64), (38, 0#64), (39, 0#64), (out + 37, 1#64)]

/-- The ports of the registered tab step, its output ports starting at the
    circuit's first output word. `CycleTabEmit` writes them as
    `panzk-zkvm/artifacts/tab_step.ports`, the file
    `word_ivc::cycle::tab_steps` registers. Proofs name that word as
    `circuit.outputOffset` itself: a definition equal to it would ask the
    kernel to compare the two by evaluating the circuit. -/
def ports : Ports := portsAt circuit.outputOffset

private abbrev padded : BushelProg := padProg .small tabStepProg

private theorem circuit_eq : circuit = progCircuit tabStepSg padded := rfl

private theorem padded_ok : padded.ok tabStepSg = true :=
  padProg_ok _ _ _ (by decide +kernel)

private theorem padded_need : max padded.need 2 = 2 := by
  rw [show padded.need = tabStepProg.need from BushelProg.padTo_need _ _]
  decide

private theorem padded_layout : progLayout tabStepSg padded = ⟨22, 12, tabBase⟩ := by
  unfold progLayout
  rw [padded_need]
  rfl

private theorem padded_tmp : progTmp tabStepSg padded = 15 := by
  unfold progTmp
  rw [padded_need]
  rfl

private theorem padded_run (env : List (BitVec 64)) :
    padded.run tabStepSg env =
      ((tabStepProg.run tabStepSg env).1, (tabStepProg.run tabStepSg env).2.1, 3) :=
  BushelProg.padTo_run tabStepSg tabStepProg 3 env (by decide)

/-- A trace that meets the fixed words carries, on its forty input ports,
    the start state of the program on its seven argument words and eight
    state words. -/
private theorem ports_in (o : Nat) (w : Nat → BitVec 64)
    (fixed : ∀ q ∈ (portsAt o).fixed, w q.1 = q.2) :
    (∀ i : Fin (nPortsP ⟨22, 12, tabBase⟩), (w i.val).toNat =
      encodeP ⟨22, 12, tabBase⟩
        (progIn [w 0, w 1, w 2, w 3, w 4, w 5, w 6]
          (tabStepMem (⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩, 0#64))
          (List.replicate 15 0#64) 4#64) i) ∧ w (o + 37) = 1#64 := by
  simp only [portsAt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at fixed
  obtain ⟨f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f30, f31, f32,
    f33, f34, f35, f36, f37, f38, f39, last⟩ := fixed
  refine ⟨?_, last⟩
  clear last
  rintro ⟨i, hi⟩
  iterate 40 (
    rcases i with _ | i
    · simp [encodeP, encode, nPorts, progIn, stOf, tabStepMem, tabCells, List.replicate, f7, f8,
        f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f30, f31, f32, f33, f34,
        f35, f36, f37, f38, f39])
  simp only [nPortsP] at hi
  omega

/-- The step on ports that start anywhere: the returned word and the
    twelve cells after the call determine the conclusion. -/
private theorem cells_sound (o : Nat) (w : Nat → BitVec 64) (s : TabState)
    (t x ca ac f ce e : BitVec 64)
    (one : w (o + 37) = 1#64)
    (rv : w (o + 37) = accWord ((opOf t x).map fun op =>
      tabCells (stateAfter s (tabStep (wordCtx ca ac f ce e) s op)) ++
        resultWords (tabStep (wordCtx ca ac f ce e) s op)))
    (mem : ∀ k, k < 12 → w (o + (22 + k)) =
      (outMem (tabStepMem (s, 0#64)) ((opOf t x).map fun op =>
        tabCells (stateAfter s (tabStep (wordCtx ca ac f ce e) s op)) ++
          resultWords (tabStep (wordCtx ca ac f ce e) s op))).getD k 0#64) :
    ∃ op, opOf t x = some op ∧
      [w (o + 22), w (o + 23), w (o + 24), w (o + 25), w (o + 26), w (o + 27), w (o + 28),
          w (o + 29)] = tabCells (stateAfter s (tabStep (wordCtx ca ac f ce e) s op)) ∧
      [w (o + 30), w (o + 31), w (o + 32), w (o + 33)] =
        resultWords (tabStep (wordCtx ca ac f ce e) s op) := by
  cases h : opOf t x with
  | none =>
    rw [h, one] at rv
    have zero : (1#64 : BitVec 64) = 0#64 := rv
    exact absurd zero (by decide)
  | some op =>
    simp only [h, Option.map_some, outMem] at mem
    refine ⟨op, rfl, ?_⟩
    generalize tabStep (wordCtx ca ac f ce e) s op = r at mem ⊢
    generalize stateAfter s r = dst at mem ⊢
    obtain ⟨a, b, c, d, res⟩ := resultWords_four r
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := dst
    rw [res] at mem ⊢
    have m0 := mem 0 (by decide)
    have m1 := mem 1 (by decide)
    have m2 := mem 2 (by decide)
    have m3 := mem 3 (by decide)
    have m4 := mem 4 (by decide)
    have m5 := mem 5 (by decide)
    have m6 := mem 6 (by decide)
    have m7 := mem 7 (by decide)
    have m8 := mem 8 (by decide)
    have m9 := mem 9 (by decide)
    have m10 := mem 10 (by decide)
    have m11 := mem 11 (by decide)
    simp [tabCells] at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11
    simp only [tabCells]
    exact ⟨by rw [m0, m1, m2, m3, m4, m5, m6, m7], by rw [m8, m9, m10, m11]⟩

/-- **Every satisfying trace under the registered ports is one call of
    `tabStep`.** For every word trace of the emitted circuit that meets
    the fixed words, the first two argument words name an operation, the
    eight state words after the call are the escrow after `tabStep` on
    that operation, from the state words before the call, at the context
    the five context words spell, and the four published result words are
    that outcome's. No assumption is made about how the trace was
    produced or about any word of it. -/
theorem tabStep_sound (w : Nat → BitVec 64) (sat : circuit.Sat w)
    (fixed : ∀ q ∈ ports.fixed, w q.1 = q.2) :
    ∃ op, opOf (w 0) (w 1) = some op ∧
      [w (circuit.outputOffset + 22), w (circuit.outputOffset + 23),
          w (circuit.outputOffset + 24), w (circuit.outputOffset + 25),
          w (circuit.outputOffset + 26), w (circuit.outputOffset + 27),
          w (circuit.outputOffset + 28), w (circuit.outputOffset + 29)] =
        tabCells (stateAfter ⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩
          (tabStep (wordCtx (w 2) (w 3) (w 4) (w 5) (w 6))
            ⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩ op)) ∧
      [w (circuit.outputOffset + 30), w (circuit.outputOffset + 31),
          w (circuit.outputOffset + 32), w (circuit.outputOffset + 33)] =
        resultWords (tabStep (wordCtx (w 2) (w 3) (w 4) (w 5) (w 6))
          ⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩ op) := by
  obtain ⟨given, one⟩ := ports_in circuit.outputOffset w fixed
  have hin : ∀ i : Fin (nPortsP (progLayout tabStepSg padded)),
      (w i.val).toNat = encodeP (progLayout tabStepSg padded)
        (progIn [w 0, w 1, w 2, w 3, w 4, w 5, w 6]
          (tabStepMem (⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩, 0#64))
          (List.replicate 15 0#64) 4#64) i := by
    rw [padded_layout]
    exact given
  have run := padded_run (opEnv [w 0, w 1, w 2, w 3, w 4, w 5, w 6]
    (tabStepMem (⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩, 0#64)))
  rw [circuit_eq] at sat
  obtain ⟨rv, mem⟩ := compileBushelProg_wprg_ports tabStepSg padded padded_ok
    [w 0, w 1, w 2, w 3, w 4, w 5, w 6]
    (tabStepMem (⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩, 0#64))
    (List.replicate 15 0#64) 4#64 rfl rfl (by rw [padded_tmp]; rfl)
    (by rw [run]; exact (by decide : 1 + 3 ≤ (4#64 : BitVec 64).toNat)) w sat hin
  have offset : (progCircuit tabStepSg padded).outputOffset = circuit.outputOffset :=
    congrArg WordCircuit.outputOffset circuit_eq.symm
  rw [padded_layout, run, run_words, offset] at rv mem
  -- The returned word's port is `37` before the offset becomes a variable: the kernel compares
  -- `o + (nPorts _ + 1)` with `o + 37` by evaluating `o`, which with `o` the circuit's offset
  -- means compiling the circuit.
  rw [show nPorts ⟨22, 12, tabBase⟩ + 1 = 37 from rfl] at rv
  -- From here the offset is a variable: no step may evaluate the circuit.
  generalize circuit.outputOffset = o at one rv mem ⊢
  exact cells_sound o w _ _ _ _ _ _ _ _ one rv mem

#assert_std_axioms tabStep_sound

/-! ## The relation of the registered step -/

/-- One escrow call as a step records it: from `src`, publishing `x`, to
    `dst`. The seven argument words are any words that name an operation.
    The transition and the four result words are `tabStep`'s at the
    context those words spell. -/
def Call (src : TabState) (x : List (BitVec 64)) (dst : TabState) : Prop :=
  ∃ (tag operand caller actor floor ceil era : BitVec 64) (op : TabOp),
    opOf tag operand = some op ∧
    x = [tag, operand, caller, actor, floor, ceil, era] ++
      resultWords (tabStep (wordCtx caller actor floor ceil era) src op) ∧
    dst = stateAfter src (tabStep (wordCtx caller actor floor ceil era) src op)

theorem tabCells_inj {s t : TabState} (h : tabCells s = tabCells t) : s = t := by
  cases s
  cases t
  simp only [tabCells, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The registered relation of the emitted circuit relates only escrow
    calls, for every state, published words and successor. -/
theorem relation_tab {s x t : List (BitVec 64)} (h : Relation circuit ports s x t) :
    ∃ src dst : TabState, s = tabCells src ∧ t = tabCells dst ∧ Call src x dst := by
  obtain ⟨w, sat, fixed, rfl, rfl, rfl⟩ := h
  obtain ⟨op, named, cells, results⟩ := tabStep_sound w sat fixed
  refine ⟨⟨w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29⟩, _, rfl, cells,
    w 0, w 1, w 2, w 3, w 4, w 5, w 6, op, named, ?_, rfl⟩
  rw [← results]
  rfl

/-- A circuit decoded from the emitted bytes has the same relation. -/
theorem relation_tab_bytes {C : WordCircuit} (dec : decodeWordCircuitWprg tabStepWprg = .ok C)
    {s x t : List (BitVec 64)} (h : Relation C ports s x t) :
    ∃ src dst : TabState, s = tabCells src ∧ t = tabCells dst ∧ Call src x dst := by
  obtain rfl : circuit = C := Except.ok.inj (circuit_decode.symm.trans dec)
  exact relation_tab h

/-! ## What a call means -/

theorem ceilOf_slice (c : AuthCtx) : ceilOf c.grant.offset c.sliceEnd = c.sliceEnd := by
  have h := c.sliceEnd_toNat
  unfold AuthGrant.sliceHi at h
  unfold ceilOf
  split
  · rfl
  · omega

/-- The words of any context spell a context with the same argument words. -/
theorem tabArgs_spelled (c : AuthCtx) (op : TabOp) :
    tabArgs (wordCtx c.caller (c.actsFor (tabBit op)) c.grant.offset c.sliceEnd c.verifiedEra)
      op = tabArgs c op := by
  cases op <;> rw [tabArgs_wordCtx] <;> simp only [ceilOf_slice, tabArgs, tabBit]

/-- **A call whose argument words are those of a context is `tabStep` at
    that context.** A receiver that holds a call context `c` and an
    operation `op` and finds `tabArgs c op` in the first seven published
    words knows the transition and the result words are `tabStep c src op`.
    Whether `c` was verified is the receiver's knowledge. The step does
    not establish it. -/
theorem Call.at_context {src dst : TabState} {x : List (BitVec 64)} (h : Call src x dst)
    (c : AuthCtx) (op : TabOp) (args : x.take 7 = tabArgs c op) :
    x = tabArgs c op ++ resultWords (tabStep c src op) ∧
      dst = stateAfter src (tabStep c src op) := by
  obtain ⟨tag, operand, caller, actor, floor, ceil, era, op', named, rfl, rfl⟩ := h
  have seven : [tag, operand, caller, actor, floor, ceil, era] = tabArgs c op := args
  have same := tabStep_of_args (tabArgs_spelled c op) src
  cases op with
  | settle tick =>
    simp only [tabArgs, List.cons.injEq, and_true] at seven
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := seven
    obtain rfl : TabOp.settle operand = op' := by simpa [opOf] using named
    simp only [tabBit] at same
    rw [same]
    exact ⟨rfl, rfl⟩
  | roll expiry =>
    simp only [tabArgs, List.cons.injEq, and_true] at seven
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := seven
    obtain rfl : TabOp.roll operand = op' := by simpa [opOf] using named
    simp only [tabBit] at same
    rw [same]
    exact ⟨rfl, rfl⟩
  | expire =>
    simp only [tabArgs, List.cons.injEq, and_true] at seven
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := seven
    obtain rfl : TabOp.expire = op' := by simpa [opOf] using named
    simp only [tabBit] at same
    rw [same]
    exact ⟨rfl, rfl⟩

/-- The four ways a call ends, with the result words of each: refused
    with a reason, or an accepted settlement, lease extension or expiry. -/
theorem Call.cases {src dst : TabState} {x : List (BitVec 64)} (h : Call src x dst) :
    (∃ reason, x.drop 7 = [0#64, 0#64, tabWhy reason, 0#64] ∧ dst = src) ∨
    (∃ tick, x.drop 7 = [src.asset, 0#64 - (tick - src.settled), 0#64, 1#64] ∧
      dst = { src with settled := tick } ∧ src.closed = 0#64 ∧
      src.settled.toNat < tick.toNat ∧ tick.toNat ≤ src.budget.toNat) ∨
    (∃ expiry, x.drop 7 = [0#64, 0#64, 0#64, 0#64] ∧ dst = { src with expiry := expiry } ∧
      src.closed = 0#64 ∧ src.expiry.toNat ≤ expiry.toNat) ∨
    (x.drop 7 = [src.asset, 0#64 - (src.budget - src.settled), 0#64, 1#64] ∧
      dst = { src with closed := 1#64 } ∧ src.closed = 0#64) := by
  obtain ⟨tag, operand, caller, actor, floor, ceil, era, op, _, rfl, rfl⟩ := h
  have drop : ∀ r : List (BitVec 64),
      ([tag, operand, caller, actor, floor, ceil, era] ++ r).drop 7 = r := fun _ => rfl
  rw [drop]
  cases step : tabStep (wordCtx caller actor floor ceil era) src op with
  | refused reason => exact .inl ⟨reason, rfl, rfl⟩
  | accepted v =>
    obtain ⟨s', ds⟩ := v
    cases op with
    | settle tick =>
      obtain ⟨_, _, open_, above, within, _, _, rfl, rfl⟩ := tabStep_settle_accepted step
      exact .inr (.inl ⟨tick, rfl, rfl, open_, above, within⟩)
    | roll expiry =>
      obtain ⟨_, open_, later, rfl, rfl⟩ := tabStep_roll_accepted step
      exact .inr (.inr (.inl ⟨expiry, rfl, rfl, open_, later⟩))
    | expire =>
      obtain ⟨_, open_, _, _, rfl, rfl⟩ := tabStep_expire_accepted step
      exact .inr (.inr (.inr ⟨rfl, rfl, open_⟩))

/-- The refusal code among the published words: `0` for an accepted call. -/
def why (x : List (BitVec 64)) : BitVec 64 := x.getD 9 0#64

/-- The units a call pays out of the escrow, read from its published
    words: the negated amount of its delta when it emitted one. -/
def paid (x : List (BitVec 64)) : Nat :=
  if x.getD 10 0#64 = 1#64 then (0#64 - x.getD 8 0#64).toNat else 0

/-- The units still escrowed: the budget less the amount settled while the
    escrow is open, and nothing once it is closed. -/
def remaining (s : TabState) : Nat :=
  if s.closed = 0#64 then s.budget.toNat - s.settled.toNat else 0

private theorem getD_drop (x : List (BitVec 64)) (r : List (BitVec 64)) (h : x.drop 7 = r)
    (k : Nat) : x.getD (7 + k) 0#64 = r.getD k 0#64 := by
  subst h
  simp [List.getD_eq_getElem?_getD]

/-- **A refused call leaves the escrow unchanged.** A call that publishes
    a nonzero refusal code ends in the state it started from. -/
theorem Call.refused {src dst : TabState} {x : List (BitVec 64)} (h : Call src x dst)
    (code : why x ≠ 0#64) : dst = src := by
  have at9 := fun r eq => getD_drop x r eq 2
  rcases h.cases with ⟨_, _, same⟩ | ⟨_, eq, _⟩ | ⟨_, eq, _⟩ | ⟨eq, _⟩
  · exact same
  all_goals exact absurd (at9 _ eq) code

/-- **Every call conserves the escrowed units.** From a state whose
    settled amount is within its budget, what a call pays out and what
    remains escrowed after it add up to what was escrowed before it. The
    settled amount stays within the budget, and the asset, budget, grace
    and parties do not change. -/
theorem Call.conserves {src dst : TabState} {x : List (BitVec 64)} (h : Call src x dst)
    (within : src.settled.toNat ≤ src.budget.toNat) :
    paid x + remaining dst = remaining src ∧ dst.settled.toNat ≤ dst.budget.toNat ∧
      dst.asset = src.asset ∧ dst.budget = src.budget ∧ dst.grace = src.grace ∧
      dst.payer = src.payer ∧ dst.payee = src.payee := by
  have at8 := fun r eq => getD_drop x r eq 1
  have at10 := fun r eq => getD_drop x r eq 3
  unfold paid
  rcases h.cases with ⟨_, eq, rfl⟩ | ⟨tick, eq, rfl, open_, above, fits⟩ |
    ⟨_, eq, rfl, _, _⟩ | ⟨eq, rfl, open_⟩
  · rw [at10 _ eq]
    simp [within]
  · refine ⟨?_, fits, rfl, rfl, rfl, rfl, rfl⟩
    rw [at10 _ eq, at8 _ eq]
    have back : (0#64 - (0#64 - (tick - src.settled))).toNat = tick.toNat - src.settled.toNat := by
      bv_omega
    simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, remaining, open_, back]
    omega
  · rw [at10 _ eq]
    simp [within, remaining]
  · refine ⟨?_, within, rfl, rfl, rfl, rfl, rfl⟩
    rw [at10 _ eq, at8 _ eq]
    have back : (0#64 - (0#64 - (src.budget - src.settled))).toNat =
        src.budget.toNat - src.settled.toNat := by
      bv_omega
    have closed : ¬ (1#64 : BitVec 64) = 0#64 := by decide
    simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, remaining, open_, back,
      closed, Nat.add_zero]

#assert_std_axioms relation_tab
#assert_std_axioms Call.at_context
#assert_std_axioms Call.cases
#assert_std_axioms Call.refused
#assert_std_axioms Call.conserves

/-! ## The tab cycle as an instance of the general induction -/

/-- A history of calls from `init`, most recent first. Each entry holds
    the words a call published and the eight cells it left, which are
    the two inputs the rolling digest absorbs for that call. -/
inductive Calls (init : TabState) : List Entry → TabState → Prop where
  | nil : Calls init [] init
  | push {es mid x dst} : Calls init es mid → Call mid x dst →
      Calls init (⟨x, tabCells dst⟩ :: es) dst

theorem executed_calls {init : TabState} {es : List Entry} {t : List (BitVec 64)}
    (h : Executed (Relation circuit ports) (tabCells init) es t) :
    ∃ final, t = tabCells final ∧ Calls init es final := by
  induction h with
  | nil => exact ⟨init, rfl, .nil⟩
  | push _ rel ih =>
    obtain ⟨mid, eq, calls⟩ := ih
    obtain ⟨src, dst, hs, rfl, call⟩ := relation_tab rel
    obtain rfl : src = mid := tabCells_inj (hs.symm.trans eq)
    exact ⟨dst, rfl, .push calls call⟩

/-- **The escrowed units are conserved along a history.** From a start
    whose settled amount is within its budget, the units paid out by all
    calls and the units still escrowed at the end add up to the units
    escrowed at the start, and the asset, budget, grace and parties are
    those of the start. -/
theorem Calls.conserved {init final : TabState} {es : List Entry} (h : Calls init es final)
    (within : init.settled.toNat ≤ init.budget.toNat) :
    (es.map fun e => paid e.pub).sum + remaining final = remaining init ∧
      final.settled.toNat ≤ final.budget.toNat ∧
      final.asset = init.asset ∧ final.budget = init.budget ∧ final.grace = init.grace ∧
      final.payer = init.payer ∧ final.payee = init.payee := by
  induction h with
  | nil => simp [within]
  | push _ call ih =>
    obtain ⟨sum, fits, asset, budget, grace, payer, payee⟩ := ih
    obtain ⟨sum', fits', asset', budget', grace', payer', payee'⟩ := call.conserves fits
    refine ⟨?_, fits', asset'.trans asset, budget'.trans budget, grace'.trans grace,
      payer'.trans payer, payee'.trans payee⟩
    simp only [List.map_cons, List.sum_cons]
    omega

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : KeyList ι} {p : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : CycleCounter.Counter} {coins : List LineFold.E}

/-- **The tab cycle**, as the instance of `CycleSound.reaches_chain` at the
    relation of the emitted circuit under the registered ports, for a
    registration without a Join key. Outside the failure event, an
    accepted receipt of size `n` under a registration whose only start is
    the cells of `init` has a history of exactly `n` escrow calls from
    `init` to the state it publishes, and the rolling digest from the leaf
    digest of those cells of the words those calls published and the cells
    they left is the receipt's digest.

    Undischarged premise: `Residual` (see its docstring for who discharges
    each field). `start` is the receiver's reading of its own registered
    start state: the receiver's registration discharges it. Nothing here says who authorized a call: each call is
    `tabStep` at the context its published words spell, and
    `Call.at_context` carries it to a context the receiver holds. -/
theorem tabs
    (res : Residual (Relation circuit ports) (fun _ _ _ _ => False) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Relation circuit ports) (fun _ _ _ _ => False) L H G k p κ
      count coins)
    (init : TabState) (start : ∀ s, e.start a s → s = tabCells init) :
    ∃ (es : List Entry) (final : TabState),
      es.length = CycleCounter.value count ∧ f.state = tabCells final ∧
      Calls init es final ∧ rolling H (L (tabCells init)) es = f.digest := by
  obtain ⟨s, es, st, n, exec, roll⟩ := reaches_chain res ok clean
  obtain rfl := start s st
  obtain ⟨final, eq, calls⟩ := executed_calls exec
  exact ⟨es, final, n, eq, calls, roll⟩

/-- **Conservation for an accepted receipt.** With a registered start
    whose settled amount is within its budget (a fact about the start the
    receiver registered, `within`), the units paid out over the history
    and the units still escrowed in the published state add up to the
    units escrowed at the start. Undischarged premise: `Residual`. -/
theorem tabs_conserved
    (res : Residual (Relation circuit ports) (fun _ _ _ _ => False) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Relation circuit ports) (fun _ _ _ _ => False) L H G k p κ
      count coins)
    (init : TabState) (start : ∀ s, e.start a s → s = tabCells init)
    (within : init.settled.toNat ≤ init.budget.toNat) :
    ∃ (es : List Entry) (final : TabState),
      es.length = CycleCounter.value count ∧ f.state = tabCells final ∧
      rolling H (L (tabCells init)) es = f.digest ∧
      (es.map fun e => paid e.pub).sum + remaining final = remaining init ∧
      final.asset = init.asset ∧ final.budget = init.budget ∧
      final.payer = init.payer ∧ final.payee = init.payee := by
  obtain ⟨es, final, n, eq, calls, roll⟩ := tabs res ok clean init start
  obtain ⟨sum, _, asset, budget, _, payer, payee⟩ := calls.conserved within
  exact ⟨es, final, n, eq, roll, sum, asset, budget, payer, payee⟩

/-- An escrow opened from its parameters starts with its whole budget
    escrowed, so the units paid out and the units remaining add up to the
    budget. -/
theorem opened_remaining (q : TabParams) :
    (TabEscrowBushel.init q).settled.toNat ≤ (TabEscrowBushel.init q).budget.toNat ∧
      remaining (TabEscrowBushel.init q) = q.budget.toNat := by
  show (0#64 : BitVec 64).toNat ≤ q.budget.toNat ∧
    (if (0#64 : BitVec 64) = 0#64 then q.budget.toNat - (0#64 : BitVec 64).toNat else 0) =
      q.budget.toNat
  simp

#assert_std_axioms executed_calls
#assert_std_axioms Calls.conserved
#assert_std_axioms tabs
#assert_std_axioms tabs_conserved
#assert_std_axioms opened_remaining

/-! ## The ports as bytes -/

private def pushU32 (b : ByteArray) (v : Nat) : ByteArray :=
  b.push (UInt8.ofNat (v % 256)) |>.push (UInt8.ofNat (v / 256 % 256))
    |>.push (UInt8.ofNat (v / 65536 % 256)) |>.push (UInt8.ofNat (v / 16777216 % 256))

/-- `WPRT` v3, little endian: the magic, the version, the numbers of
    state-in, state-out, published and fixed words and of hash ports as
    `u32`, then the state-in, state-out and published word indices as `u32`,
    then each fixed word as a `u32` index and a `u64` value, then each hash
    port (`CycleLanes.HashPort`) as the numbers of its input and output words
    and their indices, all `u32`. A Step program has as many state-out words
    as state-in; a Join program has half as many
    (`PanZk.Bushel.Cell.joinPorts`). `word_ivc::cycle::ports_from_lean` reads
    this format. -/
def encodePorts (p : Ports) (hs : List CycleLanes.HashPort := []) : ByteArray :=
  let b := pushU32 (ByteArray.mk #[0x57, 0x50, 0x52, 0x54]) 3
  let b := pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b p.stateIn.length) p.stateOut.length)
    p.pub.length) p.fixed.length) hs.length
  let b := p.pub.foldl pushU32 (p.stateOut.foldl pushU32 (p.stateIn.foldl pushU32 b))
  let b := p.fixed.foldl
    (fun b q => pushU32 (pushU32 (pushU32 b q.1) (q.2.toNat % 4294967296))
      (q.2.toNat / 4294967296)) b
  hs.foldl (fun b q => q.output.foldl pushU32 (q.input.foldl pushU32
    (pushU32 (pushU32 b q.input.length) q.output.length))) b

end PanZk.Zkvm.CycleTab
