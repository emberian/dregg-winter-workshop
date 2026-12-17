import PanZk.Bushel.Compiler
import PanZk.Bushel.Meta

/-! # `PanZk.Bushel.CompiledFloor` — the floor theorems hold of the compiled circuit

`PanZk.Bushel.Meta` gates an upgrade on a certificate that the new code refines the floor and keeps
it live, for an abstract `FloorTheory`. `PanZk.Bushel.Compiler` proves that a satisfying trace of
the word circuit of a `BushelProg` carries `BushelProg.run` on its output ports. This file joins
the two: the code a digest stands for is a `BushelProg`, its behaviours are its runs (`evalProg`),
and its digest is the digest of its compiled circuit. A proof about the program's runs is then a
proof about every trace a verifier accepts under that digest.

* **Behaviour.** An `OpBehaviour` is one call: argument words, the cells before, and the committed
  cells or `none` on refusal. `evalProg sg P b` says `b` is a run of `P`. A trace's behaviour is
  read off its ports (`observed`): the accept word, and the cell ports when it is `1`.
* **Registry.** A `CompiledRegistry` fixes the signature, the circuit digest `Hvk`, which program
  a digest stands for (`decode`), the floor digest and the floor's permitted behaviours `Floor`,
  which cell states the floor counts live, and what progress out of one is.
* **Certificate.** A `CompiledCert` names a digest, the program it decodes to, the proof that the
  digest is the digest of that program's compiled circuit, and proofs that every run of the
  program is permitted by the floor (`ProgRefines`) and that out of every live state some run
  makes progress (`ProgFloorLive`). `compiledFloorTheory` is the `FloorTheory` these certify.
* **The bridge (`compiledBushelProg_upgrade_sound`).** If `P` passes `ok`, refines the floor
  and keeps it live, and `vk_new` is the digest of `progCircuit sg P`, then any satisfying trace
  of any circuit with digest `vk_new` whose inputs carry a call (arguments, cells, clock) shows a
  behaviour that is a run of `P` and that the floor permits, or `Hvk` collides.
  `compiledBushelProg_exit_live`: out of every live state there is a run of `P` that makes
  progress, and for it a satisfying trace of the compiled circuit exists (by
  `word_region_complete`) whose ports show exactly that run. Safety and liveness are both
  statements about traces of the circuit, not only about the program.
* **Through `metaStep`.** `compiled_upgrade_accepted_traces_refine_floor`: after an accepted
  `upgradeVk` with a `CompiledCert`, every trace accepted under the class's new `vk` is
  floor-permitted (or `Hvk` collides), and `compiled_upgrade_accepted_exit_live` gives the exits.

What stays a parameter: `decode` and `Hvk` (the registry consistency `Hvk (progCircuit P) = vk` is
carried by the certificate), and the clock bound of a trace, which `compileBushelProg_wprg_sound`
also takes. -/

namespace PanZk.Bushel.CompiledFloor

open PanZk.Bushel
open PanZk.Pancake PanZk.Compile PanZk.Compile.Proc PanZk.Zkvm.WordCompile

set_option autoImplicit false

/-- One call of an operation. -/
structure OpBehaviour where
  args : List Word
  cells : List Word
  /-- The committed cells, or `none` when the call is refused. -/
  out : Option (List Word)

/-- `b` is a run of `P`. -/
def evalProg (sg : ProgSig) (P : BushelProg) (b : OpBehaviour) : Prop :=
  b.args.length = sg.nargs ∧ b.cells.length = sg.ncells ∧
    (P.run sg (opEnv b.args b.cells)).1 = b.out

/-! ## Reading a trace -/

/-- The accept word on the ports of a trace, read with the layout of `P`. -/
def obsAcc (sg : ProgSig) (P : BushelProg) (C : WordCircuit) (w : Nat → BitVec 64) : Word :=
  w (C.outputOffset + (nPorts (progLayout sg P) + 1))

/-- The cell ports of a trace, read with the layout of `P`. -/
def obsCells (sg : ProgSig) (P : BushelProg) (C : WordCircuit) (w : Nat → BitVec 64) : List Word :=
  (List.range sg.ncells).map fun k => w (C.outputOffset + ((progLayout sg P).nvars + k))

/-- The behaviour a trace shows for the call `(args, cells)`. -/
def observed (sg : ProgSig) (P : BushelProg) (C : WordCircuit) (w : Nat → BitVec 64)
    (args cells : List Word) : OpBehaviour :=
  ⟨args, cells, if obsAcc sg P C w = 1#64 then some (obsCells sg P C w) else none⟩

/-- The inputs of a trace carry the call `(args, cells)` with scratch `tmp` and clock `clock`. -/
def InputsCarry (sg : ProgSig) (P : BushelProg) (w : Nat → BitVec 64) (args cells tmp : List Word)
    (clock : Word) : Prop :=
  ∀ i : Fin (nPortsP (progLayout sg P)),
    (w i.val).toNat = encodeP (progLayout sg P) (progIn args cells tmp clock) i

/-- **A satisfying trace of the compiled circuit shows a run of `P`.** -/
theorem progCircuit_trace_shows_run (sg : ProgSig) (P : BushelProg) (hok : P.ok sg = true)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg P)
    (hcl : 1 + (P.run sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (progCircuit sg P).Sat w)
    (hin : InputsCarry sg P w args cells tmp clock) :
    evalProg sg P (observed sg P (progCircuit sg P) w args cells) := by
  obtain ⟨hacc, hcellsP⟩ :=
    compileBushelProg_wprg_ports sg P hok args cells tmp clock hargs hcells htmp hcl w hsat hin
  refine ⟨hargs, hcells, ?_⟩
  show (P.run sg (opEnv args cells)).1 =
    if obsAcc sg P (progCircuit sg P) w = 1#64 then some (obsCells sg P (progCircuit sg P) w)
    else none
  have hacc' : obsAcc sg P (progCircuit sg P) w = accWord (P.run sg (opEnv args cells)).1 := hacc
  cases hr : (P.run sg (opEnv args cells)).1 with
  | none =>
    have h0 : obsAcc sg P (progCircuit sg P) w = 0#64 := by rw [hacc', hr]; rfl
    simp [h0]
  | some c =>
    have hlen : c.length = sg.ncells := BushelProg.run_cells_length sg P _ c hr
    have hobs : obsCells sg P (progCircuit sg P) w = c := by
      apply List.ext_getElem
      · simp [obsCells, hlen]
      · intro k hk _
        have h := hcellsP k (by simpa [obsCells] using hk)
        rw [hr] at h
        simp only [outMem] at h
        simp only [obsCells, List.getElem_map, List.getElem_range]
        rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ by simpa [obsCells] using hk)]
        rfl
    have h1 : obsAcc sg P (progCircuit sg P) w = 1#64 := by rw [hacc', hr]; rfl
    simp [h1, hobs]

/-! ## The registry, the certificate and the theory -/

structure CompiledRegistry where
  sg : ProgSig
  /-- The digest of a compiled circuit: the `vk` a verifier pins. -/
  Hvk : WordCircuit → Digest50
  /-- The program a digest stands for. -/
  decode : Digest50 → Option BushelProg
  floor : Digest50
  /-- The behaviours the floor permits. -/
  Floor : OpBehaviour → Prop
  /-- The cell states the floor counts live. -/
  liveAt : List Word → Prop
  /-- The behaviour makes progress out of the cell state. -/
  progress : List Word → OpBehaviour → Prop
  /-- The commitment of a cell state under a layout. -/
  commit : Digest50 → List Word → Digest50
  tableDigest : List MethodEntry → Digest50

/-- Every run of `P` is one the floor permits. -/
def ProgRefines (R : CompiledRegistry) (P : BushelProg) : Prop :=
  ∀ b, evalProg R.sg P b → R.Floor b

/-- Out of every live cell state some run of `P` makes progress. -/
def ProgFloorLive (R : CompiledRegistry) (P : BushelProg) : Prop :=
  ∀ σ, R.liveAt σ → ∃ b, R.progress σ b ∧ evalProg R.sg P b

def CompiledRegistry.Reads (R : CompiledRegistry) (layout commit : Digest50) : Prop :=
  ∃ cells, R.commit layout cells = commit

/-- A certificate for the program behind digest `vk`. -/
structure CompiledCert (R : CompiledRegistry) where
  vk : Digest50
  P : BushelProg
  decoded : R.decode vk = some P
  ok : P.ok R.sg = true
  /-- `vk` is the digest of the circuit the compiler emits for `P`. -/
  bound : R.Hvk (progCircuit R.sg P) = vk
  refines : ProgRefines R P
  live : ProgFloorLive R P
  layouts : List (Digest50 × Digest50)
  layouts_ok : ∀ p ∈ layouts, ∀ commit, R.Reads p.1 commit → R.Reads p.2 commit

/-- The floor digest admits what the floor permits; any other digest admits the runs of the
program it stands for. -/
def admits (R : CompiledRegistry) (d : Digest50) (b : OpBehaviour) : Prop :=
  if d = R.floor then R.Floor b else ∃ P, R.decode d = some P ∧ evalProg R.sg P b

/-- **The floor theory of compiled `BushelProg`s.** -/
def compiledFloorTheory (R : CompiledRegistry) : FloorTheory where
  Behaviour := OpBehaviour
  admits := admits R
  Situation := List Word
  liveAt := fun f σ => f = R.floor ∧ R.liveAt σ
  progress := R.progress
  Cert := CompiledCert R
  check := fun vk floor cert =>
    decide (vk = cert.vk) && decide (floor = R.floor) && !decide (vk = R.floor)
  sound := by
    intro vk floor cert hc b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      at hc
    obtain ⟨⟨rfl, rfl⟩, hne⟩ := hc
    simp only [admits, hne, ↓reduceIte] at hb
    obtain ⟨P', hdec, hrun⟩ := hb
    rw [cert.decoded, Option.some.injEq] at hdec
    subst hdec
    simp only [admits, ↓reduceIte]
    exact cert.refines b hrun
  live := by
    intro vk floor cert hc σ hσ
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      at hc
    obtain ⟨⟨rfl, _⟩, hne⟩ := hc
    obtain ⟨b, hp, hrun⟩ := cert.live σ hσ.2
    refine ⟨b, hp, ?_⟩
    simp only [admits, hne, ↓reduceIte]
    exact ⟨cert.P, cert.decoded, hrun⟩
  reads := R.Reads
  checkLayout := fun old new cert => decide ((old, new) ∈ cert.layouts)
  layout_sound := fun old new cert hc commit hr =>
    cert.layouts_ok (old, new) (of_decide_eq_true hc) commit hr
  tableDigest := R.tableDigest

/-! ## The bridge -/

/-- **Compiled-program upgrade soundness.** Let `P` pass `ok`, refine the floor and keep it live,
and let `vk_new` be the digest of its compiled circuit. Any satisfying trace of any circuit with
digest `vk_new`, whose inputs carry a call, shows a behaviour that is a run of `P` and that the
floor permits; or the circuit is another one with the same digest, a collision of `Hvk`. -/
def compiledBushelProg_upgrade_sound (R : CompiledRegistry) (P : BushelProg)
    (hok : P.ok R.sg = true) (hRef : ProgRefines R P) (vk_new : Digest50)
    (hvk : R.Hvk (progCircuit R.sg P) = vk_new)
    (C : WordCircuit) (hC : R.Hvk C = vk_new)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = R.sg.nargs) (hcells : cells.length = R.sg.ncells)
    (htmp : tmp.length = progTmp R.sg P)
    (hcl : 1 + (P.run R.sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : C.Sat w) (hin : InputsCarry R.sg P w args cells tmp clock) :
    PLift (C = progCircuit R.sg P ∧ evalProg R.sg P (observed R.sg P C w args cells) ∧
        R.Floor (observed R.sg P C w args cells)) ⊕ Dsig.Digest50.Collision R.Hvk :=
  if hEq : C = progCircuit R.sg P then
    have hrun : evalProg R.sg P (observed R.sg P C w args cells) := by
      subst hEq
      exact progCircuit_trace_shows_run R.sg P hok args cells tmp clock hargs hcells htmp hcl w
        hsat hin
    .inl ⟨hEq, hrun, hRef _ hrun⟩
  else .inr ⟨C, progCircuit R.sg P, hEq, hC.trans hvk.symm⟩

/-- **Compiled-program exit liveness.** Out of every live cell state, `P` has a run that makes
progress, and for every scratch and every clock the run fits in, the compiled circuit has a
satisfying trace whose inputs carry the call and whose ports show exactly that run. -/
theorem compiledBushelProg_exit_live (R : CompiledRegistry) (P : BushelProg)
    (hok : P.ok R.sg = true) (hLive : ProgFloorLive R P) (σ : List Word) (hσ : R.liveAt σ) :
    ∃ b, R.progress σ b ∧ evalProg R.sg P b ∧
      ∀ (tmp : List Word) (clock : Word), tmp.length = progTmp R.sg P →
        1 + (P.run R.sg (opEnv b.args b.cells)).2.2 ≤ clock.toNat →
        ∃ w, (progCircuit R.sg P).Sat w ∧ InputsCarry R.sg P w b.args b.cells tmp clock ∧
          observed R.sg P (progCircuit R.sg P) w b.args b.cells = b := by
  obtain ⟨b, hp, hrun⟩ := hLive σ hσ
  refine ⟨b, hp, hrun, fun tmp clock htmp hcl => ?_⟩
  let L := progLayout R.sg P
  let ins : Fin (nPortsP L) → BitVec 64 := fun i =>
    BitVec.ofNat 64 (encodeP L (progIn b.args b.cells tmp clock) i)
  obtain ⟨w, hw, hsat, _⟩ :=
    word_region_complete (entryWordRegion L (progBody R.sg P)) (progWordRegion_isWord R.sg P hok) ins
  have hin : InputsCarry R.sg P w b.args b.cells tmp clock := fun i => by
    rw [hw i]
    exact Nat.mod_eq_of_lt (encodeP_lt L _ i)
  refine ⟨w, hsat, hin, ?_⟩
  have hobs := progCircuit_trace_shows_run R.sg P hok b.args b.cells tmp clock hrun.1 hrun.2.1
    htmp hcl w hsat hin
  obtain ⟨_, _, ho⟩ := hobs
  obtain ⟨_, _, hb⟩ := hrun
  cases b
  simp only [observed, OpBehaviour.mk.injEq, true_and] at ho hb ⊢
  exact ho.symm.trans hb

/-- A certificate's program refines the floor and keeps it live in `compiledFloorTheory`. -/
theorem cert_refines_and_live (R : CompiledRegistry) (cert : CompiledCert R)
    (hne : cert.vk ≠ R.floor) :
    (compiledFloorTheory R).Refines cert.vk R.floor ∧
      (compiledFloorTheory R).FloorLive cert.vk R.floor := by
  have hc : (compiledFloorTheory R).check cert.vk R.floor cert = true := by
    show (decide (cert.vk = cert.vk) && decide (R.floor = R.floor) && !decide (cert.vk = R.floor))
      = true
    simp [hne]
  exact ⟨(compiledFloorTheory R).sound _ _ cert hc, (compiledFloorTheory R).live _ _ cert hc⟩

/-! ## Through `metaStep` -/

theorem compiled_upgrade_accepted_vk (R : CompiledRegistry) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : CompiledCert R) (ds : DeltaVec)
    (h : metaStep (compiledFloorTheory R) c s (.upgradeVk newTable newLayout cert) =
      .accepted (s', ds)) :
    s'.vk = cert.vk ∧ s.floorSpec = R.floor ∧ s'.vk ≠ R.floor := by
  obtain ⟨_, hc, _, rfl, _⟩ := metaStep_upgrade_accepted h
  change (decide (R.tableDigest newTable = cert.vk) && decide (s.floorSpec = R.floor) &&
    !decide (R.tableDigest newTable = R.floor)) = true at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- **After an accepted compiled upgrade, every trace accepted under the new `vk` is
floor-permitted**, or `Hvk` collides. The trace is read with the layout of the certified program. -/
def compiled_upgrade_accepted_traces_refine_floor (R : CompiledRegistry) (c : AuthCtx)
    (s s' : MetaState) (newTable : List MethodEntry) (newLayout : Digest50) (cert : CompiledCert R)
    (ds : DeltaVec)
    (h : metaStep (compiledFloorTheory R) c s (.upgradeVk newTable newLayout cert) =
      .accepted (s', ds))
    (C : WordCircuit) (hC : R.Hvk C = s'.vk)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = R.sg.nargs) (hcells : cells.length = R.sg.ncells)
    (htmp : tmp.length = progTmp R.sg cert.P)
    (hcl : 1 + (cert.P.run R.sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : C.Sat w)
    (hin : InputsCarry R.sg cert.P w args cells tmp clock) :
    PLift (R.Floor (observed R.sg cert.P C w args cells)) ⊕ Dsig.Digest50.Collision R.Hvk :=
  have hv := (compiled_upgrade_accepted_vk R c s s' newTable newLayout cert ds h).1
  match compiledBushelProg_upgrade_sound R cert.P cert.ok cert.refines s'.vk
      (cert.bound.trans hv.symm) C hC args cells tmp clock hargs hcells htmp hcl w hsat hin with
  | .inl p => .inl ⟨p.down.2.2⟩
  | .inr col => .inr col

/-- **After an accepted compiled upgrade, every live state still has an exit**, provable by a
trace of the circuit the new `vk` names. -/
theorem compiled_upgrade_accepted_exit_live (R : CompiledRegistry) (c : AuthCtx)
    (s s' : MetaState) (newTable : List MethodEntry) (newLayout : Digest50) (cert : CompiledCert R)
    (ds : DeltaVec)
    (h : metaStep (compiledFloorTheory R) c s (.upgradeVk newTable newLayout cert) =
      .accepted (s', ds))
    (σ : List Word) (hσ : R.liveAt σ) :
    R.Hvk (progCircuit R.sg cert.P) = s'.vk ∧
      ∃ b, R.progress σ b ∧ evalProg R.sg cert.P b ∧
        ∀ (tmp : List Word) (clock : Word), tmp.length = progTmp R.sg cert.P →
          1 + (cert.P.run R.sg (opEnv b.args b.cells)).2.2 ≤ clock.toNat →
          ∃ w, (progCircuit R.sg cert.P).Sat w ∧
            InputsCarry R.sg cert.P w b.args b.cells tmp clock ∧
            observed R.sg cert.P (progCircuit R.sg cert.P) w b.args b.cells = b :=
  ⟨cert.bound.trans (compiled_upgrade_accepted_vk R c s s' newTable newLayout cert ds h).1.symm,
    compiledBushelProg_exit_live R cert.P cert.ok cert.live σ hσ⟩

end PanZk.Bushel.CompiledFloor
