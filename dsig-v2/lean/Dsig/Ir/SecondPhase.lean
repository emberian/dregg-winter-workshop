import Dsig.Ir.UnifiedSatAndDcbor

/-! # `Dsig.Ir.SecondPhase` — columns bound after a challenge

A descriptor's `secondPhase` names a challenge and a list of committed and public columns. The
hiding prover (`crates/dsig-piop/src/zk.rs`) binds the statement and commits every other column,
absorbs bytes the caller supplies, draws the challenge, and only then fixes the second-phase
columns: the public ones are computed by the verifier from the challenge, the committed ones are
committed after it.

1. `validateSecondPhase`, the loader's checks (`ir/loader.rs`, `second_phase`).
2. The semantics: `phaseMerge d early late` reads the second-phase columns from `late` and every
   other column from `early`. `SatAt d pub pub2 w1 w2 c` is `Sat` of the statement at challenge
   `c`: first-phase public columns `pub`, second-phase public columns `pub2 c`, first-phase
   committed columns `w1`, which do not depend on `c` (`phaseMerge_first`), and second-phase
   committed columns `w2 c`. The PIOP statement over it is
   `Dsig.Piop.Verifier.piop_sound_phase2`.
3. `phase2ParityDescriptor`, the fixture the Rust tests and the differential KAT run: one MAC-like
   parity per row, `a0 x0 + a1 x1 + b = 2 q + m`, with `x0, x1` committed in the first phase,
   the coefficients `a0, a1, b` and the parity `m` public in the second, and the carry `q` and the
   multiplicity of its range pull committed in the second.
-/

namespace Dsig.Ir

set_option autoImplicit false

/-! ## 1. Validation -/

/-- The position of the column named `cn` of the table named `tn`. -/
def columnPos (d : CanonicalDescriptor) (tn cn : String) : Option (Nat × Nat) := do
  let ti ← d.tables.findIdx? (·.name == tn)
  let t ← d.tables[ti]?
  let ci ← t.columns.findIdx? (·.name == cn)
  pure (ti, ci)

/-- Whether `(tn, cn)` is a bit column of a Keccak call. -/
def isKeccakBit (d : CanonicalDescriptor) (tn cn : String) : Bool :=
  d.keccakCalls.any (fun k => k.input == (tn, cn) || k.output == (tn, cn) || k.midpoint == some (tn, cn))

/-- `ir/loader.rs`'s `second_phase`: a valid challenge name, a nonempty list of existing
committed or public columns, strictly increasing in (table, column) position, none of them a
Keccak bit column. -/
def validateSecondPhase (d : CanonicalDescriptor) : Except String Unit := do
  match d.secondPhase with
  | none => pure ()
  | some sp =>
    unless validIdent sp.challenge do throw s!"second phase: invalid challenge name {sp.challenge}"
    if sp.columns.isEmpty then throw "second phase: an empty second phase is encoded by omitting the key"
    let mut last : Option (Nat × Nat) := none
    for (tn, cn) in sp.columns do
      let some (ti, ci) := columnPos d tn cn | throw s!"second phase: unknown column {tn}.{cn}"
      match ((d.tables.getD ti ⟨"", 0, []⟩).columns.getD ci (.committed "")) with
      | .committed _ | .pubCol _ => pure ()
      | _ => throw s!"second phase: {tn}.{cn} is preprocessed"
      if let some (lt, lc) := last then
        unless lt < ti || (lt == ti && lc < ci) do throw s!"second phase: {tn}.{cn} out of order"
      if isKeccakBit d tn cn then throw s!"second phase: {tn}.{cn} is a Keccak bit column"
      last := some (ti, ci)

/-! ## 2. Semantics -/

/-- Whether column `cn` of table `tn` is in `d`'s second phase. -/
def isSecondPhase (d : CanonicalDescriptor) (tn cn : String) : Bool :=
  match d.secondPhase with
  | none => false
  | some sp => sp.columns.contains (tn, cn)

/-- The assignment that reads the second-phase columns from `late` and every other column from
`early`. -/
def phaseMerge (d : CanonicalDescriptor) (early late : TableAssignment) : TableAssignment :=
  fun tn cn => if isSecondPhase d tn cn then late tn cn else early tn cn

/-- **The two-phase statement at challenge `c`.** `pub` and `w1` are the first-phase public and
committed columns, fixed before `c`; `pub2 c` and `w2 c` are the second-phase public columns (the
verifier's function of the challenge) and committed columns (the prover's). -/
def SatAt {Ch : Type} (d : CanonicalDescriptor) (pub : PublicAssign d) (pub2 : Ch → TableAssignment)
    (w1 : WitnessAssign d) (w2 : Ch → TableAssignment) (c : Ch) : Prop :=
  Sat d (phaseMerge d pub (pub2 c)) (phaseMerge d w1 (w2 c))

instance {Ch : Type} (d : CanonicalDescriptor) (pub : PublicAssign d) (pub2 : Ch → TableAssignment)
    (w1 : WitnessAssign d) (w2 : Ch → TableAssignment) (c : Ch) : Decidable (SatAt d pub pub2 w1 w2 c) :=
  instDecidableSat _ _ _

/-- A first-phase column of the merged assignment is `early`'s, whatever `late` is: the
first-phase columns of a two-phase witness do not depend on the challenge. -/
theorem phaseMerge_first (d : CanonicalDescriptor) (early late : TableAssignment) {tn cn : String}
    (h : isSecondPhase d tn cn = false) : phaseMerge d early late tn cn = early tn cn := by
  simp [phaseMerge, h]

/-- A second-phase column of the merged assignment is `late`'s. -/
theorem phaseMerge_second (d : CanonicalDescriptor) (early late : TableAssignment) {tn cn : String}
    (h : isSecondPhase d tn cn = true) : phaseMerge d early late tn cn = late tn cn := by
  simp [phaseMerge, h]

/-- Without a second phase the merge is the first-phase assignment. -/
theorem phaseMerge_none (d : CanonicalDescriptor) (early late : TableAssignment)
    (h : d.secondPhase = none) : phaseMerge d early late = early := by
  funext tn cn
  simp [phaseMerge, isSecondPhase, h]

/-- Without a second phase the statement at every challenge is `Sat`. -/
theorem satAt_none {Ch : Type} (d : CanonicalDescriptor) (pub : PublicAssign d)
    (pub2 : Ch → TableAssignment) (w1 : WitnessAssign d) (w2 : Ch → TableAssignment) (c : Ch)
    (h : d.secondPhase = none) : SatAt d pub pub2 w1 w2 c ↔ Sat d pub w1 := by
  simp [SatAt, phaseMerge_none d _ _ h]

/-! ## 3. The fixture -/

/-- The range pull of `phase2_parity`: every carry `q` is a row of `bits`. -/
def phase2ParityPull : EmitLogUpPull where
  name := "q_range"
  source := "link"
  target := "bits"
  selector := .const 1
  multiplicity := "mult"
  sourceTuple := [.col "q"]
  targetTuple := [.col "v"]

/-- `phase2_parity`: per row `a0 x0 + a1 x1 + b = 2 q + m` with every term a bit, so `m` is the
parity of `a0 x0 + a1 x1 + b` and `q` its carry; `q` is also range-pulled from `bits`, whose
multiplicity `mult` depends on `q` and so is committed in the second phase too. -/
def phase2ParityDescriptor : CanonicalDescriptor :=
  { tables := [
      { name := "link", logRows := 2,
        columns := [.committed "x0", .committed "x1", .pubCol "a0", .pubCol "a1", .pubCol "b",
          .committed "q", .pubCol "m"] },
      { name := "bits", logRows := 1, columns := [.preprocessedIndex "v", .committed "mult"] }]
    polyGates := [mkBoolGate "x0_bool" "link" "x0", mkBoolGate "x1_bool" "link" "x1",
      mkBoolGate "m_bool" "link" "m",
      { name := "parity", table := "link",
        expr := .sub (.add [.mul [.col "a0", .col "x0"], .mul [.col "a1", .col "x1"], .col "b"])
          (.add [.mul [.const 2, .col "q"], .col "m"]) }]
    logupPulls := [phase2ParityPull]
    linmemBuses := [], beforeBounds := [], keccakCalls := []
    secondPhase := some ⟨"mac", [("link", "a0"), ("link", "a1"), ("link", "b"), ("link", "q"),
      ("link", "m"), ("bits", "mult")]⟩ }

theorem phase2ParityDescriptor_valid :
    (validateDescriptor phase2ParityDescriptor).isOk = true ∧
    (validateSecondPhase phase2ParityDescriptor).isOk = true := by
  decide

/-- The same descriptor with `bits.v`, a preprocessed column, in its second phase is refused. -/
theorem preprocessed_second_phase_column_is_refused :
    (validateSecondPhase { phase2ParityDescriptor with
      secondPhase := some ⟨"mac", [("link", "a0"), ("bits", "v")]⟩ }).isOk = false := by
  decide

/-- Columns listed out of (table, column) order are refused. -/
theorem unordered_second_phase_is_refused :
    (validateSecondPhase { phase2ParityDescriptor with
      secondPhase := some ⟨"mac", [("link", "q"), ("link", "a0")]⟩ }).isOk = false := by
  decide

end Dsig.Ir
