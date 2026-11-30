import Hfhss.ConcreteSecurity.Audit
import HfhssReal.Rows

/-!
# Audit of the real-number statements (`HfhssReal/Audit.lean`)

`#real_audit` prints, for every shipped-row theorem at `ℝ`, the bound it states, whether the statement
still quantifies over a `RealLog` structure (it must not: `realLog` is a constructed instance) and its
kernel axioms. It fails on a `RealLog` binder in a statement, on a statement that does not mention
`realLog`, and on any axiom other than `propext`, `Classical.choice`, `Quot.sound`. Its output is
pinned by `#guard_msgs`.
-/

namespace HfhssReal.Audit

open Lean Meta Elab Command Hfhss.ConcreteSecurity

/-- Some binder in `e` ranges over `RealLog _`. -/
partial def hasRealLogBinder : Expr → Bool
  | .forallE _ t b _ => t.isAppOf ``RealLog || hasRealLogBinder t || hasRealLogBinder b
  | .lam _ t b _ => t.isAppOf ``RealLog || hasRealLogBinder t || hasRealLogBinder b
  | .letE _ t v b _ => t.isAppOf ``RealLog || hasRealLogBinder v || hasRealLogBinder b
  | .app f a => hasRealLogBinder f || hasRealLogBinder a
  | .mdata _ e => hasRealLogBinder e
  | _ => false

/-- The `Hfhss.ConcreteSecurity` statement form a real statement specialises. -/
def sourceForm (type : Expr) : Option Expr :=
  match type.getAppFnArgs with
  | (``HfhssReal.RowBoundReal, args) => some (mkAppN (mkConst ``RowBound) args)
  | (``HfhssReal.RowBoundAutReal, args) => some (mkAppN (mkConst ``RowBoundAut) args)
  | (``HfhssReal.PrimalAttackBelowReal, args) => some (mkAppN (mkConst ``PrimalAttackBelow) args)
  | (``Lattice.primalSucceeds, args) =>
    if args.size = 12 then some (mkAppN (mkConst ``PrimalAttainedAt) #[args[8]!, args[9]!, args[10]!, args[11]!])
    else none
  | _ => none

/-- `generic` applied to `ℝ`, its instances and `realLog`: the type of `generic (K := ℝ) realLog`. -/
def specialise (generic : Name) : MetaM Expr := do
  let some ci := (← getEnv).find? generic | throwError "real audit: unknown theorem {generic}"
  let ty ← deltaExpand ci.type (fun n => n == ``RowBound || n == ``RowBoundAut
    || n == ``PrimalAttackBelow || n == ``PrimalAttainedAt)
  let .forallE _ _ body _ := ty | throwError "real audit: {generic} does not quantify over a field"
  let mut t := body.instantiate1 (mkConst ``Real)
  for _ in [0:6] do
    let .forallE _ d b _ := t | throwError "real audit: {generic} has fewer instance binders than RealLog needs"
    let inst ← synthInstance d
    t := b.instantiate1 inst
  let .forallE _ d b _ := t | throwError "real audit: {generic} does not quantify over RealLog"
  unless d.isAppOf ``RealLog do throwError "real audit: {generic}: expected a RealLog binder, found {d}"
  return b.instantiate1 (mkConst ``HfhssReal.realLog)

/-- The real statement `name` is, up to definitional unfolding, `generic` specialised at `realLog`. -/
def checkPair (name generic : Name) : MetaM Unit := do
  let some ci := (← getEnv).find? name | throwError "real audit: unknown theorem {name}"
  let spec ← specialise generic
  unless ← withTransparency .default (isDefEq ci.type spec) do
    throwError "real audit: {name} is not {generic} at realLog"

/-- `HfhssReal.<row>.<model>.real` restates `Hfhss.ConcreteSecurity.Shipped.<row>.<model>`. -/
def genericOf (name : Name) : Name :=
  (name.getPrefix.replacePrefix `HfhssReal `Hfhss.ConcreteSecurity.Shipped)

def auditOne (name : Name) : CommandElabM (List String) := do
  let env ← getEnv
  let some ci := env.find? name | throwError "real audit: unknown theorem {name}"
  let axioms ← Lean.collectAxioms name
  for a in axioms do
    unless Audit.allowedAxioms.contains a do throwError "real audit: {name} depends on axiom {a}"
  let unfolded ← liftTermElabM <| deltaExpand ci.type
    (fun n => n == ``HfhssReal.RowBoundReal || n == ``HfhssReal.RowBoundAutReal
      || n == ``HfhssReal.PrimalAttackBelowReal || n == ``RowBound || n == ``RowBoundAut
      || n == ``PrimalAttackBelow || n == ``PrimalAttainedAt)
  if hasRealLogBinder unfolded then throwError "real audit: {name} still quantifies over RealLog"
  unless unfolded.getUsedConstants.contains ``HfhssReal.realLog do
    throwError "real audit: {name} does not mention realLog"
  let some src := sourceForm ci.type | throwError "real audit: unexpected statement form of {name}"
  let some gi := env.find? (genericOf name) | throwError "real audit: no generic theorem for {name}"
  unless gi.type == src do throwError "real audit: {name} does not restate {genericOf name}"
  liftTermElabM (checkPair name (genericOf name))
  let lines ← liftTermElabM (Audit.describe src)
  let short := name.replacePrefix `HfhssReal .anonymous
  let axs := if axioms.isEmpty then "none" else ", ".intercalate (axioms.toList.map toString)
  return [s!"== {short}"] ++ lines.map ("   " ++ ·)
    ++ [s!"   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [{axs}]"]

/-- The real statements, in declaration order. -/
def entries : CommandElabM (List Name) := do
  let env ← getEnv
  let generic := [``HfhssReal.RowBound.real, ``HfhssReal.RowBoundAut.real, ``HfhssReal.PrimalAttackBelow.real,
    ``HfhssReal.PrimalAttainedAt.real]
  let some mod := env.getModuleIdx? `HfhssReal.Rows | throwError "real audit: HfhssReal.Rows not loaded"
  let names := (env.header.moduleData[mod.toNat]!).constNames.toList.filter fun n =>
    (`HfhssReal).isPrefixOf n && n.getString! == "real" && !generic.contains n
  return names.toArray.qsort (fun a b => a.toString < b.toString) |>.toList

/-- Audit one theorem (used for the audit's own tooth). -/
elab "#real_audit_one " id:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  logInfo ("\n".intercalate (← auditOne n))

/-- Check that `name` restates `generic` at `realLog` (used for the audit's own teeth). -/
elab "#real_audit_pair " a:ident b:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo a)
  let g ← liftCoreM (realizeGlobalConstNoOverloadWithInfo b)
  liftTermElabM (checkPair n g)
  logInfo m!"{n} restates {g} at realLog"

elab "#real_audit" : command => do
  let mut lines : List String := ["realLog: log2 = Real.logb 2, exp2 x = 2 ^ x, pi = Real.pi, e = Real.exp 1"]
  for n in ← entries do
    lines := lines ++ (← auditOne n)
  logInfo ("\n".intercalate lines)

end HfhssReal.Audit
/-! ### Teeth of the audit -/

namespace HfhssReal

open Hfhss.ConcreteSecurity Hfhss.ConcreteSecurity.Shipped

/-- A restatement weakened behind `False →` is not the generic theorem at `realLog`. -/
theorem weakened_planes6_classical :
    False → RowBoundReal planes6.params spikeClassical planes6.weights 518 (753, 5) (1483, 10) :=
  fun _ => planes6.classical.real

/-- A restatement with a smaller threshold restates nothing it claims. -/
theorem lowered_planes6_classical :
    RowBoundReal planes6.params spikeClassical planes6.weights 518 (753, 5) (1482, 10) := by
  obtain ⟨h1, h2, h3⟩ := planes6.classical.real
  refine ⟨h1, h2, fun g d β N mass hd hβ hG => le_trans ?_ (h3 g d β N mass hd hβ hG)⟩
  norm_num

/-- The same attained primal point at an opaque `RealLog ℝ`: it mentions `realLog` but is not about it. -/
theorem planted_planes6_primalAttained :
    Lattice.primalSucceeds (Classical.choice ⟨realLog⟩) planes6.params spikeClassical 2352 518 :=
  planes6.primalAttained _

end HfhssReal

/-- error: real audit: HfhssReal.planted_planes6_primalAttained is not Hfhss.ConcreteSecurity.Shipped.planes6.primalAttained at realLog -/
#guard_msgs in
#real_audit_pair HfhssReal.planted_planes6_primalAttained Hfhss.ConcreteSecurity.Shipped.planes6.primalAttained

/-- info: HfhssReal.planes6.classical.real restates Hfhss.ConcreteSecurity.Shipped.planes6.classical at realLog -/
#guard_msgs in
#real_audit_pair HfhssReal.planes6.classical.real Hfhss.ConcreteSecurity.Shipped.planes6.classical

/-- error: real audit: HfhssReal.weakened_planes6_classical is not Hfhss.ConcreteSecurity.Shipped.planes6.classical at realLog -/
#guard_msgs in
#real_audit_pair HfhssReal.weakened_planes6_classical Hfhss.ConcreteSecurity.Shipped.planes6.classical

/-- error: real audit: HfhssReal.lowered_planes6_classical is not Hfhss.ConcreteSecurity.Shipped.planes6.classical at realLog -/
#guard_msgs in
#real_audit_pair HfhssReal.lowered_planes6_classical Hfhss.ConcreteSecurity.Shipped.planes6.classical

/-- error: real audit: HfhssReal.planes6.classical.real is not Hfhss.ConcreteSecurity.Shipped.planes7.classical at realLog -/
#guard_msgs in
#real_audit_pair HfhssReal.planes6.classical.real Hfhss.ConcreteSecurity.Shipped.planes7.classical

/-- error: real audit: Hfhss.ConcreteSecurity.Shipped.planes6.classical still quantifies over RealLog -/
#guard_msgs in
#real_audit_one Hfhss.ConcreteSecurity.Shipped.planes6.classical

/--
info: realLog: log2 = Real.logb 2, exp2 x = 2 ^ x, pi = Real.pi, e = Real.exp 1
== bonsai4Plane.classical.real
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 749 (218.708 bits) for every sample count
   proved: dual cost >= 218.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 212.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== bonsai4Plane.primalAttained.real
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4
   proved: BKZ-749 with m = 2080 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== bonsai4Plane.quantum.real
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 749 (192.493 bits) for every sample count
   proved: dual cost >= 191.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 182.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes1.classical.real
   parameters: n = 2048, q = 251 (2^7 <= q < 2^8), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 658 (192.136 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes1.quantum.real
   parameters: n = 2048, q = 251 (2^7 <= q < 2^8), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 725 (192.125 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes2.classical.real
   parameters: n = 2048, q = 60491 (2^15 <= q < 2^16), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 658 (192.136 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes2.quantum.real
   parameters: n = 2048, q = 60491 (2^15 <= q < 2^16), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 725 (192.125 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes3.classical.real
   parameters: n = 2048, q = 14457349 (2^23 <= q < 2^24), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 658 (192.136 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes3.quantum.real
   parameters: n = 2048, q = 14457349 (2^23 <= q < 2^24), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 725 (192.125 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes4.classical.real
   parameters: n = 2048, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 640 (186.880 bits) for every sample count
   proved: dual cost >= 186.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 181.600 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes4.quantum.real
   parameters: n = 2048, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 640 (169.600 bits) for every sample count
   proved: dual cost >= 168.800 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 160.300 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes5.classical.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 485 (141.620 bits) for every sample count
   proved: dual cost >= 141.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 138.400 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes5.primalAttained.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-485 with m = 1888 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes5.quantum.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 485 (128.525 bits) for every sample count
   proved: dual cost >= 127.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 123.300 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes5.tooth_d1536.real
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes6.classical.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 518 (151.256 bits) for every sample count
   proved: dual cost >= 150.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 148.300 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes6.primalAttained.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-518 with m = 2352 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes6.quantum.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 518 (137.270 bits) for every sample count
   proved: dual cost >= 136.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 132.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes6.tooth_d2048.real
   parameters: n = 2048, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes7.classical.real
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 543 (158.556 bits) for every sample count
   proved: dual cost >= 157.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 155.900 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes7.primalAttained.real
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   proved: BKZ-543 with m = 2816 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes7.quantum.real
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 543 (143.895 bits) for every sample count
   proved: dual cost >= 143.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 139.100 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes7.tooth_d2560.real
   parameters: n = 2560, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes8.classical.real
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 563 (164.396 bits) for every sample count
   proved: dual cost >= 163.800 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 161.700 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes8.primalAttained.real
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   proved: BKZ-563 with m = 3280 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes8.quantum.real
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 563 (149.195 bits) for every sample count
   proved: dual cost >= 148.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 144.600 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes8.tooth_d2560.real
   parameters: n = 2560, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes9.classical.real
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 580 (169.360 bits) for every sample count
   proved: dual cost >= 168.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 167.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes9.primalAttained.real
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   proved: BKZ-580 with m = 3744 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes9.quantum.real
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 580 (153.700 bits) for every sample count
   proved: dual cost >= 153.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 149.400 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== planes9.tooth_d3072.real
   parameters: n = 3072, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== pt6n2560Joint.classical.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 527 (153.884 bits) for every sample count
   proved: dual cost >= 153.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 151.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== pt6n2560Joint.primalAttained.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   proved: BKZ-527 with m = 2336 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== pt6n2560Joint.quantum.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 527 (139.655 bits) for every sample count
   proved: dual cost >= 139.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 135.700 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== pt6n2560TwoCorrupt.classical.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 504 (147.168 bits) for every sample count
   proved: dual cost >= 146.500 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 142.700 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== pt6n2560TwoCorrupt.primalAttained.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   proved: BKZ-504 with m = 2288 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== pt6n2560TwoCorrupt.quantum.real
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 504 (133.560 bits) for every sample count
   proved: dual cost >= 133.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 124.500 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== q5n2048Joint.classical.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 495 (144.540 bits) for every sample count
   proved: dual cost >= 143.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 141.600 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== q5n2048Joint.primalAttained.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   proved: BKZ-495 with m = 1872 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== q5n2048Joint.quantum.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 495 (131.175 bits) for every sample count
   proved: dual cost >= 130.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 126.900 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== q5n2048TwoCorrupt.classical.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 469 (136.948 bits) for every sample count
   proved: dual cost >= 136.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 132.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== q5n2048TwoCorrupt.primalAttained.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   proved: BKZ-469 with m = 1856 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== q5n2048TwoCorrupt.quantum.real
   parameters: n = 2048, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 469 (124.285 bits) for every sample count
   proved: dual cost >= 123.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 114.800 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1Joint.classical.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 3/4, |Aut| = 2304
   per-coordinate secret weights: [1, 21, 150, 385, 150, 21, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 453 (132.276 bits) for every sample count
   proved: dual cost >= 131.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 129.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1Joint.primalAttained.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 3/4
   proved: BKZ-453 with m = 2096 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1Joint.quantum.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 3/4, |Aut| = 2304
   per-coordinate secret weights: [1, 21, 150, 385, 150, 21, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 453 (116.421 bits) for every sample count
   proved: dual cost >= 116.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 111.700 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1OneCorrupt.classical.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/9, var_e = 1/2, |Aut| = 2304
   per-coordinate secret weights: [1, 14, 51, 14, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 445 (129.940 bits) for every sample count
   proved: dual cost >= 129.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 126.100 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1OneCorrupt.primalAttained.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/9, var_e = 1/2
   proved: BKZ-445 with m = 2144 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1OneCorrupt.quantum.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/9, var_e = 1/2, |Aut| = 2304
   per-coordinate secret weights: [1, 14, 51, 14, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 445 (114.365 bits) for every sample count
   proved: dual cost >= 114.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 107.600 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1TwoCorrupt.classical.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/9, var_e = 1/4, |Aut| = 2304
   per-coordinate secret weights: [1, 7, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 433 (126.436 bits) for every sample count
   proved: dual cost >= 126.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 118.800 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1TwoCorrupt.primalAttackBelow128.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/9, var_e = 1/4
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1TwoCorrupt.primalAttained.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/9, var_e = 1/4
   proved: BKZ-433 with m = 2032 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier1TwoCorrupt.quantum.real
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/9, var_e = 1/4, |Aut| = 2304
   per-coordinate secret weights: [1, 7, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 433 (111.281 bits) for every sample count
   proved: dual cost >= 111.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 98.400 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier2RingFhe.classical.real
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 853 (249.076 bits) for every sample count
   proved: dual cost >= 248.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 244.900 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier2RingFhe.primalAttained.real
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2
   proved: BKZ-853 with m = 4384 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tier2RingFhe.quantum.real
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 853 (219.221 bits) for every sample count
   proved: dual cost >= 218.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 212.200 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN2304.classical.real
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 182 (53.144 bits) for every sample count
   proved: dual cost >= 53.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 52.500 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN2304.primalAttackBelow128.real
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN2304.primalAttained.real
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   proved: BKZ-182 with m = 2256 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN2304.quantum.real
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 182 (46.774 bits) for every sample count
   proved: dual cost >= 46.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 46.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN4608.classical.real
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 506 (147.752 bits) for every sample count
   proved: dual cost >= 147.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 146.000 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN4608.primalAttained.real
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   proved: BKZ-506 with m = 4400 samples satisfies the primal condition
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
== tmhssN4608.quantum.real
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 506 (130.042 bits) for every sample count
   proved: dual cost >= 130.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 127.400 bits for every guess count, dimension, beta >= 50 and candidate list
   at realLog (Real.logb 2, Real.rpow, Real.pi, Real.exp 1); quantifies over RealLog: no; axioms [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#real_audit
