import Lean
import Hfhss.ConcreteSecurity.Findings
import Hfhss.ConcreteSecurity.CheckerControls
import Hfhss.ConcreteSecurity.SamplerLink
import Hfhss.ConcreteSecurity.Shipped.Planes1to4
import Hfhss.ConcreteSecurity.Shipped.Planes5
import Hfhss.ConcreteSecurity.Shipped.Planes6
import Hfhss.ConcreteSecurity.Shipped.Planes7
import Hfhss.ConcreteSecurity.Shipped.Planes8
import Hfhss.ConcreteSecurity.Shipped.Planes9
import Hfhss.ConcreteSecurity.Shipped.Joint
import Hfhss.ConcreteSecurity.Shipped.TwoCorrupt
import Hfhss.ConcreteSecurity.Shipped.Controls
import Hfhss.ConcreteSecurity.Shipped.Ring
import Hfhss.ConcreteSecurity.Shipped.Tier1
import Hfhss.ConcreteSecurity.Shipped.Everyday80
import Hfhss.ConcreteSecurity.Shipped.SingleServer
import Hfhss.ConcreteSecurity.Shipped.C127Lora
import Hfhss.ConcreteSecurity.Shipped.PrimalHybridRows

/-!
# Concrete-security audit (`ConcreteSecurity/Audit.lean`)

`#concrete_security_audit` prints, for every shipped parameter set, the bound that is proved and what
it rests on:

* **cost models**: the definitions of `LatticeModel.lean` / `Combinatorial.lean` the statement is
  about, found by walking the statement's definitions. These are formulas from the literature taken
  as definitions of what an attack costs. No theorem asserts that they describe real attacks, that
  the three lattice families are the only attacks, or that anything is secure.
* **model assumptions**: structures the statement quantifies over. For the lattice rows this is
  `RealLog`.
* **axioms**: from the kernel's dependency walk, as `#print axioms`. The command fails on anything
  other than `propext`, `Classical.choice`, `Quot.sound`; in particular on `sorryAx` and on
  `Lean.ofReduceBool` (`native_decide`).

The output is pinned by `#guard_msgs`, so a changed bound, a new assumption or a new axiom is a build
failure.
-/

namespace Hfhss.ConcreteSecurity.Audit

open Lean Meta Elab Command

/-- Structures a statement may quantify over, with what they assume. -/
def modelAssumptions : List (Name × String) :=
  [(``Hfhss.ConcreteSecurity.RealLog,
    "RealLog K: an ordered field with log2 (additive and strictly increasing on positives, log2 2 = 1), "
      ++ "exp2 (positive, log2 (exp2 x) = x), and pi, e within 1e-15. Instantiated at the reals in "
      ++ "lean-real/HfhssReal/RealLog.lean, where every row below is restated without it.")]

/-- Cost-model definitions, with the source of the formula. -/
def costModels : List (Name × String) :=
  [(``Hfhss.ConcreteSecurity.Lattice.logDelta,
      "GSA root-Hermite factor delta(beta) (Chen 2013), block sizes beta >= 50"),
   (``Hfhss.ConcreteSecurity.Lattice.primalSucceeds,
      "primal uSVP success condition (ADPS16), Kannan embedding rescaled by sigma_e/sigma_s"),
   (``Hfhss.ConcreteSecurity.Lattice.dualCost,
      "dual distinguisher, eps = 2^c exp(-2 pi^2 tau^2), 2^(0.2075 beta) vectors per sieve"),
   (``Hfhss.ConcreteSecurity.Lattice.hybridCost,
      "probability-ordered dual hybrid (third ingredient of ePrint 2026/2117, as accounted in "
        ++ "spikes/compact_mlwe_lwe_estimate.py)"),
   (``Hfhss.ConcreteSecurity.Lattice.hybridCostAut,
      "probability-ordered dual hybrid with the automorphism-orbit credit of "
        ++ "validation/concrete_lattice_estimator.py (ePrint 2026/2117; orbit credit after ePrint 2026/1460)"),
   (``Hfhss.ConcreteSecurity.Lattice.primalHybridCost,
      "primal hybrid: guess g coordinates from a candidate list, then primal uSVP on the n - g others, "
        ++ "one reduction per candidate: s beta + log2 N - log2 mass (log2 N / 2 under Grover)"),
   (``Hfhss.ConcreteSecurity.GuessList,
      "candidate lists: any N distinct vectors over the per-coordinate support"),
   (``Hfhss.ConcreteSecurity.aroraGeMonomials,
      "Arora-Ge linearisation: C(n + D, D) monomials, as many samples")]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Constants reachable from `e` through definitions (not theorems) of this development. -/
partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | c :: rest =>
    if seen.contains c then reach env rest seen
    else
      let seen := seen.insert c
      match env.find? c with
      | some (.defnInfo d) =>
        if (`Hfhss).isPrefixOf c then
          reach env (d.value.getUsedConstants.toList ++ d.type.getUsedConstants.toList ++ rest) seen
        else reach env rest seen
      | some (.inductInfo _) => reach env rest seen
      | _ => reach env rest seen

private def natOf (e : Expr) : MetaM Nat := do
  let e ← whnf (← instantiateMVars e)
  match e.nat? with
  | some n => return n
  | none =>
    match e.rawNatLit? with
    | some n => return n
    | none => throwError "audit: not a numeral: {e}"

private def pairOf (e : Expr) : MetaM (Nat × Nat) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return (← natOf a, ← natOf b)
  | _ => throwError "audit: not a pair: {e}"

private def boolOf (e : Expr) : MetaM Bool := do
  let e ← whnf e
  if e.isConstOf ``true then return true
  if e.isConstOf ``false then return false
  throwError "audit: not a Boolean: {e}"

/-- `num / den` to three decimals, rounded down. -/
private def dec3 (num den : Nat) : String :=
  let v := num * 1000 / den
  let f := v % 1000
  s!"{v / 1000}." ++ (if f < 10 then "00" else if f < 100 then "0" else "") ++ toString f

/-- `num / den` to four decimals, rounded down. -/
private def dec4 (num den : Nat) : String :=
  let v := num * 10000 / den
  let f := v % 10000
  s!"{v / 10000}." ++ (if f < 10 then "000" else if f < 100 then "00" else if f < 1000 then "0" else "")
    ++ toString f

/-- A statement on one line, without this development's namespace prefixes. -/
private def oneLine (f : Format) : String :=
  let t := (f.pretty 100000).replace "Hfhss.ConcreteSecurity." "" |>.replace "Hfhss." ""
  " ".intercalate (((t.replace "\n" " ").splitOn " ").filter (· ≠ ""))

private def paramsStr (e : Expr) : MetaM String := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Hfhss.ConcreteSecurity.LweParams.mk, #[n, q, a, b, c, d]) =>
    let q ← natOf q
    return s!"n = {← natOf n}, q = {q} (2^{q.log2} <= q < 2^{q.log2 + 1}), "
      ++ s!"var_s = {← natOf a}/{← natOf b}, var_e = {← natOf c}/{← natOf d}"
  | _ => throwError "audit: not LweParams: {e}"

private def modelOf (e : Expr) : MetaM (Nat × String) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Hfhss.ConcreteSecurity.CostModel.mk, #[s, v, z, c, k, g]) =>
    let s ← natOf s
    return (s, s!"sieve {dec3 s 2000} beta, vectors {dec4 (← natOf v) 2000} beta, dual length delta^(d-{← natOf z}), "
      ++ s!"eps constant 2^{← natOf c}, kannan factor {← boolOf k}, grover on list {← boolOf g}")
  | _ => throwError "audit: not CostModel: {e}"

/-- What a statement proves, for the statement forms of `Rows.lean`; the pretty-printed statement
    otherwise. -/
def describe (type : Expr) : MetaM (List String) := do
  match type.getAppFnArgs with
  | (``Hfhss.ConcreteSecurity.RowBound, #[P, C, w, X, Td, Th]) =>
    let (s, m) ← modelOf C
    let X ← natOf X
    let (dn, dd) ← pairOf Td
    let (hn, hd) ← pairOf Th
    return [s!"parameters: {← paramsStr P}",
      s!"per-coordinate secret weights: {← ppExpr (← whnf w)}",
      s!"model: {m}",
      s!"proved: primal uSVP needs beta >= {X} ({dec3 (s * X) 2000} bits) for every sample count",
      s!"proved: dual cost >= {dec3 dn dd} bits for every lattice dimension and beta >= 50",
      s!"proved: hybrid cost >= {dec3 hn hd} bits for every guess count, dimension, beta >= 50 and candidate list"]
  | (``Hfhss.ConcreteSecurity.RowBoundAtLeast, #[P, C, w, bits]) =>
    let (_, m) ← modelOf C
    return [s!"parameters: {← paramsStr P}",
      s!"per-coordinate secret weights: {← ppExpr (← whnf w)}",
      s!"model: {m}",
      s!"proved: a row bound holds whose primal, dual and hybrid thresholds are each >= {← natOf bits} bits"]
  | (``Hfhss.ConcreteSecurity.RowBoundAut, #[P, C, aut, w, X, Td, Th]) =>
    let (s, m) ← modelOf C
    let X ← natOf X
    let (dn, dd) ← pairOf Td
    let (hn, hd) ← pairOf Th
    return [s!"parameters: {← paramsStr P}, |Aut| = {← natOf aut}",
      s!"per-coordinate secret weights: {← ppExpr (← whnf w)}",
      s!"model: {m}",
      s!"proved: primal uSVP needs beta >= {X} ({dec3 (s * X) 2000} bits) for every sample count",
      s!"proved: dual cost >= {dec3 dn dd} bits for every lattice dimension and beta >= 50",
      s!"proved: hybrid cost (orbit credit) >= {dec3 hn hd} bits for every guess count, dimension, beta >= 50 and candidate list"]
  | (``Hfhss.ConcreteSecurity.PrimalHybridBound, #[P, C, w, T]) =>
    let (_, m) ← modelOf C
    let (tn, td) ← pairOf T
    return [s!"parameters: {← paramsStr P}",
      s!"per-coordinate secret weights: {← ppExpr (← whnf w)}",
      s!"model: {m}",
      s!"proved: primal hybrid cost >= {dec3 tn td} bits for every guess count, sample count, beta >= 50 "
        ++ "solving the reduced instance, and candidate list"]
  | (``Hfhss.ConcreteSecurity.Views.VarOK, #[P, w, _]) =>
    return [s!"parameters: {← paramsStr P}",
      s!"proved: secret weights {← ppExpr (← whnf w)} and the error weights have the recorded variances"]
  | (``Hfhss.ConcreteSecurity.PrimalAttackBelow, #[P, C, bits]) =>
    let (_, m) ← modelOf C
    return [s!"parameters: {← paramsStr P}", s!"model: {m}",
      s!"proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below {← natOf bits} bits"]
  | (``Hfhss.ConcreteSecurity.PrimalAttainedAt, #[P, _, m, X]) =>
    return [s!"parameters: {← paramsStr P}",
      s!"proved: BKZ-{← natOf X} with m = {← natOf m} samples satisfies the primal condition"]
  | (``Hfhss.ConcreteSecurity.Views.ViewOK, #[P, w, k]) =>
    return [s!"parameters: {← paramsStr P}",
      s!"proved: weights {← ppExpr (← whnf w)} and both variances are those of the sum of {← natOf k} custodian shares"]
  | _ => return [s!"statement: {oneLine (← ppExpr type)}"]

def auditOne (name : Name) : CommandElabM (List String) := do
  let env ← getEnv
  let some ci := env.find? name | throwError "audit: unknown theorem {name}"
  unless ci matches .thmInfo _ do throwError "audit: {name} is not a theorem"
  let axioms ← Lean.collectAxioms name
  for a in axioms do
    unless allowedAxioms.contains a do throwError "audit: {name} depends on axiom {a}"
  let used := reach env ci.type.getUsedConstants.toList {}
  let models := costModels.filter (fun (c, _) => used.contains c)
  let assumptions := modelAssumptions.filter (fun (c, _) => used.contains c)
  let lines ← liftTermElabM (describe ci.type)
  let short := name.replacePrefix `Hfhss.ConcreteSecurity .anonymous
  let axs := if axioms.isEmpty then "none" else ", ".intercalate (axioms.toList.map toString)
  let names (l : List (Name × String)) : String :=
    if l.isEmpty then "none"
    else ", ".intercalate (l.map fun (c, _) => toString (c.replacePrefix `Hfhss.ConcreteSecurity .anonymous))
  return [s!"== {short}"] ++ lines.map ("   " ++ ·)
    ++ [s!"   rests on: cost models [{names models}]; model assumptions [{names assumptions}]; axioms [{axs}]"]

/-- The theorems that carry a shipped bound. -/
def entries : List Name := Id.run do
  let sh := `Hfhss.ConcreteSecurity.Shipped
  let cs := `Hfhss.ConcreteSecurity
  let mut out : List Name := []
  let rows := ["planes1", "planes2", "planes3", "planes4", "planes5", "planes6", "planes7", "planes8",
    "planes9", "ev80Planes4", "ev80Planes5", "ev80Planes6",
    "pt6n2560Joint", "q5n2560Joint", "pt6n2560TwoCorrupt", "q5n2560TwoCorrupt"]
  for r in rows do
    out := out ++ [sh ++ Name.mkSimple r ++ `view, sh ++ Name.mkSimple r ++ `classical,
      sh ++ Name.mkSimple r ++ `quantum]
  for r in rows.drop 3 do
    out := out ++ [sh ++ Name.mkSimple r ++ `primalAttained]
  for r in [`ev80Planes4, `ev80Planes5, `ev80Planes6] do
    out := out ++ [sh ++ r ++ `quantum257, sh ++ r ++ `classical ++ `atLeast80, sh ++ r ++ `quantum ++ `atLeast80]
  out := out ++ [sh ++ `ev80Planes5 ++ `quantum257 ++ `atLeast80,
    sh ++ `ev80Planes4 ++ `quantum257 ++ `thresholds_below80, sh ++ `ev80Planes6 ++ `quantum257 ++ `thresholds_below80]
  let ring := ["tmhssN2304", "tmhssN4608", "tier2RingFhe", "bonsai4Plane",
    "tier1Joint", "tier1OneCorrupt", "tier1TwoCorrupt",
    "singleServerN1024P11", "singleServerN1024P13", "singleServerN2048P21",
    "c127Lora54N512", "c127Lora30N512", "c127Lora30N256"]
  for r in ring do
    out := out ++ [sh ++ Name.mkSimple r ++ `dist, sh ++ Name.mkSimple r ++ `classical,
      sh ++ Name.mkSimple r ++ `quantum, sh ++ Name.mkSimple r ++ `primalAttained]
  out := out ++ [sh ++ `tmhssN2304 ++ `primalAttackBelow128]
  out := out ++ [sh ++ `planes4 ++ `rejects_d1536, sh ++ `planes5 ++ `rejects_d1536,
    sh ++ `planes6 ++ `rejects_d2048, sh ++ `planes7 ++ `rejects_d2560,
    sh ++ `planes8 ++ `rejects_d2560, sh ++ `planes9 ++ `rejects_d3072,
    sh ++ `ev80Planes4 ++ `rejects_d960, sh ++ `ev80Planes5 ++ `rejects_d1280,
    sh ++ `ev80Planes6 ++ `rejects_d1536, sh ++ `singleServerN1024P13 ++ `rejects_n9216]
  out := out ++ [cs ++ `aroraGe_cap_2560_one_corrupt, cs ++ `aroraGe_cap_2560_two_corrupt,
    cs ++ `aroraGe_cap_2560_joint, cs ++ `aroraGe_cap_everyday80,
    cs ++ `aroraGe_cap_c127_and_single_server,
    cs ++ `rejects_aroraGe_cost_below_128_without_cap, cs ++ `rejects_aroraGe_cap_2_50,
    cs ++ `aroraGe_cap_pt6_2304, cs ++ `rejects_aroraGe_pt6_2_40_fails_two_corrupt,
    cs ++ `pt6_oneCorrupt_from_sampler, cs ++ `pt6_joint_from_sampler, cs ++ `pt6_twoCorrupt_from_sampler,
    cs ++ `mac_many_streams, cs ++ `mac_many_streams_bits, cs ++ `one_hot_sketch_fraction,
    cs ++ `one_hot_sketch_bits,
    cs ++ `finding_aroraGe_tmhss_4608, cs ++ `finding_aroraGe_n2304_support3, cs ++ `finding_scaling_residues,
    cs ++ `tmhss_modulus_divisible,
    cs ++ `rejects_log2_one_ulp, cs ++ `rejects_log2_consistent, cs ++ `rejects_weigh_needs_distinct,
    cs ++ `rejects_hybrid_rejects_above, cs ++ `rejects_hybrid_needs_tail,
    cs ++ `rejects_hybrid_needs_every_block, cs ++ `rejects_primal_rejects_at_bound]
  for r in [`planes6, `planes5, `ev80Planes4, `ev80Planes5, `ev80Planes6] do
    for m in [`classical, `quantum] do
      out := out ++ [sh ++ r ++ m ++ `ph, sh ++ r ++ m ++ `ph ++ `check_fails_above,
        sh ++ r ++ m ++ `ph ++ `scan0_tight, sh ++ r ++ m ++ `ph ++ `first_block_attained]
    out := out ++ [sh ++ r ++ `quantum ++ `ph ++ `rate_halved]
  for r in [`ev80Planes4, `ev80Planes5, `ev80Planes6] do
    out := out ++ [sh ++ r ++ `quantum257 ++ `ph, sh ++ r ++ `quantum257 ++ `ph ++ `check_fails_above,
      sh ++ r ++ `quantum257 ++ `ph ++ `scan0_tight, sh ++ r ++ `quantum257 ++ `ph ++ `first_block_attained,
      sh ++ r ++ `quantum257 ++ `ph ++ `rate_halved]
  return out

elab "#concrete_security_audit" : command => do
  let mut lines : List String := []
  for (c, d) in modelAssumptions do
    lines := lines ++ [s!"model assumption {c.replacePrefix `Hfhss.ConcreteSecurity .anonymous}: {d}"]
  for (c, d) in costModels do
    lines := lines ++ [s!"cost model {c.replacePrefix `Hfhss.ConcreteSecurity .anonymous}: {d}"]
  for n in entries do
    lines := lines ++ (← auditOne n)
  logInfo ("\n".intercalate lines)

end Hfhss.ConcreteSecurity.Audit

/--
info: model assumption RealLog: RealLog K: an ordered field with log2 (additive and strictly increasing on positives, log2 2 = 1), exp2 (positive, log2 (exp2 x) = x), and pi, e within 1e-15. Instantiated at the reals in lean-real/HfhssReal/RealLog.lean, where every row below is restated without it.
cost model Lattice.logDelta: GSA root-Hermite factor delta(beta) (Chen 2013), block sizes beta >= 50
cost model Lattice.primalSucceeds: primal uSVP success condition (ADPS16), Kannan embedding rescaled by sigma_e/sigma_s
cost model Lattice.dualCost: dual distinguisher, eps = 2^c exp(-2 pi^2 tau^2), 2^(0.2075 beta) vectors per sieve
cost model Lattice.hybridCost: probability-ordered dual hybrid (third ingredient of ePrint 2026/2117, as accounted in spikes/compact_mlwe_lwe_estimate.py)
cost model Lattice.hybridCostAut: probability-ordered dual hybrid with the automorphism-orbit credit of validation/concrete_lattice_estimator.py (ePrint 2026/2117; orbit credit after ePrint 2026/1460)
cost model Lattice.primalHybridCost: primal hybrid: guess g coordinates from a candidate list, then primal uSVP on the n - g others, one reduction per candidate: s beta + log2 N - log2 mass (log2 N / 2 under Grover)
cost model GuessList: candidate lists: any N distinct vectors over the per-coordinate support
cost model aroraGeMonomials: Arora-Ge linearisation: C(n + D, D) monomials, as many samples
== Shipped.planes1.view
   parameters: n = 2560, q = 251 (2^7 <= q < 2^8), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes1.classical
   parameters: n = 2560, q = 251 (2^7 <= q < 2^8), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 658 (192.136 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes1.quantum
   parameters: n = 2560, q = 251 (2^7 <= q < 2^8), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 725 (192.125 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes2.view
   parameters: n = 2560, q = 60491 (2^15 <= q < 2^16), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes2.classical
   parameters: n = 2560, q = 60491 (2^15 <= q < 2^16), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 658 (192.136 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes2.quantum
   parameters: n = 2560, q = 60491 (2^15 <= q < 2^16), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 725 (192.125 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes3.view
   parameters: n = 2560, q = 14457349 (2^23 <= q < 2^24), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes3.classical
   parameters: n = 2560, q = 14457349 (2^23 <= q < 2^24), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 658 (192.136 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes3.quantum
   parameters: n = 2560, q = 14457349 (2^23 <= q < 2^24), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 725 (192.125 bits) for every sample count
   proved: dual cost >= 192.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 192.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes4.view
   parameters: n = 2560, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes4.classical
   parameters: n = 2560, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 851 (248.492 bits) for every sample count
   proved: dual cost >= 247.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 241.700 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes4.quantum
   parameters: n = 2560, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 851 (225.515 bits) for every sample count
   proved: dual cost >= 224.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 212.700 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.view
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes5.classical
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 652 (190.384 bits) for every sample count
   proved: dual cost >= 189.800 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 186.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.quantum
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 652 (172.780 bits) for every sample count
   proved: dual cost >= 172.200 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 164.800 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.view
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes6.classical
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 518 (151.256 bits) for every sample count
   proved: dual cost >= 150.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 148.300 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.quantum
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 518 (137.270 bits) for every sample count
   proved: dual cost >= 136.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 132.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes7.view
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes7.classical
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 543 (158.556 bits) for every sample count
   proved: dual cost >= 157.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 155.900 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes7.quantum
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 543 (143.895 bits) for every sample count
   proved: dual cost >= 143.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 139.100 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes8.view
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes8.classical
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 563 (164.396 bits) for every sample count
   proved: dual cost >= 163.800 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 161.700 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes8.quantum
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 563 (149.195 bits) for every sample count
   proved: dual cost >= 148.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 144.600 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes9.view
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes9.classical
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 580 (169.360 bits) for every sample count
   proved: dual cost >= 168.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 167.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes9.quantum
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 580 (153.700 bits) for every sample count
   proved: dual cost >= 153.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 149.400 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.view
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.classical
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 318 (92.856 bits) for every sample count
   proved: dual cost >= 92.200 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 90.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 318 (84.270 bits) for every sample count
   proved: dual cost >= 83.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 80.500 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.view
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.classical
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 326 (95.192 bits) for every sample count
   proved: dual cost >= 94.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 93.100 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 326 (86.390 bits) for every sample count
   proved: dual cost >= 86.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 83.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.view
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: weights [1, 8, 18, 8, 1] and both variances are those of the sum of 2 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.classical
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 316 (92.272 bits) for every sample count
   proved: dual cost >= 91.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 90.500 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 316 (83.740 bits) for every sample count
   proved: dual cost >= 83.400 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 81.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.pt6n2560Joint.view
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   proved: weights [1, 12, 51, 88, 51, 12, 1] and both variances are those of the sum of 3 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.pt6n2560Joint.classical
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 527 (153.884 bits) for every sample count
   proved: dual cost >= 153.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 151.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.pt6n2560Joint.quantum
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 527 (139.655 bits) for every sample count
   proved: dual cost >= 139.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 135.700 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.q5n2560Joint.view
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   proved: weights [1, 12, 51, 88, 51, 12, 1] and both variances are those of the sum of 3 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.q5n2560Joint.classical
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 664 (193.888 bits) for every sample count
   proved: dual cost >= 193.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 190.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.q5n2560Joint.quantum
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   per-coordinate secret weights: [1, 12, 51, 88, 51, 12, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 664 (175.960 bits) for every sample count
   proved: dual cost >= 175.400 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 170.100 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.pt6n2560TwoCorrupt.view
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   proved: weights [1, 4, 1] and both variances are those of the sum of 1 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.pt6n2560TwoCorrupt.classical
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 504 (147.168 bits) for every sample count
   proved: dual cost >= 146.500 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 142.700 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.pt6n2560TwoCorrupt.quantum
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 504 (133.560 bits) for every sample count
   proved: dual cost >= 133.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 124.500 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.q5n2560TwoCorrupt.view
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   proved: weights [1, 4, 1] and both variances are those of the sum of 1 custodian shares
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.q5n2560TwoCorrupt.classical
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal uSVP needs beta >= 631 (184.252 bits) for every sample count
   proved: dual cost >= 183.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 177.800 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.q5n2560TwoCorrupt.quantum
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   per-coordinate secret weights: [1, 4, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 631 (167.215 bits) for every sample count
   proved: dual cost >= 166.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 153.900 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes4.primalAttained
   parameters: n = 2560, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: BKZ-851 with m = 2352 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.primalAttained
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-652 with m = 2304 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.primalAttained
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-518 with m = 2352 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes7.primalAttained
   parameters: n = 3072, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   proved: BKZ-543 with m = 2816 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes8.primalAttained
   parameters: n = 3584, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   proved: BKZ-563 with m = 3280 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes9.primalAttained
   parameters: n = 4096, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   proved: BKZ-580 with m = 3744 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.primalAttained
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: BKZ-318 with m = 1120 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.primalAttained
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-326 with m = 1488 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.primalAttained
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-316 with m = 1680 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.pt6n2560Joint.primalAttained
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/1, var_e = 3/4
   proved: BKZ-527 with m = 2336 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.q5n2560Joint.primalAttained
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/1, var_e = 3/4
   proved: BKZ-664 with m = 2384 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.pt6n2560TwoCorrupt.primalAttained
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 1/3, var_e = 1/4
   proved: BKZ-504 with m = 2288 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.q5n2560TwoCorrupt.primalAttained
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 1/3, var_e = 1/4
   proved: BKZ-631 with m = 2304 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum257
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 318 (81.726 bits) for every sample count
   proved: dual cost >= 81.200 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 78.300 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.classical.atLeast80
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum.atLeast80
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum257
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 326 (83.782 bits) for every sample count
   proved: dual cost >= 83.500 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 80.900 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.classical.atLeast80
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum.atLeast80
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum257
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal uSVP needs beta >= 316 (81.212 bits) for every sample count
   proved: dual cost >= 80.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost >= 78.800 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.classical.atLeast80
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum.atLeast80
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum257.atLeast80
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: a row bound holds whose primal, dual and hybrid thresholds are each >= 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum257.thresholds_below80
   statement: ¬MeetsBits spikeQuantum257 318 (406, 5) (783, 10) 80
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.quantum257.thresholds_below80
   statement: ¬MeetsBits spikeQuantum257 316 (809, 10) (394, 5) 80
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tmhssN2304.dist
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tmhssN2304.classical
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 182 (53.144 bits) for every sample count
   proved: dual cost >= 53.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 52.500 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tmhssN2304.quantum
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 182 (46.774 bits) for every sample count
   proved: dual cost >= 46.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 46.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tmhssN2304.primalAttained
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   proved: BKZ-182 with m = 2256 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tmhssN4608.dist
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tmhssN4608.classical
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 506 (147.752 bits) for every sample count
   proved: dual cost >= 147.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 146.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tmhssN4608.quantum
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 506 (130.042 bits) for every sample count
   proved: dual cost >= 130.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 127.400 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tmhssN4608.primalAttained
   parameters: n = 4608, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   proved: BKZ-506 with m = 4400 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier2RingFhe.dist
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tier2RingFhe.classical
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 853 (249.076 bits) for every sample count
   proved: dual cost >= 248.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 244.900 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier2RingFhe.quantum
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 853 (219.221 bits) for every sample count
   proved: dual cost >= 218.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 212.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier2RingFhe.primalAttained
   parameters: n = 4608, q = 2287828610704211969 (2^60 <= q < 2^61), var_s = 2/3, var_e = 21/2
   proved: BKZ-853 with m = 4384 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.bonsai4Plane.dist
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.bonsai4Plane.classical
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 749 (218.708 bits) for every sample count
   proved: dual cost >= 218.100 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 212.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.bonsai4Plane.quantum
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 749 (192.493 bits) for every sample count
   proved: dual cost >= 191.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 182.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.bonsai4Plane.primalAttained
   parameters: n = 2304, q = 3715538693 (2^31 <= q < 2^32), var_s = 2/3, var_e = 3/4
   proved: BKZ-749 with m = 2080 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1Joint.dist
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/1, var_e = 2/1
   proved: secret weights [1, 3, 6, 7, 6, 3, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tier1Joint.classical
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/1, var_e = 2/1, |Aut| = 2304
   per-coordinate secret weights: [1, 3, 6, 7, 6, 3, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 473 (138.116 bits) for every sample count
   proved: dual cost >= 137.800 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 136.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1Joint.quantum
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/1, var_e = 2/1, |Aut| = 2304
   per-coordinate secret weights: [1, 3, 6, 7, 6, 3, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 473 (121.561 bits) for every sample count
   proved: dual cost >= 121.300 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 118.900 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1Joint.primalAttained
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/1, var_e = 2/1
   proved: BKZ-473 with m = 2160 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1OneCorrupt.dist
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/3, var_e = 4/3
   proved: secret weights [1, 2, 3, 2, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tier1OneCorrupt.classical
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/3, var_e = 4/3, |Aut| = 2304
   per-coordinate secret weights: [1, 2, 3, 2, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 465 (135.780 bits) for every sample count
   proved: dual cost >= 135.400 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 133.400 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1OneCorrupt.quantum
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/3, var_e = 4/3, |Aut| = 2304
   per-coordinate secret weights: [1, 2, 3, 2, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 465 (119.505 bits) for every sample count
   proved: dual cost >= 119.200 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 116.600 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1OneCorrupt.primalAttained
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 4/3, var_e = 4/3
   proved: BKZ-465 with m = 2144 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1TwoCorrupt.dist
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 2/3
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.tier1TwoCorrupt.classical
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 2/3, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 452 (131.984 bits) for every sample count
   proved: dual cost >= 131.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 129.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1TwoCorrupt.quantum
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 2/3, |Aut| = 2304
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 452 (116.164 bits) for every sample count
   proved: dual cost >= 115.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 112.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tier1TwoCorrupt.primalAttained
   parameters: n = 2304, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 2/3
   proved: BKZ-452 with m = 2096 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P11.dist
   parameters: n = 18432, q = 1960976200356796321016297486326061476289136317153265135189583153433872834902059609721133331374860289 (2^329 <= q < 2^330), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.singleServerN1024P11.classical
   parameters: n = 18432, q = 1960976200356796321016297486326061476289136317153265135189583153433872834902059609721133331374860289 (2^329 <= q < 2^330), var_s = 2/3, var_e = 1/2, |Aut| = 18432
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 564 (164.688 bits) for every sample count
   proved: dual cost >= 164.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 164.300 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P11.quantum
   parameters: n = 18432, q = 1960976200356796321016297486326061476289136317153265135189583153433872834902059609721133331374860289 (2^329 <= q < 2^330), var_s = 2/3, var_e = 1/2, |Aut| = 18432
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 564 (144.948 bits) for every sample count
   proved: dual cost >= 144.900 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 144.100 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P11.primalAttained
   parameters: n = 18432, q = 1960976200356796321016297486326061476289136317153265135189583153433872834902059609721133331374860289 (2^329 <= q < 2^330), var_s = 2/3, var_e = 1/2
   proved: BKZ-564 with m = 18112 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P13.dist
   parameters: n = 18432, q = 2160934278695634584119798052275468322184610533332283144918624985107578298603485203105329815733716000018016553319704577 (2^389 <= q < 2^390), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.singleServerN1024P13.classical
   parameters: n = 18432, q = 2160934278695634584119798052275468322184610533332283144918624985107578298603485203105329815733716000018016553319704577 (2^389 <= q < 2^390), var_s = 2/3, var_e = 1/2, |Aut| = 18432
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 447 (130.524 bits) for every sample count
   proved: dual cost >= 130.500 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 130.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P13.quantum
   parameters: n = 18432, q = 2160934278695634584119798052275468322184610533332283144918624985107578298603485203105329815733716000018016553319704577 (2^389 <= q < 2^390), var_s = 2/3, var_e = 1/2, |Aut| = 18432
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 447 (114.879 bits) for every sample count
   proved: dual cost >= 114.800 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 114.300 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P13.primalAttained
   parameters: n = 18432, q = 2160934278695634584119798052275468322184610533332283144918624985107578298603485203105329815733716000018016553319704577 (2^389 <= q < 2^390), var_s = 2/3, var_e = 1/2
   proved: BKZ-447 with m = 18320 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN2048P21.dist
   parameters: n = 36864, q = 1866662837528816291032939478288214491324446095029612336231354924262887850737673588221739046088677272927557823854611162110241888681387462035444246576676997259753458836037784165018899544784897 (2^628 <= q < 2^629), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.singleServerN2048P21.classical
   parameters: n = 36864, q = 1866662837528816291032939478288214491324446095029612336231354924262887850737673588221739046088677272927557823854611162110241888681387462035444246576676997259753458836037784165018899544784897 (2^628 <= q < 2^629), var_s = 2/3, var_e = 1/2, |Aut| = 36864
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 605 (176.660 bits) for every sample count
   proved: dual cost >= 176.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 176.300 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN2048P21.quantum
   parameters: n = 36864, q = 1866662837528816291032939478288214491324446095029612336231354924262887850737673588221739046088677272927557823854611162110241888681387462035444246576676997259753458836037784165018899544784897 (2^628 <= q < 2^629), var_s = 2/3, var_e = 1/2, |Aut| = 36864
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 605 (155.485 bits) for every sample count
   proved: dual cost >= 155.400 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 154.900 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN2048P21.primalAttained
   parameters: n = 36864, q = 1866662837528816291032939478288214491324446095029612336231354924262887850737673588221739046088677272927557823854611162110241888681387462035444246576676997259753458836037784165018899544784897 (2^628 <= q < 2^629), var_s = 2/3, var_e = 1/2
   proved: BKZ-605 with m = 35472 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora54N512.dist
   parameters: n = 9216, q = 5846006536489916354916249348299060661316361687041 (2^161 <= q < 2^162), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.c127Lora54N512.classical
   parameters: n = 9216, q = 5846006536489916354916249348299060661316361687041 (2^161 <= q < 2^162), var_s = 2/3, var_e = 1/2, |Aut| = 9216
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 574 (167.608 bits) for every sample count
   proved: dual cost >= 167.600 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 166.400 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora54N512.quantum
   parameters: n = 9216, q = 5846006536489916354916249348299060661316361687041 (2^161 <= q < 2^162), var_s = 2/3, var_e = 1/2, |Aut| = 9216
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 574 (147.518 bits) for every sample count
   proved: dual cost >= 147.500 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 145.700 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora54N512.primalAttained
   parameters: n = 9216, q = 5846006536489916354916249348299060661316361687041 (2^161 <= q < 2^162), var_s = 2/3, var_e = 1/2
   proved: BKZ-574 with m = 8704 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora30N512.dist
   parameters: n = 9216, q = 1320711623263099080118603750416239617 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.c127Lora30N512.classical
   parameters: n = 9216, q = 1320711623263099080118603750416239617 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2, |Aut| = 9216
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 853 (249.076 bits) for every sample count
   proved: dual cost >= 249.000 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 247.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora30N512.quantum
   parameters: n = 9216, q = 1320711623263099080118603750416239617 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2, |Aut| = 9216
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 853 (219.221 bits) for every sample count
   proved: dual cost >= 219.200 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 215.600 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora30N512.primalAttained
   parameters: n = 9216, q = 1320711623263099080118603750416239617 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2
   proved: BKZ-853 with m = 8848 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora30N256.dist
   parameters: n = 4608, q = 1322556640713698987291315339652341249 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2
   proved: secret weights [1, 1, 1] and the error weights have the recorded variances
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.c127Lora30N256.classical
   parameters: n = 4608, q = 1322556640713698987291315339652341249 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: primal uSVP needs beta >= 328 (95.776 bits) for every sample count
   proved: dual cost >= 95.700 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 95.000 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora30N256.quantum
   parameters: n = 4608, q = 1322556640713698987291315339652341249 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2, |Aut| = 4608
   per-coordinate secret weights: [1, 1, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list true
   proved: primal uSVP needs beta >= 328 (84.296 bits) for every sample count
   proved: dual cost >= 84.200 bits for every lattice dimension and beta >= 50
   proved: hybrid cost (orbit credit) >= 83.200 bits for every guess count, dimension, beta >= 50 and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.dualCost, Lattice.hybridCostAut, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.c127Lora30N256.primalAttained
   parameters: n = 4608, q = 1322556640713698987291315339652341249 (2^119 <= q < 2^120), var_s = 2/3, var_e = 1/2
   proved: BKZ-328 with m = 4560 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.tmhssN2304.primalAttackBelow128
   parameters: n = 2304, q = 307067158182115810509586432 (2^87 <= q < 2^88), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes4.rejects_d1536
   parameters: n = 1536, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.rejects_d1536
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.rejects_d2048
   parameters: n = 2048, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes7.rejects_d2560
   parameters: n = 2560, q = 39049078408188253 (2^55 <= q < 2^56), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes8.rejects_d2560
   parameters: n = 2560, q = 8239355544127721383 (2^62 <= q < 2^63), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes9.rejects_d3072
   parameters: n = 3072, q = 1639631753281416555217 (2^70 <= q < 2^71), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.rejects_d960
   parameters: n = 960, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.rejects_d1280
   parameters: n = 1280, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.rejects_d1536
   parameters: n = 1536, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 80 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.singleServerN1024P13.rejects_n9216
   parameters: n = 9216, q = 2160934278695634584119798052275468322184610533332283144918624985107578298603485203105329815733716000018016553319704577 (2^389 <= q < 2^390), var_s = 2/3, var_e = 1/2
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-0), eps constant 2^0, kannan factor true, grover on list false
   proved: some (m, beta >= 50) satisfies the primal condition with sieving cost below 128 bits
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== aroraGe_cap_2560_one_corrupt
   statement: sampleCap < aroraGeMonomials 2560 5
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== aroraGe_cap_2560_two_corrupt
   statement: sampleCap < aroraGeMonomials 2560 3
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== aroraGe_cap_2560_joint
   statement: sampleCap < aroraGeMonomials 2560 7
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== aroraGe_cap_everyday80
   statement: sampleCap < aroraGeMonomials 1216 3 ∧ sampleCap < aroraGeMonomials 1216 5 ∧ sampleCap < aroraGeMonomials 1216 7 ∧ sampleCap < aroraGeMonomials 1536 3 ∧ sampleCap < aroraGeMonomials 1536 5 ∧ sampleCap < aroraGeMonomials 1536 7 ∧ sampleCap < aroraGeMonomials 1792 3 ∧ sampleCap < aroraGeMonomials 1792 5 ∧ sampleCap < aroraGeMonomials 1792 7
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== aroraGe_cap_c127_and_single_server
   statement: c127SampleCap < aroraGeMonomials 4608 3 ∧ c127SampleCap < aroraGeMonomials 9216 3 ∧ pt6JointCap < aroraGeMonomials 18432 3 ∧ pt6JointCap < aroraGeMonomials 36864 3
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== rejects_aroraGe_cost_below_128_without_cap
   statement: aroraGeMonomials 2560 5 ^ 237 < 2 ^ (128 * 100)
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== rejects_aroraGe_cap_2_50
   statement: ¬2 ^ 50 < aroraGeMonomials 2560 5
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Quot.sound]
== aroraGe_cap_pt6_2304
   statement: pt6JointCap < aroraGeMonomials 2304 3 ∧ pt6JointCap < aroraGeMonomials 2304 5
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== rejects_aroraGe_pt6_2_40_fails_two_corrupt
   statement: ¬2 ^ 40 < aroraGeMonomials 2304 3
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Quot.sound]
== pt6_oneCorrupt_from_sampler
   statement: Views.shareSum pt6TernaryWeights 2 = [1, 2, 3, 2, 1] ∧ Views.VarianceIs (Views.shareSum pt6TernaryWeights 2) 4 3
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== pt6_joint_from_sampler
   statement: Views.shareSum pt6TernaryWeights 3 = [1, 3, 6, 7, 6, 3, 1] ∧ Views.VarianceIs (Views.shareSum pt6TernaryWeights 3) 2 1
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== pt6_twoCorrupt_from_sampler
   statement: Views.shareSum pt6TernaryWeights 1 = [1, 1, 1] ∧ Views.VarianceIs (Views.shareSum pt6TernaryWeights 1) 2 3
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== mac_many_streams
   statement: ∀ (K : Fp61) (L : List (List (Fp61 × Fp61))), (∀ (s : List (Fp61 × Fp61)), s ∈ L → BadStream s) → (finCount p61 fun x => anyStreamAccepts K (fp61Field.ofFin x) L) ≤ L.length
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== mac_many_streams_bits
   statement: ∀ (K : Fp61) (L : List (List (Fp61 × Fp61))), (∀ (s : List (Fp61 × Fp61)), s ∈ L → BadStream s) → ∀ {k : Nat}, k ≤ 60 → L.length ≤ 2 ^ k → (finCount p61 fun x => anyStreamAccepts K (fp61Field.ofFin x) L) * 2 ^ (60 - k) ≤ p61
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== one_hot_sketch_fraction
   statement: ∀ (C : Fp61) (u : List Fp61), u.length = 256 → ∀ (i j : Nat), i < j → u.getD i fp61Field.zero ≠ fp61Field.zero → u.getD j fp61Field.zero ≠ fp61Field.zero → (finCount p61 fun x => fp61Field.sub (fp61Field.mul (fp61Field.evalPoly u x) (fp61Field.evalPoly u x)) (fp61Field.mul C (fp61Field.evalPoly u (fp61Field.mul x x))) == fp61Field.zero) * 2 ^ 51 ≤ p61
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== one_hot_sketch_bits
   statement: 510 * 2 ^ 51 ≤ p61 ∧ ¬510 * 2 ^ 52 ≤ p61
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== finding_aroraGe_tmhss_4608
   statement: aroraGeMonomials 4608 3 < 2 ^ 34 ∧ aroraGeMonomials 4608 3 ^ 237 < 2 ^ (81 * 100)
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== finding_aroraGe_n2304_support3
   statement: aroraGeMonomials 2304 3 < 2 ^ 31 ∧ aroraGeMonomials 2304 3 ^ 237 < 2 ^ (74 * 100)
   rests on: cost models [aroraGeMonomials]; model assumptions [none]; axioms [propext, Classical.choice, Quot.sound]
== finding_scaling_residues
   statement: 251 * 241 * 239 * 233 * 229 * 227 % 2 ^ 20 = 297283 ∧ 251 * 241 * 239 * 233 * 229 % 2 ^ 20 = 107553
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== tmhss_modulus_divisible
   statement: 2 ^ 27 * p61 % 2 ^ 27 = 0 ∧ 2 ^ 27 * p61 % p61 = 0
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== rejects_log2_one_ulp
   statement: log2Hi 3 = log2Lo 3 + 1 ∧ log2Hi 175107974924611 = log2Lo 175107974924611 + 1
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== rejects_log2_consistent
   statement: log2Lo 9 ≤ 2 * log2Hi 3 ∧ 2 * log2Lo 3 ≤ log2Hi 9 ∧ log2Lo 6 ≤ scale + log2Hi 3 ∧ scale + log2Lo 3 ≤ log2Hi 6
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== rejects_weigh_needs_distinct
   statement: ¬Guess.lsum (Guess.wt [3]) (List.replicate 5 [0]) * 2 ≤ (List.replicate 5 [0]).length * (2 * 2) + (Guess.sq [3]).sum ^ 1
   rests on: cost models [none]; model assumptions [none]; axioms [propext]
== rejects_hybrid_rejects_above
   statement: hybridOK Shipped.planes6.params spikeClassical 0 1484 10 Shipped.planes6.weights 509 2359 460 Shipped.planes6.classical.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [propext, Quot.sound]
== rejects_hybrid_needs_tail
   statement: hybridOK Shipped.planes6.params spikeClassical 0 1483 10 Shipped.planes6.weights 508 2359 460 Shipped.planes6.classical.blocks.dropLast = false
   rests on: cost models [none]; model assumptions [none]; axioms [propext]
== rejects_hybrid_needs_every_block
   statement: hybridOK Shipped.planes6.params spikeClassical 0 1483 10 Shipped.planes6.weights 508 2359 460 (Shipped.planes6.classical.blocks.eraseIdx 5) = false
   rests on: cost models [none]; model assumptions [none]; axioms [propext]
== rejects_primal_rejects_at_bound
   statement: primalExcluded Shipped.planes6.params false 518 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes6.classical.ph
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal hybrid cost >= 150.600 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.classical.ph.check_fails_above
   statement: phBlocksCheck Shipped.planes6.params spikeClassical 1507 10 1099511627775 Shipped.planes6.classical.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes6.classical.ph.scan0_tight
   statement: primalExcluded (Shipped.planes6.params.drop 7) spikeClassical.kannan 516 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes6.classical.ph.first_block_attained
   parameters: n = 2553, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-516 with m = 2368 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.quantum.ph
   parameters: n = 2560, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 136.700 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.quantum.ph.check_fails_above
   statement: phBlocksCheck Shipped.planes6.params spikeQuantum 684 5 549755813887 Shipped.planes6.quantum.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes6.quantum.ph.scan0_tight
   statement: primalExcluded (Shipped.planes6.params.drop 7) spikeQuantum.kannan 516 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes6.quantum.ph.first_block_attained
   parameters: n = 2553, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-516 with m = 2368 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes6.quantum.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum Shipped.planes6.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes5.classical.ph
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal hybrid cost >= 189.500 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.classical.ph.check_fails_above
   statement: phBlocksCheck Shipped.planes5.params spikeClassical 948 5 1099511627775 Shipped.planes5.classical.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes5.classical.ph.scan0_tight
   statement: primalExcluded (Shipped.planes5.params.drop 7) spikeClassical.kannan 649 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes5.classical.ph.first_block_attained
   parameters: n = 2553, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-649 with m = 2400 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.quantum.ph
   parameters: n = 2560, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 171.900 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.quantum.ph.check_fails_above
   statement: phBlocksCheck Shipped.planes5.params spikeQuantum 172 1 549755813887 Shipped.planes5.quantum.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes5.quantum.ph.scan0_tight
   statement: primalExcluded (Shipped.planes5.params.drop 7) spikeQuantum.kannan 649 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.planes5.quantum.ph.first_block_attained
   parameters: n = 2553, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-649 with m = 2400 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.planes5.quantum.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum Shipped.planes5.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.classical.ph
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal hybrid cost >= 92.200 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.classical.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes4.params spikeClassical 923 10 1099511627775 Shipped.ev80Planes4.classical.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.classical.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes4.params.drop 7) spikeClassical.kannan 316 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.classical.ph.first_block_attained
   parameters: n = 1209, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: BKZ-316 with m = 1088 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum.ph
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 83.700 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes4.params spikeQuantum 419 5 549755813887 Shipped.ev80Planes4.quantum.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.quantum.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes4.params.drop 7) spikeQuantum.kannan 316 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.quantum.ph.first_block_attained
   parameters: n = 1209, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: BKZ-316 with m = 1088 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum Shipped.ev80Planes4.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.classical.ph
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal hybrid cost >= 94.600 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.classical.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes5.params spikeClassical 947 10 1099511627775 Shipped.ev80Planes5.classical.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.classical.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes5.params.drop 7) spikeClassical.kannan 324 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.classical.ph.first_block_attained
   parameters: n = 1529, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-324 with m = 1456 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum.ph
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 85.800 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes5.params spikeQuantum 859 10 549755813887 Shipped.ev80Planes5.quantum.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.quantum.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes5.params.drop 7) spikeQuantum.kannan 324 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.quantum.ph.first_block_attained
   parameters: n = 1529, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-324 with m = 1456 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum Shipped.ev80Planes5.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.classical.ph
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.292 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list false
   proved: primal hybrid cost >= 91.600 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.classical.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes6.params spikeClassical 917 10 1099511627775 Shipped.ev80Planes6.classical.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.classical.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes6.params.drop 7) spikeClassical.kannan 314 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.classical.ph.first_block_attained
   parameters: n = 1785, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-314 with m = 1712 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum.ph
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.265 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 83.200 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes6.params spikeQuantum 833 10 549755813887 Shipped.ev80Planes6.quantum.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.quantum.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes6.params.drop 7) spikeQuantum.kannan 314 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.quantum.ph.first_block_attained
   parameters: n = 1785, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-314 with m = 1712 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum Shipped.ev80Planes6.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.quantum257.ph
   parameters: n = 1216, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 81.200 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum257.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes4.params spikeQuantum257 813 10 549755813887 Shipped.ev80Planes4.quantum257.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.quantum257.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes4.params.drop 7) spikeQuantum257.kannan 316 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes4.quantum257.ph.first_block_attained
   parameters: n = 1209, q = 3368562317 (2^31 <= q < 2^32), var_s = 2/3, var_e = 1/2
   proved: BKZ-316 with m = 1088 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes4.quantum257.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum257 Shipped.ev80Planes4.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.quantum257.ph
   parameters: n = 1536, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 83.200 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum257.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes5.params spikeQuantum257 833 10 549755813887 Shipped.ev80Planes5.quantum257.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.quantum257.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes5.params.drop 7) spikeQuantum257.kannan 324 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes5.quantum257.ph.first_block_attained
   parameters: n = 1529, q = 771400770593 (2^39 <= q < 2^40), var_s = 2/3, var_e = 1/2
   proved: BKZ-324 with m = 1456 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes5.quantum257.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum257 Shipped.ev80Planes5.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.quantum257.ph
   parameters: n = 1792, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   per-coordinate secret weights: [1, 8, 18, 8, 1]
   model: sieve 0.257 beta, vectors 0.2075 beta, dual length delta^(d-1), eps constant 2^2, kannan factor false, grover on list true
   proved: primal hybrid cost >= 80.600 bits for every guess count, sample count, beta >= 50 solving the reduced instance, and candidate list
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds, Lattice.primalHybridCost, GuessList]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum257.ph.check_fails_above
   statement: phBlocksCheck Shipped.ev80Planes6.params spikeQuantum257 807 10 549755813887 Shipped.ev80Planes6.quantum257.ph.blocks = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.quantum257.ph.scan0_tight
   statement: primalExcluded (Shipped.ev80Planes6.params.drop 7) spikeQuantum257.kannan 314 = false
   rests on: cost models [none]; model assumptions [none]; axioms [none]
== Shipped.ev80Planes6.quantum257.ph.first_block_attained
   parameters: n = 1785, q = 175107974924611 (2^47 <= q < 2^48), var_s = 2/3, var_e = 1/2
   proved: BKZ-314 with m = 1712 samples satisfies the primal condition
   rests on: cost models [Lattice.logDelta, Lattice.primalSucceeds]; model assumptions [RealLog]; axioms [propext, Classical.choice, Quot.sound]
== Shipped.ev80Planes6.quantum257.ph.rate_halved
   statement: ¬GuessRateOK spikeQuantum257 Shipped.ev80Planes6.weights 1099511627775
   rests on: cost models [none]; model assumptions [none]; axioms [none]
-/
#guard_msgs in
#concrete_security_audit
