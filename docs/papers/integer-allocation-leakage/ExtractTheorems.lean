-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Adapted from docs/papers/proof-authenticated-optimizing-daos/ExtractTheorems.lean (itself from Trjitt).
import Coordination.DenominationsMinimaxAudit

/-! Static appendix printer. Each entry is checked against its defining module.
Definitions are printed with their bodies unless they contain lengthy proofs.
The archive checker adds source hashes to the TeX generated at elaboration. -/

open Lean Meta

namespace AllocationPaper

inductive Kind where
  | thm    -- theorem: signature
  | defn   -- definition: signature and body
  | sig    -- definition: signature only
  | group  -- a type with its constructors: signatures
  | struct -- a structure or class with the types of its fields
  deriving BEq

structure Target where
  label : String
  kind : Kind
  mod : Name
  decls : List Name

def M (s : String) : Name := (`Coordination).str s
def D (s : String) : Name := s.splitOn "." |>.foldl (fun n p => n.str p) `Coordination.Denominations
def X (s : String) : Name := s.splitOn "." |>.foldl (fun n p => n.str p) `Coordination.Denominations.Minimax

def targets : Array Target := #[
  -- the model
  ⟨"Route", .group, M "Denominations", [D "Route", D "Route.done", D "Route.give"]⟩,
  ⟨"Positive", .defn, M "Denominations", [D "Counts.positive"]⟩,
  ⟨"OrderedField", .struct, M "DenominationsField", [X "OrderedField", X "OrderedField.zero", X "OrderedField.one", X "OrderedField.add_assoc", X "OrderedField.add_comm", X "OrderedField.add_zero", X "OrderedField.add_neg", X "OrderedField.mul_assoc", X "OrderedField.mul_comm", X "OrderedField.mul_one", X "OrderedField.mul_add", X "OrderedField.zero_ne_one", X "OrderedField.mul_inv", X "OrderedField.inv_zero", X "OrderedField.le_trans", X "OrderedField.le_antisymm", X "OrderedField.le_total", X "OrderedField.add_le_add", X "OrderedField.mul_nonneg"]⟩,
  ⟨"RatField", .sig, M "DenominationsField", [X "instOrderedFieldRat"]⟩,
  ⟨"Sum", .thm, M "DenominationsField", [X "sum.eq_foldr"]⟩,
  ⟨"Words", .sig, M "DenominationsRule", [X "words"]⟩,
  ⟨"MemWords", .thm, M "DenominationsRule", [X "mem_words"]⟩,
  ⟨"Rule", .struct, M "DenominationsRule", [X "Rule", X "Rule.weight", X "Rule.nonneg", X "Rule.total", X "Rule.support"]⟩,
  ⟨"Expect", .defn, M "DenominationsRule", [X "Rule.expect"]⟩,
  ⟨"Mean", .defn, M "DenominationsRule", [X "Rule.mean"]⟩,
  ⟨"Variation", .defn, M "DenominationsRule", [X "Rule.Variation"]⟩,
  ⟨"LawOfCount", .defn, M "DenominationsRule", [X "Rule.law"]⟩,
  ⟨"Gap", .defn, M "DenominationsTransport", [X "gap"]⟩,
  ⟨"Joint", .defn, M "DenominationsRule", [X "Joint"]⟩,
  ⟨"Expense", .defn, M "DenominationsRule", [X "expense"]⟩,
  ⟨"Wasserstein", .defn, M "DenominationsRule", [X "Wasserstein"]⟩,
  ⟨"Transport", .defn, M "DenominationsRule", [X "Rule.Transport"]⟩,
  ⟨"MeanOptimum", .defn, M "DenominationsOptima", [X "MeanOptimum"]⟩,
  ⟨"Optimum", .defn, M "DenominationsOptima", [X "Optimum"]⟩,
  -- generating multisets
  ⟨"Universal", .defn, M "Denominations", [D "universal"]⟩,
  ⟨"Small", .defn, M "Denominations", [D "small"]⟩,
  ⟨"Covers", .defn, M "Denominations", [D "covers"]⟩,
  ⟨"Criterion", .thm, M "Denominations", [D "criterion"]⟩,
  ⟨"CheckIff", .thm, M "Denominations", [D "check_iff"]⟩,
  ⟨"Sharp", .thm, M "Denominations", [D "sharp"]⟩,
  ⟨"UnitsNeeded", .thm, M "DenominationsTable", [X "units_needed"]⟩,
  ⟨"TwosUniversal", .thm, M "DenominationsTable", [X "twos_universal"]⟩,
  -- Result 1
  ⟨"LowerShort", .thm, M "DenominationsGeneral", [X "Rule.lower_short"]⟩,
  ⟨"LowerDivisible", .thm, M "DenominationsGeneral", [X "Rule.lower_divisible"]⟩,
  ⟨"LowerSucc", .thm, M "DenominationsGeneral", [X "Rule.lower_succ"]⟩,
  ⟨"ZeroIff", .thm, M "DenominationsGeneral", [X "Rule.zero_iff"]⟩,
  -- Result 2
  ⟨"CouplingLower", .thm, M "DenominationsRule", [X "Rule.coupling_lower"]⟩,
  ⟨"Differ", .thm, M "DenominationsRule", [X "Joint.differ"]⟩,
  ⟨"TransportMean", .thm, M "DenominationsRule", [X "Rule.Transport.variation"]⟩,
  ⟨"Law", .struct, M "DenominationsModel", [X "Law", X "Law.choices", X "Law.size", X "Law.valid"]⟩,
  ⟨"LawRule", .sig, M "DenominationsRule", [X "Law.rule"]⟩,
  ⟨"LawRuleLaw", .thm, M "DenominationsRule", [X "Law.rule_law"]⟩,
  ⟨"Targets", .struct, M "DenominationsModel", [X "Targets", X "Targets.fill", X "Targets.length", X "Targets.total", X "Targets.cap", X "Targets.width"]⟩,
  ⟨"Parts", .defn, M "DenominationsRoutes", [X "parts"]⟩,
  ⟨"RoundGet", .thm, M "DenominationsOffset", [X "roundVec_get"]⟩,
  ⟨"RoundMean", .thm, M "DenominationsOffset", [X "roundVec_mean"]⟩,
  ⟨"RoundSum", .thm, M "DenominationsOffset", [X "roundVec_sum"]⟩,
  ⟨"RoundCap", .thm, M "DenominationsOffset", [X "roundVec_cap"]⟩,
  ⟨"RoundPerm", .thm, M "DenominationsOffset", [X "roundVec_perm"]⟩,
  ⟨"AssignSpec", .thm, M "DenominationsRoutes", [X "assign_spec"]⟩,
  ⟨"SampleSpec", .thm, M "DenominationsTransport", [X "sample_spec"]⟩,
  ⟨"Cyclic", .defn, M "DenominationsTransport", [X "cyclic"]⟩,
  ⟨"Count", .defn, M "Denominations", [D "Counts.count"]⟩,
  ⟨"CyclicMean", .thm, M "DenominationsTransport", [X "cyclic_mean"]⟩,
  ⟨"CyclicWasserstein", .thm, M "DenominationsOptima", [X "cyclic_wasserstein"]⟩,
  ⟨"CyclicRule", .thm, M "DenominationsOptima", [X "cyclic_rule"]⟩,
  -- Result 3
  ⟨"IntervalSums", .thm, M "DenominationsTargets", [X "intervalSums"]⟩,
  ⟨"GreedySpec", .thm, M "DenominationsTargets", [X "greedy_spec"]⟩,
  ⟨"LinearTargets", .sig, M "DenominationsTargets", [X "linearTargets"]⟩,
  ⟨"LinearRule", .thm, M "DenominationsOptima", [X "linear_rule"]⟩,
  ⟨"OptimumDivisible", .thm, M "DenominationsOptima", [X "optimum_divisible"]⟩,
  -- Result 4
  ⟨"ParityTargets", .sig, M "DenominationsTargets", [X "parityTargets"]⟩,
  ⟨"ParityRule", .thm, M "DenominationsOptima", [X "parity_rule"]⟩,
  ⟨"OptimumEven", .thm, M "DenominationsOptima", [X "optimum_even"]⟩,
  ⟨"FourRecipients", .thm, M "DenominationsOptima", [X "optimum_four_recipients"]⟩,
  -- Result 5
  ⟨"LowerNine", .thm, M "DenominationsGeneral", [X "Rule.lower_nine"]⟩,
  ⟨"NineScore", .defn, M "DenominationsTargets", [X "nineScore"]⟩,
  ⟨"NineTargets", .sig, M "DenominationsTargets", [X "nineTargets"]⟩,
  ⟨"OptimumNine", .thm, M "DenominationsOptima", [X "optimum_nine"]⟩,
  ⟨"LowerSix", .thm, M "DenominationsGeneral", [X "Rule.lower_six"]⟩,
  ⟨"SixTargets", .sig, M "DenominationsOptima", [X "sixTargets"]⟩,
  ⟨"OptimumSix", .thm, M "DenominationsOptima", [X "optimum_six"]⟩,
  -- Result 6
  ⟨"TwosBoundary", .thm, M "DenominationsOptima", [X "Rule.twos_boundary"]⟩,
  ⟨"TenMean", .defn, M "DenominationsTen", [X "tenMean"]⟩,
  ⟨"TenLaw", .sig, M "DenominationsTen", [X "tenLaw"]⟩,
  ⟨"TenMarginal", .thm, M "DenominationsTen", [X "ten_marginal"]⟩,
  ⟨"OptimumTen", .thm, M "DenominationsOptima", [X "optimum_ten"]⟩,
  ⟨"FourUnits", .thm, M "DenominationsOptima", [X "optimum_four_units"]⟩,
  ⟨"ThreeNeeded", .thm, M "DenominationsGeneral", [X "Rule.three_needed"]⟩,
  ⟨"TenUnique", .thm, M "DenominationsOptima", [X "ten_unique"]⟩,
  -- Result 7
  ⟨"Average", .defn, M "DenominationsSymmetry", [X "Rule.average"]⟩,
  ⟨"AverageClose", .thm, M "DenominationsSymmetry", [X "Rule.average_close"]⟩,
  ⟨"AverageBound", .thm, M "DenominationsSymmetry", [X "Rule.average_bound"]⟩,
  ⟨"Row", .struct, M "DenominationsCertificates", [X "Row", X "Row.r", X "Row.B", X "Row.values"]⟩,
  ⟨"TableSize", .thm, M "DenominationsTable", [X "table_size"]⟩,
  ⟨"TableOptimum", .thm, M "DenominationsTable", [X "table_optimum"]⟩,
  ⟨"TableEnd", .thm, M "DenominationsTable", [X "table_end"]⟩,
  ⟨"ThreeNeededFour", .thm, M "DenominationsTable", [X "three_needed_four"]⟩
]

/-- Escape TeX. Identifiers can break after dots and underscores. -/
def texChar : Char → String
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '%' => "\\%" | '&' => "\\&"
  | '#' => "\\#" | '$' => "\\$" | '_' => "\\_\\allowbreak{}" | '.' => ".\\allowbreak{}"
  | '~' => "\\textasciitilde{}" | '^' => "\\textasciicircum{}" | '\'' => "\\textquotesingle{}"
  | ' ' => "\\ " | '\n' => "\\\\\n" | '-' => "{-}" | '`' => "\\textasciigrave{}"
  | '<' => "\\ensuremath{<}" | '>' => "\\ensuremath{>}" | '↑' => "\\ensuremath{\\uparrow}"
  | '∀' => "\\ensuremath{\\forall}" | '∃' => "\\ensuremath{\\exists}" | '→' => "\\ensuremath{\\to}"
  | '↦' => "\\ensuremath{\\mapsto}" | '↔' => "\\ensuremath{\\leftrightarrow}" | '¬' => "\\ensuremath{\\neg}"
  | '∧' => "\\ensuremath{\\land}" | '∨' => "\\ensuremath{\\lor}" | '≠' => "\\ensuremath{\\ne}"
  | '≤' => "\\ensuremath{\\le}" | '≥' => "\\ensuremath{\\ge}" | '∈' => "\\ensuremath{\\in}"
  | '∉' => "\\ensuremath{\\notin}" | 'ε' => "\\ensuremath{\\varepsilon}" | 'μ' => "\\ensuremath{\\mu}" | 'ν' => "\\ensuremath{\\nu}"
  | 'π' => "\\ensuremath{\\pi}" | '⁻' => "\\ensuremath{{}^{-}}" | '¹' => "\\ensuremath{{}^{1}}"
  | '×' => "\\ensuremath{\\times}" | '∘' => "\\ensuremath{\\circ}"
  | '·' => "\\ensuremath{\\cdot}" | '⟨' => "\\ensuremath{\\langle}" | '⟩' => "\\ensuremath{\\rangle}"
  | '∣' => "\\ensuremath{\\mid}" | '⋯' => "\\ensuremath{\\cdots}" | 'α' => "\\ensuremath{\\alpha}"
  | 'δ' => "\\ensuremath{\\delta}" | 'λ' => "\\ensuremath{\\lambda}"
  | '₀' => "\\ensuremath{{}_0}" | '₁' => "\\ensuremath{{}_1}" | '₂' => "\\ensuremath{{}_2}"
  | c => String.singleton c

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def keyword (env : Environment) (decl : Name) : String :=
  if (env.getProjectionFnInfo? decl).isSome then "field" else
  match env.find? decl with
  | some (.thmInfo _) => "theorem"
  | some (.inductInfo _) => if isClass env decl then "class" else if isStructure env decl then "structure" else "inductive"
  | some (.ctorInfo _) => "constructor"
  | some (.defnInfo _) => "def"
  | _ => "constant"

/-- One box: the printed text and the axioms that its declarations depend on. -/
def render (env : Environment) (t : Target) : IO (String × List Name) := do
  let opens := [`Coordination.Denominations, `Coordination.Denominations.Minimax]
  let ctx : Core.Context := {
    fileName := "<paper>", fileMap := .ofString "", maxHeartbeats := 0
    options := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
    openDecls := opens.map (.simple · [])
  }
  let act : CoreM (String × List Name) := do
    let mut text := ""
    let mut axs : List Name := []
    for decl in t.decls do
      let some info := env.find? decl | throwError "missing declaration {decl}"
      let some idx := env.getModuleIdx? t.mod | throwError "missing module {t.mod}"
      unless env.getModuleIdxFor? decl == some idx do
        throwError "{decl} is defined outside {t.mod}"
      match t.kind, info with
      | .thm, .thmInfo _ => pure ()
      | .thm, _ => throwError "{decl} is not a theorem"
      | .defn, .defnInfo _ => pure ()
      | .sig, .defnInfo _ => pure ()
      | .group, _ => pure ()
      | .struct, _ => pure ()
      | _, _ => throwError "{decl} is not a definition"
      for ax in (← collectAxioms decl).toList do
        unless allowed.contains ax do throwError "{decl} depends on {ax}"
        unless axs.contains ax do axs := ax :: axs
      let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
      let mut one := keyword env decl ++ " " ++ sig.fmt.pretty 62
      -- A field is printed with the parameters of its structure left out.
      if let some proj := env.getProjectionFnInfo? decl then
        let type ← (forallBoundedTelescope info.type (some (proj.numParams + 1)) fun _ t => do
          return (← ppExpr t)).run' {} {}
        one := "  " ++ (Format.group (Format.nest 4 (format decl.getString! ++ " :" ++ Format.line ++ type))).pretty 62
      if t.kind == .defn then
        let body ← (lambdaTelescope info.value! fun _ b => do
          return (← ppExpr b)).run' {} {}
        one := one ++ " :=\n" ++ (Format.nest 2 ("  " ++ body)).pretty 62
      text := if text.isEmpty then one else text ++ "\n" ++ one
    return (text, allowed.filter axs.contains)
  match ← (act.run ctx { env }).toIO' with
  | .error e => throw <| IO.userError (← e.toMessageData.toString)
  | .ok ((s, axs), _) =>
    let tex := String.join (s.toList.map texChar)
    for c in tex.toList do
      if c.toNat > 127 then throw <| IO.userError s!"unmapped symbol {c} (U+{c.toNat}) in {t.label}"
    return (tex, axs)

def modules : Array Name :=
  targets.foldl (fun mods t => if mods.contains t.mod then mods else mods.push t.mod) #[]

def extract (env : Environment) : IO String := do
  let mut body := ""
  for t in targets do
    let (tex, axs) ← render env t
    body := body ++ s!"% declaration {t.label} {t.mod} {t.decls}\n% axioms {t.label} {axs}\n" ++
      "\\newcommand{\\Lean" ++ t.label ++ "}{\\begin{leanbox}\n" ++ tex ++ "\n\\end{leanbox}}\n"
  return body ++ s!"% boxes {targets.size} from {modules.size} modules\n"

end AllocationPaper

run_cmd do
  IO.FS.writeFile "statements.tex" (← AllocationPaper.extract (← Lean.getEnv))

/- Export the actual executable witness for the table of sorted demands. -/
run_cmd do
  let mut rows := #[]
  for a in [:4] do
    for b in [a:((10-a)/2+1)] do
      let x := [a,b,10-a-b]
      let paths := Coordination.Denominations.Minimax.tenLaw.choices x
      rows := rows.push (x,paths)
  IO.FS.writeFile "tickets.json" (toJson rows).pretty

/- Export the rows whose entries table_optimum proves. -/
run_cmd do
  let rows := Coordination.Denominations.Minimax.table.map fun w => (w.r, w.B, w.values)
  IO.FS.writeFile "table.json" (toJson rows).pretty
