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
  | group  -- a type with its constructors or fields: signatures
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
  ⟨"Count", .defn, M "Denominations", [D "Counts.count"]⟩,
  ⟨"Law", .group, M "DenominationsModel", [X "Law", X "Law.choices", X "Law.size", X "Law.valid"]⟩,
  ⟨"Budget", .defn, M "DenominationsModel", [X "Budget"]⟩,
  ⟨"Gap", .defn, M "DenominationsTransport", [X "gap"]⟩,
  ⟨"Cost", .defn, M "DenominationsTransport", [X "cost"]⟩,
  ⟨"Copies", .defn, M "DenominationsTransport", [X "copies"]⟩,
  ⟨"Coupling", .defn, M "DenominationsTransport", [X "Coupling"]⟩,
  ⟨"Within", .defn, M "DenominationsTransport", [X "Within"]⟩,
  ⟨"OptimalCost", .defn, M "DenominationsTransport", [X "OptimalCost"]⟩,
  ⟨"TransportBudget", .defn, M "DenominationsTransport", [X "TransportBudget"]⟩,
  ⟨"Exact", .defn, M "DenominationsMinimax", [X "Exact"]⟩,
  -- known: generating multisets
  ⟨"Universal", .defn, M "Denominations", [D "universal"]⟩,
  ⟨"Covers", .defn, M "Denominations", [D "covers"]⟩,
  ⟨"Small", .defn, M "Denominations", [D "small"]⟩,
  ⟨"Criterion", .thm, M "Denominations", [D "criterion"]⟩,
  ⟨"CheckIff", .thm, M "Denominations", [D "check_iff"]⟩,
  ⟨"Sharp", .thm, M "Denominations", [D "sharp"]⟩,
  -- Result 1
  ⟨"ZeroIff", .thm, M "DenominationsMinimax", [X "zero_iff"]⟩,
  ⟨"LowerShort", .thm, M "DenominationsLower", [X "lower_short"]⟩,
  ⟨"LowerDivisible", .thm, M "DenominationsLower", [X "lower_divisible"]⟩,
  ⟨"LowerSucc", .thm, M "DenominationsLower", [X "lower_succ"]⟩,
  -- Result 2
  ⟨"Targets", .group, M "DenominationsModel",
    [X "Targets", X "Targets.fill", X "Targets.length", X "Targets.total", X "Targets.cap", X "Targets.width"]⟩,
  ⟨"Parts", .defn, M "DenominationsRoutes", [X "parts"]⟩,
  ⟨"RoundGet", .thm, M "DenominationsOffset", [X "roundVec_get"]⟩,
  ⟨"RoundMean", .thm, M "DenominationsOffset", [X "roundVec_mean"]⟩,
  ⟨"RoundSum", .thm, M "DenominationsOffset", [X "roundVec_sum"]⟩,
  ⟨"RoundCap", .thm, M "DenominationsOffset", [X "roundVec_cap"]⟩,
  ⟨"RoundPerm", .thm, M "DenominationsOffset", [X "roundVec_perm"]⟩,
  ⟨"AssignSpec", .thm, M "DenominationsRoutes", [X "assign_spec"]⟩,
  ⟨"SampleSpec", .thm, M "DenominationsTransport", [X "sample_spec"]⟩,
  ⟨"Cyclic", .defn, M "DenominationsTransport", [X "cyclic"]⟩,
  ⟨"CountGrid", .defn, M "DenominationsTransport", [X "countGrid"]⟩,
  ⟨"GridLaw", .defn, M "DenominationsTransport", [X "GridLaw"]⟩,
  ⟨"CyclicGrid", .thm, M "DenominationsTransport", [X "cyclic_grid"]⟩,
  ⟨"CyclicMean", .thm, M "DenominationsTransport", [X "cyclic_mean"]⟩,
  ⟨"Distance", .thm, M "DenominationsTransport", [X "GridLaw.distance"]⟩,
  ⟨"CouplingLower", .thm, M "DenominationsTransport", [X "coupling_lower"]⟩,
  ⟨"CyclicUpper", .thm, M "DenominationsTransport", [X "cyclic_upper"]⟩,
  ⟨"TransportMean", .thm, M "DenominationsTransport", [X "TransportBudget.mean"]⟩,
  -- Result 3
  ⟨"IntervalSums", .thm, M "DenominationsTargets", [X "intervalSums"]⟩,
  ⟨"GreedySpec", .thm, M "DenominationsTargets", [X "greedy_spec"]⟩,
  ⟨"LinearTargets", .sig, M "DenominationsTargets", [X "linearTargets"]⟩,
  ⟨"LinearUpper", .thm, M "DenominationsMinimax", [X "linear_upper"]⟩,
  ⟨"ExactDivisible", .thm, M "DenominationsMinimax", [X "exact_divisible"]⟩,
  -- Result 4
  ⟨"ParityTargets", .sig, M "DenominationsTargets", [X "parityTargets"]⟩,
  ⟨"ParityUpper", .thm, M "DenominationsMinimax", [X "parity_upper"]⟩,
  ⟨"ExactEven", .thm, M "DenominationsMinimax", [X "exact_even"]⟩,
  ⟨"FourRecipients", .thm, M "DenominationsMinimax", [X "four_recipients"]⟩,
  -- Result 5
  ⟨"LowerNine", .thm, M "DenominationsLower", [X "lower_nine"]⟩,
  ⟨"NineScore", .defn, M "DenominationsTargets", [X "nineScore"]⟩,
  ⟨"NineTargets", .sig, M "DenominationsTargets", [X "nineTargets"]⟩,
  ⟨"ExactNine", .thm, M "DenominationsMinimax", [X "exact_nine"]⟩,
  -- Result 6
  ⟨"TwosBoundary", .thm, M "DenominationsTen", [X "twos_boundary"]⟩,
  ⟨"TwosLower", .thm, M "DenominationsTen", [X "twos_lower"]⟩,
  ⟨"TenMean", .defn, M "DenominationsTen", [X "tenMean"]⟩,
  ⟨"TenLaw", .sig, M "DenominationsTen", [X "tenLaw"]⟩,
  ⟨"TenMarginal", .thm, M "DenominationsTen", [X "ten_marginal"]⟩,
  ⟨"TenUpper", .thm, M "DenominationsTen", [X "ten_upper"]⟩,
  ⟨"TenTransport", .thm, M "DenominationsMinimax", [X "ten_transport"]⟩,
  ⟨"ExactTen", .thm, M "DenominationsMinimax", [X "exact_ten"]⟩,
  ⟨"Separation", .thm, M "DenominationsMinimax", [X "separation"]⟩,
  ⟨"FourUnits", .thm, M "DenominationsMinimax", [X "four_units"]⟩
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
  | '∉' => "\\ensuremath{\\notin}" | '×' => "\\ensuremath{\\times}" | '∘' => "\\ensuremath{\\circ}"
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
  | some (.inductInfo _) => if isStructure env decl then "structure" else "inductive"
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
      | _, _ => throwError "{decl} is not a definition"
      for ax in (← collectAxioms decl).toList do
        unless allowed.contains ax do throwError "{decl} depends on {ax}"
        unless axs.contains ax do axs := ax :: axs
      let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
      let mut one := keyword env decl ++ " " ++ sig.fmt.pretty 62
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
