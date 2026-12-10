import Lean

/-!
# Standard axioms

`#assert_std_axioms n₁ n₂ …` fails unless every listed constant depends only on `propext`,
`Classical.choice` and `Quot.sound`, the axioms this project accepts. Any other axiom — `sorryAx`, a
declared `axiom`, or the auxiliary `…._native.native_decide.ax_…` / `…._native.bv_decide.ax_…`
axioms through which compiled evaluation enters a proof — is an error naming the offending axioms
and the full list. Success prints nothing.

The check is a subset test rather than a pin of the exact `#print axioms` output, so it does not
change when a toolchain moves a core lemma onto `Classical.choice` (Lean 4.37 did this to every
well-founded definition, and through them to `omega`).

`ensureStdAxioms` is the same check as a function, for the audit commands
(`Dsig.Tactics.AxiomAudit`, `Dsig.ConcreteSecurity.Audit`, `Hfhss.ConcreteSecurity.Audit`).
-/

namespace Dsig.Tactics.StdAxioms

open Lean Elab Command Meta

/-- The axioms accepted in kernel-checked theorems. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Throws unless `n` depends only on `standardAxioms`. -/
def ensureStdAxioms (n : Name) : CoreM Unit := do
  let axs := (← collectAxioms n).qsort (toString · < toString ·)
  let bad := axs.filter (!standardAxioms.contains ·)
  let render (xs : Array Name) : String := "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"
  unless bad.isEmpty do
    throwError m!"'{n}' depends on non-standard axioms {render bad} (all axioms: {render axs})"

/-- `#assert_std_axioms n₁ n₂ …`: each constant depends only on `propext`, `Classical.choice`
and `Quot.sound`. Every offending constant is reported, not only the first. -/
syntax (name := assertStdAxioms) "#assert_std_axioms" (ppSpace ident)+ : command

@[command_elab assertStdAxioms] def elabAssertStdAxioms : CommandElab
  | `(#assert_std_axioms $ids*) => do
    for id in ids do
      try
        let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
        liftCoreM <| ensureStdAxioms n
      catch e => logErrorAt id e.toMessageData
  | _ => throwUnsupportedSyntax

/-! ## Self-tests

Each probe is added to a throwaway environment (`withoutModifyingEnv`), so no theorem that rests
on a forbidden axiom reaches the olean or the axiom gate. -/

/-- Add theorem `n : True` whose proof mentions each constant in `cs` and check it. -/
private def probe (n : Name) (cs : List Name) : MetaM Unit := withoutModifyingEnv do
  let mut v := mkConst ``True.intro
  for c in cs do
    let e := mkConst c ((← getConstInfo c).levelParams.map fun _ => Level.one)
    v := mkApp (.lam `x (← inferType e) v .default) e
  addDecl <| .thmDecl { name := n, levelParams := [], type := mkConst ``True, value := v }
  ensureStdAxioms n

private theorem std_ok (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

#assert_std_axioms std_ok Nat.add_comm Classical.em

/-- Add axiom `ax : False` to a throwaway environment and probe a theorem that uses it with `cs`. -/
private def probeAxiom (n ax : String) (cs : List Name) : MetaM Unit := withoutModifyingEnv do
  addDecl <| .axiomDecl { name := ax.toName, levelParams := [], type := mkConst ``False, isUnsafe := false }
  probe n.toName (cs ++ [ax.toName])

/-- error: 'Dsig.Tactics.StdAxioms.probe_custom' depends on non-standard axioms [Dsig.Tactics.StdAxioms.customAx] (all axioms: [Dsig.Tactics.StdAxioms.customAx]) -/
#guard_msgs in
run_meta probeAxiom "Dsig.Tactics.StdAxioms.probe_custom" "Dsig.Tactics.StdAxioms.customAx" []

-- The shape of the auxiliary axiom `native_decide` adds for a compiled evaluation.
/-- error: 'Dsig.Tactics.StdAxioms.probe_native' depends on non-standard axioms [Dsig.Tactics.StdAxioms.probe_native._native.native_decide.ax_1_1] (all axioms: [Dsig.Tactics.StdAxioms.probe_native._native.native_decide.ax_1_1]) -/
#guard_msgs in
run_meta probeAxiom "Dsig.Tactics.StdAxioms.probe_native" "Dsig.Tactics.StdAxioms.probe_native._native.native_decide.ax_1_1" []

-- Standard and non-standard together: only the offending axiom is reported as such.
/-- error: 'Dsig.Tactics.StdAxioms.probe_mixed' depends on non-standard axioms [Dsig.Tactics.StdAxioms.customAx] (all axioms: [Classical.choice, Dsig.Tactics.StdAxioms.customAx, propext]) -/
#guard_msgs in
run_meta probeAxiom "Dsig.Tactics.StdAxioms.probe_mixed" "Dsig.Tactics.StdAxioms.customAx" [``propext, ``Classical.choice]

-- The command form checks every listed constant and reports each offending one; `sorryAx` is what
-- `sorry` elaborates to, so a proof using `sorry` depends on it.
/-- error: 'sorryAx' depends on non-standard axioms [sorryAx] (all axioms: [sorryAx]) -/
#guard_msgs in
#assert_std_axioms std_ok Classical.choice sorryAx Nat.add_comm

end Dsig.Tactics.StdAxioms
