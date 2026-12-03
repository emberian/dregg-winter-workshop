import Lake
open Lake DSL

package DragonsBreath where
  version := v!"0.1.0"
  leanOptions := #[⟨`linter.unusedSectionVars, false⟩]

@[default_target]
lean_lib DragonsBreath where
  roots := #[`DragonsBreath]
