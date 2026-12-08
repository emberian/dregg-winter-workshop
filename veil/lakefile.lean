import Lake
open Lake DSL

package «commonsmind-veil» where
  preferReleaseBuild := true

require veil from git "https://github.com/verse-lab/veil.git" @ "v4.35.0"

@[default_target]
lean_lib «CommonsMind» where
  srcDir := "."
  globs := #[`CommonsMind, .submodules `CommonsMind]
