import Lake
open Lake DSL

package «closed-world» where
  preferReleaseBuild := true

-- Veil has no v4.37 tag yet: this is the head of its branch bump-v4.37.0-rc1.
require veil from git "https://github.com/verse-lab/veil.git" @ "b14c7a61bb6fc2a39d8d5aef19337f3f751a1729"

-- The cvc5 bindings' own v4.37.0 release, whose archive carries the compiled FFI object; Veil's
-- fork of the bindings has no release, and building it on Linux needs the libc++ headers.
require cvc5 from git "https://github.com/abdoo8080/lean-cvc5.git" @ "25ee3a853ba38bfdcac65c146331fe8320a380ab"
require panzk from "../panzk/lean"
require solanaLift from "../solana-lift/lean"

/-- SolanaSquared's own definitions, searched by Veil's model checker (docs/notes/solana-squared-closed-world.md). -/
@[default_target]
lean_lib ClosedWorld where
  globs := #[.submodules `ClosedWorld]

/-- `lake exe closed-world-ledger [DEPTH]` -/
@[default_target]
lean_exe «closed-world-ledger» where
  root := `ClosedWorldLedger

/-- `lake exe closed-world-vault PROGRAM.so GAP DEPOSITS DEPTH [messages]` -/
@[default_target]
lean_exe «closed-world-vault» where
  root := `ClosedWorldVault

/-- `lake exe closed-world-ends PROGRAM.so DEPTH [wrongs] [own]` -/
@[default_target]
lean_exe «closed-world-ends» where
  root := `ClosedWorldEnds

/-- `lake exe closed-world-walks PROGRAM.so|lean|without:CHECK WALKS STEPS SEED [wrongs] [own]`. It has nothing of Veil's. -/
@[default_target]
lean_exe «closed-world-walks» where
  root := `ClosedWorldWalks

/-- `lake exe closed-world-agent [DEPTH]` -/
@[default_target]
lean_exe «closed-world-agent» where
  root := `ClosedWorldAgent
