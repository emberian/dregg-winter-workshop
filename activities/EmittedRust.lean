-- SPDX-License-Identifier: AGPL-3.0-or-later
import Main

/-! The Rust files that this project writes, as they lie in their crates, are what the programs here print. Lake reads the
files as inputs of this module (`needs` in `lakefile.toml`), so a change of either side alone does not build. When one does
not hold: `activities/build.sh --write`. -/

/-- What `activity emit...` prints. -/
private def printed (s : String) : String := if s.endsWith "\n" then s else s ++ "\n"

#guard printed Emit.settlementText == include_str "../panzk/crates/solana-squared-runtime/src/l1_settlement.rs"
#guard printed Emit.moduleText == include_str "../dreggference/crates/dreggference-lease/src/program/generated.rs"
