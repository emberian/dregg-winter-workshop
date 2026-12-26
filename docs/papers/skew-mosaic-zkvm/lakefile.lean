import Lake
open Lake DSL

package mosaicPaper where
  packagesDir := "../../../solana-lift/lean/.lake/packages"

require solanaLift from "../../../solana-lift/lean"
require rvLift from "../../../rvlift/lean"

@[default_target]
lean_exe «extract-theorems» where
  root := `ExtractTheorems

lean_lib PaperImports
