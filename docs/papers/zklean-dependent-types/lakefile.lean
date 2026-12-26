import Lake
open Lake DSL

package zkleanPaper where
  packagesDir := "../../../panzk/lean/.lake/packages"

require panzk from "../../../panzk/lean"

@[default_target]
lean_exe «extract-theorems» where
  root := `ExtractTheorems

lean_lib PaperImports
