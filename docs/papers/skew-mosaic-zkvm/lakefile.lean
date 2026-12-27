import Lake
open Lake DSL

package mosaicPaper where
  packagesDir := "../../../solana-lift/lean/.lake/packages"

require solanaLift from "../../../solana-lift/lean"

-- solanaLift brings in PanZk's RvMachine. Importing the entire rvLift
-- package as well provides two copies of its ISA. Build only the rest
-- of the two CFG proofs against that same machine.
lean_lib PaperRv where
  srcDir := "../../../rvlift/lean"
  roots := #[
    `RvLift.Isa.DecodeLemmas, `RvLift.Isa.MemLemmas, `RvLift.Elf, `RvLift.Sha256,
    `RvLift.Arx.Arith, `RvLift.Arx.Fork, `RvLift.Arx.Image, `RvLift.Arx.Lift,
    `RvLift.Arx.Mem, `RvLift.Arx.Ops, `RvLift.Arx.Plan, `RvLift.Arx.PlanSound,
    `RvLift.Arx.Port, `RvLift.Arx.PortArg, `RvLift.Arx.PortTwist, `RvLift.Arx.Region,
    `RvLift.Arx.Sound, `RvLift.Cfg.Book, `RvLift.Cfg.ByteMem, `RvLift.Cfg.CircuitSound,
    `RvLift.Cfg.Fallback, `RvLift.Cfg.FallbackPorts, `RvLift.Cfg.FallbackSound,
    `RvLift.Cfg.GateSound, `RvLift.Cfg.Gates, `RvLift.Cfg.Mosaic, `RvLift.Cfg.Ports,
    `RvLift.Cfg.Received, `RvLift.Cfg.RegionSound, `RvLift.Cfg.Schedule, `RvLift.Cfg.Sound,
    `RvLift.Cfg.Superblock, `RvLift.Cfg.SymMem, `RvLift.Cfg.Wire]

-- PaperImports imports the extractor. An executable root alone is not
-- registered as an importable module when Lake schedules +PaperImports.
lean_lib ExtractTheorems
lean_lib PaperBench

lean_exe «extract-theorems» where
  root := `ExtractTheorems

@[default_target]
lean_lib PaperImports
