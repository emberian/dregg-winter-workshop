-- SPDX-License-Identifier: Apache-2.0
import ExtractTheorems
import PaperBench
import Dsig.Compiler.SkewLoop
import Dsig.Compiler.SkewMosaic
import Dsig.Compiler.VirtualMosaic
import Dsig.Piop.MosaicGbf2Acc
import RvLift.Cfg.ByteMem
import RvLift.Cfg.FallbackSound
import RvLift.Cfg.Received
import RvLift.Cfg.RegionSound
import RvLift.Cfg.Sound
import SolanaLift.Cfg.Handover
import SolanaLift.Cfg.ReceiverMemory
import SolanaLift.Cfg.ReceiverPorts
import SolanaLift.Cfg.Sound
import SolanaLift.Cfg.Superblock
import SolanaLift.Refine.Step
import SolanaLift.Surface.SkewMemory
import SolanaLift.Surface.ToSkewMosaic

-- Use the ordinary importer so the delaborators of every theory are loaded.
run_cmd do
  MosaicPaper.extract (← Lean.getEnv)
