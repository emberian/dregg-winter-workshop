-- SPDX-License-Identifier: Apache-2.0
import ExtractTheorems
import Dsig.Compiler.SkewMosaic
import Dsig.Compiler.SkewPass
import Dsig.Compiler.VirtualMosaic
import Dsig.ConcreteSecurity.DagPcdQromUnionBound
import Dsig.Cost.Circuit
import Dsig.Crypto.CosetZkBaseFold
import Dsig.Crypto.PadCouplingZk
import Dsig.Piop.BinaryRouter
import Dsig.Piop.MosaicGbf2Acc
import PanZk.Zkvm.UniversalHolographicVk
import RvLift.Cfg.ByteMem
import RvLift.Cfg.Sound
import SolanaLift.Cfg.Meter
import SolanaLift.Cfg.PocketMem

-- The command sees the environment populated by the ordinary Lean importer.
run_cmd do
  let env ← Lean.getEnv
  printPaperTheorems env
