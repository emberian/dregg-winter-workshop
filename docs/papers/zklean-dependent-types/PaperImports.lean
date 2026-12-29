-- SPDX-License-Identifier: Apache-2.0
import ExtractTheorems
import PanZk.ZkLean.ConvCert
import PanZk.ZkLean.CertScaffolding
import PanZk.ZkLean.ProofCompiler
import PanZk.ZkLean.HolographicEnv
import PanZk.ZkLean.NatOpSound
import PanZk.ZkLean.ZkLeanEntryBoundary
import PanZk.ZkLean.ZkLeanTraceReceiver
import PanZk.ZkLean.KernelSound
import PanZk.ZkLean.KernelModel
import PanZk.ZkLean.KernelConsistency
import PanZk.ZkLean.KernelConsistencyBook
import PanZk.ZkLean.KernelGrammar
import PanZk.ZkLean.ZkLeanErrorBound

-- The command sees the environment populated by the ordinary Lean importer.
run_cmd do
  let env ← Lean.getEnv
  printPaperTheorems env
