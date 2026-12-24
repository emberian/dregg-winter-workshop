import PanZk.Authmesh.OnionStampSlabEmit
import PanZk.Authmesh.UniformBlindVcSlabEmit
import PanZk.Bushel.PrefixSpineSlabEmit
import PanZk.Bushel.DefeasibleReasonsAndIntention
import PanZk.Pool.Pool5JoinSplitAndPoiSlabEmit
import PanZk.Pool.RoutedNullifiersSlabEmit
import PanZk.ZkLean.ProofCompiler
import PanZk.ZkLean.U64RoundtripFutamura
import PanZk.Zkvm.Rv64ImGptMmap
import PanZk.Zkvm.SbpfCallRegions
import PanZk.Zkvm.SbpfHost
import PanZk.Zkvm.SbpfSparse
import PanZk.Zkvm.PancakeSemVmWeld
import PanZk.ZkTls.HkdfSha256Emit
import PanZk.ZkTls.ByteClassEmit

/-! `panzk-artifact-emit`: the circuits and books whose modules define an emitter but no
executable of their own. Each subcommand writes the bytes its consumer embeds.

* `onion-stamp OUT.slbc`: `PanZk.Authmesh.OnionStamp.onionStampSlbc`
  (`onion/crates/dregg-onion/descriptors/onion_stamp_d16.slbc`).
* `prefix-spine OUT.slbc`: `PanZk.Bushel.PrefixSpine.prefixSpineSlbc`
  (`panzk-zkvm/descriptors/prefix_spine_d4.slbc`).
* `uniform-blind-vc C R H OUT.slbc`: `PanZk.Authmesh.UniformBlindVc.uniformBlindVcSlbc C R H`
  (`panzk-zkvm/descriptors/uniform_blind_vc_c5_r5_h2.slbc` for `5 5 2`).
* `pool5-poi D OUT.slbc`: `Pool5JoinSplitAndPoi.pool5AssociationProofSlbc D`
  (`panzk-zkvm/descriptors/pool5_poi_d{2,6,12}.slbc`).
* `pool5-joinsplit D OUT.slbc`: `Pool5JoinSplitAndPoi.pool5JoinSplitSlbc D`
  (`panzk-zkvm/descriptors/pool5_joinsplit_d2.slbc` for `2`).
* `routed-spend L K R D G DC STEM`: `RoutedNullifiersSlab.routedSpendSlbc` and the order its
  witness is computed in, `STEM.slbc` and `STEM.slrn`
  (`panzk-zkvm/artifacts/routed_nullifiers/routed_spend_{test,l8}`).
* `futamura-upgrade-policy OUT.sembook`: `PanZk.ZkLean.ProofCompiler.upgradePolicySemBook`
  (`panzk-zkvm/artifacts/zolean/futamura_upgrade_policy.sembook`).
* `rv64im OUT.sembook`: `PanZk.Zkvm.Rv64ImGptMmap.rv64ImGptBook`
  (`panzk-zkvm/artifacts/rv64im/rv64im_gpt_mmap.sembook`).
* `sbpf-zk-exec OUT_DIR`: `sbpf_zk_exec.sembook`, `sbpf_zk_exec_sparse.sembook`, `sbpf_host.sembook` and
  `sbpf_lifted_token_settlement.wprog` (`PanZk.Zkvm.SbpfCallRegions`, `PanZk.Zkvm.SbpfSparse`,
  `panzk-zkvm/artifacts/sbpf`).
* `pancake-cap-ring OUT.sembook`: `PanZk.Zkvm.PancakeSemVmWeld.pancakeCapRingBook`
  (`panzk-zkvm/artifacts/sem_vm/pancake_cap_ring.sembook`).
* `defeasible-policy OUT.sembook`: `DefeasibleReasonsAndIntention.defeasiblePolicyBook`
  (`panzk-zkvm/artifacts/sem_vm/defeasible_policy.sembook`).
* `u64-roundtrip OUT_DIR`: `u64_roundtrip_forall_symbolic.{sembook,wprog}` and the book's digest
  line (`PanZk.ZkLean.U64RoundtripFutamura`, `benchmarks/zklean_reproducible`).
* `zktls-hkdf OUT_DIR`: `sha256_compress.wprog` and `xor3.wprog`
  (`PanZk.ZkTls.HkdfSha256Emit`, `panzk-zktls/artifacts`).
* `zktls-byte-classes OUT_DIR`: `printable_word.wprog` and `json_string_word.wprog`
  (`PanZk.ZkTls.ByteClassEmit`, `panzk-zktls/artifacts`). -/

open PanZk.Pool.Pool5JoinSplitAndPoi

def usage : String :=
  "usage: panzk-artifact-emit onion-stamp OUT | prefix-spine OUT | uniform-blind-vc C R H OUT | " ++
  "pool5-poi D OUT | pool5-joinsplit D OUT | routed-spend L K R D G DC STEM | " ++
  "futamura-upgrade-policy OUT | rv64im OUT | " ++
  "sbpf-zk-exec DIR | pancake-cap-ring OUT | defeasible-policy OUT | u64-roundtrip DIR | zktls-hkdf DIR | " ++
  "zktls-byte-classes DIR"

def natArg (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"expected a natural number, got '{s}'")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["onion-stamp", out] => PanZk.Authmesh.OnionStamp.emitMain [out]
  | ["prefix-spine", out] => PanZk.Bushel.PrefixSpine.emitMain [out]
  | ["uniform-blind-vc", c, r, h, out] =>
    PanZk.Authmesh.UniformBlindVc.emitUniformBlindVcSlbc (← natArg c) (← natArg r) (← natArg h) out
    return 0
  | ["pool5-poi", d, out] => emitPool5AssociationProofSlbc (← natArg d) out; return 0
  | ["pool5-joinsplit", d, out] => emitPool5JoinSplitSlbc (← natArg d) out; return 0
  | ["routed-spend", l, k, r, d, g, dc, stem] =>
    PanZk.Pool.RoutedNullifiersSlab.emitRoutedSpend
      ⟨← natArg l, ← natArg k, ← natArg r, ← natArg d, ← natArg g, ← natArg dc⟩ stem
    return 0
  | ["futamura-upgrade-policy", out] =>
    let bytes := PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook PanZk.ZkLean.ProofCompiler.upgradePolicySemBook
    IO.FS.writeBinFile out bytes
    IO.println s!"futamura_upgrade_policy.sembook bytes={bytes.size}"
    return 0
  | ["rv64im", out] => PanZk.Zkvm.Rv64ImGptMmap.emitRv64ImGptSemBook out; return 0
  | ["sbpf-zk-exec", dir] =>
    PanZk.Zkvm.SbpfCallRegions.emitSbpfArtifacts dir
    PanZk.Zkvm.SbpfSparse.emitSparse dir
    PanZk.Zkvm.SbpfHost.emitHost dir
    return 0
  | ["pancake-cap-ring", out] => PanZk.Zkvm.PancakeSemVmWeld.emitPancakeCapRingSemBook out; return 0
  | ["defeasible-policy", out] =>
    PanZk.Bushel.DefeasibleReasonsAndIntention.emitDefeasiblePolicySemBook out
    return 0
  | ["u64-roundtrip", dir] => PanZk.ZkLean.U64RoundtripFutamura.emitU64RoundtripArtifacts dir; return 0
  | ["zktls-hkdf", dir] => PanZk.ZkTls.HkdfSha256Emit.main [dir]
  | ["zktls-byte-classes", dir] => PanZk.ZkTls.ByteClassEmit.emit dir; return 0
  | _ => IO.eprintln usage; return 2
