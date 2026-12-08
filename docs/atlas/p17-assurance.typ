#import "style.typ": *

#let gate(n, name, cmd, c, tag, body) = box(width: 100%, stroke: (left: 4pt + c, rest: 0.8pt + faint), radius: 3pt, inset: 10pt, fill: white,
  stack(spacing: 7pt,
    [#text(size: 11pt, weight: "bold", fill: muted)[GATE #n] #h(4pt) #text(size: 15.5pt, weight: "bold", fill: c.darken(10%), name) #h(5pt) #tag],
    mono(cmd, size: 11.3pt, c: muted),
    text(size: 13.8pt, body)))
#let item(body) = (text(size: 14.2pt, fill: muted, sym.bullet), text(size: 14.2pt, body))
#let ledger(title, c, tag, sub, ..items) = panel(title, c, tag: tag, sub: sub, ht: 824pt,
  grid(columns: (10pt, 1fr), column-gutter: 5pt, row-gutter: 14pt, ..items.pos().map(item).flatten()))

#let p17 = [
  #header(17, "Assurance: the gates, and where everything stands", [Three mechanical gates keep the specification, the proofs and the deployed programs honest. Beside them, the whole atlas as one ledger.], part: "V · Proof and assurance")
  #grid(columns: (470pt, 1fr, 1fr, 1fr), column-gutter: 10pt,
    stack(spacing: 9pt,
      gate(1, "Spec lock", "scripts/check_lean_spec_lock.py --check", c-vat, live,
        [SHA-256 locks on six specifications: `IdealVatWorld`, `RefinementContract`, `UmemPcm`, `PrefixUmem`, `CommonsMindModel` and `veil/CommonsMind.lean`. A one-byte change to a locked statement fails. A source scan over the seven Lean roots forbids `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` and `@[extern]`, with four capped, reasoned exceptions. 23 protected constructions must exist and stay declared: research modules are not dead code.]),
      gate(2, "Axiom gate", "scripts/lean_axiom_gate/AxiomGate.lean", c-dsig, landed,
        [Lean's own `CollectAxioms` walk over every theorem of a package: anything outside `propext`, `Classical.choice`, `Quot.sound` fails. Mutation-tested against a direct `sorry`, `native_decide`, a `sorry` inherited through a lemma, and one hidden in a private lemma. It needs built oleans, so the seven-root run belongs to the batch integrator.]),
      gate(3, [`LiteSvmRpc` full-system acceptance], "dreggference-node/tests/full_system_litesvm_acceptance.rs", c-dreg, landed,
        [Compiled SBPFv3 programs behind an in-process RPC bridge, with several workers, a client, a challenger and a watcher as separate roles. Each test enters through the real entry point and is paired with an accepted control: forged and expired escrows, the client recourse gate, channel vouchers settled by the watcher, a packed-batch court defense replayed from the journal, the atomic qsag + pool spend, paid inference through the blind tunnel.]),
      note(size: 13.4pt, fill: white)[*Integrator, 12-08 evening.* Spec lock: pass (6 specs, 7 roots, 23 constructions). SBPFv3 rebuilds: `dreggference_program` 683,824 B, `dreggference_col_dispute` 53,424 B, `dsig_solana_sbf` 1,194,576 B, `qsag_solana_sbf`; zero warnings, zero stack warnings. `svm_pq_treasury` 6 / 6. Seven-root Lean build, workspace check and the refuter matrix: running. No final verdict yet.]),
    ledger("Proved, or tested and serving", c-live, live, [Lean kernel, model checker, or tests that ran],
      [`IdealVatWorld`: 70 theorems, 6 teeth, a 23-guard four-vat trace.],
      [`RefinementContract`: both contracts as compositions over typed carriers; `tooth_no_substrate_dominates`.],
      [`UmemPcm`: the PCM, the persistent core, the reanchored frame rule, `says` under `∗`.],
      [`veil/CommonsMind`: 241,209 states, 331 / 331 conditions, 19 locked attack traces, one liveness property.],
      [StreamReinsPIRe on the serving path: sketch before decrypt, epoch-rotated CRS, column shards, failover.],
      [`PqTab` escrow, PayWord ticks, the Dispute58 court, instant scan and Ed448 slashes.],
      [Anonymous pool and the on-chain verifier; atomic qsag deposit.],
      [`ZkSpineVault` wire rules: 20 tests, including the full-value drain and all 192 faults.],
      [`Stream` cell fit at 42 KiB: 11 / 11 onion tests.],
      [Spec lock and its eleven gate mutations.]),
    ledger("In the tree, test gate pending", c-landed, landed, [compile-checked; the integrator owns the run],
      [C₁₂₇ Matrix-FHE restored: PQ classes, sparse-ingress floor, tail-free wrap strip, B-spline flooding, Freivalds pre-check.],
      [Vulkan 30-bit `GpuUplift` and its bit-exact parity test (no GPU run yet).],
      [Hybrid ML-KEM-768 `TcpMesh` for the 3PC committee; `zero_custodian_pouw`.],
      [`VerifiableTokenMode` and `verifiable_math`.],
      [`PayChannel` billing through `PayerAccount`; canonical escrow checks; `VerifiedReceipt`.],
      [`WorkerClusterDirectory` rewrite and its five Sybil regressions.],
      [`DRGBLND1` blind stream; tier-2 acceptance modules.],
      [Spine vault V-2 economics (`DRGSPT04`), `CLOSE_OPERATOR`, escalation cap, undecodable-scale dispute.],
      [`signer-daemon`; dealerless TLS 1.3 handshake; `CertPinPolicy`.],
      [HVZK inner-sumcheck masking; Catena veiled pages and carried weights.],
      [`VatProofs/CarrierInstances`: circuit well-formedness, a spine word model, checked carriers.]),
    ledger("Open lanes and stated targets", c-flight, flight, [being built, or designed and not yet in the tree],
      [`VatProofs`: the ZK, court and hiding carriers; `Unwinding` per program; CommonsMind's remaining actions as vat turns.],
      [Linking PrivateInfer, Keygate and the sub-vat to their Rust implementations.],
      [Model gaps: multi-asset balances, run-time fact delegation, a dynamic noise ledger, slice expiry.],
      [Server-side `EvalMod` refresh; a full GPU block; 3PC round batching; node callers for C₁₂₇ and 3PC.],
      [Every client backend paying only through `VerifiedPayment`; discovery wired into client worker lists.],
      [The Lean agent circuit for spine lanes; a deeper prefix-spine rail.],
      [`ShoutRead` masking; `tab_step` and the sheetpan verifier as Lean descriptors.],
      [zkTLS on `X25519MLKEM768` with 2PC ML-KEM; a CNSA 2.0 profile (ML-KEM-1024, ML-DSA-87).],
      [Measurements: any GPU timing, the h = 264 suite, SBF compute for the pool-rail append.],
      [`dreggference-node` back to a warning-free build while lanes land in it.]))
  #footer("scripts/check_lean_spec_lock.py, scripts/lean_spec_locks.json, scripts/lean_axiom_gate/AxiomGate.lean; dreggference-node tests/full_system_litesvm_acceptance.rs and tests/full_system/*.rs; the batch integrator's verification ledger of 2026-12-08. This atlas is a map: the authority is the executable wire types, SBF processors, Lean statements and tests named in each footer.")
]
