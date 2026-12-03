// SPDX-License-Identifier: Apache-2.0 OR MIT
// Measured binaries, CU benchmarks, security profiles, and Lean 4 theorem inventory for dreggference.
window.DREGG_FIXTURES = {
  programs: [
    {
      name: "dreggference-program",
      artifact: "dreggference_program.so",
      bytes: 150600,
      sha256: "2364653deeda3977d178044bbf725f20cd8415819cc7654d7d0813a5db6a0cc1",
      heap: "0 B (no_std, pinocchio::no_allocator!)",
      rentSol: "1.04938008 SOL",
      opcodes: "14 (0..=6 core, 7..=13 DRGCHN01 channels)",
    },
    {
      name: "dreggference-col-dispute",
      artifact: "dreggference_col_dispute.so",
      bytes: 44464,
      sha256: "d2b21c71a3c6ccceb12ba2972c822c099af4c5d39d9ce00b26ecdc92ca830d04",
      heap: "0 B (no_std, pinocchio::no_allocator!)",
      rentSol: "0.31067352 SOL",
      opcodes: "7 (PTJ1 / PTC1 multi-width K in {5120, 6144, 10240, 17408})",
    },
  ],
  cu: [
    { op: "INIT_CONFIG (op 0)", litesvm: 9576, localnet: 11076, note: "Rejects freeze_authority != None on $DREGG mint" },
    { op: "REGISTER_MODEL (op 1)", litesvm: 6571, localnet: 6571, note: "Pins PTQ1_0 Merkle root + multi-width K" },
    { op: "BOND_OPERATOR (op 2)", litesvm: 17272, localnet: 17245, note: "Token-2022 vault + Sybil-capped reputation weight" },
    { op: "OPEN_CHANNEL $DREGG (op 7)", litesvm: 25219, localnet: 31191, note: "Tx #1 of 2; requires block_admissible_flag == 1" },
    { op: "CHECKPOINT_OR_CLOSE 10,000 prompts (op 8)", litesvm: 43105, localnet: 52546, note: "Tx #2 of 2; 2-of-2 Ed25519 over 127 B state; 0% cut in $DREGG" },
    { op: "FORCE_CLOSE_FINALIZE (op 10)", litesvm: 2391, localnet: null, note: "Reclaims 100% rent after challenge + open window" },
    { op: "DISPUTE_CHANNEL_PROJECTION K=5120 (op 11)", litesvm: 31793, localnet: null, note: "PDA-signed CPI into dreggference-col-dispute (PTJ1)" },
    { op: "DISPUTE_CHANNEL_PROJECTION MMR+64L K=6144", litesvm: 23698, localnet: null, note: "64-layer layer_root + 100-leaf ReceiptMmr inclusion" },
    { op: "PTJ1 resolve_cell K=5120 (col-dispute op 4)", litesvm: 132095, localnet: 132111, note: "Exact single-column ternary dot product mod Q5" },
    { op: "SLASH_FROM_CHANNEL_DISPUTE (op 12)", litesvm: 34918, localnet: 29018, note: "50/50 bounty/treasury bond slash + single-slash PDA" },
    { op: "DISPUTE_WINNING_TILE H_128 (op 6)", litesvm: 671887, localnet: null, note: "Zero-alloc exact Kronecker unfolding rank (< 12)" },
    { op: "DISPUTE_WINNING_TILE honest reject (full Kron)", litesvm: 256380, localnet: null, note: "Early exit at column 12; zero Keccak calls" },
  ],
  courtWidths: [
    { k: 5120, tiles: 40, caseBytes: 198, cacheBytes: 1216, maxAbsAcc: "2.81e14", ratioOfI64: "0.003%" },
    { k: 6144, tiles: 48, caseBytes: 202, cacheBytes: 1440, maxAbsAcc: "3.38e14", ratioOfI64: "0.004%" },
    { k: 10240, tiles: 80, caseBytes: 202, cacheBytes: 2336, maxAbsAcc: "5.63e14", ratioOfI64: "0.006%" },
    { k: 17408, tiles: 136, caseBytes: 202, cacheBytes: 3904, maxAbsAcc: "9.57e14", ratioOfI64: "0.010%" },
  ],
  securityProfiles: [
    {
      tier: "Everyday80 (default)",
      flag: "--security 80",
      stream: "n=2048, q~2^54, z=2^14, ell=4 (54.0 KiB KSK, 20 MB RAM, 85.6b Q-Core-SVP)",
      tch1: "D=1536 (Q5) / D=1216 (Q4) (rejects D < 1216 without --allow-insecure-test-dim)",
    },
    {
      tier: "Standard128 (opt-in)",
      flag: "--security 128",
      stream: "n=4096, q~2^54, z=2^14, ell=4 (108.0 KiB KSK, 40 MB RAM, >=128b Q-Core-SVP)",
      tch1: "D=2560 (Q5 / Q4)",
    },
  ],
  leanModules: [
    { file: "lean/Dreggference/Tactics.lean", proves: "Reusable arithmetic and UInt64/UInt32 non-overflow helpers" },
    { file: "lean/Dreggference/VaultInvariants.lean", proves: "Exact channel & slash conservation, 0% $DREGG treasury cut, advancing-slot unbond non-evasion while active_challenges > 0, isqrt reputation monotonicity & 4x ceiling" },
    { file: "lean/Dreggference/Channel.lean", proves: "DRGCHN01 monotonic seq, cum_fee <= deposit_cap, refund conservation, deleted-nonce non-reopenability, single-slash-per-statement, multi-width i64 bound" },
    { file: "lean/Dreggference/ColDispute.lean", proves: "PTJ1 / PTC1 layout sizes (198 B / 202 B), exact ternary dot-product mod Q5 across all 4 Bonsai widths K in {5120, 6144, 10240, 17408} with zero i64 overflow" },
  ],
};
