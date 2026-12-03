// SPDX-License-Identifier: Apache-2.0 OR MIT
// Measured binaries, CU benchmarks, security profiles, and Lean 4 theorem inventory for dreggference.
window.DREGG_FIXTURES = {
  programs: [
    {
      name: "dreggference-program",
      artifact: "dreggference_program.so",
      bytes: 158568,
      sha256: "7670b6cbd46bcf43d5561ed93a04cef3355bdc69a0abfa32107566c444c23b87",
      heap: "0 B (no_std, pinocchio::no_allocator!)",
      rentSol: "1.10483736 SOL",
      opcodes: "14 (0..=6 core + single-PDA ModelManifest, 7..=13 DRGCHN01 channels)",
    },
    {
      name: "dreggference-col-dispute",
      artifact: "dreggference_col_dispute.so",
      bytes: 45136,
      sha256: "101a6ce354a947fef4aad306f8b4f56b2517ac1a06588774ed8298c0ff9dc3c3",
      heap: "0 B (no_std, pinocchio::no_allocator!)",
      rentSol: "0.31535064 SOL",
      opcodes: "7 (PTJ1 / PTC1 multi-width K in {5120, 6144, 10240, 17408})",
    },
  ],
  cu: [
    { op: "INIT_CONFIG (op 0)", litesvm: 9576, localnet: 11076, note: "Rejects freeze_authority != None on $DREGG mint" },
    { op: "REGISTER_MODEL 1-mat / 401-mat Manifest (op 1)", litesvm: 6578, localnet: 6583, note: "136 B DRGMODL2 commits 1..=512 matrices under 1 PDA" },
    { op: "BOND_OPERATOR (op 2)", litesvm: 15772, localnet: 21745, note: "Token-2022 vault + Sybil-capped reputation weight" },
    { op: "OPEN_CHANNEL $DREGG (op 7)", litesvm: 31230, localnet: 35702, note: "Tx #1 of 2; requires block_admissible_flag == 1" },
    { op: "CHECKPOINT_OR_CLOSE 10,000 prompts (op 8)", litesvm: 47605, localnet: 49546, note: "Tx #2 of 2; 2-of-2 Ed25519 over 127 B state; 0% cut in $DREGG" },
    { op: "FORCE_CLOSE_FINALIZE (op 10)", litesvm: 2391, localnet: null, note: "Reclaims 100% rent after challenge + open window" },
    { op: "DISPUTE_CHANNEL 401-mat Manifest K=5120 (op 11)", litesvm: 32449, localnet: null, note: "9-sibling (288 B) SHA-256 manifest proof + PTJ1 CPI" },
    { op: "DISPUTE_CHANNEL 401-mat Layered K=17408 (op 11)", litesvm: 31113, localnet: null, note: "9-sib layer_root + 9-sib manifest proof + wide 202 B PTJ1 CPI" },
    { op: "PTJ1 resolve_cell K=5120 (col-dispute op 4)", litesvm: 132103, localnet: 132095, note: "Exact single-column ternary dot product mod Q5 (40 tiles)" },
    { op: "PTJ1 resolve_cell K=17408 (col-dispute op 4)", litesvm: 443281, localnet: null, note: "Exact single-column ternary dot product mod Q5 (136 tiles)" },
    { op: "SLASH_FROM_CHANNEL_DISPUTE (op 12)", litesvm: 42418, localnet: 36518, note: "50/50 bounty/treasury bond slash + single-slash PDA" },
    { op: "DISPUTE_WINNING_TILE H_128 1-mat / 401-mat (op 6)", litesvm: 678380, localnet: null, note: "Zero-alloc exact Kronecker unfolding rank (< 12) on manifest PDA" },
    { op: "DISPUTE_WINNING_TILE honest reject (full Kron)", litesvm: 256451, localnet: null, note: "Early exit at column 12; zero Keccak calls" },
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
      stream: "n=2048, q~2^54, z=2^14, ell=4 (54.0 KiB packed KSK, DRGBIN01 b*-only 14 KiB downlink, 85.6b Q-Core-SVP)",
      tch1: "D=1536 (Q5) / D=1216 (Q4) (rejects D < 1216 without --allow-insecure-test-dim)",
    },
    {
      tier: "Standard128 (opt-in)",
      flag: "--security 128",
      stream: "n=4096, q~2^54, z=2^14, ell=4 (108.0 KiB packed KSK, >=128b Q-Core-SVP)",
      tch1: "D=2560 (Q5 / Q4)",
    },
  ],
  leanModules: [
    { file: "lean/Dreggference/Tactics.lean", proves: "Reusable arithmetic, LE byte-codec injectivity, and binary Merkle fold uniqueness helpers" },
    { file: "lean/Dreggference/VaultInvariants.lean", proves: "Exact wire lengths (178 B config, 148 B bond, 136 B ModelRecord), channel & slash conservation, 0% $DREGG treasury cut, advancing-slot unbond non-evasion, isqrt reputation 4x ceiling" },
    { file: "lean/Dreggference/Channel.lean", proves: "DRGCHN01 monotonic seq, cum_fee <= deposit_cap, refund conservation, deleted-nonce non-reopenability, single-slash-per-statement, single-PDA ModelManifest binding via explicit constructive collision extractors (Everyday80 & Standard128, 401 matrices in 9 siblings = 288 B)" },
    { file: "lean/Dreggference/ColDispute.lean", proves: "PTJ1 / PTC1 layout sizes (198 B / 202 B), exact ternary dot-product mod Q5 across all 4 Bonsai widths K in {5120, 6144, 10240, 17408} with zero i64 overflow" },
  ],
};
