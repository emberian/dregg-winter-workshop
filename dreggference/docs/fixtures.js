// SPDX-License-Identifier: AGPL-3.0-or-later
// Static data for the dreggference explorer: Devnet addresses, compute-unit figures with their
// sources, the PayWord known-answer chain, stream profiles, and the Lean module inventory.
// A `null` compute-unit figure renders as "not yet measured".
window.DREGG_FIXTURES = {
  devnet: {
    rpcUrl: "https://api.devnet.solana.com",
    coreProgramId: "Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En",
    courtProgramId: "CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4",
    txs: [
      { label: "INIT_CONFIG", sig: "V28ikbsMgR3DXr2UeSq9vqnFB3YEtFukonQHUPYznTbJLU6hF4rmK5uL3uqkvfmdFkv3HB3wpoJgx47v2MDJLHD", cu: 11069, note: "ProtocolConfig" },
      { label: "REGISTER_MODEL", sig: "4ySFtULDSaKW2ZypmjzMzmWoNMUV182QPmir68DvcgRMAcPTgLabB2w4pAGZzen7qxskTXUm5rMBrSada3BCUWyU", cu: 11083, note: "ModelManifest with num_layers = 2" },
      { label: "BOND_OPERATOR", sig: "3F2F8w2VEwcSJFyxLgq4ZniLuiuiBswdkVJw72Xe8RMhH2hMmtwwhDBjJkQYU3SDcUrQreG8T57SRhFb83UWyFoo", cu: 18837, note: "Token-2022 $DREGG operator bond" },
    ],
  },
  // The binaries that ran at these Devnet addresses until they were closed; they are not builds of this tree.
  programs: [
    {
      name: "dreggference-program",
      programId: "Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En",
      artifact: "dreggference_program.so",
      bytes: 149624,
      sha256: "86a91a428b3a16a0b6d26ccbf56251279b8a05ac408c74989facbcadcb67c7d7",
      rentSol: "0.385727275 SOL (Devnet)",
    },
    {
      name: "dreggference-col-dispute",
      programId: "CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4",
      artifact: "dreggference_col_dispute.so",
      bytes: 41824,
      sha256: "5b8370758573ece67b3563d373b01ea3acbd53d5677027e0d1f245c3e51af067",
      rentSol: "0.108142275 SOL (Devnet)",
    },
  ],
  // Same rows and sources as docs/CU_BENCHMARKS.md.
  cu: [
    { op: "INIT_CONFIG (op 0)", litesvm: "9,569", devnet: "11,069", note: "svm_e2e CU[init_config]; linked Devnet tx" },
    { op: "REGISTER_MODEL (op 1)", litesvm: "6,572", devnet: "11,083", note: "svm_e2e CU[register_model]; linked Devnet tx" },
    { op: "BOND_OPERATOR (op 2)", litesvm: "18,760", devnet: "18,837", note: "svm_e2e CU[bond_operator]; linked Devnet tx" },
    { op: "DISPUTE_WINNING_TILE (op 6), inadmissible H_128, 1 matrix / 401-matrix manifest", litesvm: "671,950 / 673,868", devnet: null, note: "svm_e2e CU[dispute_winning_tile ...]" },
    { op: "DISPUTE_WINNING_TILE (op 6), honest tile rejected, selector 0 / 14", litesvm: "534,645 / 256,442", devnet: null, note: "svm_e2e CU[dispute_winning_tile honest reject sel=..]" },
    { op: "OPEN_BOND_DISPUTE (op 14)", litesvm: null, devnet: null, note: "printed by svm_e2e" },
    { op: "SETTLE_BOND_SLASH (op 15)", litesvm: null, devnet: null, note: "printed by svm_e2e" },
    { op: "RELEASE_BOND_DISPUTE (op 16)", litesvm: null, devnet: null, note: "" },
    { op: "OPEN_ANON_POOL_TAB (op 19)", litesvm: null, devnet: null, note: "" },
    { op: "Ed448 identity and fraud slashing (ops 22..=25)", litesvm: "<= 1,350,000 per tx", devnet: null, note: "bound asserted by svm_e2e (TX_CU_BUDGET)" },
    { op: "OPEN_PQ_TAB (op 26), SOL", litesvm: null, devnet: null, note: "" },
    { op: "OPEN_PQ_TAB (op 26), Token-2022 / SPL", litesvm: null, devnet: null, note: "" },
    { op: "CLAIM_PQ_TAB_TICKS (op 27), SOL", litesvm: null, devnet: null, note: "hashing alone: 137 CU per step (derived)" },
    { op: "CLAIM_PQ_TAB_TICKS (op 27), Token-2022 / SPL", litesvm: null, devnet: null, note: "hashing alone: 137 CU per step (derived)" },
    { op: "INITIATE_TAB_EXPIRY (op 28)", litesvm: null, devnet: null, note: "" },
    { op: "FINALIZE_TAB_EXPIRY (op 29)", litesvm: null, devnet: null, note: "" },
    { op: "Dispute58 court, every round", litesvm: "< 50,000", devnet: null, note: "bound asserted by svm_dispute58 (ROUND_CU_CEILING)" },
  ],
  // Known answers of `dregg-tab` (`payword_step_is_sol_keccak256_single_block`):
  // H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x), chain = [H^1(seed), H^2(seed), H^3(seed)].
  paywordKat: {
    tabId: "1111111111111111111111111111111111111111111111111111111111111111",
    chainId: "2222222222222222222222222222222222222222222222222222222222222222",
    seed: "3333333333333333333333333333333333333333333333333333333333333333",
    chain: [
      "f1fa36341892a076343dc72bc718bfc0ff295439be1ae69ae1e6a7d98fbd7c15",
      "829270354d8d822ff30ee240d487307f67197ec9f2d144daf73f39b6ed37ae9d",
      "b8a3c53a127a0aaa0a6cceeac4797ee09cb84ebea29c242a2cbab7b365fb5230",
    ],
    keccakEmpty: "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
  },
  // `StreamReinsPireProfile::{params, security}` and `StreamParams::upload_bytes_per_row`.
  securityProfiles: [
    {
      tier: "Everyday80 (default)",
      flag: "--security 80",
      params: "n = 2048, q_bits = 58, z_bits = 8, ell = 8",
      security: "92.2-bit classical, 80.1-bit quantum",
      upload: "118,784 B (116.0 KiB)",
    },
    {
      tier: "Standard128",
      flag: "--security 128",
      params: "n = 4096, q_bits = 58, z_bits = 8, ell = 8",
      security: "234.2-bit classical, 202.2-bit quantum",
      upload: "237,568 B (232.0 KiB)",
    },
  ],
  // The modules imported by lean/Dreggference.lean.
  leanModules: [
    { file: "lean/Dreggference/Tactics.lean", proves: "Shared arithmetic, fixed-width little-endian codec, and Merkle fold helpers" },
    { file: "lean/Dreggference/VaultInvariants.lean", proves: "Operator bond vault: fee and slash split conservation, dispute locks on withdrawal, reputation weight bounds" },
    { file: "lean/Dreggference/TabEscrow.lean", proves: "DRGTAB01 escrow state machine" },
    { file: "lean/Dreggference/Manifest.lean", proves: "ModelManifest Merkle binding" },
    { file: "lean/Dreggference/ColDispute.lean", proves: "Dispute58 column court arithmetic and Ed448 slashing bounds" },
    { file: "lean/Dreggference/EnclaveQuorum.lean", proves: "Attested shard quorum: measurement pinning, failure-domain caps, unique decoding" },
  ],
};
