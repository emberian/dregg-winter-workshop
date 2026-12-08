# Recheck of findings 1 and 2 against 13c69564 (HEAD d2b45638)

Read: git show 13c69564 for dsig-solana-sbf and dsig-solana-wire, current program.rs:61-102, 177, 340, 554-577,
pinocchio-system-0.7.1 create_account_allow_prefund.rs, litesvm/agave feature table. Nothing executed.

## Finding 1 (pre-funded PDA) : FIXED
- program.rs:61-102 create_pda_funded_3 is now the only creator (VK :177, stage :340, MMR :565). It still checks payer signer,
  target == find_program_address(seeds), owned by system program, data_len == 0, then calls the system program's
  CreateAccountAllowPrefund (instruction 13), not Transfer+Allocate+Assign. The PDA signs with [seed0, seed1, seed2, bump]
  (all 3 seeds + bump; MMR now uses 3 seeds too). Funding is Some only when rent(final_size) > target.lamports; if the donation is >= rent
  no transfer happens and the excess stays in the account (refunded to the writer when a stage closes; stays in VK/MMR PDAs: harmless).
- Pre-funded but already allocated or assigned to another program: rejected by the owned_by(system) and data_len==0 checks before the CPI
  (InvalidSeeds). Such an account cannot be made by a third party anyway (allocate/assign need the PDA signature).
- Rent: computed on final_rent_size, initial space min(final, 10240) unchanged, so later resize growth stays rent-exempt.
- Test: tests/svm_pq_zk_verifier.rs:619-696 airdrops 1 lamport to the VK, MMR and stage PDAs, then uploads, freezes, cranks to VERIFIED and
  finalizes. With plain CreateAccount each creation would fail, so it would fail without the fix (assuming litesvm has the feature on; it lists
  create_account_allow_prefund at features.rs:665). I did not run it. Not covered: donation >= rent, wrong-owner target.
- NEW RISK (deployment): CreateAccountAllowPrefund is a feature-gated system instruction (agave feature create_account_allow_prefund,
  SIMD-0312). On a cluster/validator where it is inactive (older localnet/devnet, test validator) EVERY OP_INIT_VK/OP_INIT_STAGE/OP_INIT_MMR
  now fails, a regression from "works everywhere, griefable". litesvm's table suggests mainnet activation but confirm per target cluster.
  Also the funding account must be a CPI signer: the writer is (checked is_signer), fine.

## Finding 2 (MMR namespace) : FIXED (squatting), with a residual
- OP_INIT_MMR (program.rs:554-577) now requires data.len()==64, rejects an all-zero pin (ERR_INVALID_MMR), and the PDA is
  [MMR_SEED, namespace, pinned_vk_digest]. mmr_init also rejects a zero pin (mmr.rs:84-92) and mmr_append rejects a zero pin before
  the VK compare (mmr.rs:117-123), so legacy open MMRs are inert. There is no creator authentication, and none is needed: because the
  PDA commits to (namespace, pin) and init data is a pure function of them, a squatter can only create the identical account. Prefund
  squat is handled by finding 1's fix.
- Consumers: no other in-repo code derives the MMR address (grep for MMR_SEED / pq-zk-mmr / OP_INIT_MMR outside dsig-solana-*: only
  docs/DRG_PROTOCOL_INDEX.md:1145, already updated). Old-address MMRs on any existing deployment are abandoned.
- Residual (unchanged design, low): appends are permissionless for any writer holding a VERIFIED stage under the pinned VK, so an MMR
  proves "some valid proof under VK V", not "authorized by X"; authorization must live in statements_root.
- Test: svm test :640-666 asserts new address != legacy and != other-VK address and zero pin rejected; helper init_mmr and all callers
  updated; mmr.rs unit test asserts zero-pin init rejected without mutation. Without the fix these assertions fail.

## Does the commit touch the verification path? No
Diff to dsig-solana-wire is mmr.rs (init/append pin checks, tests) and a wire.rs doc comment only; dsig-solana-sbf program.rs changes are
create_pda_funded_3/removal of create_pda_funded_2 and OP_INIT_MMR. slab.rs, pcs.rs, wprg.rs, transcript.rs, OP_FREEZE_*, OP_VERIFY_CRANK,
finalize/close are untouched, so my earlier "sound" conclusions for transcript, cursor machine, freeze immutability and finalize stand.
One side effect: OP_FINALIZE_APPEND_MMR now fails on any MMR with a zero pin (intended).
