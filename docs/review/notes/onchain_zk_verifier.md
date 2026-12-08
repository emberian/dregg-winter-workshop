# On-chain ZK verifier review (dsig-solana-sbf program.rs + dsig-solana-wire slab/pcs/wprg/transcript/wire/mmr)

Read in full: program.rs, slab.rs (all 2765 lines), pcs.rs, wprg.rs, transcript.rs, wire.rs, mmr.rs, keccak.rs;
field.rs only the sumcheck/eq helpers (730-960). pinocchio/solana-account-view `close()` checked in the cargo registry.
slbc.rs deliberately not reviewed (out of lane); SLBC-specific steps in slab.rs were read for state-machine shape only.

## Findings

### 1. [medium, liveness only] PDA creation via CreateAccount fails if the PDA was pre-funded
program.rs:61-96 (create_pda_funded_3), :98-127 (create_pda_funded_2). Both compute
`lamports = rent.saturating_sub(target.lamports())`, i.e. they intend to tolerate a pre-funded target, but then
call system CreateAccount. The system program's create_account rejects a `to` account with lamports > 0
(AccountAlreadyInUse). Anyone can transfer lamports to any address. For OP_INIT_MMR the PDA is [MMR_SEED, namespace]
with no writer in the seed, so one transfer to the derived address permanently prevents that namespace from ever being
initialised. Stage/VK PDAs include the writer so only same-(writer,salt) retries are griefed.
Status: code path CONFIRMED; the runtime rule is from memory of Agave's system_processor (not re-read here), no test covers it.
Fix: when target.lamports() > 0 use Transfer(shortfall) + Allocate + Assign with the PDA signer instead of CreateAccount.

### 2. [low-medium, CONFIRMED] MMR namespace is first-come, unauthenticated, and open namespaces accept any VK
program.rs:585-599, mmr.rs:84-100, mmr.rs:117-120. Any payer can create [MMR_SEED, namespace] and choose
pinned_vk_digest (zero = open). An open accumulator takes any verified statement under any attacker-uploaded VK
(vk_digest is inside the leaf, so inclusion proofs are still VK-specific, but the root is polluted and the creator is
not recorded). A consumer that trusts "namespace N" without checking pinned_vk_digest and the address can be fooled by
a squatter. Fix: put the pinned vk digest in the PDA seeds (or record + check a creator), forbid zero pin.

### 3. [info, CONFIRMED] Receipts are not bound to stage, writer or slot; VERIFIED stage never expires
program.rs:143-164, 166-188. The same (vk_digest, statements_root) can be re-proved into any number of receipts.
Replay protection is entirely the consumer's statements_root (pool root, nullifier, binding). The consumer in
dreggference-wire/src/anon_pool.rs:547-556 builds the full pub-io (all words, indices 0..N) and the root includes a
nullifier + program-id binding, so this is handled there. Note for other consumers: a WPRG VK does not pin which words
are public (only SLBC does, slab.rs:412), so a consumer must recompute the complete pub block incl. every input word.

### 4. [info] Upgrade authority is outside the checked code
The pinned verifier program id is only as strong as the program's upgrade authority. Not examined.

No high-severity soundness hole found in this lane. Details of what was tried and refuted follow.

## Refuted / sound (with the reasoning)

Fiat-Shamir (slab.rs crank_*; transcript.rs)
- Transcript init binds vk_digest (keccak of the whole VK payload incl. Shout spec), statements_root, batch_count,
  params descriptor (tier, word_vars, code_word_vars, pad, final_vars, num_trees, fold schedule[0..6], queries, pow), root0
  (slab.rs:1039-1044). Challenges tau_*, outer rounds, gamma, shout, eta/beta, inner rounds, seg_val, s[64] (whole 1536 B
  slice absorbed), alpha, mask_claim, gamma_bf, per-round c0/c2, each commit root t>=1, final coeffs, then PoW nonce, then
  queries: every message is absorbed before the challenge that depends on it. Checked each crank: every crank that uses the
  transcript loads it from ST_TRANSCRIPT and stores it back; tree cranks do not use it.
- Everything else read from the proof is authenticated: stage0 leaves/siblings/inner fibers by Merkle against absorbed roots,
  pub blocks by statements_root (recomputed in crank_outer, slab.rs:1029), header bytes by explicit checks, log_b vs stage batch_count.
  Ext3/GF2_64 accept any bit pattern, so no non-canonical encodings. Final cursor must equal proof_len (slab.rs:2705).
- Challenge degeneracy: r_rb, rho_b rejected for 0/1; gamma, eta, beta, alpha, gamma_bf nonzero. squeeze32 counter reset on absorb,
  so challenges between absorbs are distinct. Query sampling power-of-two masked (no bias); sorted+dedup; count==0 rejected.
- deg3_next_claim / quad_next_claim checked by hand (Lagrange denominators over {0,1,X0,X0+1}); prefix_eq_dot and
  dp_shift_add_6 carry automaton re-derived and correct; Shout GKR + table sumcheck + high-address-bit (shi) constraint re-derived.
- PoW: trailing_zeros(lo64) >= 24 over state||"POW1"||nonce, nonce absorbed afterwards.

Immutability / state machine
- Payload only writable in PHASE_WRITING at offset == written (sequential, end <= proof_len, cannot touch the tail, cannot rewrite).
  FREEZE_STAGE needs written == proof_len, tail_len == vk-derived, vk key+digest match, validate_proof_prefix. No instruction moves a
  stage back to WRITING. VK: WRITE_VK needs offset == written and end <= total_len, so after written == total_len nothing can be written
  even during a multi-call freeze; VK_CHECKED_TERMS / VK_DIGEST[..4] progress is program-written only.
- Crank order is a pure function of STAGE_CRANK_STEP; caller controls only max_steps and row_chunk. row_chunk only partitions a
  linear accumulation (crank_wprg_weights / _bucketed), cursor advanced atomically with the accumulator, so any chunking gives the
  same sum; chunk boundaries in fill_eq_resumable, const_sum_rows, merkle climb (budget at level boundary, lvl/count persisted,
  count==0 sentinel never occurs mid-climb), tree open/climb split (MERKLE_COUNT==0 as "unopened") all re-derived and correct.
- Scratch: stage accounts are freshly created zeroed and never reused; layout A (tables) vs layout B (queries/roots/final) regions are
  disjoint where they must live across cranks (checked SCR_* offsets against each step's reads/writes, incl. SCR_FINAL_TMP end ==
  SCR_DOM_TW, shout r_t parked at TBL_SHOUT_R_T_ENTRY and consumed in GKR before INNER_EQ/pub_and_inner rebuild the word table).
- VERIFIED is set only from STEP_FINAL_CHECK/STEP_DONE; failed cranks revert with the transaction.

Account validation
- VK/stage/MMR PDAs derived from distinct seed prefixes; creation requires payer signer, system owner, data_len==0. Stage/VK writer
  baked into the PDA seeds and rechecked on every write/freeze/close/finalize (signer + stored writer). Crank is permissionless but
  deterministic. VK key and digest in the stage are rechecked on every crank, FREEZE_STAGE and INIT_STAGE.
- close(): solana-account-view zeroes owner, lamports and data_len immediately, so a second finalize in the same transaction fails
  owned_by(id); receipt is set before close. A VERIFIED stage cannot be finalized by anyone but its writer. Duplicate-account aliasing
  is blocked by RefCell-style borrow flags (try_borrow vs try_borrow_mut) and by signer-vs-program-owned.
- program_entrypoint!(…, 4): accounts beyond 4 are dropped; every pattern is an exact slice so extras only cause InvalidInstructionData.

Proof format / parameters
- batch_count power of two <= 8; tier == EVERYDAY80; params come from BaseFoldParams::everyday80(wv_total) (table, not the proof);
  wv_total > 13 returns None and is rejected at FREEZE_STAGE; w_idx < num_words < = 2^wv; num_pub <= 64; pub block lengths exact.
  Octopus climb: positions are verifier-derived, node hash binds level+parent index, leaf/node domain bytes differ, final idx==0 and root equal.
  Final-polynomial check compares every opened index against the re-evaluated RS codeword. tree k_fold != 2 rejected.
- Release has overflow-checks=false; I checked each proof/VK-derived length used in an index/multiply: all are bounded by
  validated VK dims (<= 2^13), the 190-query cap (arrays 200), checked_add in read_proof_*, or exact-length slice checks.

MMR (mmr.rs): carry-merge append, ring fast path (leaf_count-leaf_index<=16 guarantees slot not overwritten), peak path
(h_peak from highest differing bit is always an active peak), leaf/node/root domain-separated, pinned-VK check precedes mutation.

## Not done
- slbc.rs (SLBC freeze, blocks, affine_cluster_sum) and the SLBC-only steps' arithmetic.
- No execution; ring-switch / ZK-padding algebra (w_blind quadrant layout, ring_switch_w_final) validated only structurally
  (variable counts, which challenge binds which coordinate), not re-derived end to end.
- Upgrade authority / deployment config of the verifier program.
