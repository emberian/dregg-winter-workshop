# recheck at d2b45638

## Part 1
1. Pool spend runnable alone: FIXED (13c69564). qsag treasury.rs require_matching_pool_deposit (fn ~214-276), called from the
   opcode-6 arm (~315-325), before any state change. Checks: current top-level ix program == qsag (blocks CPI wrapper), next
   ix exists, recipient.owner == next program, 5 metas, data == [18,1,id_leaf], pool PDA ["anonpool",pool_id] under next
   program, pool/vault/qsag_vault/qsag_program/sysvar keys and flags. Instructions::try_from checks sysvar address
   (pinocchio 0.12 instructions.rs:124). Deposit side (processor.rs:1338-1349) updated to 3 metas + sysvar check. SDK builder
   adds the sysvar (sdk lib.rs:409-430). Attempted breaks, all fail: spend last in tx; [spendA, spendB, depositB]; two
   spend+deposit pairs (each paired); deposit for other pool (PDA/pool_id bound, deposit also checks pool_id); other leaf
   (data compare; deposit decodes id_leaf too); look-alike next program (must own the signed recipient; a system-owned
   recipient would make next = system program whose decode of this data fails); CPI (program-id check against top-level ix).
   Test: qsag tests/svm_pq_treasury.rs pool_spend_requires_exact_trailing_deposit...: standalone -> ERR_POOL_DEPOSIT, wrong
   leaf -> ERR_POOL_DEPOSIT, exact match gets past qsag. Gap: next program in that test is the system program, so no test
   runs real qsag + real pool program together (sdk svm_e2e has no ix_qsag_spend_atomic call). Hard-coded 18/1/34/5 couple
   qsag to dreggference opcodes. Plain opcode 1 still exists but needs a signature over the non-pool tag.
2. Leaf-order griefing: OPEN (unchanged, low, inherent to the latch: treasury.rs ~366-368, belt_latch.rs:391-394). Fix 1
   narrows it: a mempool observer can only replay a complete spend+deposit pair, so it can only reorder pairs it can see.
3. Equivocation slot key lacks statement-type discriminator: OPEN (suspected, unchanged). slash.rs:186. 13c69564 adds
   DRGSLSH2 deployment-bound signatures (program id + cluster genesis) which stop cross-cluster replay only. The program
   still calls non-_in verifiers at ed448_slash.rs unless d2b45638 switched (not re-read).

## Part 2: ZkSpineVault (program spine_vault.rs 671 lines read in full; wire spine_vault.rs lines 1-1350 read in full;
host builders 1350-1838 and tests not read; sdk and svm_spine_vault.rs only skimmed)
Implemented (no stubs found): init, assert, challenge, 3 responses, slash, close_challenge, finalize, claim, with real
CPI to the pinned verifier and return-data receipt check. Nothing stubbed.

HIGH, CONFIRMED (no code constraint found): the block content is not tied to the spine, so any asserter can fabricate a
tip that is internally consistent and drain the vault. wire spine_vault.rs:1008-1023 (object_lane_obligation), :976-1004,
program spine_vault.rs:243 (admit_tip), :451-465.
 - Lane vk_digest/statements_root are asserter-chosen; the vault pins only outbox_vk_digest. An ObjectLaneProof answer is
   satisfied by any verified proof of ANY vk (permissionless VK registration in the verifier) for that lane's own
   statements_root; the statement is not tied to payout_lamports, the outbox, the vault or the agent.
 - outbox_root is not linked to lane payouts or to the previous outbox (no append-only check); payouts_total is a number the
   asserter picks (only bounded by spendable).
 - The three faults only test self-consistency, all answerable by the asserter, so an honest challenger has no fault to name.
 Attack: post tip h+1 with prev=finalized root, lanes with a self-made vk and a proof, payouts_total = spendable,
 outbox_root = tree containing a note for attacker recipient; answer any challenge; finalize after window; claim_outbox with
 a proof from the pinned outbox circuit (note seed is public: pool_note(payout_seed, 0)). Same slot-squatting kills
 liveness: bundle finalize + next assert so the honest agent never gets the single pending slot; after 8 heights the honest
 payouts leave the outbox ring. Also a fake tip with payouts_total = spendable and an empty outbox pins liability at the
 spendable maximum (admit_tip :468-474 then refuses every honest tip with payouts).
 Smallest fix: pin the object-circuit vk set (or a Merkle root of allowed vks) in the rules and require lane vk in it; make
 the lane statement bind (payout amount, outbox leaf); require outbox append-only (previous root a prefix) via a proven
 statement; require a tip to carry an agent-authenticated commitment (signature or proof under rules) so only the spine
 can extend.

MEDIUM, CONFIRMED: bonds are not scaled to value at risk. wire :263-275 requires asserter_bond >= 10 lamports and
challenger_bond != 0; admit_tip never relates bond to payouts_total. Slash costs the bond only. Fix: require
asserter_bond >= k * payouts_total (or a rules minimum relative to vault balance).

MEDIUM, CONFIRMED (parameter dependent): challenge spam is cheap. Challenger bond can be 1 lamport and its rent is
refunded on defended (program :381-387, closes to challenger); up to 127 distinct codes per tip (1 fold, 64 gap, 63 object),
each requires an asserter response (object responses need a ZK stage). An unanswered one slashes an honest asserter (10% to
spammer). Cost to spammer ~ bond per answered challenge. Fix: minimum challenger bond >= response cost, and cap open
challenges per tip.

LOW, CONFIRMED: payout to a fresh recipient with amount < rent-min reverts the claim (claim_outbox :658, runtime rent
check); nonce-keyed record means a different (recipient, amount) with the same nonce is blocked once any is paid (fine).
LOW: rules do not check verifier_program/outbox_vk_digest are the genuine program/key; the address commits to rules so a
funder must verify the address (spine_vault.rs :200-204).

## Sound
 - Timeouts: answer allowed now <= respond_deadline, slash only now > deadline (no overlap); challenge now <= asserted+window,
   finalize needs now > end and open_challenges == 0; cancelled tips cannot be challenged, answered or finalized
   (status/seq == pending checks in every path).
 - Claim only against roots in the ring, written only by finalize; slashed/cancelled/pending tips never enter. Payout is
   booked against finalized liability; invariant liability <= spendable holds (admit_tip checks, only payouts reduce both).
 - Replay: nf PDA [vault, nonce] created after the receipt check, fails on repeat. Receipt binding: verifier address ==
   rules.verifier_program, CPI finalize, return-data program id == verifier, magic, reserved, vk digest, 1 statement, tier,
   statements_root = zk_statements_root(outbox_root, note nullifier, binding(program id, vault, outbox_root, recipient,
   amount, nonce)) (anon_pool.rs:599-623, wire :1229-1280).
 - Account validation: owner + disc + canonical bump for vault/tip/challenge, tip.vault and challenge.tip linkage,
   asserter/challenger accounts matched to stored keys, aliasing refused by distinct() and transfer_pda_lamports_indexed,
   signer/writable checked on stage writers. Arithmetic is checked (u128 in the slash split; checked_add/sub elsewhere).
 - Nullifier gap step (nft_gap_apply) and header fold math, lane Merkle and fold accumulator read and consistent.

## Not read
wire spine_vault.rs 1350-1838 (host builders/tests), sdk spine_vault.rs, svm_spine_vault.rs bodies, d2b45638 diff,
verifier program (dsig-solana-sbf) VK registration rules (assumed permissionless: INIT_VK), ScanEvidenceHeader internals.
