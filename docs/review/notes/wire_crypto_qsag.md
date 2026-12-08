# wire_crypto_qsag review notes

## Findings

1. MEDIUM, CONFIRMED. qsag SPEND_ATOMIC_1TX_POOL is not atomic with the deposit; it can be run alone.
   - qsag-solana-sbf/src/treasury.rs:251-259 (opcode 6 arm) and 323-429 (spend_atomic_1tx): no signer, no
     instructions-sysvar introspection. Anyone holding the signed instruction bytes can submit it as a tx of its own.
   - dreggference-program/src/processor.rs:1334-1358 (verify_qsag_spend_atomic_1tx_ix) only looks BACKWARD from the deposit.
     Nothing forces the deposit to follow the spend. The comment at 1293-1294 ("whoever copies that instruction ... can
     deposit id_leaf and nothing else") only covers copies that keep the deposit.
   - Path: mempool observer / leader / RPC copies instruction 0 only. qsag verifies the sig, burns the one-time leaf
     (bind_consensus_slot 422-425), debits `denomination` from the qsag vault and credits pool_vault (428). The owner's own
     tx then fails (ERR_LEAF). id_leaf is never inserted and pool_vault.liability is not raised, so the lamports are
     untracked surplus (only liability-tracked lamports can be opened). Funds stranded; no attacker profit, cost = fee.
   - Fix: in qsag opcode 6, take the instructions sysvar and require the NEXT top-level instruction to be a call to
     `recipient.owner()` (the pool program that owns pool_vault) whose data is DEPOSIT with funding_mode 1 and id_leaf ==
     binding[32..64]. Or have the pool program pull the funds (CPI) instead of qsag pushing them.

2. LOW, CONFIRMED. Leaf-order griefing. bind_consensus_slot (belt_latch.rs:391-394, 414) sets next_epoch = slot+1, and
   treasury.rs:366-368 rejects leaf < next_epoch. If two signed spends at leaves a<b are pending, whoever lands b first
   permanently invalidates a (liveness only, committee must re-sign). Combine with (1).

3. LOW, SUSPECTED (cross-crate, not verified). check_equivocation_pair (identity/crates/dregg-id/src/slash.rs:186) keys a
   slot only by (kind, epoch, session_id, round_or_step, accused). OffCodewordShare is used by two honest statement
   families through the same HolderRoster: share-fountain SignedContribution (cluster.rs:372) and bonsai-lora
   SignedShareAttestation (m61.rs:821, 2210). Different digests. I did NOT find a shared session_id (m61 uses a random one
   per run, m61.rs:2074-2075), so no concrete collision. Same-key multi-node workers with separate journals would equivocate
   on CorruptStreamColumn (worker_ed448.rs:1167-1200 journal is per process). Deployment constraint, not a code bug.

## What a DRGCFLT1 witness proves
Only that the operator-signed payload_digest commits (BLAKE3/SHAKE preimage) to data violating an algebraic invariant:
 - v1: <gamma(commitment_header), y_strip> != spark_hint_eval, where header = H(session_id, round, session_context, H(y)).
 - v2: values[bad_flat] != (query*strip)[bad_flat] mod M31, with session_id content-addressed to (query ctx, strip, nonce)
   and payload to (task, ctx, strip, rows, cols, values).
 - v3: m=d+2 opened shares (x_j,y_j) not on a degree<=d polynomial (SCRAPE dual parity), shares bound by flat hash or
   depth<=4 Merkle root, with n_points, depth, degree, specs_digest, session, round in the payload.
All three are domain-separated hash preimages; an honest signer's digest cannot be reinterpreted without a collision.
Variant-1/2 kind CorruptDropletStrip is excluded from equivocation (slash.rs:61-69) and variant-1 uses its own session id
domain (column_fountain.rs droplet_freivalds_session_id), so honest request/response signing cannot become an equivocation.
v3 does not check x_j against specs_digest or idx; harmless for honest signers (they sign their own x_j) .

## Read and sound
- mldsa44.rs lines 1-1090, all. Checked against FIPS 204: Alg 21 HintBitUnpack (ordering, omega, zero pad), z bound
  (u in [beta+1, 2*gamma1-beta-1]; recomputed), 18-bit z unpack, t1 10-bit unpack, ExpandA (rho||col||row, rate 168,
  3-byte coeff, reject>=q), SampleInBall (sign bits LSB first, j<=i), tr=H(pk,64), mu=H(tr||0|||ctx|||ctx||M) with state
  reuse (zeroing st[8..25] equals fresh-sponge absorb of tr), c~'=H(mu||w1), c~ 32 bytes, w1Encode 6 bit, Decompose and
  UseHint incl. the q-1 wrap case, forward/inverse NTT zeta order, F_MONT=41978 (python-checked), schedule/zeta
  derivation, i32/i64 overflow bounds of the lazy MAC and final InvNTT stage (256q < 2^31).
  finish_in_place checks next_row==4 and compares all 32 bytes. Hint/z checks only in begin(), but the job payload is
  immutable once state leaves WRITING (program pq_receipt.rs:95 write requires WRITING, step moves it on first call).
  Cursor from_bytes validates only length, pos<136, next_row<=4 (not bound to pk/sig/msg): fine only because the program
  alone writes it.
- program/src/pq_receipt.rs and wire/src/pq_receipt.rs, all: PDA by (digest, owner), operator bound at open, kind in
  discriminator, owner-only first step, pin hash checked at begin, consume_accepted binds kind/owner/operator/digest.
- ed25519_strict.rs, all: canonical y, x recovery, dbl-2008-hwcd formulas, p-5/8 chain, 8-torsion check by 3 doublings,
  limb bounds, d and sqrt(-1) constants (matched against remembered dalek limbs).
- ed448_slash.rs, all (layouts offsets, replay digests, BLAKE3 1-chunk (schedule/flags), M31/M61 arithmetic, v1/v2/v3
  verifiers, batch inversion in scrape_syndrome_nonzero).
- identity slash.rs 1-330 (FraudStatement canonical encoding, check_equivocation_pair, verify_equivocation) and program
  ed448_slash.rs 200-600 for context.
- anon_pool.rs 1-440, 1100-2500: BLAKE3 compress (flags 0x0b/0x1b, schedule python-checked), ticket nonces,
  insert_leaf_with/quad frontier logic, vault and nullifier layouts, qsag digest/ix codec (matches wire.rs frame order
  and tags field by field).
- qsag treasury.rs, wire.rs, lib.rs: signature covers domain(genesis, program, vault), vault addr, profile, committee key,
  (pool_id,id_leaf), recipient, amount, leaf. Replay protected by next_epoch latch. Std128 stage flow checked.

## Not read
anon_pool.rs 2500-3015 (tests), 440-1100 (assigned as already reviewed); qsag-core jorts verification internals;
belt_latch kernel (Aeneas) beyond bind_consensus_slot wrapper; dregg_id Ed448 cursor.
