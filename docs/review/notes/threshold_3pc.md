# threshold_3pc review notes (read-only)

Paths: C=hfhss/crates. S=dark-pouw/src/threshold_service.rs, D=dark-pouw/src/threshold_decrypt.rs.

## Findings (most serious first)

### F1 medium, CONFIRMED mechanism / SUSPECTED trigger rate: key retirement is cheap and can fire spuriously
- D:2203 `SessionLease::reserve` writes nonce file + `in-flight` marker (fsynced). Marker is removed only by `lease.finish()` at D:3135 on full success. Every error path drops the lease and leaves the marker: D:2206-2217 (`broadcast_ok` transport error `?` at 2206 returns with an Ok lease, before any key material is used), D:2249-2255 (`session_entropy` fails), D:3127-3135.
- Anyone able to reset or blackhole ONE inter-custodian TCP link for >60 s (S:80 LINK_TIMEOUT, set at S:715 and S:658) retires the honest custodians' keys permanently (S doc: needs replacement pair keys and hints). No key needed. A restart of a daemon (deploy, OOM kill) does the same. A corrupt custodian just drops out.
- Spurious variant: D:3122 `round_hints` computes both `hint_partial_pair` matrices (rows*2560*n i128 MACs, D:3352) AFTER reserve + charge (D:3113-3121) and BEFORE the first peer exchange. Custodians that finish early block in `open_to_pair` for the slowest one, with a 60 s read timeout. At 108 rows x 34816 that is ~1.9e10 i128 MACs per custodian; a >60 s skew (one box with --threads 1, noisy neighbour, throttled VM) aborts honest custodians and retires all keys. I did not measure.
- Fix: compute `hints` before `reserve` (local, reveals nothing) or insert a barrier with a long timeout right after it; and in `new()` treat a transport failure of the pre-`keyed` status exchange (D:2206) as non-retiring (call `finish()` on the lease; nothing secret was used, the nonce stays burned).

### F2 medium, CONFIRMED: pre-auth connection-cap lockout by slowloris
- S:77 MAX_CONNECTIONS=32, S:630-633 drops every new connection while 32 are live, S:79 HANDSHAKE_TIMEOUT is a per-read socket timeout (set S:646), not a deadline. `read_framed` (D:1202-1217) uses `read_exact`, so a peer that sends one byte every 9 s keeps a thread for ~(8+98)*9 s = 16 min and never reaches signature checks. 32 such sockets from anyone who can reach the port lock out the owner and the custodians (rendezvous links are also created through `accept`). No key retirement, availability only.
- Also S:629 `listener.accept().map_err(..)?` kills the whole daemon on any accept error (EMFILE, ECONNABORTED). SUSPECTED low.
- Fix: absolute wall-clock deadline for the hello+auth phase; per-source cap; continue on transient accept errors.

### F3 low, CONFIRMED: documentation says things the code does not do
- docs/SECURITY_MODEL.md:176 "every batch is MAC-checked before its plaintext is opened". Code: D:3426 `open_to_all(0, sh_m)` opens [m] to all three custodians, THEN D:3427 `verify_all_pending_macs`. Every earlier opening is checked first (open_to_pair D:2383), and the owner only gets the plaintext after the check, but the final plaintext is in the clear at all three custodians before its own check, so a tampering evaluator learns the correct plaintext and can then abort (owner gets nothing, key retired). Consistent with "custodians learn the plaintext", not with the sentence.
- SECURITY_MODEL.md:176 "816 bytes per output"; code comment D:2186 and arithmetic say 1008: first `beaver_mul` in `exact_div8_ext2` is over 3n entries, deal = (3*16+9*32)*3n = 1008 n. 32768*1008 = 33,030,144 vs half cap 33,554,432: margin 1.6%, so any added field or tag breaks "under half".
- SECURITY_MODEL.md:164 says Ed25519 identity; S:18-22 and code use Ed448/X448 (task text also says X25519/Ed25519).
- dark-3pc-core/src/lib.rs describes `net::tcp` (ChaCha20-Poly1305, Ed25519+ML-DSA); the threshold service does not use that transport at all (it uses S's own AES-256-GCM-SIV/Ed448 handshake). Only `net::Stream` and the Ext2 types are shared.

### F4 low, CONFIRMED: service layer lacks the roster distinctness checks the TCP mesh has
- S:594-609 pins four Ed448 keys but never checks they are pairwise distinct (or distinct operators). dark-3pc-core/src/net/tcp.rs:185-195 refuses shared operators/keys. If owner_key == a custodian key, that custodian can speak as owner (`hello.from == ROLE_OWNER`, S:652). Misconfiguration only.

### F5 low, CONFIRMED: panics instead of aborts in legacy Party paths
- mpc.rs:1009, 1153, 1323, 1540 (`assert_eq!` on a decoded peer frame length), vgates.rs:763-764 partially, Mesh::exchange `.expect("peer writer send")` (net.rs:370). A corrupt dealer sending a wrong-length frame panics the custodian process, not a clean `WireError`; `run_wire_session` only maps `WireError`. Abort is allowed; noting that the process, not the session, dies.

### F6 low, SUSPECTED: rendezvous eviction
- S:535-537 `park` evicts the oldest of 8 parked links; one corrupt higher custodian can park 8 junk (authenticated) links to evict an honest peer's link: pre-reservation DoS only.

## Checked and found sound (with the argument)

Transport / handshake (S:166-264, D:1220-1360)
- Transcript hash binds hello (magic, from, to, session, initiator ephemeral) and responder ephemeral; both signatures cover it with distinct role labels; directional keys via direction byte; custodian links also mix pair key; per-session rekey mixes handshake key, pair seed, requested nonce and (from,to). No reflection (distinct keys, ordered (from,to)), no cross-session replay (fresh ephemerals), low-order DH refused (S:193).
- GCM-SIV nonce = 4 zero bytes || 64-bit sequence per direction per key; keys are fresh per handshake and per session; abort notices use a distinct AAD and the next tx sequence. Unique.
- Pre-auth frame caps: hello 256 (S:241), ephemeral 56, signature 114; length checked before allocation (D:1209). Post-auth owner frames bounded by header-implied sizes (S:438-449).
- `from > id` rule: only higher custodians dial lower; owner role 3; key chosen by `hello.from` and covered by signature.

Session ordering (S:724-765, D:2192-2218, 3084-3125)
- Nonce reservation is create_new + fsync of file, then of the marker, then fsync of dir (D:2146-2166); happens only after settlement, verdict exchange and statement digest agreement; row charge (fsynced ledger, benches/src/row_ledger.rs:128-152) happens after a second digest agreement and before any hint is computed or MAC key derived (keys come from `keyed`, D:2237, after reserve). Charge is not refunded on abort. Ledger and journal are keyed by hash of (id, own two pair seeds), so the cap follows the actual key. Rollback of the state dir is documented.
- Header, nonce, job id, params, A digest, W digest, Y digest agree or the session never rendezvouses (session id = hash of the whole header, S:427) or fails to decrypt (nonce in rekey).

MPC (D:2377-3067)
- Every opening (`open_to_pair`) starts with `verify_all_pending_macs`, which checks all earlier openings, sacrifice probes and sigma values. `unverified` counters are identical across roles by construction. Sacrifice shifts (rho shift + sigma negation) are caught before `(x-A, y-B)` is opened (D:2783).
- MAC check: entries are fixed before the a-b coin toss (commit then reveal, includes session nonce, stage, tag, sender); chi is Ext2 in both planes; digest names sender and receiver and includes the opened z lists, so echo, equal-value and zero-sum are all enforced. A rushing evaluator cannot compute the other side's expected digest without the other side's key part (a lacks delta_a, b lacks delta_b, d lacks delta_d). Corrupt d cannot shift value+MAC consistently without delta_d.
- Key reuse: MAC keys and every PRG stream derive from (pair seed, label, session_nonce or call_nonce) with a three-way committed session entropy (D:1602-1632); call counter is monotonic and identical on all roles; labels are disjoint ("open-val", "open-mac", "beaver-a/b/m", "rns-trunc-mask", "div8-mask", "modq-pair-mask", "input-split", "round-out-zero"). I found no (seed,label,nonce) used for two purposes.
- `TurboShake256::absorb` has no length framing; every use I read has fixed-width fields after the one variable label (XofStream::new, channel_keys, commitments), so no concatenation ambiguity.
- Canonical decoding: `dec_zm`, `dec_ext2`, `dec_fp61`, `dec_m61`, additive input pieces reject >= p / >= m.
- Equivocation: `open_to_all` requires a and b to send d identical values (D:2470-2473) and barriers; client requires three bit-identical plaintexts (D:3501).
- Privacy of openings: each custodian misses exactly one pair mask in every `xhat`, `U_hat`, `vhat`; dealers never see the openings that use their own triples; pair-held masks for U_hat are only revealed to {0,1}.
- Ext2 fields: u^2=3 irreducible mod p61 = 2^61-2^54+1 (p=1 mod 4, p=2 mod 3), i^2=-1 irreducible mod 2^61-1 (3 mod 4). Inverses and products check out.
- row/cap: `rows` and entries bounded before allocation (S:677-689).

dark-3pc-core
- net.rs pair_seeds: commit-then-reveal with XOR+hash, symmetric labels; ok.
- net/tcp.rs: signatures over transcript hash, hybrid KEM+X25519 KDF with transcript, key confirmation M4, AEAD sequence nonce with header AAD, incremental body read; sound. (Setup stalls on one slow unauthenticated connection until setup_timeout; sequential accept is a DoS surface only.)
- rep.rs / rep_r.rs: nine cross terms covered once, zero-shares telescope, Freivalds uses authenticated operands and a post-commitment coin.
- par.rs: pool lifetime argument holds (job waits for running==0 before return/unwind).
- ops.rs: client preconditions only; no protocol.
- dealerfree.rs, dfgates.rs: mask rejection (top 7 bits all ones) gives uniform [0,p-1); rejection bit opened MAC-checked.
- pcgcorr.rs 1-520: sacrifice coin is a hash of fresh OS contributions after shares are bound (release ordering); a last-mover can grind its contribution but that costs ~2^61 hashes inside the link timeout.

## Not read / only partly read
- D:660-800 (test-only SmudgingFreeCustodianCluster), D:2020-2080 (fault-injection tamper parsing), D:3593-4691 (tests).
- mpc/ring.rs (only 27-230), mpc/ringmpc.rs (56-256), mpc/vgates.rs (740-920), mpc/pcgcorr.rs (1-520), and fully unread: mpc/gemm_m61.rs, mpc/modconv.rs, mpc/rnsgates.rs, mpc/rnsspline.rs, mpc/rss.rs, net/tcp/tests.rs. dark_nonlin rns_trunc/output_public/crt_centered, coheld5 key_share, settle_q5_lift are outside the lane and were assumed correct.
- Files in the working tree may be mid-edit by other agents; nothing looked half-written.
