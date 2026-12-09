# DRG Protocol Index

A registry of every wire magic, account discriminator, signature context and hash-domain label in this repository, with the exact bytes, sizes, primitives, producers, consumers, formal coverage and status of each.

**Basis.** Every cell was taken from source code (Rust, C++, GLSL, Lean) at the file and line cited, read on 2026-12-08 against the working tree. Nothing was compiled or executed for this document. Where documentation or a comment disagrees with code, the code is recorded and the disagreement is noted. A `?` marks a cell that could not be determined and says what was checked. Line numbers drift; the function names next to them do not.

## How to read the tables

| Column | Meaning |
|---|---|
| Tag | Exact ASCII bytes, their length, and where they sit (wire magic at offset 0, account discriminator, prefix of a hash input, signature context string) |
| Kind | wire frame, on-chain account, instruction, hash domain, KDF label, file format, journal |
| Size & layout | Total bytes or a formula, then the ordered fields with widths. Integers are little-endian unless stated |
| Hash | The primitive as called in code |
| Auth | What authenticates the object |
| PQ status | `PQ (pure hash)`: security rests on hash preimage or collision resistance only. `PQ (ML-DSA-44)`. `PQ-hybrid (ML-KEM-768 + X)`: key agreement that stays confidential if either part holds. `CLASSICAL ONLY (alg)`: an adversary who can forge or break `alg` defeats the object's stated guarantee. `symmetric only`. `unauthenticated` |
| Producer -> Consumer | The functions that encode or sign it and that decode or verify it. `no consumer` and `no producer` are findings |
| Lean | `[Mechanized] file:name` only when a Lean file models this object and the statement was read; otherwise `[Unmodeled]` |
| Status | `Canonical`; `Duplicated/Fragmented` (the twin is named); `Legacy/Retire` (what replaced it, and whether live code still refers to it) |

Each layer then gives a domain-separation map (the exact preimage of every hash and signature domain and which of program, cluster, epoch, session and role it binds), a cross-crate call graph, a list of collisions and dead weight, and findings with evidence.

## Layers

1. Payment, Tabs and Pool
2. Onion and Transport
3. Verifiable Inference and Dispute Courts
4. Identity, Custody and Passkey
5. Spine, Object Host and Proofs
6. Fountain, Dead-Drop and Storage

## Cross-layer summary

### Versions that coexist, and names with no code

| Tag or pair | What the code says | Layer |
|---|---|---|
| `DRGSKT03` / `DRGSKT04` | Different containers, not successive versions. `03` is retired: no production producer or consumer remains, and its decoder/builder are confined to test fixtures. `04` is the indexed direct/packed cache loaded by `query --dsketch` and packed `bonsai-infer --dsketch` / `--dsketch-cache`. No parser accepts the other's bytes | 3, 6 |
| `DRGSNAP1` / `DRGSNAP2` | Not successive versions. `DRGSNAP1` is the only snapshot codec. `DRGSNAP2` names a latch-and-quorum protocol with verifiers and no in-tree producer | 4 |
| `DRGCHN/SRCPT/v1` / `v2` | Both live and accepted by `OPEN_BOND_DISPUTE` and `INSTANT_SCAN_COLUMN_SLASH`. `v1` (232 B) checks the worker Ed25519 signature plus an accepted ML-DSA-44 job; `v2` (289 B) recomputes the worker digest, checks its Ed448 key and ML-DSA-44 key hash against `OperatorNodeIdentity`, and consumes an accepted job over that digest without a worker Ed25519 signature. Dispute flag `0x10` selects v2 and appends the identity account | 3 |
| `DRGDEL02` | Two unrelated layouts under one magic, selected by a version byte (`2` pinned, `4` pool). `3` is refused by every decoder although comments still say "v3" | 4 |
| `DRGDEL01`, `DRGCHN01`, `DRGPVLT2`, `DRGHOR01` | No decoder exists. They survive in Lean, README text or stale comments. `DRGPVLT4` and `DRGHOR03` are the live forms | 1, 2, 4 |
| `DRGWKR01`, `DRGDISP1`, `DRGCSL01`, `DRGFBA02` | No code. Documentation, a script, or Lean prose only | 3, 5, 6 |
| `DRGCONV01`, `DRGCODE1`, `DRGRPAY1` | Protocol-name constants that are never written to a wire and have no consumer | 1, 2 |
| `DRGDRPL1` | Produced, never parsed | 6 |
| `DRGD58P1`, `DRGCCS01` | Encoder only; consumer only | 3 |
| `PZKTLS01` | Retired with no live producer/consumer; current objects are `PWCP0001`, `ZTL3`, `PZKTLS/PROXY/v1`, `PZKTLS/EXCH/v1` and `PZKTLS/SESSION/v1` | 5 |
| `DRGTAB/BUSHEL/v1`, `DRGDEL02/DOM/IDLEAF/v1`, `DRGDEL02/NK-POOL/v1` | Defined; used by tests only or not at all | 1, 4 |

### Objects that collide in role

| Role | Competing constructions | Layer |
|---|---|---|
| Tab escrow state machine | Solana `DRGTAB01`; credential-layer `DESC0001`; object-host `TabState` with a PayWord anchor; custody policy ledger; worker-node tab account. They share the `DTABPW01` step and the 108 B frame and nothing else | 1, 4, 5 |
| "Tick" | PayWord payment unit; conveyor clock slot; stamp slot allowance; cumulative amount in the object-host settle call | 1, 2, 5 |
| Paying a relay | `DRGRPAY1` metering (no settlement); `DRGSTMP2` passes (no payment in or out); neither is wired into the running conveyor | 1, 2 |
| Settlement voucher | `DVCH0001` (108 B) on the object host and credential layer; a 36 B argument block on Solana | 1 |
| Worker receipt | `DRGCHN/SRCPT/v1`, `DRGCHN/SRCPT/v2`, `DRGPACK/RCPT/v1`, `DPW/RECEIPT/v1` | 3 |
| Computational-fault witness | `DRGCFLT1`: one magic, three courts over two fields; canonical `#![no_std]` domains and layouts shared from `dreggference-wire` by all three producers | 3, 6 |
| Wire magic that is also a signature context | `DRGNET01`, `DRGNODE1`, `DRGNDID1`, `DRGHOR03`, `DRGSLSH1` | 2, 3, 4 |

### Deployment binding

Closed 2026-12-08 for the object host (Layer 5): `BushelHost` carries a 32 B `host_id`, set to the spine `chain_id` by `LayerlessSpineHost::new` and so by the daemon, whose genesis refuses the zero id. Every tag the host checks is over `host_bound_message(host_id, message)` (domain `bushel.host.bind.v1`), and the tab chain domain `DRGTAB/BUSHEL/v2` hashes `host_id`. `BushelHost::new` now selects the deterministic, still domain-bound `DEFAULT_LOCAL_HOST_ID`; only an explicit `with_host_id(UNBOUND_HOST_ID)` takes tags on bare messages. A `SignedCall` accepted by one host is refused as `BadCallTag` by another.

Closed for deployment-selecting receipt, fraud and passkey verifiers (Layers 3 and 4). Legacy `v1`/`v2` objects remain decodable and are not silently re-versioned; the bound forms below are additional, explicitly selected verification paths. The program id and genesis are supplied by the verifier, never trusted from the signature payload.

| Object | Exact deployment-bound preimage / carriage | Verification |
|---|---|---|
| `DRGCHN/QAUTH/v2` | `tag ‖ program_id ‖ cluster_genesis ‖ tab ‖ seq ‖ query_root ‖ ksk_root ‖ min_slot ‖ fee` (199 B) | `qauth_message_in`; the on-chain bound dispute checks the same message in the Ed25519 precompile |
| `DRGCHN/SRCPT/v3` / `v4` | `tag ‖ program_id ‖ cluster_genesis ‖ receipt_body`; `v3` is the 232 B Ed25519-worker body, `v4` the 289 B Ed448-worker body | `StreamReceipt::digest_in` / `WorkerStreamReceiptBody::digest_in`; bound worker Ed448 receipts also sign `DRGCHN/SATTS/v2` and its ML-DSA-44 attestation over the same domain |
| `DRGCHN/SATTS/v2` / `DRGCHN/FSTMT/v2` | `tag ‖ program_id ‖ cluster_genesis ‖ digest` (111 B) | `PqAttestation::verify_in` and `verify_fraud_statement_in`; `ReceiptPqKey` has matching bound signing methods |
| `DRGSLSH2` | Ed448 context `DRGSLSH2` over `program_id ‖ cluster_genesis ‖ DRGSLSH1_statement` (185 B); the canonical statement itself stays 121 B | `FraudStatement::sign_in`, `verify_signed_statement_in`, bound equivocation and cursor APIs. A bound fraud instruction is `opcode ‖ genesis ‖ legacy_body`; `Ed448Job` persists the genesis for the second cursor and `FSTMT/v2` digest checking |
| `DRGCHN/PASSKEY-DELEGATE/v3` | `tag ‖ program_id ‖ cluster_genesis ‖ pk_chan ‖ epoch ‖ channel_id ‖ spend_cap ‖ expiry_epoch` (178 B before SHA-256). This challenge tag is distinct from the `DRGDEL02` bundle version bytes `2` and `4` | `DelegationDeployment` with `statement_in`, `verify_in` and `prove_in` on pinned and pool bundles. The live `AnonPoolLedger` uses its worker's `(program_id, cluster_genesis)` for both the ZK statement and the conjunctive Baggy leg |

`OPEN_BOND_DISPUTE` flag `0x20` adds a nonzero genesis immediately after the flags, and the same bound decoder is accepted by instant scan slashing. Legacy dispute bodies remain accepted under their original domains. `WorkerEd448Signer::open_persistent_in` uses the `DRGWSG02` journal header, which also binds program id and genesis so recovered cached signatures cannot cross deployments.

Closed for `StreamReinsPIRe` CRS preprocessing amortization: `derive_epoch_stream_crs(base_crs, cluster_genesis, crs_epoch)` returns `base_crs` exactly only for epoch `0` with zero genesis; every other pair uses domain `stream-reinspire/crs-epoch/v1` under TurboSHAKE256. `dreggference-node serve --cluster-genesis <32-byte-hex> --crs-epoch <u64>` derives the worker CRS (a nonzero epoch requires a nonzero genesis). `StreamParamsWire` carries `cluster_genesis_hex` and `crs_epoch`; `to_layer_and_mask_from_weight_at_epoch` refuses foreign metadata and independently derives the expected public `A` matrices, while direct, packed and dispute `H'_W` paths use the same rotated seed. Unit tests refute equal matrices across epochs and cross-genesis proof/wire acceptance.

Legacy findings below describe the original unbound objects and remain useful for compatibility analysis. They do not apply to the bound verification paths in this table.

### Where a classical primitive is the only protection

| Layer | Classical-only links |
|---|---|
| 1 | Zero-cost session binds (Ed25519); the C++ worker's tab-open attestation (Ed448); refunds (the settlement chain's own Ed25519 addresses) |
| 2 | The legacy `NodeDescriptor` / `EpochDirectory` path authenticates relay KEM keys by Ed448 alone; raw-key `connect` / `build_pq_setup` helpers perform no authentication. Closed for descriptor-based setup: `DRGRDSC1` requires fresh conjunctive Ed448 and ML-DSA-44 signatures before any hybrid KEM encapsulation. Key agreement itself is hybrid everywhere |
| 3 | Query authorisations, the standalone column-court statement, sketch bundles, the Ed448-only receipt, and every transaction signer of a court move. The two slashing paths that move a bond require a pinned ML-DSA-44 signature in addition |
| 4 | Every installed custody policy at rest (Ed25519, signer named inside the signed bytes); snapshot quorum attestations (Ed25519); operator fraud statements (Ed448). Passkey enrolment at custody additionally requires a hash-based signature |
| 5 | None for proofs (hash-based). Closed 2026-12-08: upgrade-floor certificates and the bare `ZkLeanCircuit` / `ZkHolCircuit` `prove` / `verify` are at `Standard128`, and `BushelHost` refuses a co-receipt, batch, class turn or off-spine step proof that names another profile than its own (`Standard128` unless built otherwise; the spine's profile under `LayerlessSpineHost`) |
| 6 | Committee `SignedContribution` / `SignedRoot` / `SignedAccusation` and the erasure receipt (Ed448). Closed for M31 droplet responses, Freivalds commitments and M61 SCRAPE commitments: each carries a conjunctive `DRGMLJF1` ML-DSA-44 attestation verified off-chain and staged for on-chain slashing |

### Hand-maintained duplicates of one encoding

PayWord step and tick frame (Rust, C++); pool spend nonce (two crates); pool hash-based-leg domain (two crates); `digest50` framing (three copies); object-host call and operation encodings (wire form and tag form of the same structs); receipt, authorisation and Merkle encoders (Rust, C++; compared, no mismatch found); the node-identity account (Rust and a JavaScript offset reader). `DRGCFLT1` was removed from this list on 2026-12-08: its producers call the canonical wire builders. Details in each layer's call graph.

## Quick index of scanned tags

170 distinct tag strings were found by pattern search. "Count" is occurrences across the tree, including documentation and tests. The file shown is the source file with the most occurrences. Tags built at run time by concatenation, and families outside the `DRG` prefix (`QSAG.TAB.*`, `DTAB0002`, `bushel.*`, `ZKFC`, `SLZ2`, `DPW/*` and others), are not in this list; they are in the layer tables.

| Tag | Layer | Count | Main source file | Note |
|---|---|---|---|---|
| `DPWT` | 3, 5 | 78 | `hfhss/crates/dark-pouw/src/pouw_receipt.rs` |  |
| `DRGBDC01` | 3 | 8 | `dreggference/crates/dreggference-col-dispute/src/lib.rs` |  |
| `DRGBIN01` | 2, 3 | 105 | `dreggference/crates/dreggference-node/src/bonsai_engine.rs` |  |
| `DRGBLND1` | 2 | 5 | `onion/crates/dregg-onion/src/blind_stream.rs` |  |
| `DRGBLNE1` | 2 | 1 | `onion/crates/dregg-onion/src/blind_stream.rs` |  |
| `DRGBLT2` | 4, 5 | 26 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGBRTH1` | 6 | 19 | `hfhss/crates/bonsai-lora/src/lib.rs` |  |
| `DRGBRTH1/BANK` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/raa.rs` |  |
| `DRGBRTH1/E` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/spray.rs` |  |
| `DRGBRTH1/LT` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/spray.rs` |  |
| `DRGBRTH1/PC/WITNESS` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/positive_cryptanalysis.rs` |  |
| `DRGBRTH1/PROBE` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/spray.rs` |  |
| `DRGBRTH1/R` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/spray.rs` |  |
| `DRGBRTH1/RAA` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/raa.rs` |  |
| `DRGCCS01` | 3 | 3 | `dreggference/crates/dreggference-col-dispute/src/lib.rs` |  |
| `DRGCFLT1` | 3, 6 | 27 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M31/COMMIT_HDR/v1` | 6 | 3 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M31/GAMMA/v1` | 3, 6 | 3 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M31/PAYLOAD/v1` | 6 | 8 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M31/STRIP_VALUES/v1` | 6 | 3 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M61` | 3, 6 | 2 | `hfhss/crates/share-fountain/src/roster.rs` |  |
| `DRGCFLT1/M61/PAYLOAD/v1` | 6 | 11 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M61/SHARE_FLAT/v1` | 6 | 3 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M61/SHARE_LEAF/v1` | 3, 6 | 2 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCFLT1/M61/SHARE_NODE/v1` | 6 | 2 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGCHN` | 3, 4 | 2 | `dreggference/crates/dreggference-wire/src/receipt.rs` |  |
| `DRGCHN/CHANWRAP-AAD/v1` | 4 | 2 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/CHANWRAP/v1` | 4 | 3 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/CUSTODY-ROOT/v1` | 4 | 3 | `keygate/crates/keygate-solana-policy/src/passkey.rs` |  |
| `DRGCHN/FSTMT/v1` | 3 | 5 | `dreggference/crates/dreggference-wire/src/pq_receipt.rs` |  |
| `DRGCHN/KV-INDEX/v1` | 4 | 3 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/KV-PREFIX/v1` | 4 | 4 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/PASSKEY-DELEGATE/v2` | 4 | 19 | `panzk/crates/panzk-passkey/src/delegation.rs` |  |
| `DRGCHN/PRF-SALT/v1` | 4 | 1 | `panzk/docs/studio.js` | prose only (docs, scripts or comments) |
| `DRGCHN/QAUTH/v1` | 3 | 14 | `dreggference/crates/dreggference-node/src/bonsai_engine.rs` |  |
| `DRGCHN/ROOT-PQ-LEG/v1` | 4 | 4 | `keygate/crates/keygate-solana-policy/src/passkey.rs` |  |
| `DRGCHN/SATTS/v1` | 3 | 14 | `dreggference/crates/dreggference-node/src/worker_ed448.rs` |  |
| `DRGCHN/SNAP-LATCH-KEY/v1` | 4 | 3 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/SNAP-LATCH/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/SNAPSHOT-AAD/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN/SRCPT/v1` | 3 | 10 | `dreggference/crates/dreggference-node/src/bonsai_engine.rs` |  |
| `DRGCHN/SRCPT/v2` | 3 | 7 | `dreggference/crates/dreggference-node/src/worker_ed448.rs` |  |
| `DRGCHN/VAULT/v1` | 4 | 3 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGCHN01` | 4 | 7 | `dreggference/README.md` | prose only (docs, scripts or comments) |
| `DRGCODE1` | 2 | 13 | `onion/crates/dregg-onion/src/coded.rs` |  |
| `DRGCODE1/HEADER_PROTECTION` | 2 | 1 | `onion/crates/dregg-onion/src/coded.rs` |  |
| `DRGCODE1/SHARD_KEY` | 2 | 1 | `onion/crates/dregg-onion/src/coded.rs` |  |
| `DRGCODE1/STRIPE_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/coded.rs` |  |
| `DRGCONF5` | 3 | 9 | `dreggference/crates/dreggference-wire/src/protocol.rs` |  |
| `DRGCONV01` | 2 | 9 | `onion/crates/dregg-onion/src/conveyor.rs` |  |
| `DRGCSL01` | 3, 6 | 2 | `panzk/docs/studio.js` | prose only (docs, scripts or comments) |
| `DRGD5801` | 3 | 1 | `hfhss/crates/hfhss-wire/src/col_dispute.rs` |  |
| `DRGD58CL` | 3 | 12 | `dreggference/crates/dreggference-node/src/stream_dispute.rs` |  |
| `DRGD58OP1` | 3 | 36 | `dreggference/crates/dreggference-node/src/stream_dispute.rs` |  |
| `DRGD58P1` | 3 | 1 | `dreggference/crates/dreggference-node/src/stream_dispute.rs` |  |
| `DRGDEL/KEY-COMMIT` | 4 | 8 | `panzk/crates/panzk-passkey/src/delegation.rs` |  |
| `DRGDEL01` | 4 | 3 | `panzk/lean/PanZk/Passkey/Delegation.lean` | Lean only |
| `DRGDEL02` | 1, 4 | 130 | `panzk/crates/panzk-passkey/src/delegation.rs` |  |
| `DRGDEL02/DOM/CHANYM/v1` | 4 | 1 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/DOM/IDLEAF/v1` | 4 | 1 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/DOM/NULLIF/v1` | 4 | 1 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/DOM/PKHASH/v1` | 4 | 1 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/DOM/PQBIND/v1` | 4 | 2 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/NK-POOL/v1` | 4 | 2 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/NK/v1` | 4 | 2 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/REDELEGATE/v1` | 1, 4 | 4 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDEL02/SPEND-TICKET/v1` | 1, 4 | 4 | `panzk/crates/panzk-passkey/src/statement.rs` |  |
| `DRGDISP1` | 3 | 1 | `panzk/docs/studio.js` | prose only (docs, scripts or comments) |
| `DRGDRPL1` | 6 | 1 | `dragons-breath/crates/dragons-breath-core/src/column_fountain.rs` |  |
| `DRGED448SLASH/C` | 3 | 1 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGED448SLASH/E` | 3 | 1 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGEDJB1` | 3 | 4 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGENV01` | 2, 4 | 2 | `identity/crates/dregg-id/src/slash.rs` |  |
| `DRGERAS1` | 6 | 10 | `hfhss/crates/hfhss-wire/src/erasure.rs` |  |
| `DRGFBA02` | 3, 5 | 3 | none (the Lean model `ShieldedFbaSound.lean` was removed 2026-12-08 with the classical-curve code it described) | Retired |
| `DRGHOR01` | 2, 6 | 2 | `dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs` |  |
| `DRGHOR03` | 1, 2, 6 | 20 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/BMAC` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/FS` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/FS_PREAUTH/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/FS_PREAUTH_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/FS_WIRE_AAD/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/FS_WIRE_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/HOP_BWD_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/HOP_FWD_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/RELAY_PAY_SESSION/v1` | 1, 2 | 2 | `onion/crates/dregg-onion/src/relay_pay.rs` |  |
| `DRGHOR03/RELAY_PK` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/RELAY_PQ_ROOT` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/REPLY` | 2 | 3 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/SETUP` | 2 | 3 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/SETUP_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/SURBE2E` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/SURB_E2E_NONCE` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/TICK_TOKEN` | 1, 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/WORKER_E2E_FWD/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/WORKER_E2E_FWD_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/WORKER_SEALED_AAD/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/WORKER_SEALED_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGHOR03/WORKER_SESSION_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/hornet.rs` |  |
| `DRGMAN/LEAF/v1` | 3, 5, 6 | 1 | `dreggference/crates/dreggference-wire/src/receipt.rs` |  |
| `DRGMAN/NODE/v1` | 3, 5, 6 | 1 | `dreggference/crates/dreggference-wire/src/receipt.rs` |  |
| `DRGMLJB1` | 3 | 1 | `dreggference/crates/dreggference-wire/src/pq_receipt.rs` |  |
| `DRGMLJF1` | 3 | 1 | `dreggference/crates/dreggference-wire/src/pq_receipt.rs` |  |
| `DRGMODL2` | 3 | 12 | `dreggference/crates/dreggference-wire/src/protocol.rs` |  |
| `DRGNDID1` | 2, 3 | 6 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGNDID1/POP` | 2, 3 | 2 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGNDID1/POPJOB` | 2, 3 | 2 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGNDID1/ROT` | 2, 3 | 2 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGNDID1/ROTJOB` | 2, 3 | 2 | `dreggference/crates/dreggference-wire/src/ed448_slash.rs` |  |
| `DRGNET01` | 2, 6 | 67 | `dragons-breath/crates/dragons-breath-condenser/src/net_pool.rs` |  |
| `DRGNET01/CLI` | 2 | 1 | `identity/crates/dregg-id/src/transport.rs` |  |
| `DRGNET01/HS` | 2 | 1 | `identity/crates/dregg-id/src/transport.rs` |  |
| `DRGNET01/KEYS` | 2 | 1 | `identity/crates/dregg-id/src/transport.rs` |  |
| `DRGNODE1` | 2 | 6 | `identity/crates/dregg-id/src/node.rs` |  |
| `DRGOPBD4` | 3 | 7 | `dreggference/crates/dreggference-wire/src/protocol.rs` |  |
| `DRGOPSL1` | 3 | 4 | `dreggference/crates/dreggference-wire/src/receipt.rs` |  |
| `DRGPACK/RCPT/v1` | 3 | 1 | `dreggference/crates/dreggference-node/src/http_node.rs` |  |
| `DRGPNFA2` | 4 | 5 | `keygate/crates/keygate-broker/src/channel_vault.rs` |  |
| `DRGPNFS2` | 4 | 7 | `keygate/crates/keygate-broker/src/channel_vault.rs` |  |
| `DRGPNUL1` | 1 | 3 | `dreggference/crates/dreggference-wire/src/anon_pool.rs` |  |
| `DRGPOOL/ANON-PQ-LEG/v1` | 1, 4 | 5 | `dreggference/crates/dreggference-node/src/channel.rs` |  |
| `DRGPOOL2` | 1, 3, 4, 5 | 60 | `keygate/crates/keygate-solana-policy/src/passkey.rs` |  |
| `DRGPOOL2/ZK_SPEND/v1` | 1 | 1 | `dreggference/crates/dreggference-wire/src/anon_pool.rs` |  |
| `DRGPVLT2` | 1, 4 | 1 | `dreggference/crates/dreggference-sdk/src/lib.rs` |  |
| `DRGPVLT4` | 1, 4 | 9 | `dreggference/crates/dreggference-wire/src/anon_pool.rs` |  |
| `DRGRPAY1` | 1 | 4 | `onion/crates/dregg-onion/src/relay_pay.rs` |  |
| `DRGSESS/BIND/v1` | 1, 3 | 1 | `dreggference/crates/dreggference-node/src/binwire.rs` |  |
| `DRGSFRC1` | 2, 6 | 1 | `hfhss/crates/share-fountain/src/cluster.rs` |  |
| `DRGSKT03` | 3, 6 | 23 | `dreggference/crates/dreggference-node/src/inference.rs` |  |
| `DRGSKT03/SIGN/v1` | 3, 6 | 1 | `dreggference/crates/dreggference-node/src/inference.rs` |  |
| `DRGSKT04` | 3, 6 | 15 | `dreggference/crates/dreggference-node/src/dsketch.rs` |  |
| `DRGSLSH1` | 2, 3, 4, 6 | 44 | `dragons-breath/crates/dragons-breath-core/src/column_fountain.rs` |  |
| `DRGSNAP1` | 4 | 70 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2` | 4, 5 | 24 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/BELT-WAL-AAD/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/BELT-WAL-KEY/v1` | 4, 5 | 2 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/BELT-WAL-NONCE/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/COMMIT-CHAL/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/COMMIT/v1` | 4 | 7 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/DIG/v1` | 4 | 2 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/FLOOR-CHAL/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/FLOOR/v1` | 4 | 7 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/NONCE-SEED/v1` | 4 | 1 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSNAP2/NONCE/v1` | 4 | 3 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGSPNJ1` | 5 | 3 | `panzk/crates/panzk-zkvm/src/spined.rs` |  |
| `DRGSTMP2` | 1, 2 | 42 | `dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs` |  |
| `DRGSTMP2/BATCH_ROOT/v1` | 1, 2 | 2 | `onion/crates/dregg-onion/src/stamps.rs` |  |
| `DRGSTMP2/LEAF/v1` | 1 | 3 | `onion/crates/dregg-onion/src/stamps.rs` |  |
| `DRGSTMP2/MLDSA44/v1` | 1, 2 | 1 | `onion/crates/dregg-onion/src/stamps.rs` |  |
| `DRGSTMP2/NODE/v1` | 1, 2 | 2 | `onion/crates/dregg-onion/src/stamps.rs` |  |
| `DRGSTMP2/NULLIF/v1` | 1, 2 | 3 | `onion/crates/dregg-onion/src/stamps.rs` |  |
| `DRGSTMP2/ZK/v1` | 1, 2 | 1 | `onion/crates/dregg-onion/src/stamps.rs` |  |
| `DRGSTRM1` | 2 | 14 | `onion/crates/dregg-onion/src/coded/stream.rs` |  |
| `DRGSTRM1/STREAM_MAC_KEY/v1` | 2 | 1 | `onion/crates/dregg-onion/src/coded/stream.rs` |  |
| `DRGSURB1` | 2 | 2 | `onion/crates/dregg-onion/src/coded.rs` |  |
| `DRGTAB/BUSHEL/v1` | 1, 5 | 1 | `panzk/crates/panzk-zkvm/src/bushel_host.rs` |  |
| `DRGTAB/CHAIN/v1` | 1, 5 | 13 | `panzk/crates/panzk-zkvm/src/bushel_host.rs` |  |
| `DRGTAB/PAYSEED/v1` | 1, 4 | 6 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGTAB/POOLID/v1` | 1 | 3 | `dreggference/crates/dreggference-wire/src/tab_escrow.rs` |  |
| `DRGTAB/POOLNONCE/v1` | 1 | 4 | `panzk/crates/panzk-passkey/src/delegation.rs` |  |
| `DRGTAB01` | 1, 3 | 267 | `panzk/crates/panzk-passkey-wasm/src/chan.rs` |  |
| `DRGWKR01` | 3, 6 | 1 | `dragons-breath/README.md` | prose only (docs, scripts or comments) |
| `DRGWSG01` | 3, 6 | 2 | `dreggference/crates/dreggference-node/src/worker_ed448.rs` |  |
| `DRGWSG01/rec` | 3, 6 | 1 | `dreggference/crates/dreggference-node/src/worker_ed448.rs` |  |
| `DTABPW01` | 1, 5 | 15 | `identity/crates/dregg-tab/src/lib.rs` |  |
| `DTIK0001` | 1, 2, 3, 4 | 113 | `keygate/crates/keygate-broker/src/channel_vault.rs` |  |
| `DVCH0001` | 1, 3, 4, 5 | 79 | `panzk/crates/panzk-zkvm/src/bushel_host.rs` |  |
| `PWCP0001` | 5 | 1 | `panzk/crates/panzk-zktls/src/lib.rs` |  |
| `PZKTLS01` | 5 | 3 | `panzk/crates/panzk-zktls/src/lib.rs` |  |
| `SLBC` | 5 | 155 | `panzk/crates/panzk-zkvm/src/residual_membrane.rs` |  |
| `SLBZ` | 5 | 90 | `dsig-v2/crates/dsig-compress/src/labinius71.rs` |  |

---

## Layer 1: Payment, Tabs and Pool

Sizes are exact and come from the encoders cited. "LE" means little-endian. All paths are repo-relative.

### 1.1 Tick, voucher and escrow

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DTABPW01` (8 B, first bytes of every hash input) | hash domain (PayWord step) | 104 B input: `tag 8 ‖ tab_id 32 ‖ chain_id 32 ‖ x 32`; 32 B output. `pay_root = H^max_ticks(pay_seed)`, tick `k` reveals `H^(max_ticks-k)(pay_seed)` | Keccak-256, legacy `0x01..0x80` pad, one rate block (bit-identical to `sol_keccak256`) | preimage knowledge only | PQ (pure hash) | `payword_iterate`, `payword_input` in `identity/crates/dregg-tab/src/lib.rs:298,355` -> `TabTickVerifier::verify_tick` (same file `:646`), `TabEscrow::claim` (`dreggference/crates/dreggference-wire/src/tab_escrow.rs:543`), `payword_keccak` SBF syscall (`dreggference/crates/dreggference-program/src/pq_tab.rs:56`), C++ `tab_tick_verifier` (`dark-pouw/stream-reinspire.cpp:2207`), `apply_payword_voucher_inner` (`panzk/crates/panzk-zkvm/src/bushel_host.rs:2330`) | [Unmodeled] (the hash chain itself; the Bushel tab model treats a verified voucher as an authorised `Settle`) | Canonical |
| `DTIK0001` (8 B wire magic at offset 0) | wire frame (payment tick, payer -> payee) | 108 B: `magic 8 ‖ tab_id 32 ‖ allowance_id 32 ‖ tick u32 LE ‖ preimage 32` | none in the frame; verified with `DTABPW01` | hash-chain preimage; `allowance_id` is routing metadata and is NOT hashed | PQ (pure hash) | `TabTickFrame::to_wire_bytes` (`dregg-tab/src/lib.rs:452`), keygate broker `TabTickReleased` -> node `verify_tab_tick_wire` (`dreggference/crates/dreggference-node/src/http_node.rs:2059`), `SessionProof::Tick` (`binwire.rs:231`), relay `RelayBandwidthGate::apply_tick` (`onion/crates/dregg-onion/src/relay_pay.rs`), C++ `verify_wire_tick` (`dark-pouw/stream-reinspire.cpp:2280`), credential layer `AllowancePayeeVerifier` (`qsag/crates/qsag-cred/src/tab.rs:2065`) | [Unmodeled] | Canonical |
| `DVCH0001` (8 B wire magic at offset 0) | wire frame (settlement voucher, payee -> settlement layer) | 108 B, byte-identical to `DTIK0001` except the magic | none in the frame | hash-chain preimage; bearer: whoever holds it can submit it, the payout destination is fixed by the settlement account | PQ (pure hash) | `TabTickVerifier::current_voucher` (`dregg-tab/src/lib.rs:688`) -> `TabTickVoucher::verify_against_root` (`:513`, stateless, no step cap), `BushelHost::settle_payword_voucher` (`bushel_host.rs:2305`), `TabEscrowState::settle_payee_voucher` (`qsag-cred/src/tab.rs:3207`). The Solana claim does NOT carry this frame: it carries the 36 B `ClaimPqTabArgs` | [Unmodeled] | Canonical, but see finding P-17 (the on-chain claim uses a different 36 B encoding) |
| `DRGTAB01` (8 B account discriminator at offset 0) | on-chain account (Solana escrow), PDA `["pqtab", payer, nonce]` | 416 B: `disc 8 ‖ payer 32 ‖ nonce 32 ‖ worker 32 ‖ worker_ed448_id 32 ‖ payer_pq_root 32 ‖ allowance_id 32 ‖ chain_id 32 ‖ pay_root 32 ‖ last_preimage 32 ‖ settled_tick u32 ‖ max_ticks u32 ‖ unit_price u64 ‖ expiry_slot u64 ‖ claim_grace_slots u64 ‖ expiry_initiated_slot u64 ‖ payment_mint 32 ‖ model_id u64 ‖ status u8 ‖ bump u8 ‖ payment_decimals u8 ‖ vault_bump u8 ‖ zero 4 ‖ payword_id 32` (all integers LE) | SHA-256 for `chain_id`, Keccak-256 for claims | open: payer's Solana transaction signature (Ed25519) or, for pool opens, a zero-knowledge spend-proof receipt from the vault's pinned verifier program; claim: hash preimage, permissionless; expiry: permissionless after the windows | Claims are PQ (pure hash). Opening and refunding are CLASSICAL ONLY (Ed25519 transaction signer; pool opens carry no authorizing signature; refund goes to an Ed25519 address) | `pq_tab::open`, `open_anon_pool_tab`, `claim`, `initiate_expiry`, `finalize_expiry` (`dreggference-program/src/pq_tab.rs:159,804,313,449,467`); state machine in `dreggference-wire/src/tab_escrow.rs:383-598`; read by node `register_tab_escrow` (`http_node.rs`) | [Unmodeled] for this account. `panzk/lean/PanZk/Bushel/TabRefinement.lean` and `TabFloorInstance.lean` model the Bushel `TabState`, which has a different lifecycle (payer-initiated `Expire`, `Roll`) | Canonical for Solana; Duplicated/Fragmented against the credential-layer escrow `DESC0001` and the Bushel `TabState` |
| `OPEN_PQ_TAB` (opcode 26) | instruction | 1 + 197 B: `nonce 32 ‖ allowance_id 32 ‖ pay_root 32 ‖ max_ticks u32 ‖ unit_price u64 ‖ expiry_slot u64 ‖ claim_grace_slots u64 ‖ payer_pq_root 32 ‖ worker_ed448_id 32 ‖ model_id u64 ‖ payment_decimals u8` | - | payer signer | CLASSICAL ONLY (Ed25519 signer) | `OpenPqTabArgs::encode` (`tab_escrow.rs:291`) -> `pq_tab::open` | [Unmodeled] | Canonical |
| `CLAIM_PQ_TAB_TICKS` (opcode 27) | instruction | 1 + 36 B: `tick u32 LE ‖ preimage 32`; at most 4,096 steps per claim | Keccak-256 | preimage | PQ (pure hash) | `ClaimPqTabArgs::encode` (`tab_escrow.rs:364`) -> `pq_tab::claim` | [Unmodeled] | Canonical |
| `INITIATE_TAB_EXPIRY` / `FINALIZE_TAB_EXPIRY` (opcodes 28, 29) | instruction | 1 B each, empty body | - | none (slot windows only) | no signature | `pq_tab::initiate_expiry`, `finalize_expiry` | [Unmodeled] | Canonical |
| `DRGUVLT1` / `DRGPCHN1` (8 B account discriminators) | on-chain accounts: dynamic user vault and pay channel | `UserVault::LEN = 192 B`, PDA `["uvault", owner, nonce]`; `PayChannel::LEN = 200 B`, PDA `["pchan", vault, channel_id]`. Monotonic `last_channel_id` / `next_channel_id` prevents reuse of a closed channel's PayWord segment. Opcodes `64..=71` cover vault/channel open, funding, settlement and close | Keccak-256 Merkle PayWord | owner signer for owner actions; settlement permissionless but pays the recorded payee/split | hash-based settlement; Solana owner authorization is classical | `identity/crates/dregg-tab/src/vault.rs` -> `dreggference-wire/src/pay_channel.rs`, `dreggference-program/src/pay_channel.rs` | [Unmodeled] here | Canonical |
| `TabPayerProof` | instruction body for `SETTLE_BOND_SLASH` / `INSTANT_SCAN_COLUMN_SLASH` | `PqTab = payer(32) ‖ nonce(32) ‖ bump(1)` = `65 B`; `PayChannel = owner(32) ‖ vault_nonce(32) ‖ vault_bump(1) ‖ channel_id(32) ‖ channel_bump(1)` = `98 B`; empty body for no finder | Solana PDA derivation | locks the `SLASH_FINDER_BPS = 1_000` share to the owner of `receipt.tab`; `tab == 0` takes the empty body and pays no finder | n/a | `dreggference-wire/src/receipt.rs:610-727` -> `bond_dispute::tab_finder` | [Unmodeled] | Canonical |
| `OPEN_ANON_POOL_TAB` (opcode 19) | instruction | 1 + 325 B: `claim 201 ‖ terms 92 ‖ refund_owner 32`; `terms = pay_root 32 ‖ payer_pq_root 32 ‖ max_ticks u32 ‖ expiry_slot u64 ‖ claim_grace_slots u64 ‖ model_id u64`; 12 accounts, including the proof stage and the vault's pinned verifier program | SHA-256 (nonce, ids), Keccak-256 (statement) | none. The program invokes the pinned verifier's finalize on the stage and requires its 80 B `PQVERF02` receipt to name the vault's pinned spend verifying key and the claim's statement | PQ by construction (hash-based proof system); no key authorizes a spend | `OpenAnonPoolTabArgs::encode_bytes`, `PoolTabSession::ix_open` (`dreggference-sdk/src/pool_tab.rs`) -> `pq_tab::open_anon_pool_tab`, `require_spend_receipt` (`pq_tab.rs`), `check_spend_receipt` (`anon_pool.rs`) | [Unmodeled] | Canonical pinned-program/VK gate |

### 1.2 Tab hash domains

| Tag (exact bytes) | Kind | Preimage (ordered) | Hash | Binds program / cluster / epoch | Producer -> Consumer | Status |
|---|---|---|---|---|---|---|
| `DRGTAB/CHAIN/v1` (15 B) | hash domain: PayWord `chain_id` | `tag ‖ payword_id 32 ‖ allowance_id 32 ‖ payer_pq_root 32 ‖ worker 32 ‖ worker_ed448_id 32` | SHA-256 | program id only through `payword_id` when that is the escrow address; no cluster, no epoch, no model, no mint | `tab_chain_id` (`tab_escrow.rs:177`) -> escrow open, SDK `pool_payword_chain`, keygate `AnonPoolTabIntent::payword_chain` (`keygate/crates/keygate-broker/src/anon_tab.rs:50`), node (`http_node.rs:3371`) | Canonical |
| `DRGTAB/POOLID/v1` (16 B) | hash domain: `payword_id` of a pool-funded escrow | `tag ‖ pool_id 32 ‖ nullifier 32` | SHA-256 | neither program id nor cluster (`pool_id` is a free 32 B value chosen at pool creation) | `pool_payword_id` (`tab_escrow.rs:171`) | Canonical |
| `DRGTAB/POOLNONCE/v1` (19 B) | hash domain: escrow PDA nonce of a pool-funded escrow | `tag ‖ OpenPqTabArgs[32..197] (165 B: every term except the nonce) ‖ refund_owner 32` | SHA-256 | program id through the PDA derivation that consumes it | `pool_tab_nonce` (`tab_escrow.rs:190`) | Canonical |
| `DRGTAB/BUSHEL/v1` (16 B) | hash domain: `chain_id` of a tab settled on the object host | `tag ‖ bushel_id u64 ‖ instance_id u64 ‖ payword_id 32 ‖ allowance_id 32 ‖ payer u64 ‖ worker u64` | SHA-256 | no host or spine identifier; and the host does not check that a pinned `chain_id` equals this value | `bushel_tab_chain_id` (`bushel_host.rs:1018`) -> tests only; `PinPayword` accepts any non-zero `chain_id` (`bushel_host.rs:2213`) | Duplicated/Fragmented (twin of `DRGTAB/CHAIN/v1`, advisory) |
| `DRGTAB/PAYSEED/v1` (17 B) | KDF label: PayWord seed in the browser channel module | `HKDF-SHA256(salt = tab_id, ikm = sk_chan, info = tag ‖ chain_id)` | HKDF-SHA-256 | through `chain_id` | `panzk/crates/panzk-passkey-wasm/src/chan.rs:56,1706` | Canonical (browser); the custody broker derives its seed independently |
| `DRGSESS/BIND/v1` (15 B) | signature domain: binds a staged key-material session to an escrow | `tag ‖ tab 32 ‖ len(session_id) u16 LE ‖ session_id ‖ ksk_root 32`. Wire trailer: `tab 32 ‖ kind u8 ‖ (sig 64 | DTIK0001 frame 108)` = 97 B or 141 B | none (message signed directly) | kind 1: Ed25519 signature of the escrow's `payer` (for pool escrows this is `refund_owner`); kind 2: the escrow's next unpaid tick | kind 1 CLASSICAL ONLY (Ed25519); kind 2 PQ (pure hash) but costs a tick | `SessionBind::sign_payer`, `with_tick` (`dreggference-node/src/binwire.rs:249,264`) -> `admit_session` (`http_node.rs:1298`) | Canonical; no worker id, program id, cluster or expiry in the message |

### 1.3 Anonymous pool

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGPOOL2` (8 B account discriminator) | on-chain account, PDA `["anonpool", pool_id]` | `ANON_POOL_STATE_LEN = 10,006 B`: header (`disc 8 ‖ pool_id 32 ‖ payment_mint 32 ‖ denomination u64 ‖ qsag_vault 32 ‖ qsag_program 32 ‖ depth u8 ‖ bump u8 ‖ next_leaf_index u32 ‖ ...`), depth-20 left-sibling frontier, 224-entry recent-root ring, 64-entry checkpoint-root ring (`pool_off`, `anon_pool.rs`) | BLAKE3 (single-chunk pair compression, bit-identical to `sol_blake3`) for the Merkle tree | deposits: Solana signer or a co-executed `SPEND_ATOMIC_1TX_POOL` instruction from the pool's pinned `qsag_program`; opens: pinned zero-knowledge verifier/VK | tree and QSAG spends are hash-only; direct-signer deposits remain classical | `AnonPoolState::new_boxed`, insert (`anon_pool.rs`) -> `handle_init_anon_pool`, `handle_deposit_anon_pool_leaf`, `verify_qsag_spend_atomic_1tx_ix` (`dreggference-program/src/processor.rs`) | [Unmodeled] | Canonical |
| `DRGPVLT4` (8 B account discriminator) | on-chain account, PDA `["anonpool_vault", pool_id]` | 136 B: `disc 8 ‖ pool_id 32 ‖ liability u64 ‖ total_deposits u64 ‖ total_opens u64 ‖ bump u8 ‖ zero 7 ‖ zk_verifier_program 32 ‖ spend_vk_digest 32` | none | none; the gate is written once at `INIT_ANON_POOL` and has no update instruction | n/a (holds no key) | `PoolVaultState` (`anon_pool.rs`) -> `require_spend_receipt` (`pq_tab.rs`) | [Unmodeled] | Canonical |
| `DRGPNUL1` (8 B account discriminator) | on-chain account, PDA `["poolnull", pool_id, nullifier]` | 152 B: `disc 8 ‖ pool_id 32 ‖ nullifier 32 ‖ chan_nym 32 ‖ channel_pda 32 ‖ spent_slot u64 ‖ bump u8 ‖ zero 7` | none | existence of the account is the spent flag | n/a | `PoolNullifierRecord::pack` (`anon_pool.rs:1727`) <- `finalize_open_anon_pool_tab` (`pq_tab.rs:754`) | [Unmodeled] | Canonical |
| `DRGPOOL2/ZK_SPEND/v1` (20 B) | hash domain (statement binding) | `keccak256(tag 20 ‖ program_id 32 ‖ claim 201)`; the statement's 12 public words are `pool_root`, `nullifier` and this digest as little-endian `u64`s | Keccak-256 | none | n/a (hash) | `PoolOpenClaim::spend_binding` / `spend_statements_root` (`anon_pool.rs`) -> `check_spend_receipt` | [Unmodeled] | Canonical. Binds the settlement program id; not the cluster |
| `DRGPOOL/ANON-PQ-LEG/v1` (22 B) | signature domain (hash-based leg of a pool spend) | `tag ‖ pool_id 32 ‖ pq_key_id 32 ‖ nullifier 32 ‖ action_digest 32` | per the hash-based scheme | hash-based ("Baggy") signature under the key whose identity is committed in the pool leaf | PQ (hash-based), but verified OFF-CHAIN only by the worker, as its own admission check | `anon_pool_pq_leg_message` (`dreggference-node/src/channel.rs:949`), `keygate-solana-policy/src/passkey.rs:81` -> `precheck_open_bundle` (`channel.rs:1692-1704`) | [Unmodeled] | Duplicated/Fragmented: the constant is defined twice (node and custody policy) |
| `DRGDEL02/SPEND-TICKET/v1` (24 B), `DRGDEL02/REDELEGATE/v1` (22 B) | hash domains: per-pool spend nonce and re-delegation nonce | spend: `BLAKE3_keyed(BLAKE3(tag), pool_id ‖ 0^32)`; re-delegate: `BLAKE3_keyed(BLAKE3(tag ‖ pool_id), channel_pda ‖ epoch u64 LE)` | BLAKE3 | n/a | n/a | `spend_ticket_nonce`, `redelegation_ticket_nonce` (`anon_pool.rs:322,343`), duplicated bit-for-bit in `panzk/crates/panzk-passkey/src/statement.rs` | see the Identity layer | Canonical (two hand-kept copies) |
| `PQVAULT2` (8 B magic) | on-chain account magic of the hash-signature treasury that may fund deposits | 360 B account. `qsag-solana-sbf` `SPEND_ATOMIC_1TX_POOL = 6` is exactly `941 B` for Ev80 or `769 B` for Cat1: `op(1) ‖ pool_id(32) ‖ id_leaf(32) ‖ amount u64(8) ‖ signature(868 or 696)` | Keccak-256, including `QSAG.SOL.POOL.SPEND1.v2` over `(pool_id, id_leaf)` | hash-based ring/one-time signature; the pool pins both `qsag_vault` and its owning `qsag_program`, and requires the spend immediately before its deposit instruction | PQ (hash-based) | `qsag/crates/qsag-solana-sbf/src/wire.rs:23-29` and `dreggference-wire/src/anon_pool.rs:151-168,1798-1833` -> `verify_qsag_spend_atomic_1tx_ix` (`processor.rs`) | [Unmodeled] here | Canonical |

### 1.4 Relay metering and stamps

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGRPAY1` (8 B) | protocol identifier only; never written to a wire frame | tick envelope 140 B: `session 32 ‖ DTIK0001 frame 108` | Keccak-256 via `DTABPW01` | hash-chain preimage; session handle is a keyed hash of the hop key | PQ (pure hash) for the tick; nothing checks an escrow | `HopPayer::on_cell_sent` (`onion/crates/dregg-onion/src/relay_pay.rs`) -> `RelayPayTable::apply_envelope`; cells metered in `ConveyorMiddleBatcher::ingest_paid` (`conveyor.rs:1682`) | [Unmodeled] | Fragmented: no carrier delivers the envelope, no caller of `open_session`, and no settlement account a relay could claim from |
| `DRGHOR03/RELAY_PAY_SESSION/v1` | KDF label | `BLAKE3_keyed(k_fwd, tag)` -> 32 B session handle | BLAKE3 | symmetric | symmetric only | `derive_relay_pay_session` (`hornet.rs:2674`) | [Unmodeled] | Canonical |
| `DRGHOR03/TICK_TOKEN` | KDF label: replay-dedup token for one conveyor TIME slot | `BLAKE3_keyed(k_dir, tag ‖ dir u8 ‖ tick_id u64 LE)[..16]` | BLAKE3 | symmetric | symmetric only | `derive_tick_slot_token` (`hornet.rs:2681`) -> `TickDedupSet` | [Unmodeled] | Canonical, but NOT a payment object: "tick" here is a clock slot. Rename recommended |
| `DRGSTMP2` (8 B wire magic) | wire frame: unlinkable relay access stamp | header 2,540 B: `magic 8 ‖ batch_id u64 ‖ root 50 ‖ ML-DSA-44 sig 2,420 ‖ nullifier 50 ‖ proof_len u32`, then the proof; hard cap 448 KiB. Epoch pass adds a 13 B context (`epoch u64 ‖ relay_id u32 ‖ tier u8`) and a length | TurboSHAKE256, 50 B digests | mint: ML-DSA-44 over the batch root; holder: zero-knowledge proof of Merkle membership and nullifier derivation | PQ (ML-DSA-44 + hash-based proof) | `PqStampMint::admit_blinded_leaf`, `batch_membership`, `client_prove_stamp` -> `RelayStampVerifier::verify_and_spend_*` (`onion/crates/dregg-onion/src/stamps.rs:1089,1113,769,1437`) | [Mechanized] `panzk/lean/PanZk/Authmesh/OnionStampSlabEmit.lean` (circuit and nullifier statements; see the Spine layer for the theorem list) | Canonical as an access token. It is not a payment rail: admission takes no payment and a relay has nothing to redeem |
| `DRGSTMP2/LEAF/v1`, `/NULLIF/v1`, `/NODE/v1`, `/BATCH_ROOT/v1`, `/MLDSA44/v1`, `/ZK/v1` | hash / signature / transcript domains | leaf and nullifier: `tag ‖ epoch ‖ (relay_id, tier) ‖ auth_ticks ‖ secret`; batch root message: `tag ‖ epoch u64 ‖ tier u8 ‖ authorized_ticks u32 ‖ batch_id u64 ‖ root 50` | TurboSHAKE256 | as above | PQ | `stamps.rs:104-112,268-310` | as above | Canonical. No mint identity, network or program in any preimage; separation between mints rests on the per-tier public key alone |

### 1.5 Credential-layer tab (host-side, not on a chain)

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DTAB0002`, `DALW0002`, `DECR0002`, `DSUB0002`, `DESC0001` (8 B wire magics) | wire frames: issuer state, signed allowance, payee-signed early close, sub-tab grant, neutral escrow state | variable length (keys and signatures are length-prefixed) | cSHAKE256 with framed inputs | two-level constant-sum Winternitz hypertree (4,096 signatures per 32 B key) or ML-DSA-44 | PQ (hash-based or ML-DSA-44) | `qsag/crates/qsag-cred/src/tab.rs:66-78`; `TabEscrowState::{register_allowance, settle_payee_voucher, settle_cooperative_close, initiate_expiry_reclaim, finalize_expiry_reclaim, slash_equivocation, top_up}` (`:3098-3403`) | [Unmodeled] | Canonical at the credential layer; it is the most general tab state machine in the tree (many payees per escrow by budget interval, cooperative close, top-up, sub-delegation, equivocation slashing) and has no on-chain implementation |
| `QSAG.TAB.*` (19 domains: `ESCROW.ID/v1`, `ALLOWANCE.ID/v2`, `PAYWORD.DOMAIN/v1`, `SUBTAB.ID/v2`, `GRANT.ALLOWANCE/v2`, `GRANT.SUBTAB/v2`, `EARLY_CLOSE.PAYEE/v1`, `EARLY_CLOSE.WORKER/v1`, `ESCROW.REVOKE/v1`, `ESCROW.SUBTAB.RELEASE/v1`, `LEASE.PROGRESS/v1`, `TOOLS/v1`, `CEILING/v1`, `MLDSA44.ID/v1`, `WOTSC.*`) and `DTABWPRF`, `DTABWCHN`, `DTABWGRD`, `DTABWLEF`, `DTABWMRK`, `DTABWPK1` | hash and signature domains | `PAYWORD.DOMAIN/v1`: `tab_id ‖ principal_id ‖ seq u64 ‖ worker_id ‖ payee_id ‖ budget_offset u64 ‖ lease_epoch u64` | cSHAKE256 / Keccak | as above | PQ | `qsag-cred/src/tab.rs:120-150,1402-1525` | [Unmodeled] | Canonical. No settlement-layer identifier in `ESCROW.ID/v1` |

### Domain-separation map (payment layer)

| Domain | Program id | Cluster / genesis | Epoch or slot | Channel / session | Role | Replay that the omission permits |
|---|---|---|---|---|---|---|
| `DTABPW01` step | via `tab_id` only when `tab_id` is a PDA | no | no | yes (`tab_id`, `chain_id`) | no (payer-to-payee and payee-to-chain use the same bytes) | none by itself; inherits whatever `chain_id` omits |
| `DRGTAB/CHAIN/v1` | via escrow address for directly opened escrows; NOT for pool escrows | no | no | yes | worker bound | Same program id on two clusters with the same `(payer, nonce)` yields the same escrow address and chain: ticks revealed on one cluster are valid claims on the other. For pool escrows the binding is `(pool_id, nullifier)`, both replayable across deployments that reuse a `pool_id` |
| `DRGTAB/BUSHEL/v1` | n/a | no host id | no | yes | payer and worker ids (64-bit) | advisory only: the host accepts any `chain_id`, so one chain can be pinned on the object host and on a Solana escrow at once and settled on both |
| `DRGSESS/BIND/v1` | no | no | no expiry, no counter | tab and session name | no worker id | a payer signature for `(tab, session_id, ksk_root)` is valid forever and at any party that registered the same tab |
| `DRGPOOL2/ZK_SPEND/v1` | program id yes, cluster no | no | no | pool, root, nullifier, escrow address, amount | n/a | a proof is valid on another cluster only where the same program id holds the same pool root |
| `DRGPOOL/ANON-PQ-LEG/v1` | no | no | via `action_digest` (epoch inside the delegation challenge) | pool and nullifier | n/a | cross-deployment as above |
| `DRGSTMP2/*` | n/a | no | epoch yes | relay id and tier yes | n/a | two mints that share a key are indistinguishable; nothing else |
| `QSAG.TAB.ESCROW.ID/v1` | n/a | no | open and expiry era | principal key, nonce | n/a | the same terms on two adjudicators share a `tab_id` and therefore every allowance and PayWord domain |

### Cross-crate call graph (payment layer)

```
custody broker (keygate-broker: TabPayRoot, TabTickRelease)
   └─ pay_root, DTIK0001 ──> client (dreggference-sdk pool_tab / node client)
client ── PoolDelegationBundle + hash-based leg + terms ──> worker node (/pool/open_tab)
worker node ── checks the bundle for its own admission; the spend proof is staged and cranked in the pinned verifier program
            ── OPEN_ANON_POOL_TAB (consumes the verified stage by CPI) ──> Solana program (pq_tab)
client ── DRGSESS/BIND trailer + key material ──> worker node (admit_session)
client ── DTIK0001 (OP_PAY_TAB_TICK or inside a query) ──> worker node (TabTickVerifier)
                                                     └──> C++ GPU worker (tab_tick_verifier)
worker node ── CLAIM_PQ_TAB_TICKS (36 B, not DVCH0001) ──> Solana program
object host  <── DVCH0001 (SettlePaywordVoucher) ── any holder
relay        <── 140 B envelope (no carrier exists) ── client
```

Hand-maintained duplicates of the same bytes:

- PayWord step and 108 B frame: Rust (`dregg-tab`) and C++ (`dark-pouw/stream-reinspire.{h,cpp}`), pinned to each other by shared known-answer vectors (`dregg-tab/src/lib.rs:979`, `dark-pouw/test-stream-reinspire.cpp:149`).
- `DRGPOOL/ANON-PQ-LEG/v1`: `dreggference-node/src/channel.rs:945` and `keygate-solana-policy/src/passkey.rs:81`.
- Pool spend nonce: `dreggference-wire/src/anon_pool.rs:322` and `panzk-passkey/src/statement.rs`.
- `chain_id` derivation call: four call sites (wire, SDK, custody client, node) each pass the six fields by hand.

### Collisions, duplicates and dead weight (payment layer)

1. **Five tab state machines.** (a) `DRGTAB01` on Solana: one worker, one model, no cooperative close, no extension, permissionless two-phase expiry. (b) `DESC0001` at the credential layer: many payees by budget interval, cooperative close, top-up, sub-tabs, slashing reserve. (c) Bushel `TabState` plus a PayWord anchor: payer-initiated `Expire`, `Roll` to extend, cumulative amount instead of tick index. (d) the custody `ChannelPolicy` ledger. (e) the worker node's `TabAccount`. They share only the `DTABPW01` step and the 108 B frame.
2. **Three meanings of "tick".** A PayWord payment unit (`DTIK0001`), a conveyor clock slot (`DRGHOR03/TICK_TOKEN`, `tick_id`), and the slot allowance of a stamp (`authorized_ticks`). In the Bushel `TabOp::Settle { tick }` the field is a cumulative amount, a fourth meaning.
3. **Three relay-payment mechanisms, none settled.** `DRGRPAY1` (metered ticks without an escrow), `DRGSTMP2` epoch passes (mint-issued access with no payment in or out), and the conveyor clock token (not a payment at all).
4. **Two voucher encodings.** `DVCH0001` (108 B) for the object host and credential layer; `ClaimPqTabArgs` (36 B) for Solana.
5. **Dead weight.** `DRGPVLT2` (one stale comment). `DRGTAB/BUSHEL/v1` (tests only). `allowance_id` in the 108 B frame (unhashed; for pool escrows it equals the nullifier, for direct escrows it is free).

### Findings

Read from source; nothing was executed. Each is CONFIRMED by reading the cited path end to end unless marked.

1. **Closed 2026-12-08: pool funds move only through pinned proof programs.** The attester roster, its instructions and the `Ed25519SigVerify` check are deleted. An open requires the pinned verifier program's `PQVERF02` receipt for the vault's pinned spend verifying key and the claim's statement; the Lean-emitted `PanZk.Authmesh.PoolSpend.poolSpendCircuit` and `dreggference-wire/src/pool_spend.rs` now implement that gate. QSAG-funded deposits separately require opcode `6` `SPEND_ATOMIC_1TX_POOL` immediately before the deposit, from the exact `qsag_program` pinned in the `10,006 B` pool account.
2. **A pool exit publishes one worker and one model and locks the note to them.** `tab_escrow.rs:135-138,177-192,241-267`; `pq_tab.rs:114-153,684-700`. No second payee, no failover, no relay or directory payee; a stalled worker strands the note until expiry.
3. **`payer_pq_root` is a public per-key identifier with no on-chain function.** It must equal the leaf-committed key identity (`dreggference-node/src/channel.rs:1686-1690`) and is stored in the account (`tab_escrow.rs:391,474`). Tabs funded by one key are linkable unless every deposit uses a fresh key, which nothing enforces.
4. **The worker pays the open and the opener is refunded the rent.** Fee payer is the worker key (`http_node.rs:3346-3366`); the escrow closes to `refund_owner` (`pq_tab.rs:476-492,770`). An opener who never pays recovers the denomination plus the escrow rent (about 3.79M lamports) after about 300 slots, and repeats.
5. **A pool tab is registered and served even when no escrow was created.** `http_node.rs:3296-3407`: the on-chain submission is conditional on the request flag and an RPC URL; `register_tab` is not.
6. **One unpaid answer per tab.** `TAB_CREDIT_QUERIES = 1`, `http_node.rs:117,1112-1136`. With finding 4 this is one free answer per anonymous open.
7. **The payer cannot leave early.** No cooperative close, extension, top-up or partial refund on chain (`tab_escrow.rs:573-597`); the credential-layer escrow and the object host each have some of these.
8. **The refund goes to a classical address in the clear** (`channel.rs:1712`); the remainder reveals the tab's total spend.
9. **Session binds for hash-funded tabs fall back to Ed25519.** `http_node.rs:1314-1330,3389-3393`, `binwire.rs:217-236`. The signing key is the refund address; the message has no worker identity, expiry or counter; the escrow's committed hash-based authority is never used.
10. **On the object host a voucher pays its submitter**, the pinned `chain_id` is unchecked, and escrows are opened unfunded: Layer 5, findings 1, 2 and 4.
11. **The stateless voucher check has no step cap.** `dregg-tab/src/lib.rs:513-530`: up to 2^20 permutations per 108 B input.
12. **Settling a full escrow needs up to 256 claims** of 4,096 steps (`tab_escrow.rs:70`), inside a window that can be as short as about 300 slots.
13. **The C++ worker accepts tab terms from the connection unless an Ed448 attestor is pinned** (`dark-pouw/dark-pouw-worker.cpp:601-650`). Pinned, the only link from GPU work to an escrow is that classical signature.
14. **Relays cannot be paid and stamps are not money.** Layer 2, finding 4; `stamps.rs:1089-1110,1386-1440` (admission takes no payment; spent nullifiers live in process memory and are cleared on epoch rotation).
15. **Self-dealing check is `payer != worker` only** (`pq_tab.rs:192-194`).
16. **Worker tab table is 4,096 fixed entries** (`http_node.rs:103,3249`). SUSPECTED: no eviction of expired tabs was found in the paths read.
17. **`current_slot` in the pool-open request is client-supplied** (`http_node.rs:3240`, `channel.rs:1739`).


---

## Layer 2: Onion and Transport

Scope read end to end (non-test code): `onion/crates/dregg-onion/src/{lib,hornet,blind_stream,coded,coded/stream,conveyor}.rs`,
`identity/crates/dregg-id/src/{transport,node,lib,slash}.rs`, `dreggference/crates/dreggference-node/src/{onion_transport,connections}.rs`,
`dreggference/crates/dreggference-wire/src/ed448_slash.rs` (identity part), `hfhss/crates/share-fountain/src/roster.rs` (tag parts),
plus `onion/crates/dregg-onion/src/relay_pay.rs` only to answer how the transport calls into it.
`dreggference/crates/dreggference-node/src/inference.rs` contains no onion, `DRGSTRM1`, stripe or worker-key code (searched; zero hits),
so the `DRGSTRM1` consumer in that crate is `onion_transport.rs` alone. `connections.rs` defines no tag.

Sizes used below (from code): ML-KEM-768 ciphertext `1088`, encapsulation key `1184`; Decaf448 point `56`; X448 key `56`;
Ed448 public key `57`, signature `114`; Poly1305 tag `16`. All integers little-endian unless stated.

### 1. Tag table

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGHOR03` (8 B ASCII). NOT a wire magic: no frame carries these bytes. Consumed only as the Ed448 context string of the relay onion-key signature and as the textual prefix of the sub-domains in table 2 (`hornet.rs:66`). Object A: **forward packet**. | wire frame | `3672 + cell` B: `tick_id u64 (8)`, `cohort_id u32 (4)`, `iv (12)`, `ahdr (3648 = 3 x 1216)`, `payload (cell)`. Slot `1216` = `FS_wire 1196` + `tau 16` + `flags 4`. `FS_wire 1196` = `preauth 16` + `mlkem_ct 1088` + `AEAD ct 76` + `tag 16`. Inner `FS sealed 76` = `nonce 12` + `ct 48` + `tag 16`; `FS plaintext 48` = `k_dir 32`, `cohort_id 4`, `t_start 4`, `t_end 4`, `next_hop_id 4`. Cell is `4096 / 43008 / 65536 / 524288` B (`hornet.rs:74-98,1240-1248`; `conveyor.rs:78-85`). `flags` is always zero and never interpreted. | BLAKE3 (keyed and plain) for KDF, cookie MAC, IV chain, padding | Per hop: 16 B BLAKE3-keyed pre-screen cookie, then ChaCha20-Poly1305 over `FS_wire` (key from ML-KEM shared secret), then ChaCha20-Poly1305(`SV`) over `FS`, then ChaCha20-Poly1305(`k_fwd`) over rest-of-header plus payload with AAD `dir,tick,cohort,flags` (`hornet.rs:755-800,992-1069`) | PQ-hybrid (ML-KEM-768 + Decaf448) for the hop key set at setup; the per-tick `FS_wire` re-seal is ML-KEM-768 ONLY (no DH term, `hornet.rs:2791-2792`); authenticity of the relay keys it encapsulates to is CLASSICAL ONLY (Ed448), see F2 | `ClientCircuit::build_forward` `hornet.rs:1980-2081`, `ForwardPacket::try_build_exit_cover` `hornet.rs:1276-1323` -> `RelayNode::process_forward_scratch_inner` `hornet.rs:992-1069`, `ForwardPacket::from_wire` `hornet.rs:1250-1270` | [Unmodeled] | Canonical |
| `DRGHOR03` object B: **backward packet / SURB-AHDR** (no magic) | wire frame | `3672 + cell` B: `tick_id 8`, `cohort_id 4`, `iv 12`, `ahdr 3648`, `payload`. Slot `1216` = `FS_wire 1196` + `beta 16` + `flags 4` (`hornet.rs:88-96,1359-1367`) | BLAKE3 keyed (`DRGHOR03/BMAC`), ChaCha20 stream | Cookie + `FS_wire` AEAD + `FS` AEAD as above; then a 16 B BLAKE3-keyed MAC over the REST OF THE HEADER ONLY; payload is XORed with a ChaCha20 keystream and has no per-hop tag (`hornet.rs:1118-1137,2924-2933`). End-to-end ChaCha20-Poly1305 under `reply_key` at the client (`hornet.rs:2127-2150`) | symmetric only for payload; header as object A | `build_surb_from_bwd_hops` `hornet.rs:2831-2911`, `SurbEnvelope::try_seal_reply` `hornet.rs:1453-1474` -> `RelayNode::process_backward_inner` `hornet.rs:1086-1145`, `ClientCircuit::open_surb_reply` `hornet.rs:2127-2150` | [Unmodeled] | Canonical |
| `DRGHOR03` object C: **SurbEnvelope** (no magic) | wire frame (embedded in a forward cell) | `3692` B: `ahdr_bwd 3648`, `iv_2 12`, `reply_key 32` (`hornet.rs:98,1409-1435`). Carries a raw 32 B reply key. | none | none of its own; confidentiality and integrity come from the enclosing worker-key AEAD or `DRGCODE1` shard AEAD | symmetric only | `ClientCircuit::build_surb_envelope` `hornet.rs:2094-2109` -> `SurbEnvelope::from_bytes` `hornet.rs:1417-1435` | [Unmodeled] | Canonical |
| `DRGHOR03` object D: **setup capsule, sealed setup meta, sealed reply** (no magic) | wire frame (in-process only, see F11) | Capsule `1144` = `mlkem_ct 1088` + `ephem Decaf448 56`. Sealed meta = `nonce 12` + `ct` + `tag 16`, where `ct` is `SetupMeta 20` (`cohort_id, t_start, t_end, next_hop_id, prev_hop_id`, each u32) optionally followed by a serialized `EpochPass`; `48` B without a pass. Reply `212` = `nonce 12` + `ct 184` (`fs_fwd 76`, `fs_bwd 76`, `preauth_key 32`) + `tag 16` (`hornet.rs:70,110-121,195-200,1205-1213`) | BLAKE3 (`DRGHOR03/SETUP_KEY/v1`) | ChaCha20-Poly1305 under the hybrid key, AAD `"DRGHOR03/SETUP" / "DRGHOR03/REPLY" + relay_id`; optional `DRGSTMP2` EpochPass verified after the AEAD (`hornet.rs:898-901`) | PQ-hybrid (ML-KEM-768 + Decaf448) | `ClientCircuit::build_pq_setup_with_operators` `hornet.rs:1707-1803`, `setup_single_hop_pq` `hornet.rs:2312-2399` -> `RelayNode::process_pq_setup_inner` `hornet.rs:828-944`; reply -> `PendingPqSetup::finalize_with_worker_key` `hornet.rs:1526-1573` | [Unmodeled] | Canonical |
| `DRGHOR03` object E: **relay onion-key signature** (the one place the 8 bytes are used) | signature domain (Ed448 context = `DRGHOR03`) | Message `1293` B: `"DRGHOR03/RELAY_PK" 17`, `relay_id u32 4`, `operator_id 32`, `mlkem768_ek 1184`, `decaf448_pk 56`; signature `114` B (`hornet.rs:2167-2175`) | none (Ed448ctx hashes internally with SHAKE256) | Ed448 | CLASSICAL ONLY (Ed448) | `RelayNode::sign_onion_pk` `hornet.rs:655-659` -> `verify_relay_onion_pk` `hornet.rs:2179-2202` (only caller: `build_pq_setup_directory` `hornet.rs:1672`, itself called only from tests) | [Unmodeled] | Canonical, no non-test consumer |
| `DRGHOR03` object F: **worker session capsule, worker E2E cell, worker sealed box** (no magic) | wire frame | Session capsule `1144` = `mlkem_ct 1088` + `ephem 56`; the struct has NO byte encoder (`hornet.rs:246-250`). E2E cell = `nonce 12` + `ct` + `tag 16` (`28` B overhead). Sealed box = `mlkem_ct 1088` + `ephem 56` + `ct` + `tag 16` (`1160` B overhead) (`hornet.rs:101-109,2426-2452,2522-2575`) | BLAKE3 | ChaCha20-Poly1305; AAD binds `tick_id, cohort_id` (and for the sealed box the capsule and worker key hashes) | PQ-hybrid (ML-KEM-768 + Decaf448) for the session key and the sealed box; `ClientCircuit::setup` / `finalize` instead draw a random `worker_key` with no key agreement at all (`hornet.rs:1575-1582,1863-1873`): symmetric only | `encapsulate_worker_session_key` `hornet.rs:2243`, `seal_worker_payload` `2426`, `seal_worker_payload_anonymous` `2522` -> `decapsulate_worker_session_key` `2275`, `open_worker_payload` `2454`, `open_worker_payload_anonymous` `2579` | [Unmodeled] | Canonical |
| `DRGHOR01` (8 B) | none (name only) | no bytes anywhere in code | - | - | - | no producer, no consumer; appears only in module doc comments at `dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs:2,18` | [Unmodeled] | Legacy/Retire: superseded by `DRGHOR03`; no live code references it, two comments still do |
| `DRGCONV01` (9 B, `CONVEYOR_PROTOCOL_TAG`, `conveyor.rs:50`) | none on the wire (identifier constant). The conveyor TCP framing has NO magic. | Client -> R1: `tick_id u64`, `count u32`, `count` forward frames of `3672 + cell`. R1 -> R2: `op u8` (`1` ingest: `tick u64`, `count u32`, frames; `2` flush: `tick u64`). R2 -> R3 and R3 -> W: `tick u64` then exactly `B` frames / cells. Backward batch: `count u32`, then per packet `len u32` + bytes. Sentinels in the R1 -> client count field: `0xFFFFFFFF` stale tick (`+ tick 8 + current 8`), `0xFFFFFFFE` epoch closed (`+ tick 8 + t_end 4`). Cell plaintext framing: `kind u8 (0 cover, 1 data)`, `len u32`, message, random pad (`conveyor.rs:54,243-262,1775-1783,2869-2892,3046-3066`) | none | links: nothing (plain loopback TCP, `conveyor.rs:18-20`); frames inside are `DRGHOR03` | unauthenticated (link framing) | `TcpConveyorClient::send_tick_measured` `conveyor.rs:3018-3043`, `write_bwd_batch` `3046` -> R1 acceptor `2839-2925`, `read_bwd_batch` `3068-3100`, `read_client_bwd_response` `3102-3156` | [Mechanized] `lean/Spec/DropletSrpm3.lean`:`cohort_intersection_random_vs_sticky_separation` (models only the churn / intersection arithmetic of `StickyCohortGuard`; no frame is modeled) | Canonical as a name; the constant itself has zero consumers |
| `DRGBLND1` (8 B, wire magic, first 8 bytes of the client hello; also AEAD AAD prefix and a BLAKE3 `derive_key` context prefix) | wire frame | Client hello `2884` B: `magic 8`, `ingress capsule 1144` (`mlkem_ct 1088`, `ephem 56`), `ct 1716`, `tag 16`. Outer plaintext `1716` = `egress addr field 256` (`len u16`, address, zero pad), `pay_session 32`, `egress capsule 1144`, `inner sealed 284`. Ingress reply `33` = `status u8` + `MAC 32`. Data frame = `len u32` (plaintext length), `word u64 = seq << 8 OR flags`, `ct len`, `tag 16`; `28` B overhead; `len <= 2^20`. Flags: `1` cover, `2` fin, `4` open, `8` padded (`blind_stream.rs:63-108,380-403,495-527`) | BLAKE3 (`derive_key`, keyed hash) | Hello: ChaCha20-Poly1305, zero nonce, key = `keyed(secret,"setup")`, AAD = magic + capsule. Reply: BLAKE3-keyed MAC over `status` and `BLAKE3(hello)`. Frames: ChaCha20-Poly1305, nonce = `0^4 + seq u64`, AAD = 12 B header, strict next-sequence check, key ratchet every `rekey_frames` | PQ-hybrid (ML-KEM-768 + Decaf448); the relay public keys are taken on trust by this module (no signature or directory check) | `build_client_hello` `blind_stream.rs:380-403`, `FrameKey::seal` `495-527` -> `open_client_hello` `414-430`, `BlindIngressRelay::serve` `1065-1110`, `FrameKey::open` `530-560` | [Unmodeled] | Canonical; no consumer outside the module's own tests |
| `DRGBLNE1` (8 B, wire magic of the ingress -> egress hello; AAD prefix of the inner seal) | wire frame | `1436` B: `magic 8`, `egress capsule 1144`, `ct 268`, `tag 16`. Inner plaintext `268` = `worker addr field 256`, `rekey_frames u64`, `pad_to u32` (`blind_stream.rs:85-87,383-387,1146-1151`) | BLAKE3 | ChaCha20-Poly1305 as above; first downstream frame (flag open, 1 B status) proves key possession | PQ-hybrid (ML-KEM-768 + Decaf448) | `build_client_hello` `383-387`, forwarded by `BlindIngressRelay::serve` `1084-1087` -> `BlindEgressRelay::serve` `1143-1151`, `open_inner_hello` `440-459` | [Unmodeled] | Canonical; no consumer outside tests |
| `DRGCODE1` (8 B, `CODED_PROTOCOL_TAG`, `coded.rs:44`). Not a wire magic; the constant has zero consumers. Object: **sealed shard** | wire frame (one per cell, fills the whole cell) | `24 + shard_len + 16` B. Header `24` (stream-encrypted on the wire): `stripe_id 16`, `k u8`, `m u8`, `index u8`, `dir u8`, `payload_len u32`. `shard_len = cell - 40` forward, `cell - 56` reply. `dir`: `0` forward, `1` reply, `2` forward with SURBs, `3` stream forward, `4` stream reply (`coded.rs:51-75,422-490`) | BLAKE3 keyed | ChaCha20-Poly1305 per shard, key `keyed(stripe_key,"DRGCODE1/SHARD_KEY"+stripe_id)`, nonce = `index` then 11 zero bytes, AAD = clear header + `tick_id u64`; header then XORed with ChaCha20(`hp_key`, nonce = first 12 B of the tag) | symmetric only (rooted in `worker_key`) | `seal_stripe` `coded.rs:422-490`, `seal_coded_reply` `1108-1139` -> `open_stripe_with_params` `583-696`, `open_coded_cells` `1011-1033` | [Mechanized] `lean/Spec/DropletSrpm3.lean`:`coded_kn_stripe_exact_recovery` and a twin `dragons-breath/lean/DragonsBreath/PositiveCryptanalysis.lean`:`coded_kn_relay_disjoint_recovery` (fault counting plus K-point polynomial interpolation over an abstract field; neither the shard frame, the AEAD, nor the Cauchy `GF(2^8)` generator used in Rust is modeled) | Canonical; the Lean statement is Duplicated/Fragmented across two roots |
| `DRGSURB1` (8 B, magic at offset 0 of the plaintext of a `dir = 2` stripe) | wire frame (inside an authenticated stripe) | `20 + n x 3696 + payload`: `magic 8`, `reply_tick_id u64`, `surb_count u8`, `reserved 3` (must be zero), then `n` entries of `cohort_id u32` + `SurbEnvelope 3692`, then the request (`coded.rs:46-50,923-932`) | none | enclosing `DRGCODE1` shard AEADs | symmetric only | `CodedMultiCircuitConveyor::emit_tick_with_surbs` `coded.rs:906-953` -> `open_coded_cells_with_surbs` `coded.rs:1039-1104` | [Unmodeled] | Duplicated/Fragmented: `DRGSTRM1` carries the same `(cohort_id, SurbEnvelope)` entries with no magic and no header (`coded/stream.rs:766-776,611-634`) |
| `DRGSTRM1` (8 B, `STREAM_PROTOCOL_TAG`, `coded/stream.rs:35`). Not on the wire; it is the first field of the stream-tag preimage. Object: **stream chunk header** | wire frame (inside a `dir = 3/4` stripe) + hash domain | Chunk header `68` B: `stream_id 16`, `chunk_idx u16`, `total_chunks u16`, `total_len u32`, `base_tick u64`, `reply_ticks u16`, `reply_n u8`, `dir u8`, `stream_tag 32`; then chunk data. Logical stream = `reply_ticks x reply_n x 3696` B of SURB entries followed by the payload (`coded/stream.rs:37,86-96`) | BLAKE3 keyed | Per chunk: the stripe AEAD. Whole stream: 32 B BLAKE3-keyed tag under `keyed(stripe_key,"DRGSTRM1/STREAM_MAC_KEY/v1")`, checked after all chunks arrive (`coded/stream.rs:124-149,589-602`) | symmetric only (rooted in `worker_key`) | `seal_stream_chunks` `coded/stream.rs:173-247`, `CodedMultiCircuitConveyor::emit_stream_with_surbs` `735-825`, `StreamReplySurbs::seal_reply` `302-347` -> `CodedStreamAssembler::accept_chunk` / `finish` `512-654`; cross-crate: `OnionStreamClient::call_raw` `dreggference/crates/dreggference-node/src/onion_transport.rs:138-179`, `OnionExitBridge::deposit` `:252-306` | [Unmodeled] | Canonical |
| `DRGNET01` (8 B). Wire magic at offset 0 of the client hello; ALSO the Ed448 context of both handshake signatures; also inside the `DRGNET01/CLI` digest (`transport.rs:22-24`) | wire frame (handshake + record layer) | Client hello `1281` B: `magic 8`, `eph X448 pk 56`, `ML-KEM-768 ek 1184`, `nonce 32`, `auth flag u8`; with client auth `1818` B (`+ NodeDescriptor 423 + sig 114`). Server hello `1713` B: `NodeDescriptor 423`, `eph X448 pk 56`, `mlkem_ct 1088`, `nonce 32`, `sig 114`. Client confirm `32` B. Record: `body_len u32`, then `body_len + 16` B ciphertext; plaintext = `tag u8` + payload; default payload cap `16 MiB` (`transport.rs:26-34,170-244`) | SHAKE256 | Server: Ed448ctx over `SHAKE256("DRGNET01/HS" + client_hello + server_hello_body)[64]`. Client (optional): Ed448ctx over `SHAKE256("DRGNET01/CLI" + magic + eph pk + ek + nonce + descriptor)[64]`. Key confirmation: 32 B from the key schedule. Records: ChaCha20-Poly1305, nonce = `iv XOR seq` on bytes 4..12, AAD = `seq u64 + body_len u32` | PQ-hybrid (ML-KEM-768 + X448) for confidentiality, both ephemeral; peer authentication is CLASSICAL ONLY (Ed448) | `connect_with_policy` `transport.rs:343-477`, `AuthenticatedChannel::send_frame` `170-202` -> `accept_server` `514-660`, `recv_frame` `208-244`. Cross-crate users: `dragons-breath/crates/dragons-breath-condenser/src/{wire.rs:383,424; net_pool.rs:440}` | [Unmodeled] | Canonical. `net_pool.rs:64` re-exports the same constant as `MAGIC` (alias, not a second definition) |
| `DRGNODE1` (8 B). Wire magic at offset 0 of the descriptor AND the Ed448 context of its self-signature (`node.rs:183-185`) | wire frame / signed record | `423` B: `magic 8`, `operator_id 32`, `ed448_pk 57`, `x448_pk 56`, `mlkem768_ek_hash 32`, `pq_root 32`, `domain 82`, `roles_mask u16`, `epoch u64`, `sig 114`. Signed body = first `309` B. Domain `82` = `tag u8` then bare-metal (`asn u32`, `operator_tag 16`, 61 zero bytes) or enclave (`vendor u8`, `measurement 48`, `quote_digest 32`) (`node.rs:105-135,187-225`) | BLAKE3 for `operator_id = BLAKE3("DRG-OP-ID-v1" + ed448_pk + pq_root)` | Ed448 self-signature; `verify_descriptor` recomputes `operator_id` and checks the signature (`node.rs:328-336`) | CLASSICAL ONLY (Ed448). `pq_root` is an opaque 32 B value that no verifier in this layer checks against any post-quantum key (F13) | `NodeDescriptor::sign_descriptor` `node.rs:296-324`, `to_bytes` `219-225` -> `from_bytes` `231-293`, `verify_descriptor` `328-336`; embedded in `DRGNET01` hellos and in the directory leaf hash | [Unmodeled] | Canonical |
| `DRGNDID1` (8 B). On-chain account discriminator at offset 0; ALSO the Ed448 context of the proof of possession (`ed448_slash.rs:45-51`) | on-chain account + signature domain | Account `428` B: `disc 8`, `operator 32` (settlement-chain key), `operator_id 32`, `ed448_pk 57`, `x448_pk 56`, `pq_root 32`, `verified u8` (offset 217), `bump u8`, `mldsa44_pk_hash 32`, then the key set the last rotation replaced (`prev_operator_id 32`, `prev_ed448_pk 57`, `prev_pq_root 32`, `prev_mldsa44_pk_hash 32`), `rotated_at_slot u64`, `prev_valid_until_slot u64`, `generation u64`. `ROTATE_OPERATOR_NODE_ID` (21) installs a new key set after an Ed448 proof of possession by the new key over `"DRGNDID1/ROT" 12 ‖ program 32 ‖ operator 32 ‖ generation u64 ‖ prev_ed448_pk 57 ‖ new_ed448_pk 57 ‖ new_pq_root 32 ‖ new_x448_pk 56 ‖ new_mldsa44_pk_hash 32`; the replaced set stays slashable until `prev_valid_until_slot` (challenge window + receipt skew). Proof-of-possession message `164` B: `"DRGNDID1/POP" 12`, `operator 32`, `pq_root 32`, `x448_pk 56`, `mldsa44_pk_hash 32` (`dreggference/crates/dreggference-wire/src/ed448_slash.rs:53,97-110,176-192`) | SHA-256 for the job digest `SHA-256("DRGNDID1/POPJOB" + operator)`; BLAKE3 inside `operator_id` | Ed448 proof of possession verified on chain in resumable steps; the registering transaction must be signed by the bonded operator key (`dreggference/crates/dreggference-program/src/ed448_slash.rs:113-120`) | CLASSICAL ONLY (Ed448) for the identity; it pins a hash of an ML-DSA-44 key but that key signs nothing here | `dreggference/crates/dreggference-sdk/src/ed448_slash.rs:67-70` -> `register_node_id` / `begin_pop_cursor` `dreggference/crates/dreggference-program/src/ed448_slash.rs:105-196`; readers `OperatorNodeIdentity::unpack` `ed448_slash.rs:194-215`, `dreggference/docs/app.js:141-144` | [Unmodeled] | Canonical. Duplicated/Fragmented decoder: the JS reader accepts `>= 219` B and decodes by hand (F14) |
| `DRGENV01` (8 B, wire magic at offset 0, `slash.rs:286`) | wire frame / file format (fraud-proof container) | `337 + aux` B, or `572 + aux` with a second statement: `magic 8`, `accused_pk 57`, `pq_root 32`, `stmt_a 121`, `sig_a 114`, `has_b u8`, [`stmt_b 121`, `sig_b 114`], `aux_len u32`, `aux` (`<= 16 MiB`, must end the buffer) (`slash.rs:314-346,350-426`) | BLAKE3 inside `OperatorId::derive` | Ed448ctx (context `DRGSLSH1`) on each statement; `verify` also requires `OperatorId::derive(pk, pq_root) == stmt_a.accused_operator`. `aux_evidence` is covered by nothing (F15) | CLASSICAL ONLY (Ed448) | `FraudProofEnvelope::to_bytes` `slash.rs:314-346`; builders `HolderRoster::envelope` `hfhss/crates/share-fountain/src/roster.rs:135-152`, `dragons-breath/crates/dragons-breath-core/src/column_fountain.rs:1843-1880`, `hfhss/crates/bonsai-lora/src/m61.rs:830` -> `from_bytes` `slash.rs:350-426`, `verify` `290-311` | [Unmodeled] | Canonical |

### 2. Domain separators

Lengths are the byte lengths of the ASCII label. "keyed" means `BLAKE3` keyed mode with the 32 B key named.

| Label (exact bytes) | Kind | Primitive and exact preimage | Site |
|---|---|---|---|
| `DRGHOR03/SETUP_KEY/v1` (21) | KDF label | `BLAKE3(label, relay_id u32, ss_kem 32, ss_dh 56, mlkem_ct 1088, ephem 56, BLAKE3(relay ek) 32, relay decaf pk 56)` -> setup key | `hornet.rs:2641-2660` |
| `DRGHOR03/SETUP` (14), `DRGHOR03/REPLY` (14) | AEAD AAD | 18 B AAD = label + `relay_id u32` | `hornet.rs:877,931,2824-2829` |
| `DRGHOR03/HOP_FWD_KEY/v1` (23), `DRGHOR03/HOP_BWD_KEY/v1` (23) | KDF label | keyed(setup key, label) | `hornet.rs:2662-2672` |
| `DRGHOR03/FS` (11) | AEAD AAD | 16 B AAD = label, `dir u8`, `relay_id u32`; key = relay secret `SV` | `hornet.rs:704-710` |
| `DRGHOR03/FS_PREAUTH_KEY/v1` (26) | KDF label | keyed(`SV`, label, `relay_id u32`) -> cookie key. One value per relay per epoch, the same for every client | `hornet.rs:2693-2698` |
| `DRGHOR03/FS_PREAUTH/v1` (22) | MAC | keyed(cookie key, label, `dir`, `tick_id u64`, `cohort_id u32`, `iv 12`, the 1180 B after the tag), truncated to 16 B | `hornet.rs:2701-2720` |
| `DRGHOR03/FS_WIRE_KEY/v1` (23) | KDF label | `BLAKE3(label, ss_kem 32, mlkem_ct, relay ek 1184, dir, tick_id, cohort_id, iv)` | `hornet.rs:2734-2753` |
| `DRGHOR03/FS_WIRE_AAD/v1` (23) | AEAD AAD | 112 B = label, `dir`, `tick_id`, `cohort_id`, `iv`, `BLAKE3(ct)`, `BLAKE3(ek)`; AEAD nonce is all zero with a one-time key | `hornet.rs:2755-2774,2796` |
| `DRGHOR03/TICK_TOKEN` (19) | dedup token | keyed(hop key, label, `dir`, `tick_id u64`), first 16 B | `hornet.rs:2681-2690` |
| `DRGHOR03/RELAY_PAY_SESSION/v1` (29) | handle derivation | keyed(`k_fwd`, label) -> 32 B pay-session handle; computed by the relay only after the hop AEAD verified | `hornet.rs:2674-2678,1064-1066`; consumed by `relay_pay.rs` tables |
| `DRGHOR03/BMAC` (13) | MAC | keyed(`k_bwd`, label, `tick_id`, `iv`, header bytes after the MAC field), first 16 B. Payload not covered | `hornet.rs:2924-2933` |
| `IV` (2), `PADFWD` (6), `BPAD` (4) | KDF labels without the protocol prefix | keyed(hop key, label, [`tick_id`,] `iv`) -> next IV (12 B) / 1216 B padding | `hornet.rs:2955-2963,3019-3038` |
| (no label) packet AAD | AEAD AAD | 17 B = `dir u8`, `tick_id u64`, `cohort_id u32`, `flags 4` | `hornet.rs:3009-3016` |
| `DRGHOR03/SURB_E2E_NONCE` (23) | nonce derivation | `BLAKE3(label, tick_id, iv_2)`, first 12 B | `hornet.rs:2988-2997` |
| `DRGHOR03/SURBE2E` (16) | AEAD AAD | 28 B = label, `tick_id u64`, `cohort_id u32`; key = `reply_key` | `hornet.rs:3000-3006` |
| `DRGHOR03/WORKER_SESSION_KEY/v1` (30) | KDF label | `BLAKE3(label, worker_id u32, ss_kem, ss_dh, mlkem_ct, ephem, BLAKE3(worker ek), worker decaf pk)` | `hornet.rs:2220-2239` |
| `DRGHOR03/WORKER_E2E_FWD_KEY/v1` (30) | KDF label | keyed(`worker_key`, label, `tick_id`, `cohort_id`) | `hornet.rs:2409-2415` |
| `DRGHOR03/WORKER_E2E_FWD/v1` (26) | AEAD AAD | 38 B = label, `tick_id`, `cohort_id` | `hornet.rs:2418-2424` |
| `DRGHOR03/WORKER_SEALED_KEY/v1` (29) | KDF label | `BLAKE3(label, ss_kem, ss_dh, mlkem_ct, ephem, BLAKE3(worker ek), worker decaf pk, tick_id, cohort_id)` | `hornet.rs:2476-2497` |
| `DRGHOR03/WORKER_SEALED_AAD/v1` (29) | AEAD AAD | 217 B = label, `tick_id`, `cohort_id`, `BLAKE3(ct)`, `BLAKE3(worker ek)`, `ephem 56`, `worker decaf pk 56`; zero nonce, one-time key | `hornet.rs:2499-2517` |
| `DRGHOR03/RELAY_PQ_ROOT` (22) | hash domain | `BLAKE3(label, relay_id u32, mlkem768_ek, decaf448_pk)` -> the relay's `pq_root` | `hornet.rs:2158-2165` |
| `DRGHOR03/RELAY_PK` (17) | signed-message prefix | see object E in table 1 | `hornet.rs:2167-2175` |
| `DRGBLND1 hybrid ML-KEM-768 + Decaf448 shared secret v1` | KDF context | `BLAKE3 derive_key(ctx)` over `role u8 (1 ingress, 2 egress)`, `ss_kem`, `ss_dh`, `capsule 1144`, `BLAKE3(ek)`, `decaf pk` | `blind_stream.rs:112,188-203` |
| `setup`, `ingress confirm`, `client to worker`, `worker to client` | subkey labels (no prefix) | keyed(hybrid secret, label) | `blind_stream.rs:114-117,252-254` |
| `DRGBLND1 frame key ratchet v1` | KDF context | `derive_key(ctx, current key)` every `rekey_frames` frames | `blind_stream.rs:113,485-492` |
| `DRGCODE1/STRIPE_KEY/v1` (22) | KDF label | keyed(`worker_key`, label) | `coded.rs:496-500` |
| `DRGCODE1/SHARD_KEY` (18) | KDF label | keyed(`stripe_key`, label, `stripe_id 16`) | `coded.rs:386-391` |
| `DRGCODE1/HEADER_PROTECTION` (26) | KDF label | keyed(`stripe_key`, label) -> ChaCha20 key for the 24 B header | `coded.rs:400-411` |
| `DRGSTRM1/STREAM_MAC_KEY/v1` (26) | KDF label | keyed(`stripe_key`, label) | `coded/stream.rs:124-128` |
| `DRGSTRM1` (8) | MAC prefix | keyed(mac key, `DRGSTRM1`, `stream_id`, `dir`, `reply_n`, `base_tick u64`, `total_chunks u16`, `total_len u32`, `reply_ticks u16`, then per chunk `i u16`, `len u32`, bytes) | `coded/stream.rs:130-149` |
| `DRGNET01` (8) | Ed448 context | context of both handshake signatures | `transport.rs:24,381,449,575,627` |
| `DRGNET01/CLI` (12) | hash domain | `SHAKE256(label, magic, eph X448 pk, ML-KEM ek, client nonce, client descriptor 423)[64]` | `transport.rs:247-263` |
| `DRGNET01/HS` (11) | hash domain | `SHAKE256(label, client_hello, server_hello without signature)[64]` | `transport.rs:265-273` |
| `DRGNET01/KEYS` (13) | KDF label | `SHAKE256(label, ss_x448 56, ss_pq 32, client_hello, full server_hello)[120]` -> `c2s_key 32, s2c_key 32, c2s_iv 12, s2c_iv 12, confirm 32` | `transport.rs:283-317` |
| `DRGNODE1` (8) | Ed448 context | over the 309 B body | `node.rs:185,319,335` |
| `DRG-OP-ID-v1` (12) | hash domain | `BLAKE3(label, ed448_pk 57, pq_root 32)` | `node.rs:41-51` |
| `DRG-DIR-LEAF-v1`, `DRG-DIR-NODE-v1`, `DRG-DIR-EMPTY-v1` | hash domain | leaf = `BLAKE3(label, descriptor 423, bonded u64)`; node = `BLAKE3(label, left, right)`; empty = `BLAKE3(label, epoch u64)` | `node.rs:379-395,499-505` |
| `DRGNDID1` (8) | Ed448 context | proof of possession | `ed448_slash.rs:49` |
| `DRGNDID1/POP` (12) | signed-message prefix | see table 1 | `ed448_slash.rs:51,97-110` |
| `DRGNDID1/POPJOB` (15) | hash domain | `SHA-256(label, operator 32)` -> job address seed | `ed448_slash.rs:123-126` |
| `DRGNDID1/ROT` (12) | signed-message prefix | rotation proof of possession by the new key, binds program id, operator, generation and the replaced key | `ed448_slash.rs` `rotate_message` |
| `DRGNDID1/ROTJOB` (15) | hash domain | `SHA-256(label, operator 32, generation u64)` -> rotation job address seed | `ed448_slash.rs` `rotate_job_digest` |
| `DRG-SF-roster/x448/v1`, `/mlkem-d/v1`, `/mlkem-z/v1`, `/operator-tag/v1`, `/pq-root/v1` | KDF contexts | `BLAKE3 derive_key(ctx, 57 B seed)`; simulation committee only | `hfhss/crates/share-fountain/src/roster.rs:177-184` |

`hfhss/crates/share-fountain/src/cluster.rs` defines no transport or handshake tag: it never touches `dregg_id::transport`.
Its `DRG-SF-CLUSTER-v1`, `DRGSFRC1`, `DRG-SF-CLUSTER-session-id` and `DRG-SF-CLUSTER-holder-key` strings (`cluster.rs:48,458,1614,1618`) are
fountain-protocol and simulation domains outside this layer.

### Domain-separation map

Binding legend: C = chain id, P = program id, E = epoch or tick, S = session / channel / circuit, R = role or direction.

| Domain | C | P | E | S | R | Consequence of the gaps |
|---|---|---|---|---|---|---|
| `DRGHOR03` setup key and setup AEADs | no | no | no (the tick range is inside the plaintext, not the key) | per-capsule (ct and ephemeral point) | relay id only | No chain exists at this layer. A recorded setup message replays at the same relay for as long as its onion key is current and `t_start` is in the lead window (`hornet.rs:889-897`); see F6 |
| `DRGHOR03` hop AEAD / BMAC / tick token | no | no | tick | hop key | direction byte (and distinct fwd / bwd keys) | none found |
| `DRGHOR03/FS` | no | no | no | no (key is the relay-wide `SV`) | direction + relay id | The 76 B sealed segment is a bearer capability valid on any tick in `[t_start, t_end)` until two key rotations pass |
| `DRGHOR03/RELAY_PK` signature | no | no | NO (`hornet.rs:2167-2175` has no epoch field) | - | relay id, operator id | An old epoch's signed onion key stays a valid signature for ever; freshness rests only on the descriptor hash check `mlkem768_ek_hash` (`hornet.rs:2191`) |
| `DRGHOR03` worker session key | no | no | no | per-capsule | `worker_id u32` only | The same function is reused with `worker_id = 0x48534B31` as a handshake domain by `dragons-breath/crates/dragons-breath-condenser/src/dead_drop/discovery.rs:423,533,568`: two protocols separated by one caller-chosen u32 |
| `DRGHOR03` worker E2E / sealed box | no | no | tick | cohort only | no | One `worker_key` is shared by all circuits of a session; nothing binds a cell to its circuit |
| `DRGBLND1` / `DRGBLNE1` hello | no | no | NO | per-capsule only; no relay-contributed nonce | role byte | Cross-time replay of a whole hello re-derives the same stream keys (F1) |
| `DRGCODE1` shard | no | no | tick (AAD) | `stripe_id`, `stripe_key` | `dir` byte | none found |
| `DRGSTRM1` stream tag | no | no | `base_tick` | `stream_id`, mac key | `dir` byte | none found |
| `DRGNET01` handshake | no | no | only through the embedded descriptor's `epoch`, which the pinned policy does not compare to anything (`transport.rs:424-436`) | both nonces and both ephemerals (server signature); client signature covers client-chosen values only (`transport.rs:247-263`) | client / server labels differ | A descriptor of any past epoch is accepted under the pinned policy; a deployment on another network with the same keys is indistinguishable |
| `DRGNODE1` descriptor | no | no | yes | - | `roles_mask` | Same descriptor is valid on every deployment |
| `DRGNDID1/POP` | NO | NO | NO | - | - | The proof of possession for one operator key verifies under any deployment of the program and on any cluster (`ed448_slash.rs:97-110`); the registering transaction still needs the operator's own signature, so the replay needs that operator's cooperation or key reuse across deployments |
| `DRGENV01` / `DRGSLSH1` statement | NO | NO | yes | `session_id`, `round_or_step` | `kind` | A fraud envelope verifies identically on any deployment (`slash.rs:93-110,290-311`) |

### Cross-crate call graph

- `dregg-id` (`node.rs`, `ed448`, `mlkem768`, `decaf448`, `x448`) -> used by `dregg-onion::hornet` for relay descriptors, hybrid KEM and the directory check (`hornet.rs:47-55`).
- `dregg-onion::stamps` (Layer 1) <- `hornet::RelayNode::process_pq_setup_with_pass` calls `EpochPass::from_bytes` and `RelayStampVerifier::verify_and_spend_epoch_pass(pass, t_end - t_start)` (`hornet.rs:898-901`); bounds come from `MAX_EPOCH_PASS_WIRE_BYTES`, `STAMP_CONTEXT_BYTES`, `BLIND_STAMP_HEADER_BYTES` (`hornet.rs:60-63,121`).
- `dregg-onion::relay_pay` (Layer 1) <- `hornet::derive_relay_pay_session` (`hornet.rs:2674`) supplies the handle; `RelayNode::process_forward_scratch_paid` (`hornet.rs:971-980`) returns it; `conveyor::ConveyorMiddleBatcher::ingest_paid` (`conveyor.rs:1682-1701`) calls `RelayPayTable::admit_cell`; `blind_stream::pay_table_meter` (`blind_stream.rs:917-925`) calls `RelayPayTable::gate` and `admit_cell`. The payment ticks themselves (`DTIK0001` inside a 140 B envelope) have no carrier in `hornet`, `conveyor` or `blind_stream` (`relay_pay.rs:21-25`).
- `hornet` -> `conveyor` (cells, cover pools, batching) -> `coded` -> `coded::stream`.
- `coded::stream` + `conveyor::TcpConveyorClient` -> `dreggference-node::onion_transport` (`OnionStreamClient`, `OnionExitBridge`), which replays the reassembled request as `DRGBIN01` frames to a worker socket (`onion_transport.rs:317-347`).
- `conveyor::LiveTcpConveyor` -> `dragons-breath-condenser::net_pool` (`net_pool.rs:1393,1535`) and `dead_drop_net` (`dead_drop_net.rs:1148`).
- `dregg_id::transport` -> `dragons-breath-condenser::{wire.rs:383,424; net_pool.rs:440; condenser_net.rs:1269,1438}`, plus `dreggference-node::{bonsai_engine,dpw_packed_gpu,cli_total}` and `hfhss/crates/dark-pcg-custody/src/verifiable_unlearn.rs` (found by search, not read).
- `DRGNDID1`: SDK builds and signs (`dreggference-sdk/src/ed448_slash.rs:67-70`) -> program verifies (`dreggference-program/src/ed448_slash.rs:105-196`) -> node and web page read.

Same bytes encoded by hand in two places:
1. `DRGNDID1` account: Rust `OperatorNodeIdentity::pack/unpack` (`ed448_slash.rs:178-215`) versus the JavaScript offset reader (`dreggference/docs/app.js:141-144`, hard-coded `8..40` and `217`, minimum length `219` although the account is `251` B).
2. The `(cohort_id u32, SurbEnvelope 3692)` entry list: `coded.rs:928-931 / 1081-1092` (with the `DRGSURB1` header) versus `coded/stream.rs:770-773 / 615-633` (bare).
3. The hybrid capsule `mlkem_ct 1088 + Decaf448 56` and its KDF: `hornet.rs` setup (`2641`), worker session (`2220`), worker sealed box (`2476`) and `blind_stream.rs:188-250` are four hand-written copies of one construction with four different transcripts.
4. The cell framing `kind u8, len u32, message, random pad` is written three times in `conveyor.rs` (`256-262`, `337-343`, `412-418`).
5. `NodeDescriptor`: single definition (`node.rs`), no second encoder found in the files read.

### Collisions, duplicates and dead weight

- `DRGHOR01` versus `DRGHOR03`: only `03` exists in code; `01` survives in two doc comments (`dead_drop_net.rs:2,18`).
- `DRGNET01`, `DRGNODE1`, `DRGNDID1`, `DRGHOR03` each serve as BOTH a wire magic / discriminator (or name) AND an Ed448 context string. `DRGNODE1` additionally begins the signed body, so the magic is signed under a context equal to itself. No collision between these four contexts and `DRGSLSH1`.
- Constants with zero consumers: `CONVEYOR_PROTOCOL_TAG = "DRGCONV01"` (`conveyor.rs:50`), `CODED_PROTOCOL_TAG = "DRGCODE1"` (`coded.rs:44`). `RELAY_PAY_PROTOCOL_TAG` (`relay_pay.rs:45`, Layer 1) likewise has none.
- Code with zero callers anywhere, tests included: `ConveyorMiddleBatcher::ingest_paid` and `RelayNode::process_forward_scratch_paid` (the paid forwarding path).
- Code with test-only callers: `RelayNode::rotate_sv`, `sign_onion_pk`, `verify_relay_onion_pk`, `ClientCircuit::build_pq_setup_directory`, `setup_with_directory`, all of `blind_stream`, `RelayPayTable::open_session` / `apply_envelope`.
- The 4 B `flags` field in every forward and backward slot is authenticated and always zero; nothing reads it (`hornet.rs:1029-1032,1992`).
- `NodeDescriptor.x448_pk` and `mlkem768_ek_hash` are carried and signed but the `DRGNET01` handshake uses neither (both sides use fresh ephemerals, `transport.rs:350-352,610-613`).
- Unprefixed labels `IV`, `PADFWD`, `BPAD`, `setup`, `ingress confirm`, `client to worker`, `worker to client`: safe only because each is keyed by a key that is itself domain-separated.
- Two Lean theorems state the same coded-recovery property in two roots (table 1, `DRGCODE1`).

### Findings


1. **`DRGBLND1` hello replay re-derives the stream keys: keystream and one-time-MAC key reuse.** CONFIRMED (read the code path end to end; not executed).
   The hybrid secret depends only on the client's capsule and the relay's static key (`blind_stream.rs:188-203,228-250`); neither relay adds a nonce and neither keeps a replay cache (`open_client_hello` `414-430`, `open_inner_hello` `440-459`). `BlindEgressRelay::serve` starts both directions at sequence 0 under `keyed(secret, label)` (`1154-1160`).
   Attack: anyone who recorded the 2884 B hello (an observer of the client link, or the ingress relay itself, or anyone replaying the 1436 B inner hello straight to the egress, which accepts any TCP peer) replays it followed by the recorded client frames. The egress accepts them (same key, same sequence numbers), the worker receives the request a second time, and the egress encrypts the second response under the same ChaCha20 key and nonces as the first. Wherever the two responses differ, the XOR of the two ciphertext streams is the XOR of the two plaintexts, and the Poly1305 one-time key is reused. With a metered ingress the replayed hello also re-presents the same pay session.

2. **Every key-agreement public key in this layer is authenticated by Ed448 alone, or not at all.** CONFIRMED.
   Key agreement itself is hybrid everywhere it exists: circuit setup ML-KEM-768 + Decaf448 (`hornet.rs:855-871`), worker session and sealed box ML-KEM-768 + Decaf448 (`2243-2271,2522-2575`), `DRGBLND1` ML-KEM-768 + Decaf448, `DRGNET01` ML-KEM-768 + X448. No hop, reply path or worker-sealed key is classical-only for confidentiality. The classical-only links are all signatures: `DRGNODE1` self-signature (`node.rs:319`), the onion-key signature (`hornet.rs:658`), both `DRGNET01` signatures (`transport.rs:381,627`), the `DRGNDID1` proof of possession.
   Failure: an adversary able to forge Ed448 substitutes its own ML-KEM and Decaf448 keys for a relay or server and reads every new session; recorded past traffic stays safe. Worse today: the setup entry points every non-test caller uses, `ClientCircuit::build_pq_setup` / `setup_with_worker_key` (`hornet.rs:1632-1651,1805-1829`; callers `net_pool.rs:1374,1509`), verify no signature and no directory at all, and `blind_stream` accepts raw public keys (`364-372`).
   Two narrower points: the per-tick `FS_wire` header seal is ML-KEM-768 with no classical partner (`hornet.rs:2791`), so cross-tick header unlinkability on a link rests on ML-KEM alone (the inner 76 B segment is constant for a circuit's life); and `ClientCircuit::setup` / `finalize` use a locally random `worker_key` with no agreement, which only works when client and worker are the same process.

3. **Key rotation changes the relay's `OperatorId`, and nothing outside tests ever rotates.** CONFIRMED.
   `rotate_sv` recomputes `pq_root` from the new onion key and re-signs the descriptor (`hornet.rs:686-695`); `OperatorId` is `BLAKE3(ed448_pk, pq_root)` (`node.rs:45-51`), so the descriptor's `operator_id` changes on every rotation, while the `RelayNode.operator_id` field is not updated and `sign_onion_pk` signs the stale value (`hornet.rs:657`) that `verify_relay_onion_pk` then compares against the new descriptor (`2197`). A relay built with an explicit `pq_root` (`with_identity`, `472-501`) loses that root at the first rotation.
   Failure: after one rotation a directory-verified setup rejects the relay, and its bond, which the directory and the fraud statements key by `OperatorId`, no longer names it. Separately, `rotate_sv` has no caller outside tests, so in every shipped path the onion keys and `SV` never change and the forward-secrecy property described at `hornet.rs:12-14` is not in effect.

4. **How a relay learns it is paid: a hash-chain tick checked against a root the relay was told; no chain or escrow state is read anywhere in this crate.** CONFIRMED for the code; absence established by search.
   The relay derives a 32 B handle from the hop key (`hornet.rs:2674-2678`) and counts cells against a `RelayPayTable` entry. A tick is accepted by `TabTickVerifier::verify_wire_tick` (`relay_pay.rs:231-237`), i.e. against the `pay_root` inside the `HopPayOpen` the client presented (`relay_pay.rs:114-135`). The check that an escrow with that root exists is delegated to the operator in prose (`relay_pay.rs:30-32`); `open_session` takes the verifier as given (`313-315`) and has no caller outside its own tests.
   Further: (a) the paid forwarding path `ingest_paid` has zero callers, and the running conveyor's middle relay calls the unpaid `ingest` (`conveyor.rs:2401`); (b) `admit_cell` creates an unopened session for any new handle and forwards `max_unpaid_cells` cells before any payment (`relay_pay.rs:296-310`), and a new circuit costs nothing without an EpochPass, so a client that rebuilds its circuit every `max_unpaid_cells` cells is never charged; (c) the table holds at most `max_sessions` entries and drops none unless the operator calls `expire` (`340-351`), so filling it with unopened sessions makes every later honest circuit fail with `TableFull`; (d) the tick envelope has no transport in the files read; (e) in `blind_stream` the pay session is a bearer value sealed in the hello, and the meter only checks that the table knows it (`919`).

5. **The pre-screen cookie key is one relay-wide secret handed to every client.** CONFIRMED.
   `preauth_cookie_key` depends on `SV` and the relay id only (`hornet.rs:2693-2698`) and is returned in every setup reply (`923-929`). Failure: after one free setup a flooder computes valid cookies for arbitrary `FS_wire` bodies, so the gate described as rejecting unauthenticated floods before KEM work (`751-754`) stops only parties that never completed a setup.

6. **Setup is stateless, unmetered by default, and unbounded in duration.** CONFIRMED.
   `process_pq_setup` keeps no replay cache; without a stamp verifier each (replayed or fresh) request costs one ML-KEM decapsulation, one Decaf448 scalar multiplication and three AEAD operations and returns a fresh reply (`hornet.rs:828-944`). It accepts any `cohort_id` and any `t_end` up to `2^32 - 1` (`883-897`), which the conveyor's own comment notes (`conveyor.rs:1106-1109`). With a stamp verifier, replay is stopped by the pass nullifier (other reader's module).

   Replay protection per frame type:

   | Frame | Mechanism | Bounded? |
   |---|---|---|
   | Forward packet | per-relay, per-tick 128-bit token set, inserted only after the hop AEAD verifies (`hornet.rs:1020-1053`); the conveyor entry relay accepts ticks in `[now-1, now+1]` with three sets (`conveyor.rs:1182-1193`), middle and exit accept one current tick | Set doubles on load (`hornet.rs:320-342`) but only authenticated packets insert, one per circuit per tick. `hornet` itself does not compare `tick_id` to the clock; a caller that skips the conveyor batchers gets replay across ticks inside `[t_start, t_end)` |
   | Backward packet | same token set via `process_backward_in_place_dedup`; the plain `process_backward_in_place` has none (`hornet.rs:1072-1083`) | as above |
   | SURB reply | one use enforced by move semantics on the honest sender only (`hornet.rs:1453`); nonce fixed by `(tick_id, iv_2)` | a dishonest holder can seal two replies; relays dedup per tick |
   | Setup | none (pass nullifier if enforced) | - |
   | `DRGBLND1` hello | none (F1) | - |
   | `DRGBLND1` data frame | strict next sequence number, 56-bit (`blind_stream.rs:535-537`) | counter, O(1) |
   | `DRGCODE1` shard / `DRGSTRM1` chunk | `tick_id` in the AAD and `base_tick + idx == tick` (`coded/stream.rs:489-493`); abandoned stream ids remembered until their last tick | open streams capped at 4, 16 MiB each; see F12 |
   | `DRGNET01` record | strict sequence counter in nonce and AAD (`transport.rs:217-239`) | counter, O(1) |
   | `DRGNET01` handshake | fresh server ephemerals and nonce; a replayed client hello dies at the confirm tag | no cache needed |
   | Worker sealed box | none beyond `(tick_id, cohort_id)` in the AAD | see F13 |

7. **Reply payloads are not authenticated hop by hop.** CONFIRMED.
   `bwd_header_mac` covers the header remainder only (`hornet.rs:1118,2924-2933`); the payload gets a keystream XOR (`1135-1137`). Failure: the exit relay, the middle relay, or anything on the links between them flips bits in a reply; the next relay accepts it, the middle relay's cover substitution (`conveyor.rs:2514-2524`) never triggers, and only the client's end-to-end tag fails. A relay can destroy chosen replies with no attribution, and a relay plus an observer of client behaviour gain a one-bit-per-reply marker. The statement at `hornet.rs:26-27` that any payload tamper is rejected at the next honest hop is true of the forward direction only.

8. **Forward-direction tagging: none found** after reading `process_forward_scratch_inner` and `build_forward`: every byte after the first slot plus the payload is under the hop AEAD, the first slot is under the cookie and the `FS_wire` AEAD, and `tick_id`, `cohort_id`, `iv`, `flags` enter the AAD or the nonce. By construction `tick_id` and `cohort_id` are cleartext and identical at all three hops, so two colluding relays narrow a packet to one cohort and tick without any tampering.

9. **Lengths that drive allocation.** CONFIRMED for the code paths; impact figures are arithmetic, not measurements.
   (a) Conveyor entry relay, before any authentication: a client sends `count u32`; up to `max(B, 256) x 4` frames of `forward_wire_bytes` are each allocated and buffered (`conveyor.rs:2149,2878-2892`), with up to 256 concurrent connections (`1773,2850`). For the 512 KiB class that is `1024 x 527,960 B` (about 516 MiB) per connection; for the 4 KiB class about 7.6 MiB. The module calls this a loopback harness (`18-20`), and it is the object the two downstream crates start.
   (b) `DRGNET01` `recv_frame` allocates `body_len + 16` before that record is authenticated (`transport.rs:211-224`), capped at 16 MiB by default; one downstream wrapper raises the cap to 256 MiB (`dragons-breath/.../wire.rs:22,391`) on a listener that accepts unauthenticated clients (`condenser_net.rs:1269`). SUSPECTED impact: the buffer is zero-initialised and filled by `read_exact`, so committed memory should track bytes actually sent; not measured.
   (c) `DRGBLND1` `recv_frame`: `len + 16`, `len <= 2^20`, before authentication (`blind_stream.rs:664-668`); bounded.
   (d) Backward batches between relays: `count <= max(B,256)`, each `len <= 528,984 B` (`conveyor.rs:1783,3075-3093`); bounded.
   (e) Setup: sealed meta length bounded by the maximum pass size before the copy (`hornet.rs:834-843,874`). `DRGENV01`: `aux_len` must equal the remaining input (`slash.rs:409-415`). `DRGSTRM1`: `total_chunks u16` sizes a vector of options and `total_len <= 16 MiB`, both only after a shard authenticated (`coded/stream.rs:508,554`). `DRGCODE1`: `payload_len <= k x shard_len` checked before the AEAD (`coded.rs:621`). None of these amplify.

10. **The three-relay conveyor has no networked form in the tree.** CONFIRMED by search.
    Every caller of `process_pq_setup*` is an in-process function call (`hornet.rs`, `conveyor.rs`, an example binary); the setup capsule's `to_bytes` has no transport; the only inter-relay link is plain loopback TCP inside `LiveTcpConveyor` (`conveyor.rs:2152-2159`); and both downstream users build all three `RelayNode`s, the client and the worker in one process (`net_pool.rs:1364-1393`, `dead_drop_net.rs:1143-1148`). The sentence that production wraps relay links in `DRGNET01` (`conveyor.rs:18-20`) has no code behind it. Consequence: in the shipped configuration the "three relays" are one trust domain that sees client address, route and worker.

11. **No wire carrier for the worker session capsule.** CONFIRMED by search.
    `WorkerSessionCapsule` has no encoder, and every non-test user encapsulates and decapsulates in the same process (`net_pool.rs:1366-1370,1501-1505`). `OnionExitBridge::new` takes one fixed `worker_key` (`onion_transport.rs:232`). So `DRGSTRM1` inference has no defined way for a remote client to establish its key with a worker, and one bridge serves exactly one client key.

12. **`OnionExitBridge` and stream assembler housekeeping.** CONFIRMED (small).
    `deposit` creates a map entry for any tick an exit relay names and prunes only when some tick completes (`onion_transport.rs:258,289-293`); a relay re-depositing an already processed tick strands the entry and blocks its own thread for 120 s (`296-300`). In the assembler, a malformed chunk records its stream id as dead until `base_tick + total_chunks` taken from the attacker-controlled header (`coded/stream.rs:529`), so a holder of the session key can add one never-expiring 24 B entry per tick (`670`).

13. **Worker sealed boxes can be duplicated across circuits.** SUSPECTED (worker-side handling is outside the files read).
    The sealed box binds `(tick_id, cohort_id)` and the worker key but no circuit and no sender (`hornet.rs:2499-2517`). The exit relay sees the sealed cell and can resubmit a copy in the same tick and cohort through a circuit of its own; relay dedup is per circuit and will not stop it. Whether the worker deduplicates was not checked.

14. **`pq_root` has four unrelated meanings and no verifier.** CONFIRMED.
    It is a hash of the onion keys in `hornet.rs:2158`, a hash binding a session nonce to an X448 key in `dragons-breath/.../wire.rs:301-307,329`, a KDF output in `roster.rs:184`, and an operator-supplied value on chain (`dreggference-program/src/ed448_slash.rs:131-135`). `verify_descriptor` only recomputes `OperatorId` from it (`node.rs:328-336`). The identity's name suggests post-quantum rooting; the code gives none. Related: the `DRGNET01` pinned policy checks `operator_id` and nothing else (`transport.rs:424-436`), so roles, epoch and domain of the presented descriptor are unconstrained, and no code in the files searched compares `EpochDirectory::root()` with an on-chain value (`bonded_dregg` is whatever the directory's builder supplied, `node.rs:370-374`).

15. **`DRGNDID1` gaps.** CONFIRMED.
    The proof-of-possession preimage omits program id and cluster (domain map above). The on-chain identity stores no ML-KEM key or hash, so the onion and transport KEM keys are not anchored on chain. The JavaScript decoder treats `219` B as a full account while Rust requires `251` (`app.js:142`, `ed448_slash.rs:176,195`).

16. **`DRGENV01` carries unauthenticated evidence.** CONFIRMED.
    `aux_evidence` (up to 16 MiB) is covered by no signature and `verify` never relates it to `payload_digest` (`slash.rs:290-311`). Failure: a relay of envelopes swaps the evidence and `verify` still passes; any binding must be re-derived by each consumer.

17. **`DRGNET01` does expensive work before it knows the peer.** CONFIRMED (small).
    `accept_server` performs an Ed448 verification (if client auth is present), an X448 exchange, an ML-KEM encapsulation and an Ed448 signature before reading the confirm tag (`transport.rs:572-639`); an unauthenticated peer triggers all of it with 1281 arbitrary bytes that pass `validate_ek`.

18. **Documentation that disagrees with code.**
    `conveyor.rs:128` gives the sealed-box overhead as 72 B; the code constant is 1160 (`hornet.rs:109`). `conveyor.rs:700-701` names a `process_sphinx_setup` endpoint and a Decaf448 Sphinx setup that do not exist (the pools call `setup_single_hop_pq`). `dead_drop_net.rs:2,18` name `DRGHOR01`. `lib.rs:5` announces four layers and lists six. `hornet.rs:1-2` calls the design active-tagging-immune without the reply-direction qualification of F7. The Lean coded-recovery theorems interpolate a polynomial code, while `coded.rs:262-274` implements a systematic Cauchy matrix code: the K-of-N property is the same, the object is not.


---

## Layer 3: Verifiable Inference and Dispute Courts

Scope: signed stream receipts, query authorizations, the `Dispute58` column court, bond-direct slashing, chunked
`ML-DSA-44` / `Ed448` verification jobs, on-chain registry accounts, client sketch files, the `DRGBIN01` framing, and
the C++ worker twins. All cells below come from the source files cited. `?` marks a cell that could not be
determined, with what was checked. Payment objects (`DRGTAB01`, `DTIK0001`, `DVCH0001`, `DRGPOOL2`, `DRGSESS/BIND/v1`,
`DPW/TABOPEN/v1`) belong to Layer 1; only their touch points are noted here.

Shorthand: `wire` = `dreggference/crates/dreggference-wire/src`, `node` = `dreggference/crates/dreggference-node/src`,
`prog` = `dreggference/crates/dreggference-program/src`, `court` = `dreggference/crates/dreggference-col-dispute/src/lib.rs`,
`cd` = `hfhss/crates/hfhss-wire/src/col_dispute.rs`, `cpp` = `dark-pouw/dark-pouw-worker.cpp`.

### 1. Tag registry

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGCONF5` (8 B ASCII, no padding, bytes 0..8) | on-chain account discriminator (`ProtocolConfig`, PDA `["config"]`) | 174 B: disc 8, authority 32, dregg_mint 32, builder_treasury 32, col_dispute_program_id 32, treasury_bps u16, slash_bps u16, unbond_slots u64, challenge_window_slots u64, max_bond_cap u64, min_operator_bond u64, dregg_decimals u8, bump u8; all LE (`wire/protocol.rs:384,416-436`) | none | Created once by the program upgrade authority (`prog/processor.rs:266-363`, checks the loader `ProgramData` account) | CLASSICAL ONLY (Solana transaction signature, Ed25519) | `handle_init_config` `prog/processor.rs:266` -> `load_config` `prog/processor.rs:142` (every instruction) | `[Mechanized] dreggference/lean/Dreggference/VaultInvariants.lean:protocolConfig_encoded_length` (length only) | Canonical |
| `DRGMODL2` (8 B, bytes 0..8) | on-chain account discriminator (`ModelRecord`, PDA `["model", model_id_le8]`) | 206 B: disc 8, model_id u64, registrar 32, ptq1_merkle_root 32, dim_m/k/n/r u32 x4, num_layers u32, block_admissible_flag u8, creator_royalty_pubkey 32, royalty_bps u16, bump u8, w_mat_root 32, h_mat_root 32, case_a_len u32, scale_mode u8, scale_shift_s i8 (`wire/protocol.rs:614-646`) | none (roots inside are SHA-256 / TurboSHAKE256 Merkle roots) | `REGISTER_MODEL` requires `cfg.authority` signer (`prog/processor.rs:405-408`); `DISPUTE_WINNING_TILE` (permissionless) clears `block_admissible_flag` (`prog/processor.rs:484-595`) | CLASSICAL ONLY (transaction signature) for writes; the tile dispute is `PQ (pure hash)` | `handle_register_model` `prog/processor.rs:366` -> `load_model` `prog/processor.rs:161`, `open_bond_dispute` `prog/bond_dispute.rs:256` | `[Mechanized] VaultInvariants.lean:modelRecord_encoded_length` (length); manifest opening in `Manifest.lean:manifest_binding_extractor_sound` | Canonical |
| `DRGOPBD4` (8 B, bytes 0..8) | on-chain account discriminator (`OperatorBond`, PDA `["operator", operator]`) | 168 B: disc 8, operator 32, vault 32, bonded_amount u64, unbonding_amount u64, unbond_requested_slot u64, unbond_ready_slot u64, withdraw_locked_until_slot u64, epochs_clean u64, reputation_weight u128, slashed_count u32, active_challenges u32, active_disputes u32, total_slashed u64, auto_compound u8, active u8, bump u8, vault_bump u8, last_clean_epoch u64 (`wire/protocol.rs:717-747`) | none | Operator transaction signature for bond/unbond; program logic for slashing | CLASSICAL ONLY (transaction signature) | `handle_bond_operator` `prog/processor.rs:598` -> `load_bond` `prog/processor.rs:177`; mutated by `open_bond_dispute`, `settle_bond_slash`, `open_fraud`, `finalize_fraud`, and `pq_tab::open` / `open_anon_pool_tab` (raise `withdraw_locked_until_slot` to `tab_withdraw_lock_slot`) | `[Mechanized] VaultInvariants.lean:operatorBond_encoded_length`, `dispute_lock_blocks_withdrawal`; `lean/Spec/Dispute58.lean:bond_direct_unbond_extension_prevents_escape` (abstract state, not the byte layout) | Canonical |
| `DRGBDC01` (8 B, bytes 0..8) | on-chain account discriminator (`BondDisputeRecord`, PDA `["bondcase", dispute58_pda]`) | 153 B: disc 8, worker 32, challenger 32, dispute58_pda 32, receipt_digest 32, issued_slot u64, deadline_slot u64, bump u8 (`wire/receipt.rs:448-462`) | none | Created by `OPEN_BOND_DISPUTE` after Ed25519 precompile + consumed `ML-DSA-44` job; signs the CPI into the court as a PDA | PQ (ML-DSA-44) for the evidence that creates it, conjunctive with Ed25519; see Findings 1-4 for what this does not cover | `open_bond_dispute` `prog/bond_dispute.rs:383-396` -> `load_bond_record` `prog/bond_dispute.rs:175`; the court recognises the literal at `court:521` | `[Mechanized] lean/Spec/Dispute58.lean:lockOnDisputeOpen`, `unbond_eq_open_races_court` (abstract) | Canonical. Same 8 bytes hand-typed in the court (`court:521`) instead of importing `BONDCASE_DISC` |
| `DRGOPSL1` (8 B, bytes 0..8) | on-chain account discriminator (replay marker, PDA `["opslash", worker, digest]`) | 16 B: disc 8, tag u8 (`1` for bond-direct, the job purpose `2`/`3` for Ed448 fraud), 7 zero bytes (`prog/bond_dispute.rs:489-506`, `prog/ed448_slash.rs:613-630`) | digest in the seed is SHA-256 | Existence only | PQ (pure hash) | `settle_bond_slash` `prog/bond_dispute.rs:489`, `finalize_fraud` `prog/ed448_slash.rs:611` -> `settle_bond_slash:485`, `release_bond_dispute:551`, `open_fraud:257` | `[Mechanized] dreggference/lean/Dreggference/BondSlash.lean:second_slash_refused` | Canonical |
| `DRGD5801` (8 B, bytes 0..8) | on-chain account discriminator (`Dispute58State`, court-owned PDA) | 1,248 B; offsets in `cd:1351-1386`: magic 8, status u8, fault_kind u8, case_kind u8, scale_mode u8, scale_shift_s i8, bump u8, coarse_count u8, fine_count u8, receipt_digest 32, worker 32, challenger 32, source_record 32, w_mat_root 32, h_mat_root 32, query_root 32, ksk_root 32, y_root 32, b_star_root 32, col_root 32, ksk_row_root 32, m_rows u32, dim_k u32, dim_n u32, case_a_len u32, row_t u32, col_j u32, b_star_val u64, y_val u64, target_val u64, deadline_slot u64, total_steps u32, picked_chunk u32, coarse_sums 65 x u64, fine_sums 33 x u64 | SHA-256 Merkle openings (`DPW/*` domains, `cd:600-617`) | Role-bound transaction signers (`court:458-476`); PDA seeds `["dispute58", source_program, worker, receipt_digest, challenger]` for CPI opens, `["dispute58", worker, SHA-256(open_body)]` for standalone opens (`court:127-167`) | PQ (pure hash) for the adjudicated arithmetic; every move is authenticated by a CLASSICAL ONLY Solana Ed25519 transaction signature | `init_dispute_state` `cd:1510` via `handle_open` `court:191` -> `apply_*` `cd:1556-2090`; read by `proven` / `exonerated` / `dispute58_blocks_release` `prog/bond_dispute.rs:165-239` | `[Mechanized] lean/Spec/Dispute58.lean:two_round_court_cheater_always_slashed`, `two_round_court_honest_worker_exonerated`, `bisect_court_false_claim_slashed_or_collision`; `dreggference/lean/Dreggference/ColDispute.lean:dispute58_two_round_cheater_always_slashed`. Timeouts, bonds and PDA seeds are not modeled | Canonical |
| `DRGD58CL` (8 B, bytes 0..8) | on-chain account discriminator (closed-dispute tombstone) | 16 B: magic 8, status u8, fault_kind u8, 6 zero bytes (`court:414-420`) | none | Written by `CLOSE_DISPUTE` (permissionless once terminal) | PQ (pure hash) | `handle_close` `court:356` -> blocks re-creation of the same PDA (`court:207-208`); host `tombstone_verdict` `node/stream_dispute.rs:2156` | `[Unmodeled]` | Canonical. Not written for a CPI-opened dispute that ends `ExonerateWorker` (`court:408`): that PDA is closed and can be re-opened |
| `DRGD58OP1` (9 B ASCII, hash-domain prefix and message prefix) | hash domain + signed statement (standalone court open) | Message 41 B = `"DRGD58OP1"` (9) + SHA-256(`"DRGD58OP1"` + court_program_id 32 + open_body 274). `open_body` = scale_mode u8, scale_shift_s i8, receipt_digest 32, worker 32, w_matrix_root 32, h_matrix_root 32, query_root 32, ksk_root 32, y_root 32, b_star_root 32, m_rows u32, dim_k u32, dim_n u32, case_a_len u32 (`cd:750-800`) | SHA-256 | Worker Ed25519 over the 41 B message, checked through the Solana `Ed25519SigVerify` precompile (`court:70-105`, `cd:914-961`) | CLASSICAL ONLY (Ed25519); there is no `ML-DSA-44` leg | `produce_packed_row_d58_sigs_and_defenses` `node/stream_dispute.rs:3075`, called from `node/http_node.rs:2019` -> `require_standalone_open_sig` `court:70`; host `StandaloneDispute58Proof::verify` `node/stream_dispute.rs:3171` | `[Unmodeled]` | Canonical for the standalone path; its verdict has no stake consumer (Finding 6) |
| `DRGD58P1` (8 B, bytes 0..8) | file/blob format (standalone proof inside `FraudProofEnvelope.aux_evidence`) | 8 + 4 + 4 + 4 + a + 4 + b B: magic, row_slot u32, col_j u32, ed25519_ix_len u32, ed25519_ix data (a), open_ix_len u32, open_ix data (b) (`node/stream_dispute.rs:3216-3228`) | none | Inherits the Ed25519 `DRGD58OP1` signature it carries | CLASSICAL ONLY (Ed25519) | `StandaloneDispute58Proof::to_aux_evidence_bytes` `node/stream_dispute.rs:3216` -> no decoder in the tree (`rg DRGD58P1` finds only the encoder) | `[Unmodeled]` | Dead weight: no consumer |
| `DRGCCS01` (8 B) | on-chain account discriminator expected by the court for a second CPI source (`["chcase", dispute58_pda]`) | ? (no struct in the tree; `rg "chcase\|DRGCCS01"` finds only `court:519-520` and a JS doc viewer) | none | n/a | unauthenticated | no producer -> `court:519` accepts it as a valid `OPEN_FROM_PROGRAM` source record | `[Unmodeled]` | Legacy/Retire: accepted by live code, produced by nothing |
| `DRGMLJB1` (8 B, bytes 0..8) | on-chain account discriminator (`ML-DSA-44` job, kind `StreamReceipt`, PDA `["mldsajob", digest, owner]`) | 4,040 B: disc 8, state u8, bump u8, owner 32, operator 32, receipt_digest 32, cursor 202, payload = pk 1,312 + signature 2,420 (`wire/pq_receipt.rs:126-136`, `wire/mldsa44.rs:25-28`) | SHA-256 of pk for the pin check | `ML-DSA-44` verification of `"DRGCHN/SATTS/v1" + digest` under context `dreggference/stream-receipt`, run a few rows per transaction; key must hash to `OperatorNodeIdentity.mldsa44_pk_hash` (`prog/pq_receipt.rs:144-162`) | PQ (ML-DSA-44) | `open` / `write` / `step` `prog/pq_receipt.rs:41-140` -> `consume_accepted` `prog/pq_receipt.rs:199`, called at `prog/bond_dispute.rs:434` | `[Unmodeled]` (no Lean file mentions the job or `ML-DSA`; checked `lean/Spec`, `dreggference/lean`) | Canonical |
| `DRGMLJF1` (8 B, bytes 0..8) | on-chain account discriminator (same job, kind `FraudStatement`) | 4,040 B, identical layout; the digest field holds `fraud_stmt_digest` | SHA-256 | `ML-DSA-44` over `"DRGCHN/FSTMT/v1" + digest` under context `dreggference/fraud-stmt` | PQ (ML-DSA-44) | `open_fraud_stmt` `prog/pq_receipt.rs:47` -> `consume_statement_pq_jobs` `prog/ed448_slash.rs:328` | `[Unmodeled]` | Canonical; worker, M31 droplet and M61 SCRAPE producers emit real attestations |
| `DRGEDJB1` (8 B, bytes 0..8) | on-chain account discriminator (`Ed448Job`, PDA `["ed448job", digest, owner]`) | 1,623 B: disc 8, purpose u8, state u8, sig_index u8, bump u8, owner 32, operator 32, digest 32, challenger_bond u64, stmt_b 121, sig_b 114, cursor 1,272 (`wire/ed448_slash.rs:223-238`, `identity/crates/dregg-id/src/ed448.rs:350`) | SHA-256 (job digest) | Strict RFC 8032 Ed448 verification stepped in place; fraud jobs additionally require one consumed `DRGMLJF1` per statement | PQ-conjunctive for fraud jobs (Ed448 AND ML-DSA-44); CLASSICAL ONLY (Ed448) for the proof-of-possession purpose | `register_node_id` `prog/ed448_slash.rs:105`, `open_fraud` `:221` -> `step` `:456`, `finalize` `:533` | `[Mechanized] lean/Spec/Dispute58.lean:equivocation_or_fault_witness_never_slashes_honest`, `lean/Spec/CourtNoFramingReduction.lean:court_no_framing_reduction` (abstract signature scheme; the job account and cursor are not modeled) | Canonical |
| `DRGNDID1` (8 B, bytes 0..8; also the Ed448 context string of the proof of possession) | on-chain account discriminator (`OperatorNodeIdentity`, PDA `["nodeid", operator]`) + signature context | 428 B: disc 8, operator 32, operator_id 32, ed448_pk 57, x448_pk 56, pq_root 32, verified u8, bump u8, mldsa44_pk_hash 32, prev_operator_id 32, prev_ed448_pk 57, prev_pq_root 32, prev_mldsa44_pk_hash 32, rotated_at_slot u64, prev_valid_until_slot u64, generation u64 (`wire/ed448_slash.rs:176-191`) | SHA-256 (`mldsa44_pk_hash`) | Operator transaction signature + Ed448 proof of possession over the 164 B `"DRGNDID1/POP"` message | CLASSICAL ONLY (Ed25519 transaction signature + Ed448). The `ML-DSA-44` pin it stores is never proven possessed | `register_node_id` `prog/ed448_slash.rs:105` -> `load_node_id` `:58` (used by both job families) | `[Unmodeled]` | Canonical |
| `DRGCFLT1` (8 B, first bytes of the witness; byte 8 is the variant) | wire blob (computational fault witness appended to `OPEN_ED448_FRAUD_SLASH`) | 9..600 B: magic 8, variant u8 (`1` Freivalds strip over M31, `2` signed droplet response, `3` SCRAPE parity over M61), variant body (`wire/ed448_slash.rs:401-426,1119-1135`) | BLAKE3 single-chunk, SHAKE256 | Self-verifying; bound to `FraudStatement.payload_digest` | PQ (pure hash) | `build_droplet_freivalds_statement_and_witness` `wire/ed448_slash.rs:1141`, `build_fountain_scrape_statement_and_witness` `:1255` -> `verify_comp_fault_witness` `:1119`, called at `prog/ed448_slash.rs:409` | `[Mechanized] lean/Spec/CourtNoFramingReduction.lean:extractFault_valid`, `court_no_framing_reduction` (abstract witness predicate) | Canonical. No variant covers `CorruptStreamColumn` (Finding 5) |
| `DRGSLSH1` (8 B magic at bytes 0..8 of the statement; the same bytes are the Ed448 context string) | signed statement (`FraudStatement`) | 121 B: magic 8, kind u8, epoch u64, session_id 32, round_or_step u64, accused_operator 32, payload_digest 32 (`identity/crates/dregg-id/src/slash.rs:87-110`); signed form 235 B with the 114 B Ed448 signature | none over the statement (signed directly) | Ed448 with context `DRGSLSH1`; on chain additionally `ML-DSA-44` via `DRGMLJF1` | CLASSICAL ONLY (Ed448) for every off-chain verifier (`verify_signed_statement` `slash.rs:172`, `verify_stream_column_envelope` `node/worker_ed448.rs:400`); PQ-conjunctive only inside `OPEN_ED448_FRAUD_SLASH` | `FraudStatement::sign` `slash.rs:163`, `WorkerStreamReceipt::sign_commitment` `node/worker_ed448.rs:365` -> `classify_fraud_body` `prog/ed448_slash.rs:374`, `begin_statement_cursor` `slash.rs:215` | `[Mechanized] lean/Spec/Dispute58.lean:ed448_slash_wire_constants` (121 B), `single_sig_fraud_statement_slashes_honest_floor`; `CourtNoFramingReduction.lean:Stmt` | Canonical (owned by the identity crate; listed here because the dispute path consumes it) |
| `DRGCHN/SRCPT/v1` (15 B hash-domain prefix) | hash domain (L1 `StreamReceipt` digest) | Preimage 15 + 232 B. Receipt body 232 B: tab 32, worker Ed25519 key 32, model_id u64, matrix_idx u32, m_rows u32, seq u64, issued_slot u64, query_root 32, ksk_root 32, y_root 32, b_star_root 32, fee u64 (`wire/receipt.rs:121-138`). Signed wire 4,028 B = body + Ed25519 sig 64 + ML-DSA pk 1,312 + ML-DSA sig 2,420 (`node/stream_dispute.rs:84`) | SHA-256 | Ed25519 + `ML-DSA-44`, both over the `SATTS` message | PQ (ML-DSA-44), conjunctive with Ed25519, for slashing evidence | `SignedStreamReceipt::sign_with` `node/stream_dispute.rs:195`, from `execute_query` `node/http_node.rs:1598` -> `open_bond_dispute` `prog/bond_dispute.rs:284-295`, client `verify_against_client_auth` `node/stream_dispute.rs:224` | `[Unmodeled]` (the receipt preimage appears in no Lean file) | Canonical for the on-chain path |
| `DRGCHN/SRCPT/v2` (15 B hash-domain prefix) | hash domain (off-chain worker `WorkerStreamReceipt` digest) | Preimage 15 + 289 B. Body 289 B: channel 32, worker Ed448 key 57, model_id u64, matrix_idx u32, m_rows u32, seq u64, issued_slot u64, query_root 32, ksk_root 32, y_root 32, b_star_root 32, fee u64, SHA-256(ML-DSA pk) 32 (`node/worker_ed448.rs:198-213`). Wire 4,135 B = body + Ed448 sig 114 + pk 1,312 + sig 2,420; compact 2,823 B omits the pk | SHA-256 | Ed448 (empty context) + `ML-DSA-44`, both over the `SATTS` message | PQ (ML-DSA-44) conjunctive with Ed448 for client acceptance; not accepted by any on-chain instruction | Rust `WorkerStreamReceipt::sign_with` `node/worker_ed448.rs:232`; C++ `sign_stream_receipt` `cpp:323-360` -> `WorkerStreamReceipt::from_bytes` / `verify_worker_sig` `node/worker_ed448.rs:243-320` | `[Unmodeled]` | Duplicated/Fragmented with `SRCPT/v1`: the two are parallel formats for two key types, not successive versions. Hand-encoded twice (Rust, C++) |
| `DRGCHN/SATTS/v1` (15 B message prefix) | signed-message domain | 47 B = prefix 15 + receipt digest 32 (`wire/receipt.rs:206-211`) | (digest is SHA-256) | Ed25519, Ed448 and `ML-DSA-44` all sign these same 47 bytes; the ML-DSA leg uses context `dreggference/stream-receipt` | n/a (domain) | `stream_attest_message` `wire/receipt.rs:206`; C++ `cpp:345-347` -> `prog/bond_dispute.rs:286`, `prog/pq_receipt.rs:156` | `[Unmodeled]` | Canonical. One domain serves both receipt versions and three signature schemes |
| `DRGCHN/QAUTH/v1` (15 B message prefix) | signed message (client query authorization) | 135 B = prefix 15 + tab 32 + seq u64 + query_root 32 + ksk_root 32 + min_slot u64 + fee u64 (`wire/receipt.rs:61,81-98`). L1 wire 216 B (body 120 + Ed25519 key 32 + sig 64, `node/stream_dispute.rs:80`); off-chain wire 291 B (body 120 + Ed448 key 57 + sig 114, `node/worker_ed448.rs:56`, `cpp:78-79`) | none (signed directly) | Ed25519 on L1, Ed448 off chain | CLASSICAL ONLY (Ed25519 or Ed448) | `SignedStreamQueryAuth::sign` `node/stream_dispute.rs:101`, `WorkerQueryAuth::sign` `node/worker_ed448.rs:95` -> `require_signed` `prog/bond_dispute.rs:288-295`; C++ `parsed_qauth::parse_and_verify` `cpp:302-318` | `[Unmodeled]` | Canonical; hand-encoded in Rust and C++ |
| `DRGCHN/FSTMT/v1` (15 B message prefix) | signed-message domain (operator's PQ attestation of its own fraud statement) | 47 B = prefix 15 + SHA-256(`"dreggference/fraud-stmt/digest/v1"` + 121 B statement) (`wire/pq_receipt.rs:34-36,104-114`) | SHA-256 | `ML-DSA-44`, context `dreggference/fraud-stmt` | PQ (ML-DSA-44) | `ReceiptPqKey::attest_fraud_statement` `node/receipt_pq.rs:68` (only caller: `sign_commitment_pq` `node/worker_ed448.rs:1064`, itself uncalled) -> `begin_job` `prog/pq_receipt.rs:144` | `[Unmodeled]` | Canonical on chain; producer unreachable in shipped flows (Finding 5) |
| `DRGSKT03` (8 B file magic, bytes 0..8) with `DRGSKT03/SIGN/v1` (16 B hash-domain prefix) | retired file format (`ModelSketchBundle` test fixture) | 104 B header followed by the legacy whole-model body described in `node/inference.rs` | SHA-256 (`DRGSKT03/SIGN/v1` + body) | Optional, unpinned Ed25519 in the legacy decoder | CLASSICAL ONLY (Ed25519) when signed; unauthenticated otherwise | `cfg(test)` builder/writer -> `load_file`; no production caller | `[Unmodeled]` | Legacy/Retire: replaced by `DRGSKT04`; production generation removed |
| `DRGSKT04` (8 B; file header magic and trailing footer magic) | file format (indexed direct/packed sketch cache) | header 16 B; back-to-back entry bodies; name/kind/offset/len/digest index; 64 B footer with index digest and trailing magic (`node/dsketch.rs`) | BLAKE3 derive-key (`DRGSKT04 entry v1`, `DRGSKT04 index v1`) | Integrity digests only; no signature or key. Packed entries additionally require GGUF weight-digest and packed-layer parity; direct entries require exact worker-layer equality | unauthenticated local cache holding private probes | `build_dsketch_from_gguf` / `build_direct_dsketch_from_ptq1` -> `DsketchReader`; packed `DpwPackedGpuClient::load_dsketch`, `query --dsketch`, and retiring consumers in `node/{dpw_packed_gpu,main}.rs` | `[Unmodeled]` | Canonical for production client sketch caches |
| `DRGWSG01` (8 B, bytes 0..8 of the journal) with `DRGWSG01/rec` (12 B BLAKE3 input prefix) | journal (worker anti-equivocation log) | header 105 B: magic 8, worker Ed448 key 57, epoch u64, pq_root 32; records 243 B: kind u8 (`1` commitment, `2` retired), channel 32, seq u64, issued_slot u64, y_root 32, payload_digest 32, Ed448 signature 114, tag 16 = first 16 bytes of BLAKE3(`"DRGWSG01/rec"` + payload) (`node/worker_ed448.rs:45-51,455-482`) | BLAKE3 (unkeyed, truncated to 16 B) | none; exclusive `flock` on the file | unauthenticated (corruption check only; anyone who can write the file can recompute tags) | `encode_commitment_frame` / `append_journal` `node/worker_ed448.rs:464,1054` -> `open_persistent` `:617-829` | `[Unmodeled]` | Canonical |
| `DRGBIN01` (8 B; present only as the first 8 bytes of an HTTP `POST /bin` body, absent from raw TCP frames) | wire frame | 16 B frame header: stream_id u32, op u8, flags u8, matrix_idx u16, payload_len u32, reserved 4 (written as zero, not checked on read); payload <= 32 MiB (`node/binwire.rs:28-30,86-143`). HTTP body = magic 8 + one frame | none | none at the frame level; payloads carry their own signatures | unauthenticated | `DrgBinFrame::write_to` / `encode_http_body` `node/binwire.rs:86,146` -> `read_from` / `decode_http_body` `:105,153`; dispatch in `node/http_node.rs` (`unknown DRGBIN01 opcode` at `:2623`) | `[Unmodeled]` | Canonical. The session bind (`DRGSESS/BIND/v1`) lives at `node/binwire.rs:208-223` (payment registry) |
| `DRGPACK/RCPT/v1` (15 B hash-domain prefix) | hash domain (fallback receipt digest for packed queries when the worker has no Ed448 signer) | Preimage 15 + tab 32 + seq u64 + y_batch_root 32 + b_batch_root 32 = 119 B (`node/http_node.rs:2006-2012`) | SHA-256 | none of its own; the digest is embedded in the `DRGD58OP1` statement | unauthenticated digest; CLASSICAL ONLY once wrapped in `DRGD58OP1` | `node/http_node.rs:2006` -> used as `receipt_digest` at `:2022`; no verifier recomputes it | `[Unmodeled]` | Duplicated/Fragmented: a third receipt-digest scheme beside `SRCPT/v1` and `SRCPT/v2` |
| `DPWT` (4 B, bytes 0..4) | wire bundle (`TileDisputeBundle`, admissibility / winning-tile evidence) | fixed prefix 103 B: magic 4, sigma 32, eta u64, root 32, m/k/n/r u32 x4, num_primes u8, digest_mode u8, target u64, has_proof u8; then optional proof (t,i,l,j u16 x4, su u8, sv u8, m_sub 256, a_strip len u32 + bytes, b_strip len u32 + bytes, two u8-counted 32 B paths) and a tagged opening (`hfhss/crates/hfhss-wire/src/pouw.rs:1076-1150`) | TurboSHAKE256 (ticket and Merkle), per `pouw.rs:19` | Self-verifying; no signature | PQ (pure hash) | `TileDisputeBundle::to_bytes` `pouw.rs:1076` -> `from_bytes` `pouw.rs:1152` (rejects trailing bytes at `:1249`); the on-chain `DISPUTE_WINNING_TILE` takes a different, compact 15 B body plus a staged witness account (`wire/protocol.rs:982-1031`, `prog/processor.rs:484`) | `[Mechanized] hfhss/lean/Hfhss/ConsensusTicketSound.lean:dpwt_public_verify_sound_or_collision`, `merkle_verify_sound_or_collision` (models a `DpwtCheckpoint`, not this byte layout) | Canonical in this layer as a tile-evidence bundle; the work-token / checkpoint reading of the same tag is the proof layer's |
| `DRGMAN/LEAF/v1` (14 B), `DRGMAN/NODE/v1` (14 B) hash-domain prefixes | hash domain (model manifest Merkle tree, up to 512 matrices, depth <= 9) | leaf preimage 14 + matrix_idx u32 + dim_k u32 + dim_n u32 + root 32 = 58 B; node preimage 14 + 32 + 32 = 78 B (`wire/receipt.rs:266-279`) | SHA-256 | none (commitment under `ModelRecord`) | PQ (pure hash) | `manifest_tree` `wire/receipt.rs:283` -> `manifest_root_from_path_bytes` `:322`, called at `prog/bond_dispute.rs:336,348` and `prog/processor.rs:579` | `[Mechanized] dreggference/lean/Dreggference/Manifest.lean:manifest_binding_extractor_sound`, `manifestDepthValid_unique` | Canonical |
| `DPW/RECEIPT/v1` (14 B signing prefix) | signed statement (C++/Rust worker execution receipt) | signing bytes 158 B: prefix 14, manifest_root 32, layer_idx u64, query_sha256 32, b_star_sha256 32, y_col_merkle_root 32, seq u64; wire 315 B: those fields without the prefix + Ed448 key 57 + sig 114 (`dark-pouw/stream_reinspire_constants.h:63,74-75`, `dark-pouw/dpw-receipt.cpp:785-796`) | SHA-256 (field digests) | Ed448, empty context | CLASSICAL ONLY (Ed448) | C++ `worker_receipt::sign_with` (`dark-pouw/dpw-receipt.h:107`); Rust twin `hfhss/crates/dark-pouw/src/stream_reinspire.rs:4818-4843` -> `node/dpw_packed_gpu.rs:767` | `[Unmodeled]` | Canonical for the C++ transport; overlaps in role with `SRCPT/v2` |
| `DRGWKR01`, `DRGDISP1`, `DRGCSL01`, `DRGFBA02` | none in code | n/a | n/a | n/a | n/a | No Rust, C++, GLSL or Lean definition. `DRGWKR01` appears only in `dragons-breath/README.md:76`; `DRGDISP1` and `DRGCSL01` only in `panzk/docs/studio.js:665-668` and `panzk/docs/index.html:217`; `DRGFBA02` only in prose of `dsig-v2/lean/Dsig/DarkCoord/ShieldedFbaSound.lean`, removed 2026-12-08 | `[Unmodeled]` | Legacy/Retire: documentation-only names with no producer and no consumer |

#### 1a. Domain separators and context strings under the tags above

| String (exact bytes) | Parent | Use | Source |
|---|---|---|---|
| `DRGNDID1/POP` (12 B) | `DRGNDID1` | prefix of the 164 B proof-of-possession message: prefix + operator 32 + pq_root 32 + x448_pk 56 + mldsa44_pk_hash 32; signed by Ed448 under context `DRGNDID1` | `wire/ed448_slash.rs:51-110` |
| `DRGNDID1/POPJOB` (15 B) | `DRGNDID1` | SHA-256(prefix + operator): job digest seeding the proof-of-possession `Ed448Job` | `wire/ed448_slash.rs:124-126` |
| `DRGNDID1/ROT` (12 B) | `DRGNDID1` | prefix of the 318 B rotation proof-of-possession message (program, operator, generation, replaced and new keys); signed by the new Ed448 key under context `DRGNDID1` | `wire/ed448_slash.rs` `rotate_message` |
| `DRGNDID1/ROTJOB` (15 B) | `DRGNDID1` | SHA-256(prefix + operator + generation): job digest seeding the rotation `Ed448Job` | `wire/ed448_slash.rs` `rotate_job_digest` |
| `DRGED448SLASH/E` (15 B) | `DRGEDJB1` / `DRGOPSL1` | SHA-256(prefix + kind u8 + epoch u64 + session_id 32 + round_or_step u64 + accused_operator 32): replay digest of an equivocated slot | `wire/ed448_slash.rs:131-143` |
| `DRGED448SLASH/C` (15 B) | `DRGEDJB1` / `DRGOPSL1` | SHA-256(prefix + 121 B statement): replay digest of a computational fault | `wire/ed448_slash.rs:148-154` |
| `DRGCFLT1/M31/GAMMA/v1`, `/M31/STRIP_VALUES/v1`, `/M31/COMMIT_HDR/v1`, `/M31/PAYLOAD/v1` | `DRGCFLT1` | BLAKE3 single-chunk domains of the M31 Freivalds strip witness | `wire/ed448_slash.rs:698,757,763,773` |
| `DRGCFLT1/M61/SHARE_LEAF/v1`, `/M61/SHARE_NODE/v1`, `/M61/SHARE_FLAT/v1`, `/M61/PAYLOAD/v1` | `DRGCFLT1` | BLAKE3 single-chunk domains of the M61 SCRAPE parity witness | `wire/ed448_slash.rs:919,925,1043,1099` |
| `dreggference/stream-receipt` | `DRGMLJB1` | `ML-DSA-44` context string of the receipt attestation | `wire/pq_receipt.rs:27`, `dark-pouw/dpw-receipt.h:66` |
| `dreggference/fraud-stmt` | `DRGMLJF1` | `ML-DSA-44` context string of the fraud-statement attestation | `wire/pq_receipt.rs:31` |
| `dreggference/fraud-stmt/digest/v1` | `DRGCHN/FSTMT/v1` | SHA-256 prefix of the statement digest | `wire/pq_receipt.rs:36,104-106` |
| `dreggference/mldsa44-seed/v1` | `DRGMLJB1` | SHAKE256(prefix + classical seed) -> `ML-DSA-44` key-generation seed | `node/receipt_pq.rs:6,35-37`, `wire/mldsa44.rs:916`, `dark-pouw/dpw-receipt.h:64` |
| `DREGG/ED448-COURT-SOURCE-PROG/v1` (32 B, used as a fake program address) | `DRGD5801` | source-program seed for the host-side court simulation of Ed448 receipts; never a deployed program | `node/stream_dispute.rs:1046` |
| `DPW/Q58/CHUNK/v1`, `DPW/Q58/NODE/v1`, `DPW/KSK58/CHUNK/v1`, `DPW/KSK58/NODE/v1`, `DPW/KROW/ROW/v1`, `DPW/KROW/NODE/v1`, `DPW/Y58/CELL/v1`, `DPW/Y58/NODE/v1`, `DPW/B58/CELL/v1`, `DPW/B58/NODE/v1`, `DPW/WCOL/CHUNK/v1`, `DPW/WCOL/NODE/v1`, `DPW/WMAT/COL/v1`, `DPW/WMAT/NODE/v1`, `DPW/HCOL/CHUNK/v1`, `DPW/HCOL/NODE/v1`, `DPW/HMAT/COL/v1`, `DPW/HMAT/NODE/v1` | `DRGD5801` | SHA-256 leaf / node domains of the six roots the court opens. Leaf preimages: cell = domain + cell_idx u32 + value u64; chunk = domain + row u32 + step u32 + 116 B packed 16 x 58-bit; row = domain + row u32 + root 32; node = domain + left 32 + right 32. Missing leaves are padded with 32 zero bytes | `cd:600-617,1283-1345,2121-2160`; C++ twin `cpp:160-266` |
| `dreggference/Bc-i40/v1`, `dreggference/Yq5/v1`, `dreggference/matrix-node/v1`, 4 B tags `PTC1`, `PTJ1` | older column court | declared at `cd:27-28,53-55` and duplicated at `node/inference.rs:48-50`; the deployed court program dispatches only the `Dispute58` opcodes (`court:483-635`), so no on-chain consumer of `PTC1`/`PTJ1` was found | `cd:27-55` |

### Domain-separation map

Binding legend: C = chain / cluster id, P = program id, S = slot or epoch, I = session / channel / tab id, R = role or key identity.

| Domain | Exact preimage (ordered) | C | P | S | I | R | Replay left open |
|---|---|---|---|---|---|---|---|
| `DRGCHN/SRCPT/v1` digest (`wire/receipt.rs:160-162`) | domain, tab, worker, model_id, matrix_idx, m_rows, seq, issued_slot, query_root, ksk_root, y_root, b_star_root, fee | no | no (only indirectly when `tab` is a non-zero escrow PDA; `tab` may be all-zero, `wire/receipt.rs:105`) | yes (`issued_slot`, but its value is supplied by the client, Finding 2) | tab + seq | worker key | Same operator key bonded under two deployments (two clusters, or two program ids) with a `ModelRecord` of the same `model_id` and roots: a receipt signed on one is admissible evidence on the other |
| `DRGCHN/SRCPT/v2` digest (`node/worker_ed448.rs:222-224`, `cpp:340-343`) | domain, channel, worker Ed448 key, model_id, matrix_idx, m_rows, seq, issued_slot, four roots, fee, SHA-256(ML-DSA pk) | no | no | client-supplied | channel + seq | worker key + PQ key hash | Off-chain only; cross-deployment replay as above for any off-chain arbiter |
| `DRGCHN/SATTS/v1` message (`wire/receipt.rs:206`) | domain, digest | inherits | inherits | inherits | inherits | none of its own | Three schemes and two receipt versions sign the same 47 bytes; separation between `v1` and `v2` rests only on the inner digest domain |
| `DRGCHN/QAUTH/v1` (`wire/receipt.rs:81-98`) | domain, tab, seq, query_root, ksk_root, min_slot, fee | no | no | `min_slot` (a floor, chosen by the signer) | tab + seq | none: neither the worker, the model, the matrix index nor the client's relation to the tab is bound | Any key can sign a `QAUTH` for any receipt after the fact (Finding 3); the same `QAUTH` is valid toward any worker and any matrix |
| `DRGD58OP1` (`cd:787-800`) | domain, court_program_id, scale_mode, scale_shift_s, receipt_digest, worker, six roots, m_rows, dim_k, dim_n, case_a_len | no | yes (the court id, but the id is taken from the client's request, `node/http_node.rs:2017-2018`) | no | only through `receipt_digest` | worker key | Never expires; replayable on any cluster where the same court address exists |
| `DRGCHN/FSTMT/v1` / `DRGSLSH1` statement (`identity/crates/dregg-id/src/slash.rs:93-110`) | magic, kind, epoch, session_id, round_or_step, accused_operator, payload_digest | no | no | `epoch` is a free field; no on-chain instruction compares it with the clock (`prog/ed448_slash.rs:374-419`) | session_id | accused `OperatorId` = derive(ed448_pk, pq_root) | A statement is slashable forever and under every deployment where the same identity is registered |
| `DRGNDID1/POP` (`wire/ed448_slash.rs:97-110`) | domain, operator, pq_root, x448_pk, mldsa44_pk_hash | no | no | no | n/a | operator Solana key | Replayable across deployments by the operator only (registration needs its transaction signature) |
| `DRGED448SLASH/E`, `/C` | see 1a | no | no (the marker PDA is program-scoped) | as signed | as signed | accused operator | none beyond the statement's own |
| `DRGSKT03/SIGN/v1` (`node/inference.rs`) | legacy fixture: domain, body (model_id, security_bits, count, manifest_root, entries) | no | no | no | n/a | signer key carried in the file | Retired from production; no live replay consumer |
| `DRGPACK/RCPT/v1` (`node/http_node.rs:2006`) | domain, tab, seq, y_batch_root, b_batch_root | no | no | no | tab + seq | none (no worker, model or matrix) | Two workers answering the same `(tab, seq)` with the same roots produce the same digest |
| `DRGMAN/LEAF|NODE/v1` | see table | n/a | n/a | n/a | n/a | n/a | none found (index and both dimensions are in the leaf; depth is fixed by `num_layers`) |
| `DPW/*58*` Merkle domains | see 1a | n/a | n/a | n/a | n/a | row / cell index in every leaf | none found; zero-digest padding is safe only because depth is derived from the signed dimensions (`cd:1248-1262`) |
| `DRGWSG01/rec` | domain, 227 B record payload | n/a | n/a | n/a | n/a | header binds key, epoch, pq_root | unkeyed: tags can be recomputed by anyone with file access |

### Cross-crate call graph

- Receipt, L1 form: `node/http_node.rs:execute_query` -> `node/stream_dispute.rs:produce_signed_stream_receipt` -> `wire/receipt.rs:StreamReceipt::digest` -> client `SignedStreamReceipt::verify_against_client_auth` -> `dreggference-sdk/src/bond_dispute.rs:ix_stream_receipt_sig`, `ix_open_bond_dispute` -> `prog/bond_dispute.rs:open_bond_dispute` -> CPI `court:OPEN_FROM_PROGRAM` -> `cd:init_dispute_state`.
- PQ leg: `node/receipt_pq.rs:ReceiptPqKey::attest` -> `dreggference-sdk/src/pq_receipt.rs` (job instructions) -> `prog/pq_receipt.rs:open/write/step` -> `wire/mldsa44.rs:Mldsa44Cursor` -> `prog/pq_receipt.rs:consume_accepted`.
- Court rounds: `node/stream_dispute.rs:StreamDisputeChallenger` / `StreamWorkerDefense` -> `court:process` -> `cd:apply_*`; verdict read back by `prog/bond_dispute.rs:proven` -> `prog/processor.rs:slash_operator_bond_indexed`.
- Ed448 fraud: `identity/crates/dregg-id/src/slash.rs:FraudStatement::sign` -> `dreggference-sdk/src/ed448_slash.rs:ix_open_ed448_fraud_slash` -> `prog/ed448_slash.rs:open_fraud/step/finalize` -> `prog/processor.rs:slash_operator_bond_ed448_indexed`.
- Off-chain receipt: C++ `cpp:sign_stream_receipt` or Rust `node/worker_ed448.rs:WorkerEd448Signer::sign_receipt_and_commitment` -> `node/binwire.rs:QueryPackedCompactBinResp` -> `node/stream_dispute.rs:PendingPackedDispute58Evidence::verify_admissibility`.
- Sketch: `build-dsketch` / `export-sketch` -> `node/dsketch.rs` (`DRGSKT04`) -> packed `DpwPackedGpuClient::load_dsketch` or direct `query --dsketch`; `node/inference.rs` retains only the legacy `03` test fixture.

Same bytes encoded by hand in more than one place:

1. `SRCPT/v2` body (289 B): Rust `node/worker_ed448.rs:198-213` and C++ `cpp:326-338`. Offsets agree byte for byte (0, 32, 89, 97, 101, 105, 113, 121, 153, 185, 217, 249, 257). The field at offset 113 is named `issued_slot` in Rust and written from `qauth.min_slot` in C++ (`cpp:332`); see Finding 2.
2. `QAUTH` body (120 B) and message (135 B): `wire/receipt.rs:81-98`, `node/stream_dispute.rs:149-160`, `node/worker_ed448.rs:125-136`, C++ `cpp:302-317`. Offsets agree.
3. `SATTS` message: `wire/receipt.rs:206`, C++ `cpp:345-347`.
4. `Dispute58` Merkle trees (query, KSK, Y, b*): Rust `cd:2163-2262`, C++ `cpp:160-266`. Leaf field order, LE widths (`dark-pouw/dpw-receipt.cpp:584-594`), 58-bit packing and zero-leaf padding agree.
5. The `OPEN_FROM_PROGRAM` payload: packed in `prog/bond_dispute.rs:96-130` (offsets include the opcode byte) and parsed in `court:215-262` (offsets exclude it). They agree; there is no shared struct.
6. Account discriminator `DRGBDC01`: constant in `wire/receipt.rs:40`, literal in `court:521`.
7. Ed25519 strictness helpers exist three times: `wire/protocol.rs:311-360`, `cd:813-860`, `court:36-63`.
8. `DPW/RECEIPT/v1` signing bytes: C++ `dark-pouw/dpw-receipt.cpp:785-796`, Rust `hfhss/crates/dark-pouw/src/stream_reinspire.rs:4839-4850`.
9. Older column-court domains `dreggference/Bc-i40/v1`, `dreggference/matrix-node/v1`: `cd:53-55` and `node/inference.rs:48-50`.

### Collisions, duplicates and dead weight

- Three receipt-digest schemes are live at once: `DRGCHN/SRCPT/v1` (Ed25519 + ML-DSA), `DRGCHN/SRCPT/v2` (Ed448 + ML-DSA), and `DRGPACK/RCPT/v1` (unsigned digest used when no Ed448 signer is configured). A fourth receipt, `DPW/RECEIPT/v1` (Ed448 only), rides in the same C++ reply. `v1` is not retired by `v2`; neither parser accepts the other's length (232 vs 289 B body), so there is no downgrade between them. Both `SRCPT` forms are chain-admissible: v2 carries its worker binding in dispute flag `0x10`, requires `OperatorNodeIdentity`, and consumes the accepted ML-DSA-44 job over the exact 289 B body digest without a worker Ed25519 signature.
- Comments still describe the `v2` receipt as `DRGCHN/SRCPT/v1`, `371 B` (`node/bonsai_engine.rs:5953`, `node/stream_dispute.rs:405`); the code is `v2`, 4,135 B.
- `DRGSKT03` is retired from production; `DRGSKT04` is the only binary-loaded sketch cache. The containers remain incompatible, and there is no fallback from `04` to `03`. Legacy optional-signature concerns survive only in the test fixture decoder.
- `DRGD58P1`: encoder only. `DRGCCS01`: consumer only. `DRGMLJF1` / `DRGCHN/FSTMT/v1`: canonical on-chain jobs with real worker, droplet and SCRAPE producers. `DRGWKR01`, `DRGDISP1`, `DRGCSL01`, `DRGFBA02`: no code.
- `DRGNDID1` is both an account discriminator and an Ed448 context string; `DRGSLSH1` is both a wire magic and an Ed448 context string. No ambiguity was found, since the context string and the message magic are checked independently.
- `OperatorBond.active_challenges` is written as `0` at creation and read in `WITHDRAW_UNBOND` (`prog/processor.rs:678,825`) but never incremented anywhere in the program.

### Findings

1. **Worker availability still requires retained defense data and a live responder, but the worker turn is `4,320` slots, not `150`.** `ROUND_TIMEOUT_SLOTS = 150` governs challenger turns; `WORKER_ROUND_TIMEOUT_SLOTS = 4_320` governs worker turns (`hfhss-wire/src/col_dispute.rs:553-561`). The node's packed defense cache is a bounded FIFO with default and minimum capacity `4,096` `(tab, seq)` keys (`node/http_node.rs:86-87,1119-1147`), replacing the former 256-entry/non-FIFO behavior. `defend_dispute58_with_executor` exists (`node/stream_dispute.rs:2173`), but no production binary call was found; an evicted or otherwise unavailable defense therefore still needs an out-of-tree responder. On a timeout conviction the default slash remains 50% of bonded + unbonding stake, while any `10%` finder share of that slash belongs to the proved `receipt.tab` payer, not automatically to the challenger. `MAX_CASE_SLOTS = 13_560` bounds three worker and four challenger turns.
2. **`issued_slot` is chosen by the client, so the dispute window can be placed anywhere in the future.** The Rust worker copies the request's `min_slot` into the receipt (`node/http_node.rs:1598-1603`, `:1984`); the C++ worker does the same (`cpp:332`). Neither compares it with a clock (`rg min_slot` in both files shows only equality with the `QAUTH`). On chain the window is `issued_slot - 10 <= now <= issued_slot + challenge_window_slots` (`prog/bond_dispute.rs:297-303`). Scenario: request a query with `min_slot` one month ahead, wait, open the dispute when the window starts; Finding 1 then applies with certainty, and if the operator has an unbond pending the same receipt pushes `unbond_ready_slot` to `issued_slot + unbond_slots` (`prog/bond_dispute.rs:422-430`). CONFIRMED.
3. **The `QAUTH` check in `OPEN_BOND_DISPUTE` constrains nothing.** `client_pubkey` only has to be non-zero and different from the operator (`prog/bond_dispute.rs:263-268`); it is not tied to the escrow payer, and the L1 worker path never sees a `QAUTH` at all (`execute_query` takes `min_slot` as a plain request field). Any challenger signs a matching `QAUTH` with a fresh key at dispute time. Consequence: the stated protection that a worker cannot be held to a query the client did not authorize is not enforced by this signature; what holds the worker is its own receipt alone. CONFIRMED.
4. **Closed 2026-12-08: self-challenge no longer recovers half the penalty.** Every bond-slashing path now uses `SLASH_FINDER_BPS = 1_000`: `10%` of the slash to an eligible finder and `90%` to treasury/burn (`wire/protocol.rs:352-369`). For receipt paths the finder is not simply the court challenger: `SETTLE_BOND_SLASH` and `INSTANT_SCAN_COLUMN_SLASH` require a `65 B` `PqTab` or `98 B` `PayChannel` `TabPayerProof` deriving `receipt.tab`, and pay only that payer/owner. A sybil challenger cannot capture the share; direct offender/finder equality is also rejected. Empty bodies pay no finder, and unbilled `tab == 0` receipts therefore send the whole slash to treasury.
5. **A wrong `CorruptStreamColumn` has no single-fault computational witness.** `verify_comp_fault_witness` has variants for droplet strips and SCRAPE parity only (`wire/ed448_slash.rs:1119-1135`); a `CorruptStreamColumn` commitment can be slashed only as an equivocation. The producer-side `DRGMLJF1` carriage gap is closed: packed worker bundles carry `commitment_pq_sig`, and M31/M61 fault bundles carry their own attestations into `OPEN_ED448_FRAUD_SLASH`. Remaining scenario: a worker returns one wrong projection with a valid v2 receipt and no conflicting second statement; the client still needs a computational-fault court for that column. CONFIRMED.
6. **The standalone `DRGD58OP1` court has no stake behind it and its statement is classical-only.** The only reader of a `Dispute58` verdict that moves stake requires `SOURCE_RECORD` to equal its own `DRGBDC01` PDA (`prog/bond_dispute.rs:469-478`); a standalone dispute has `source_record = 0` (`court:495`) and settles only the 0.01 SOL challenger bond (`court:425-448`, `cd:557`). The statement is Ed25519 only, never expires, and is signed for whatever court id the client names in its request (`node/http_node.rs:2017-2019`). Comments calling it a bond-slashing proof (`node/stream_dispute.rs:75,3149`) disagree with the code. CONFIRMED.
7. **Classical-only links, complete list for this layer.** `DRGCHN/QAUTH/v1` (Ed25519 / Ed448); `DRGD58OP1` (Ed25519); `DPW/RECEIPT/v1` (Ed448); `DRGSLSH1` for every off-chain verifier (Ed448); `DRGNDID1/POP` (Ed448) and the registration that pins `mldsa44_pk_hash` (Solana Ed25519 signer, no proof of possession of the ML-DSA key, `prog/ed448_slash.rs:105-174`); every court move and `CLAIM_TIMEOUT` (Solana Ed25519 signers, `court:458-476`). `DRGSKT03` no longer appears here because production generation and loading were removed; its fixture-only decoder is not a production link. The two slashing paths are conjunctive (Ed25519 or Ed448 AND pinned `ML-DSA-44`), so a forged classical signature alone cannot frame an operator. What a classical break still buys: forging the worker's transaction signature lets an attacker post losing court rounds for it, or, before the operator has registered, pin an attacker-chosen `ML-DSA-44` key and then frame it. CONFIRMED by reading; no exploit beyond the stated preconditions.
8. **Receipts and fraud statements bind neither program id nor cluster.** See the domain map. With testing features that inject faults into worker answers present in the same binaries (`node/http_node.rs:1596-1597`, `cpp` `--inject-fault-call`), a deliberately wrong receipt produced on a test deployment with the production key is valid evidence against the production bond if the model id and roots match. CONFIRMED omission; the scenario needs key reuse across deployments.
9. **Capital locking and griefing costs.** Who can open: anyone holding a worker-signed receipt (any client). Cost: 0.01 SOL court bond (`cd:557`), forfeited to the worker on exoneration, plus refundable rent; the Ed448 path costs 0.05 SOL, burned on rejection (`wire/ed448_slash.rs:65`). Cap on `active_disputes`: none except `u32` overflow (`prog/bond_dispute.rs:417-420`, `prog/ed448_slash.rs:281-284`). The court PDA is per challenger (`court:145-167`), and a CPI dispute that ends in exoneration is closed completely (`court:408`), so the same receipt can be disputed again by the same or another key until its window ends. Each open blocks `WITHDRAW_UNBOND` for at least `COURT_WINDOW_SLOTS = 13_710` (`MAX_CASE_SLOTS = 13_560` plus the 150-slot settlement cushion; `MIN_UNBOND_SLOTS = 34_110`) (`prog/bond_dispute.rs:382,421`) and forces up to three on-chain worker replies. A worker cannot lock a challenger's capital beyond the bond the challenger posted. A dispute stuck on a worker turn pins the bond until someone calls the permissionless `CLAIM_TIMEOUT` (`prog/bond_dispute.rs:226-231`). An Ed448 job nobody steps stays `RUNNING` and pins the bond until someone cranks it (`prog/ed448_slash.rs:545-547`); stepping is permissionless. CONFIRMED.
10. **Front-running.** Job and court PDAs are owner-scoped, so a copied `OPEN_BOND_DISPUTE` cannot displace the original. A copier can read every field it needs from the victim's landed transactions (receipt fields, Ed25519 signature, `ML-DSA-44` key and signature, and by Finding 3 it signs its own `QAUTH`), but it needs several transactions to finish its own `ML-DSA-44` job and always trails the victim's court rounds. SUSPECTED low impact: not verified against real transaction ordering, and the worker-controlled case is already Finding 4.
11. **Retired: `DRGSKT03` accepted unsigned and arbitrarily signed bundles.** Production no longer reads or writes this format; the old decoder and encoder are confined to the legacy test fixture. `DRGSKT04` does not claim signatures: it uses local integrity checksums, explicit GGUF/layer parity checks, and client-side file protection for its private probes.
12. **`CLOSE_DISPUTE` and `OPEN_FROM_PROGRAM` trust any program that writes the right 8 bytes.** `court:508-532` accepts any signer PDA owned by any program whose data begins `DRGCCS01` or `DRGBDC01`. The resulting dispute is namespaced by that program id and cannot reach the real bond (`prog/bond_dispute.rs:469-478`), so the effect is limited to spurious court state naming a worker who must either answer or let the caller reclaim its own bond. CONFIRMED, low impact.
13. **Rust vs C++ encoders.** No byte mismatch found in the `SRCPT/v2` body, `QAUTH`, `SATTS`, or the four `Dispute58` Merkle trees after reading both sides. One semantic difference: the Rust struct documents offset 113 as the slot of issue while both implementations write the client's floor there (Finding 2). `DPW/RECEIPT/v1` was compared for the signing layout only (158 B, same field order in both).
14. **Unbounded allocation.** `DrgBinFrame::read_from` allocates `payload_len` up to 32 MiB from an unauthenticated 16 B header before reading any payload (`node/binwire.rs:126-135`); bounded, but paid per connection. `TileDisputeBundle::from_bytes` and `QueryPackedCompactBinResp::decode` take lengths against the remaining slice before allocating (`pouw.rs:1181-1193`, `node/binwire.rs:776-817`). `DRGSKT04` caps entries at 256 MiB and 65,536 names (`node/dsketch.rs:54-56`). None found beyond the 32 MiB frame.
15. **Lean coverage.** The court's arithmetic and bisection are mechanized (`lean/Spec/Dispute58.lean`, `dreggference/lean/Dreggference/ColDispute.lean`), as are manifest binding and slash-once. No Lean file models the receipt or `QAUTH` preimages, the `ML-DSA-44` or Ed448 job accounts, the round timeout, the challenger bond, defense-data retention, or the per-challenger PDA seeds; `two_round_court_honest_worker_exonerated` assumes the worker answers every round. Findings 1-5 and 9 are therefore outside every proved statement.


---

## Layer 4: Identity, Custody and Passkey

Scope: passkey-to-tab delegation (`DRGDEL02`), custody-root pinning and the conjunctive post-quantum leg
(`keygate`), the browser session vault and snapshot latches (`panzk-passkey-wasm`), the worker-side delegation
verifier (`dreggference-node`), and the `dregg-id` fraud statement (`DRGSLSH1`).
All cells come from the Rust / Lean / JS sources cited; sizes are summed from the encoders.

Abbreviations: `LE` little-endian; `H256` SHA-256; `B3` BLAKE3; `B3K` BLAKE3 keyed hash; `Baggy` = the hash-based
signature of `qsag-core` under `BaggyParams::SHA3_128F` (`keygate/crates/keygate-solana-policy/src/passkey.rs:77`).

### 1. Framed objects (wire frames, file formats, signed statements)

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGDEL02` (8 B ASCII, wire magic at offset 0; version byte `2` at offset 8) — pinned-key bundle | wire frame | `160 + len(rp_id) + len(origin) + len(proof)` B, `+184` if a voucher is attached. Fields: magic 8, version 1 (`=2`), profile 1 (`0` Everyday80 / `1` Standard128), base u64 LE, rp_id (u32 LE len + bytes), origin (u32 LE len + UTF-8), key_commitment 32, require_uv 1 (`0/1`), stored_sign_count u32 LE, cdj_len u32 LE, pk_chan 32, epoch u64 LE, channel_id 32, spend_cap u64 LE, expiry_epoch u64 LE, proof (u32 LE len + bytes), has_voucher 1, [voucher binding 184]. `panzk/crates/panzk-passkey/src/delegation.rs:425-454` | SHA-256 (challenge, key commitment); proof-internal hashes not traced here | ZK proof (`ZkPasskeySystem::verify_spine_with_profile`) of a WebAuthn ES256 (P-256 ECDSA) assertion over the delegation challenge; no signature on the frame itself | `CLASSICAL ONLY (P-256 ECDSA inside the ZK statement)` — the module header says so itself (`delegation.rs:30-33`). PQ only when the consumer adds the `ROOT-PQ-LEG` check (keygate does, and the node's anon-pool open does; the P-256-only worker verifier was removed). | Producers: `DelegationBundle::to_bytes` `delegation.rs:425`; packers `pack_delegation_bundle` `panzk/crates/panzk-passkey-wasm/src/lib.rs:976`; test authenticator `keygate-solana-policy/src/passkey.rs:1026`. Consumers: `verify_passkey_zk_bundle` `keygate-solana-policy/src/passkey.rs:525` (via `verify_root_authorization` :774, called from `enroll_passkey_channel` `keygate/crates/keygate-broker/src/channel_vault.rs:1447`); `verify_delegation_bundle` wasm `lib.rs:1051`. | `[Mechanized] panzk/lean/PanZk/Passkey/Delegation.lean: delegationChallenge_binding_or_collision, passkey_channel_delegation_sound, encodeTabVoucherBinding_inj` (challenge, commitment and voucher binding; the outer frame codec is not modeled) | Canonical |
| `DRGDEL02` (same 8 B magic; version byte `4`) — anonymous-pool bundle | wire frame | `353 + len(rp_id) + len(origin) + len(proof)` B, `+184` with voucher. Fields: magic 8, version 1 (`=4`), profile 1, base u64 LE, rp_id (u32 LE + bytes), origin (u32 LE + bytes), require_uv 1, stored_sign_count u32 LE, cdj_len u32 LE, pk_chan 32, epoch u64 LE, channel_id 32, spend_cap u64 LE, expiry_epoch u64 LE, depth 1, pool_id 32, pool_root 32, channel_pda 32, ticket_nonce 32, chan_nym 32, nullifier 32, pq_key_id 32, proof (u32 LE + bytes), has_voucher 1, [voucher 184]. `delegation.rs:690-726` | BLAKE3 (leaf, Merkle, nym, nullifier); SHA-256 (challenge) | ZK proof of ES256 assertion + Merkle membership of `id_leaf`; conjunctive `Baggy` signature carried OUTSIDE the frame | `PQ-hybrid (Baggy AND P-256)` at both in-tree verifiers: `pq_key`/`pq_signature` are mandatory (`keygate-solana-policy/src/passkey.rs:618-619`, `dreggference-node/src/channel.rs:1591`). The frame alone is classical. | Producer: `PoolDelegationBundle::prove`/`to_bytes` `delegation.rs:604,690` (only test / `testing`-module callers: `keygate-solana-policy/src/passkey.rs:1118`, `dreggference-node/src/http_node.rs:4528` inside `mod tests`). Consumers: `verify_anon_pool_zk_bundle` `keygate-solana-policy/src/passkey.rs:608` (from `enroll_anon_pool_channel` `channel_vault.rs:1649`); `precheck_open_bundle` `dreggference-node/src/channel.rs:1580`; wasm `verify_pool_delegation_bundle` `lib.rs:1462`. | `[Unmodeled]` (no pool statement, `id_leaf`, nullifier or `PQBIND` in `panzk/lean`) | Canonical. Doc drift: comments still say "v3" (`delegation.rs:556,689,728`; `channel_vault.rs:275`) while the constant is `4` (`delegation.rs:84`). |
| `DVCH0001`-led voucher binding (embedded in `DRGDEL02`, no own magic beyond the voucher's) | wire sub-frame | 184 B: voucher 108 (`"DVCH0001"` 8, tab_id 32, allowance_id 32, tick u32 LE, preimage 32), chain_id 32, pay_root 32, max_ticks u32 LE, unit_price u64 LE. `delegation.rs:327-335` | Keccak-256 PayWord (in `dregg-tab`) | hash-chain preimage: `H^tick(preimage) == pay_root` (`delegation.rs:316`) | `PQ (pure hash)` | `TabVoucherBinding::encode` `delegation.rs:327` -> `TabVoucherBinding::decode` :339, `verify_payword` :316 | `[Mechanized] Delegation.lean: decodeTabVoucherBinding_encodeTabVoucherBinding, decodeTabVoucherBinding_iff, verifyScopedTabVoucher_sound` | Canonical (the `DVCH0001` frame itself belongs to the payment layer) |
| `DRGSNAP1` (8 B ASCII magic at offset 0 of the PLAINTEXT; version byte `1`) | file format (AES-256-GCM sealed) | Plaintext: magic 8, version 1, epoch u64 LE, revision u64 LE, checkpoint_count u16 LE, checkpoints `176 * n` (tab_id 32, allowance_id 32, chain_id 32, pay_root 32, max_ticks u32 LE, tick u32 LE, unit_price u64 LE, preimage 32), has_active 1 [+32], has_steering 1 [+ layer u16, scale i32, label_len u16 + label, coords_len u16 + 2*coords], kv_count u16 LE, kv entries `76 * k`, note_len u32 LE + note. Minimum `35 B`. Sealed blob = nonce 12, ciphertext, tag 16. Bounds: 256 checkpoints, 256 kv entries, 4096 coords, 64 KiB note. `panzk/crates/panzk-passkey-wasm/src/chan.rs:666-743`, `2040-2046` | SHA-256 (latch digest), HKDF-SHA256 (key) | AES-256-GCM under `vault_key`, AAD `"DRGCHN/SNAPSHOT-AAD/v1" || epoch || pk_chan`; rollback gate = HMAC-SHA256 latch anchor (see `SNAP-LATCH`) | `symmetric only` (key root is the WebAuthn `prf` output of the authenticator) | `Session::snapshot_seal` `chan.rs:1832` -> `Session::snapshot_open` `chan.rs:1878`; wasm exports `lib.rs:779-860` | `[Unmodeled]` (only the HKDF info labels are in `Delegation.lean: hkdf_domain_infos_disjoint`) | Canonical and LIVE. `DRGSNAP2` did not replace it (see next row). |
| `DRGSNAP2` (no magic, no encoder; appears only as the prefix of nine domain strings and as an AAD literal in a test) | protocol name (belt-latched seal attempt) | No frame. `begin_snap2_attempt` returns `chan_nym 32, epoch 8, msg_digest 32, retry_salt 32, aead_nonce 12, sealed belt 193, floor_quorum 8, retry flag 1` as length-prefixed fields (`lib.rs:1389-1398`). | BLAKE3, HKDF-SHA256 | 2-of-N distinct-vendor Ed25519 countersignatures (`verify_quorum_floor` / `verify_quorum_commit`) | `CLASSICAL ONLY (Ed25519 quorum attestations)` | `Session::begin_snap2_attempt` `chan.rs:1298`, `commit_snap2_attempt` :1490, `sync_superseded_belt` :1431. Nothing in the tree seals a `DRGSNAP2` ciphertext: the returned `aead_nonce` is consumed only by a test that calls `vault_seal(..., b"DRGSNAP2", ...)` (`panzk/crates/panzk-passkey-wasm/tests/chan.rs:1042`). | `[Unmodeled]` | Incomplete: latch and quorum logic exist, the snapshot format does not. |
| `DRGBLT2\0` (7 ASCII + 1 NUL = 8 B magic at offset 0) | file format (sealed belt record) | 117 B idle / 193 B latched: magic 8, chan_nym 32, nonce 12, ciphertext 49 or 125 (inner `QSAGBLT1` state), tag 16. `chan.rs:73,86-91,1139-1161` | BLAKE3 keyed (nonce), HKDF-SHA256 (key) | AES-256-GCM, AAD `"DRGSNAP2/BELT-WAL-AAD/v1" || chan_nym`; nonce re-derivation checked on open (`chan.rs:1185-1192`) | `symmetric only` | `Session::seal_belt_state` `chan.rs:1139` -> `unseal_belt_state` :1163 / `restore_belt_state` :1224 | `[Unmodeled]` | Canonical (browser-side twin of keygate's `FsBeltWal` file, which uses a different envelope) |
| Snapshot latch anchor (no magic) | file format / host-retained record | 64 B: epoch u64 LE, revision u64 LE, checkpoint_seq u64 LE, checkpoint_cum_fee u64 LE, tag 32. `chan.rs:147-155` | HMAC-SHA256 | `tag = HMAC(latch_key, "DRGCHN/SNAP-LATCH/v1" || epoch || pk_chan || revision || seq || cum_fee || H256(plaintext))` (116 B message), `chan.rs:1555-1582`. The tag is NOT verified when the anchor is installed (`enforce_latch_anchor` :1666), only compared when a snapshot of equal revision is opened. | `symmetric only` | `compute_latch_anchor` `chan.rs:1555` -> `enforce_latch_anchor` :1666, `snapshot_open` :1901-1939; host path `session_restore_anchored` `lib.rs:599` | `[Unmodeled]` | Canonical |
| Channel-key wrap blob (no magic) | file format | 60 B: nonce 12, ciphertext 32 (`sk_chan`), tag 16. `chan.rs:975-987` | HKDF-SHA256 | AES-256-GCM under `wrap_key`, AAD `"DRGCHN/CHANWRAP-AAD/v1" || epoch || pk_chan` | `symmetric only` | `Session::open` `chan.rs:975` -> `Session::restore_raw` :1584 | `[Unmodeled]` (label only) | Canonical |
| `DRGSLSH1` (8 B ASCII; used twice: statement magic at offset 0 AND RFC 8032 Ed448 context string) | signed statement | 121 B: magic 8, kind 1 (`1..=7`), epoch u64 LE, session_id 32, round_or_step u64 LE, accused_operator 32, payload_digest 32. Signature 114 B separate. `identity/crates/dregg-id/src/slash.rs:86-110` | none in the statement (payload is pre-hashed by callers); `OperatorId = B3(domain 12 || ed448_pk 57 || pq_root 32)` `identity/crates/dregg-id/src/node.rs:45` | Ed448ctx(`"DRGSLSH1"`, statement), strict verify (`slash.rs:174`) | `CLASSICAL ONLY (Ed448)`. `pq_root` enters only the `OperatorId` hash; no post-quantum signature is ever checked on a fraud statement. | `FraudStatement::sign` `slash.rs:163` -> `verify_signed_statement` :174, `verify_equivocation` :239, cursor forms :211/:224. Cross-crate users: `dragons-breath-core/src/column_fountain.rs:1380-1577`, `hfhss/crates/share-fountain/src/roster.rs:399`, `dreggference-node/src/worker_ed448.rs:558,1074`, on-chain `dreggference-wire/src/ed448_slash.rs:429`. | `[Mechanized] lean/Spec/Dispute58.lean` section 6 (`121 B` statement and abstract Ed448 interface, lines 1507-1567); also `dreggference/lean/Dreggference/ColDispute.lean:2330` | Canonical |
| `DRGENV01` (8 B ASCII magic at offset 0) | wire frame (fraud-proof envelope) | `337 + [235] + aux_len` B: magic 8, accused_pk 57, pq_root 32, stmt_a 121, sig_a 114, has_b 1, [stmt_b 121, sig_b 114], aux_len u32 LE, aux (max 16 MiB). `slash.rs:314-346` | BLAKE3 (`OperatorId` check) | one or two Ed448 signatures; `aux_evidence` is unauthenticated and unparsed here | `CLASSICAL ONLY (Ed448)` | `FraudProofEnvelope::to_bytes` `slash.rs:314` -> `from_bytes` :350, `verify` :290 | `[Unmodeled]` (envelope codec) | Canonical |
| `DRGPVLT4` (8 B ASCII account discriminator at offset 0) | on-chain account | 136 B: disc 8, pool_id 32, liability u64, total_deposits u64, total_opens u64, bump 1, pad 7, zk_verifier_program 32, spend_vk_digest 32. `dreggference/crates/dreggference-wire/src/anon_pool.rs` | n/a | program-owned PDA `["anonpool_vault", pool_id]` | not assessed here (payment layer owns it) | payment layer | not assessed here | Canonical |
| `DRGPVLT2` | — | No definition anywhere. One stale doc comment: `dreggference/crates/dreggference-sdk/src/lib.rs:94`. | — | — | — | `no producer`, `no consumer` | `[Unmodeled]` | Legacy/Retire: superseded by `DRGPVLT4`; only a comment still names it. |
| `DRGDEL01` | — | No Rust definition. Named only in Lean as the static-blind negative baseline. | — | — | — | `no producer`, `no consumer` | `[Mechanized] Delegation.lean: unblinded_and_static_fail_cross_channel_unlinkability` (models why it was dropped) | Legacy/Retire: not parseable by any decoder (`from_bytes` accepts magic `DRGDEL02` only). |
| `DRGCHN01` | — | No definition in code. README text (`dreggference/README.md:75,94` and four sibling READMEs) plus one negative test that writes it as a wrong magic (`panzk-passkey-wasm/tests/chan.rs:108`). | — | — | — | `no producer`, `no consumer` | `[Unmodeled]` | Legacy/Retire: the READMEs describe a retired channel account; no live code references it. |
| `DRGPNFS2` / `DRGPNFA2` (8 B ASCII file magics) | journal / anchor file (keygate) | Log: magic 8 then 120 B records (seq u64 LE, pool_id 32, nullifier 32, channel_id 32, chain_mac 16). Anchor: 56 B (magic 8, count u64 LE, chain_tip 16, mac 24). `keygate/crates/keygate-broker/src/channel_vault.rs:66-71,395-435` | BLAKE3 keyed | MAC chain under the broker key root (16 B tags), anchor MAC 24 B | `symmetric only` | `append_spent_nullifier_locked` `channel_vault.rs:1197` -> `decode_spent_nullifiers` :474, `decode_nullifier_anchor` :437 | `[Unmodeled]` | Canonical |
| `ChannelPolicy` / `SignedChannelPolicy` (no magic) | file format + signed statement | 320 B policy (channel_id, allowance_id, chain_id, settle_dom, pay_root, key_id, owner_pubkey, broker_pubkey: 8 x 32; policy_version, expiry_epoch u64; max_ticks u32; unit_price, deposit_cap, max_fee_per_prompt, window_secs, window_fee_cap: u64; agent_uid u32; all LE) + 64 B signature = 384 B. `keygate-solana-policy/src/channel.rs:339-357` | BLAKE3 `derive_key("keygate-solana-policy/drgtab-policy/v2", bytes)` | Ed25519 by `owner_pubkey`, which is a field of the signed bytes; the operator path installs it only when that key is in the broker's configured `channel_owner_pubkeys` | `CLASSICAL ONLY (Ed25519)` | `SignedChannelPolicy::sign` `channel.rs:398` -> `verify` :414, `set_policy_locked` `channel_vault.rs:1852` | `[Unmodeled]` | Canonical |
| Tab tick release action (dCBOR tag `4`, no ASCII tag) | instruction (agent -> broker) | <= 65 B canonical dCBOR array of 7: `4`, tab_id bstr 32, tick u32, delta_ticks u32, cum_fee u64, delta_fee u64, settled flag `0/1`. `channel.rs:146-156` | none | Unix-socket peer uid equals `policy.agent_uid`; no signature | `unauthenticated` (OS credential only) | `TabTickRelease::to_dcbor_bytes` `channel.rs:146` -> `from_dcbor_bytes` :159 -> `ChannelPolicyEngine::prepare` :564 -> `begin_release_latched` `channel_vault.rs:2048` | `[Unmodeled]` | Canonical |

### 2. Domain separators

#### 2a. `DRGDEL02/...` and `DRGDEL/...`

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGDEL/KEY-COMMIT` (17 B prefix) | hash domain | 137 B preimage: tag 17, salt 32, pk_chan 32, epoch u64 LE, channel_id 32, spend_cap u64 LE, expiry_epoch u64 LE -> 32 B blind. Then `key_commitment = H256(COSE_Key 77 || blind 32)` (109 B, no tag). `delegation.rs:168-198` | SHA-256 | none (secret salt) | `PQ (pure hash)` for hiding/binding | `derive_commitment_blind` `delegation.rs:168` (sole caller `channel_key_commitment` :202) -> opened by `PasskeyOwnerPin::expected_key_commitment` `keygate-solana-policy/src/passkey.rs:202` | `[Mechanized] Delegation.lean: channelBlindPreimage_inj, blindedKeyCommitment_binding_or_collision, channel_salted_cross_channel_unlinkable` | Canonical |
| `DRGDEL02/NK/v1` (14 B) | KDF label | `nk = B3(tag || prf 32)` | BLAKE3 | — | `symmetric only` | `derive_nullifier_key` `statement.rs:166` -> `Session::open` `chan.rs:982`, `restore_raw` :1609 | `[Unmodeled]` | Duplicated/Fragmented with `NK-POOL` (see Findings 12) |
| `DRGDEL02/NK-POOL/v1` (19 B) | KDF label | `nk_pool = B3(tag || pool_id 32 || prf 32)` | BLAKE3 | — | `symmetric only` | `derive_pool_nullifier_key` `statement.rs:176`; callers only in tests (`keygate-solana-policy/src/passkey.rs:1459,1776`, `dreggference-node/src/http_node.rs:4471` inside `mod tests`) | `[Unmodeled]` | Defined; no non-test producer |
| `DRGDEL02/SPEND-TICKET/v1` (24 B) | hash domain | `B3K(key = B3(tag), pool_id 32 || 0^32)` | BLAKE3 keyed | — | `PQ (pure hash)` | `spend_ticket_nonce` `statement.rs:246` -> `verify_anon_pool_spend_zk_bundle` `keygate-solana-policy/src/passkey.rs:755`, `channel_vault.rs:1647`, `dreggference-node/src/channel.rs:1669`; hand twin in `dreggference-wire/src/anon_pool.rs:321` ("bit-identical") | `[Unmodeled]` | Canonical, duplicated in `dreggference-wire` |
| `DRGDEL02/REDELEGATE/v1` (22 B) | hash domain | `B3K(key = B3(tag || pool_id 32), channel_pda 32 || epoch u64 LE)` | BLAKE3 keyed | — | `PQ (pure hash)` | `redelegation_ticket_nonce` `statement.rs:259` -> `enroll_anon_pool_channel` `channel_vault.rs:1645` | `[Unmodeled]` | Canonical |
| `DRGDEL02/DOM/PKHASH/v1` (22 B) | hash domain | `pk_hash = B3-compress(cv = B3(tag), qx 32 || qy 32, flags 0x1b)` | BLAKE3 (single block, keyed flags) | in-circuit | `PQ (pure hash)` | `pool_pk_hash` `statement.rs:186` | `[Unmodeled]` | Canonical |
| `DRGDEL02/DOM/PQBIND/v1` (22 B) | hash domain | `leaf_key = B3(tag || pq_key_id 32)`, used as the chaining value of `id_leaf` | BLAKE3 | in-circuit (`vole.rs:944,1042`) | `PQ (pure hash)`; this is what makes the Baggy key part of the leaf | `pool_pq_bind` `statement.rs:193` | `[Unmodeled]` | Canonical |
| `DRGDEL02/DOM/IDLEAF/v1` (22 B) | hash domain (unused) | `pool_cv_idleaf()` computes `B3(tag)` but `pool_id_leaf` uses `pool_pq_bind(pq_key_id)` as the chaining value instead (`statement.rs:126-129` vs `:204-212`) | BLAKE3 | — | — | `pool_cv_idleaf` `statement.rs:126`; not called by `pool_id_leaf` | `[Unmodeled]` | Dead weight: `pool_cv_idleaf` has no caller anywhere in the tree (searched all `*.rs`) |
| `DRGDEL02/DOM/CHANYM/v1` (22 B) | hash domain | `chan_nym = B3-compress(cv = B3(tag), nk 32 || channel_pda 32, flags 0x1b)` | BLAKE3 | in-circuit | `PQ (pure hash)` | `pool_chan_nym` `statement.rs:216` -> bundle field, `Session::chan_nym` `chan.rs:990` | `[Unmodeled]` | Canonical |
| `DRGDEL02/DOM/NULLIF/v1` (22 B) | hash domain | `nullifier = B3-compress(cv = B3(tag), nk 32 || ticket_nonce 32, flags 0x1b)` | BLAKE3 | in-circuit | `PQ (pure hash)` | `pool_nullifier` `statement.rs:223` | `[Unmodeled]` | Canonical |

#### 2b. `DRGCHN/...` custody and vault side

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGCHN/PASSKEY-DELEGATE/v2` (26 B) | hash domain (WebAuthn challenge) | 114 B preimage: tag 26, pk_chan 32, epoch u64 LE, channel_id 32, spend_cap u64 LE, expiry_epoch u64 LE -> 32 B | SHA-256 | signed by the passkey (P-256) and, at keygate, by Baggy over a message that embeds it | `PQ-hybrid` only where the Baggy leg is enforced | `delegation_challenge` `delegation.rs:218` (single definition, re-exported by keygate and wasm); comment-only copy in `panzk/docs/studio.js` | `[Mechanized] Delegation.lean: delegationPreimage_inj, delegationChallenge_binding_or_collision` (`#guard` on the literal at line 284) | Canonical (`/v1` does not exist in code) |
| `DRGCHN/ROOT-PQ-LEG/v1` (21 B) | signature domain | 85 B message: tag 21, root_id 32, action_digest 32 | none (Baggy hashes internally) | Baggy `SHA3_128F` under the pinned key | `PQ (hash-based signature)` | signed by the owner tool (test signer `passkey.rs:893`); verified by `RequireConjunctivePqSignature::verify` `keygate-solana-policy/src/passkey.rs:100` | `[Unmodeled]` | Canonical |
| `DRGCHN/CUSTODY-ROOT/v1` (22 B) | hash domain | 119 B preimage: tag 22, credential_pubkey 65 (SEC1 uncompressed), pq_key_identity 32 -> `root_id` | SHA-256 | — | `PQ (pure hash)` | `custody_root_id` `keygate-solana-policy/src/passkey.rs:122` -> file name and lookup key `channel_vault.rs:1091,1392` | `[Unmodeled]` | Canonical |
| `DRGPOOL/ANON-PQ-LEG/v1` (22 B) | signature domain | 150 B message: tag 22, pool_id 32, pq_key_id 32, nullifier 32, action_digest 32 | none | Baggy `SHA3_128F` under the per-deposit key | `PQ (hash-based signature)` | `anon_pool_pq_leg_message` defined TWICE: `keygate-solana-policy/src/passkey.rs:145` and `dreggference-node/src/channel.rs:949` | `[Unmodeled]` | Duplicated/Fragmented (two hand encoders) |
| `DRGCHN/VAULT/v1` (15 B) | KDF label | `vault_key = HKDF-SHA256(salt "", ikm prf, info tag)`, 32 B | HKDF-SHA256 | — | `symmetric only` | `Session::open` `chan.rs:976`, `restore_raw` :1599 | `[Mechanized] Delegation.lean: hkdf_domain_infos_disjoint` (label distinctness only) | Canonical |
| `DRGCHN/CHANWRAP/v1` (18 B) | KDF label | `wrap_key = HKDF(prf, tag)` | HKDF-SHA256 | — | `symmetric only` | `chan.rs:983,1591` | same theorem | Canonical |
| `DRGCHN/CHANWRAP-AAD/v1` (22 B) | AEAD AAD prefix | 62 B AAD: tag 22, epoch u64 LE, pk_chan 32. Written as a literal twice (`chan.rs:1542`, `:1592`), not a shared constant | — | — | `symmetric only` | `wrap_aad` :1541 / `restore_raw` :1592 | `[Unmodeled]` | Canonical (literal duplicated in one file) |
| `DRGCHN/KV-INDEX/v1` (18 B) | KDF label | `kv_index_key = HKDF(prf, tag)` | HKDF-SHA256 | — | `symmetric only` | `chan.rs:980,1607` | `hkdf_domain_infos_disjoint` | Canonical |
| `DRGCHN/KV-PREFIX/v1` (19 B) | MAC domain | `HMAC-SHA256(kv_index_key, tag || prefix_bytes)` -> 32 B | HMAC-SHA256 | — | `symmetric only` | `Session::kv_prefix_tag` `chan.rs:1821`, export `lib.rs:750` | `[Unmodeled]` | Canonical |
| `DRGCHN/SNAP-LATCH-KEY/v1` (24 B) | KDF label | `latch_key = HKDF(prf, tag)` | HKDF-SHA256 | — | `symmetric only` | `chan.rs:981,1608` | `hkdf_domain_infos_disjoint` | Canonical |
| `DRGCHN/SNAP-LATCH/v1` (20 B) | MAC domain | 116 B message (see anchor row) | HMAC-SHA256 | — | `symmetric only` | `compute_latch_anchor` `chan.rs:1555` | `[Unmodeled]` | Canonical |
| `DRGCHN/SNAPSHOT-AAD/v1` (22 B) | AEAD AAD prefix | 62 B AAD: tag 22, epoch u64 LE, pk_chan 32 | — | — | `symmetric only` | `snapshot_aad` `chan.rs:1548` | `[Unmodeled]` | Canonical |
| `DRGCHN/PRF-SALT/v1` (18 B) | WebAuthn `prf` salt | passed as the `prf` extension input | — | — | — | JavaScript only: `panzk/docs/studio.js:35`. No Rust or Lean definition. | `[Unmodeled]` | Fragmented: a root-of-everything constant that lives only in a demo script. |
| `DRGTAB/PAYSEED/v1` (17 B) | KDF label | `pay_seed = HKDF(salt tab_id 32, ikm sk_chan 32, info tag || chain_id 32)` | HKDF-SHA256 | — | `symmetric only` | `derive_tab_pay_seed` `chan.rs:1694` | `hkdf_domain_infos_disjoint` | Canonical for the browser. keygate derives the same role differently (see below). |

#### 2c. `DRGSNAP2/...`

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGSNAP2/FLOOR/v1` (17 B) | signature domain | 122 B: tag 17, chan_nym 32, epoch u64 LE, msg_digest 32, challenge_nonce 32, vendor 1. Attestation record 4,878 B: vendor 1, enclave_key_id 32 (`SHA-256("DRGSNAP2/ENCLAVE-KEY/v2" || vendor || ed448 57 || mldsa87 2,592)`), chan_nym 32, epoch 8, msg_digest 32, nonce 32, Ed448 sig 114, ML-DSA-87 sig 4,627; pinned key record 2,650 B (`QuorumEnclaveKey`) | none | hybrid: strict Ed448 AND ML-DSA-87, both under context `DRGSNAP2/ENCLAVE-SIG/v2`, >= 2 distinct vendor bytes among pinned keys | `PQ-hybrid (ML-DSA-87 + Ed448)` | no producer in the tree (enclave side absent; tests sign locally) -> `verify_quorum_floor` `chan.rs:316` | `[Unmodeled]` | Canonical, producer missing |
| `DRGSNAP2/COMMIT/v1` (18 B) | signature domain | 123 B: tag 18, then the same fields | none | hybrid Ed448 + ML-DSA-87 as for `FLOOR`, >= 2 vendors | `PQ-hybrid (ML-DSA-87 + Ed448)` | no producer in the tree -> `verify_quorum_commit` `chan.rs:364` | `[Unmodeled]` | Canonical, producer missing |
| `DRGSNAP2/DIG/v1` (15 B) | hash domain | 199 B preimage: tag 15, chan_nym 32, epoch 8, seq 8, cum_fee 8, mmr_root 32, steering_hash 32, kv_hash 32, prev_tag 32 | BLAKE3 | — | `PQ (pure hash)` | `snap2_digest` `chan.rs:417` | `[Unmodeled]` | Canonical |
| `DRGSNAP2/NONCE/v1` (17 B) | KDF label (AEAD nonce) | `HKDF(salt retry_salt 32, ikm vault_key, info tag || chan_nym || epoch u64 LE || msg_digest)[:12]` | HKDF-SHA256 | — | `symmetric only` | `derive_snap2_nonce` `chan.rs:1269` -> exported to the host (`lib.rs:1394`) | `[Unmodeled]` | Canonical; no in-tree sealer uses it |
| `DRGSNAP2/NONCE-SEED/v1` (22 B) | KDF label | `Session::new`: `HKDF(salt epoch LE, ikm channel seed, tag)` (`chan.rs:902`); `restore_raw`: `HKDF(salt epoch LE, ikm prf, tag)` (`chan.rs:1601`) | HKDF-SHA256 | — | `symmetric only` | as cited | `[Unmodeled]` | Fragmented: two different IKMs for one label |
| `DRGSNAP2/FLOOR-CHAL/v1` (22 B) | KDF label | `HKDF(salt host_entropy 32, ikm vault_key, info tag || chan_nym || counter u64 LE || nonce_seed)` -> 32 B challenge | HKDF-SHA256 | — | `symmetric only` | `mint_floor_challenge` `chan.rs:1032` | `[Unmodeled]` | Canonical |
| `DRGSNAP2/COMMIT-CHAL/v1` (23 B) | KDF label | same, with `epoch || msg_digest` inserted before the counter | HKDF-SHA256 | — | `symmetric only` | `mint_commit_challenge` `chan.rs:1064` | `[Unmodeled]` | Canonical |
| `DRGSNAP2/BELT-WAL-KEY/v1` (24 B) | KDF label | `belt_wal_key = HKDF(salt "", ikm vault_key, tag)` | HKDF-SHA256 | — | `symmetric only` | `chan.rs:977,1600` | `[Unmodeled]` | Canonical |
| `DRGSNAP2/BELT-WAL-AAD/v1` (24 B) | AEAD AAD prefix | 56 B AAD: tag 24, chan_nym 32 | — | — | `symmetric only` | `belt_wal_aad` `chan.rs:1121` | `[Unmodeled]` | Canonical |
| `DRGSNAP2/BELT-WAL-NONCE/v1` (26 B) | nonce domain (synthetic IV) | `B3K(belt_wal_key, tag || chan_nym || plaintext)[:12]` | BLAKE3 keyed | — | `symmetric only` | `belt_wal_siv_nonce` `chan.rs:1128` | `[Unmodeled]` | Canonical |

#### 2d. keygate broker derivation contexts (untagged with `DRG`, same layer)

All are `blake3::keyed_hash(key_root, context || fields)` with `key_root = master.derive("keygate 2026-12 channel signer root v1")`
(`channel_vault.rs:85,879`):
`"keygate 2026-12 passkey channel owner v1" || root_id` (Ed25519 policy-signing seed, :1371);
`"keygate 2026-12 anon pool chan_nym owner v1" || chan_nym` (:1350);
`"keygate 2026-12 drgtab01 payword seed v1" || key_id || tab_id || chain_id` (:1766);
`"keygate 2026-12 channel belt wal v1" || channel_id` (:1336);
`"keygate 2026-12 belt retry aead nonce v2" || channel_id || seq u64 LE || msg_digest || retry_salt`, first 12 B (:340);
`"keygate 2026-12 drgtab01 release digest v1" || dcbor || frame` (unkeyed BLAKE3, :2029);
the tab authority key is `keyed_hash(key_root, key_id)` with NO context string (:1750).
PQ status of all: `symmetric only`. Lean: `[Unmodeled]`.

### Domain-separation map

| Domain | Preimage (ordered) | chain_id | program_id | epoch / slot | session or channel id | role |
|---|---|---|---|---|---|---|
| `DRGCHN/PASSKEY-DELEGATE/v2` | pk_chan, epoch, channel_id, spend_cap, expiry_epoch | no | indirectly (channel_id is a PDA) | epoch yes | channel_id yes | no |
| `DRGCHN/ROOT-PQ-LEG/v1` | root_id, challenge | via challenge | via challenge | via challenge | via challenge | root_id |
| `DRGPOOL/ANON-PQ-LEG/v1` | pool_id, pq_key_id, nullifier, challenge | via challenge | via challenge | via challenge | via challenge | no |
| `DRGDEL/KEY-COMMIT` | salt, pk_chan, epoch, channel_id, spend_cap, expiry_epoch | no | indirect | yes | yes | no |
| `DRGCHN/CUSTODY-ROOT/v1` | credential_pubkey, pq_key_identity | no | no | no | no | no (rp_id, origin and ceilings are NOT in the id) |
| `DRGDEL02/SPEND-TICKET/v1` | pool_id | no | no | no | pool only | spend |
| `DRGDEL02/REDELEGATE/v1` | pool_id, channel_pda, epoch | no | indirect | yes | yes | redelegate |
| `DRGDEL02/DOM/NULLIF`, `CHANYM` | nk, ticket_nonce / channel_pda | no | indirect | no | yes | by tag |
| `DRGCHN/SNAP-LATCH/v1` | epoch, pk_chan, revision, seq, cum_fee, digest | no | no | epoch | pk_chan | no |
| `DRGSNAP2/FLOOR/v1`, `COMMIT/v1` | chan_nym, epoch, msg_digest, nonce, vendor | no | no | epoch | chan_nym | floor vs commit by tag |
| `DRGSLSH1` statement | kind, epoch, session_id, round_or_step, accused_operator, payload_digest | no | no | epoch | session_id | kind |
| keygate policy signature | whole 280 B policy (includes policy `chain_id`, which is the PayWord domain hash, not a cluster id) | no | no | policy_version | channel_id | no |

Omissions that permit replay:

1. The delegation challenge has no cluster / genesis identifier and no program id (`delegation.rs:218-231`). `channel_id`
   is documented as the escrow PDA, so the program id is bound only if the caller really passes a PDA; nothing in the
   verifiers recomputes it. A delegation made for a program deployed at the same address on two clusters (the demo names a
   devnet program and a mainnet genesis side by side, `panzk/docs/studio.js:33-34`) verifies on both.
2. The delegation challenge does not bind `allowance_id`, `chain_id` (PayWord domain, which commits the worker),
   `max_ticks`, `unit_price`, `max_fee_per_prompt`, `window_secs`, `window_fee_cap` or `agent_uid`. All eight are supplied
   by the operator at enrollment (`channel_vault.rs:1470-1490`); the engine comment admits it (`engine.rs:705-707`).
3. `DRGSLSH1` binds neither a cluster nor a program id (`slash.rs:93-110`). A signed fraud statement or equivocation pair is
   valid evidence against the same `OperatorId` in any deployment that shares the epoch numbering.
4. `DRGCHN/CUSTODY-ROOT/v1` omits `rp_id_hash`, `origin` and ceilings; immutability of those is enforced by a full-struct
   comparison at pin time (`channel_vault.rs:1394-1399`), not by the id.
5. `DRGSNAP2` attestations carry a vendor byte but no enclave measurement or quote: "TEE vendor" is a label on a raw hybrid Ed448 + ML-DSA-87
   key (`chan.rs:198-201`, `:998-1021`).

### Cross-crate call graph

- Browser (`panzk/docs/studio.js`) -> wasm `chan_new` / `chan_challenge` -> WebAuthn tap with `prf` salt
  `DRGCHN/PRF-SALT/v1` -> wasm `session_open` (derives `VAULT`, `CHANWRAP`, `KV-INDEX`, `SNAP-LATCH-KEY`, `NK`) -> wasm
  `prove` + `pack_delegation_bundle` -> `DRGDEL02` v2 bytes.
- `DRGDEL02` v2 -> `keygate` CLI `channel passkey-enroll` (`keygate/crates/keygate/src/main.rs:225-244`) -> socket request
  `ChannelPasskeyEnroll` (`keygate-core/src/proto.rs:145`) -> `enroll_passkey_channel` (`channel_vault.rs:1434`) ->
  `verify_root_authorization` (`keygate-solana-policy/src/passkey.rs:774`) -> `DelegationBundle::verify`
  (`panzk-passkey`) AND `baggy_verify` (`qsag-core`) -> broker signs a `ChannelPolicy` with a derived Ed25519 key ->
  `set_policy_locked`.
- `DRGDEL02` v4 -> worker HTTP `/v1/pool/open-tab` (`dreggference-node/src/http_node.rs:2900,3439`) ->
  `precheck_open_bundle` (`dreggference-node/src/channel.rs:1580`); and -> keygate library call
  `Broker::enroll_anon_pool_channel` (`engine.rs:750`), which has NO socket request variant in `proto.rs`.
- Agent -> socket `TabTickRelease` (`proto.rs:184`) -> `Broker::release_tab_tick` (`engine.rs:870`) ->
  `ChannelPolicyEngine::prepare` -> audit record -> `FsBeltWal` latch -> ledger file -> `DTIK0001` frame.
- `keygate-broker/src/anon_tab.rs` plugs into custody through the plain operator path: `Client::tab_pay_root`, an
  owner-signed `ChannelPolicy` checked with `authorize_open_anon_pool_tab` (`channel.rs:320`), then `release_tab_tick`. It does
  not go through `enroll_anon_pool_channel`, so that flow involves no passkey and no Baggy signature.
- `DRGSLSH1`: `dregg-id` defines; `dragons-breath-core`, `share-fountain`, `dreggference-node` (worker) sign; `dreggference-wire`
  `ed448_slash.rs` verifies on chain.

Same bytes encoded by hand in more than one place:

- `anon_pool_pq_leg_message`: `keygate-solana-policy/src/passkey.rs:145` and `dreggference-node/src/channel.rs:949`.
- `spend_ticket_nonce`: `panzk-passkey/src/statement.rs:246` and `dreggference-wire/src/anon_pool.rs:321`.
- `drgtab_chain_id`: `panzk-passkey/src/delegation.rs:236` restates `dreggference_wire::tab_escrow::tab_chain_id`; keygate
  uses the wire crate's version (`channel.rs:295`).
- `DRGPOOL2` account offsets: restated as local constants in `keygate-solana-policy/src/passkey.rs:288-293` instead of
  importing `dreggference-wire`.
- PayWord seed derivation differs by holder: browser `HKDF(tab_id, sk_chan, "DRGTAB/PAYSEED/v1" || chain_id)`
  (`chan.rs:1694`), broker `B3K(key_root, context || key_id || tab_id || chain_id)` (`channel_vault.rs:1766`). The two never
  produce the same `pay_root` for one tab, by construction: a tab is custodied by one or the other.
- `"DRGCHN/CHANWRAP-AAD/v1"` literal twice in `chan.rs`; `DRGCHN/PRF-SALT/v1` only in JavaScript.
- WebAuthn `clientDataJSON` handling: serde JSON parse in keygate's direct path (`passkey.rs:498`) versus the fixed-prefix
  template inside the ZK statement (`statement.rs:347`); the two accept different sets of byte strings for the same
  assertion (the direct path tolerates reordered or extra members).

### Collisions, duplicates and dead weight

- `DRGDEL02` carries two unrelated layouts under one magic, selected by the version byte (`2` pinned, `4` pool). Version `3`
  is refused by every decoder (`delegation.rs:934-941`), yet a dozen comments still call the pool format "v3".
- `DRGDEL01`: Lean only. `DRGCHN01`: README text only. `DRGPVLT2`: one stale comment. None is parseable.
- `DRGSNAP1` vs `DRGSNAP2`: not successive versions of one format. `DRGSNAP1` is the only snapshot codec; `DRGSNAP2` is a
  latch-and-quorum protocol with no ciphertext format. Both are live in the same `Session`.
- `DRGDEL02/DOM/IDLEAF/v1`: constant and `pool_cv_idleaf()` exist; the leaf hash does not use them.
- `DRGDEL02/NK-POOL/v1`: no non-test producer; the browser session uses `NK/v1`.
- `dreggference-node/src/passkey.rs` (`PinnedPasskey`, `DelegationPolicy`, `verify_delegation`): removed 2026-12-08 (it was
  exported, exercised only by `tests/passkey_delegation.rs`, never called, and accepted a passkey with no PQ leg; see Finding 1).
- `Broker::enroll_anon_pool_channel`, `pin_anon_pool`, `update_anon_pool_roots`: public Rust API, no socket request.
- `DRGSNAP2/FLOOR/v1` and `COMMIT/v1`: verifiers only; nothing in the tree produces an attestation outside tests.
- `MAX_ANON_POOL_ROOTS = 128` (`channel_vault.rs:84`) versus `DRGPOOL2_MAX_VALID_ROOTS = 288`
  (`keygate-solana-policy/src/passkey.rs:228`): a policy filled by `sync_from_drgpool2_account` from a mature pool exceeds
  what the vault will persist (`channel_vault.rs:702,1593`).
- `dreggference/lean/Dreggference/VaultInvariants.lean` models the operator bond vault, payment split and reputation
  weight. It contains no statement about the passkey vault, channel custody, or the pool vault account.

### Findings

1. **A passkey signature alone moves nothing at keygate; it does at the worker-side pinned verifier, which is unused.**
   CONFIRMED (read the code path end to end).
   keygate: `verify_root_authorization` returns `PqLegMissing` before any other work when `pq_signature` is `None`
   (`keygate-solana-policy/src/passkey.rs:782-784`), then verifies Baggy under the key stored in the pin over
   `"DRGCHN/ROOT-PQ-LEG/v1" || root_id || challenge` (`:786-790`, `:100-118`). The only caller is
   `enroll_passkey_channel` (`channel_vault.rs:1447`); there is no code path that reaches `verify_passkey_leg` otherwise
   (it is private). The pool path is equally strict (`passkey.rs:618-619`, `:713-726`). So a quantum forger of the P-256
   key cannot enroll or re-epoch a tab at keygate.
   Worker (historical, module removed 2026-12-08): `dreggference-node/src/passkey.rs:52-78` accepted a `DRGDEL02` v2 bundle on the P-256 proof alone and
   `PinnedPasskey::authorize` then admits `pk_chan`. No PQ leg, no check of `scope.channel_id`, `base`, `cdj_len` or
   `stored_sign_count`. It has no caller in the node today; if wired in as written, one forged P-256 assertion admits an
   attacker channel key and, via a higher `epoch`, evicts the owner's keys (`:86-88`).
   What the passkey authorises, exactly: the statement "`pk_chan` is my session key for `channel_id` at `epoch`, up to
   `spend_cap`, until `expiry_epoch`". It never signs a tick, an open instruction, or a worker identity.

2. **`expiry_epoch` is signed but never enforced after enrollment.** CONFIRMED.
   The only comparisons are `epoch <= expiry_epoch` on the bundle's own two fields (`delegation.rs:110`,
   `keygate-solana-policy/src/passkey.rs:460`). `ChannelPolicy` has no expiry field (`channel.rs:202-230`); the broker has
   no notion of a current epoch; `prepare` never consults one (`channel.rs:564-681`). `epoch` itself is caller-chosen
   and only has to exceed the stored `policy_version`. Scenario: an owner delegates with `expiry_epoch = epoch`,
   expecting a short grant; the agent keeps drawing ticks until `deposit_cap` regardless of elapsed time. The module
   doc claim that a tap cannot "outlive its authorized expiry" (`keygate-solana-policy/src/passkey.rs:36-37`) is not
   implemented.

3. **The two custody legs do not cover who may spend, to whom, or how fast.** CONFIRMED.
   `agent_uid`, `allowance_id`, `chain_id` (which commits the worker), `max_ticks`, `unit_price`, `max_fee_per_prompt`,
   `window_secs`, `window_fee_cap` are request fields outside the challenge (`channel_vault.rs:765-790`, `:1470-1490`),
   bounded only by the pin's ceilings. Scenario: an operator who relays a genuine passkey + Baggy authorization
   substitutes its own uid as `agent_uid` and a `chain_id` for a worker it controls, sets the per-prompt and window limits
   to the ceilings, and draws the full `deposit_cap`. The authorization is also not bound to one enrollment request, so
   for a not-yet-enrolled tab whoever holds the two signatures picks these fields.

4. **The operator `ChannelSetPolicy` path needs neither passkey nor post-quantum signature; its only authentication is a
   self-named Ed25519 key.** CONFIRMED.
   `set_policy_locked` checks `signed.verify()` (Ed25519 under `policy.owner_pubkey`, a field of the signed bytes),
   the broker key and `pay_root` (`channel_vault.rs:1859-1873`). On first install nothing ties `owner_pubkey` to any
   pinned owner, so an operator uid can install a tab for any free `(key_id, tab_id, chain_id)` with itself as agent and
   obtain every preimage. On update the same `owner_pubkey` is required (`channel.rs:512-526`), which is a classical
   Ed25519 check: for passkey-enrolled tabs that key is derived inside the broker and its public half is returned by
   `ChannelStatus` (`channel_vault.rs:1959-1966`). Scenario (quantum adversary with operator socket access): recover the
   Ed25519 secret from the published `owner_pubkey`, sign a policy with `policy_version + 1`, raised caps and a new
   `agent_uid`; the conjunctive custody root is bypassed. `PQ status` of every installed policy is therefore
   `CLASSICAL ONLY (Ed25519)` at rest, whatever authorised its creation.

5. **Downgrade / old-version acceptance: none found for `DRGDEL`, `DRGSNAP1`, `DRGCHN01`.** CONFIRMED by reading every
   decoder. `DelegationBundle::from_bytes` requires version `2` exactly (`delegation.rs:469-472`), the pool decoder `4`
   exactly (`:741-744`), the unified decoder rejects all else (`:934-941`). `SessionSnapshot::decode` requires version
   `1` (`chan.rs:750-753`). No decoder for `DRGDEL01`, `DRGCHN01` or a `DRGPVLT2` layout exists.
   What IS prover-selectable: the proof profile byte. Both keygate and the worker accept `Everyday80`
   (`keygate-solana-policy/src/passkey.rs:544-549`, `:638-643`; `dreggference-node/src/channel.rs:1606-1613`), which the
   prover crate describes as `>= 80`-bit in the quantum random-oracle model (`panzk-passkey/src/zk_passkey.rs:17`).
   There is no policy knob to demand `Standard128`. Since the statement proved is a P-256 signature, this does not
   change the quantum picture; it does mean the classical-side proof strength is attacker-chosen.

6. **Browser snapshot anti-rollback holds only if the 64-byte anchor is kept somewhere the snapshot is not; the shipped
   host stores them together.** CONFIRMED for `panzk/docs/studio.js`; the Rust API is as described.
   Mechanism: `(epoch, revision, checkpoint_seq, checkpoint_cum_fee)` plus an HMAC tag, held in `Session.latch_anchor`
   and in the module-level `SNAPSHOT_LATCHES` map (`lib.rs:422`), both of which vanish on page reload. Across reloads
   the host passes the anchor back (`session_restore_anchored`, `lib.rs:599`). `enforce_latch_anchor` cannot and does
   not authenticate the anchor it is given (`chan.rs:1666-1692`). The demo writes `wrapped`, `snapshot` and `anchor`
   into one `localStorage` record (`studio.js:371-384`) and reads them back together (`:201`, `:245-246`).
   Scenario: restore an older copy of that one record; the old anchor matches the old snapshot, every check passes, and
   the session resumes at the old tick counters.
   Consequence, stated carefully: this does NOT let anyone re-spend ticks. PayWord preimages are a deterministic
   function of `sk_chan` (`chan.rs:1694-1700`), so a rolled-back session re-emits preimages the worker already holds and
   the worker rejects them as non-advancing. The damage is loss of the payer's own accounting and of steering / KV
   state, and a stalled tab. Omitting the anchor entirely is limited to `revision <= 1` snapshots (`chan.rs:1891-1896`).

7. **keygate ledger rollback: detected only against an operator-supplied external floor.** CONFIRMED (and the spec says
   so, `keygate/SPEC.md` section 1.7 "Not protected").
   Counter: `ledger.last_tick` in `channels/<id>.json` (plain JSON, no MAC, `channel_vault.rs:552-570`) cross-checked
   against `FsBeltWal.next_epoch` (`:953-961`), and against `BrokerOptions::channel_belt_floors` if the embedding
   program supplies them (`engine.rs:129`, `channel_vault.rs:942-945`). Default is an empty map (`engine.rs:146`).
   Restoring the JSON and the `.belt.wal` together passes. As in finding 6 the re-released preimages are identical, so
   funds are not double-spent; what is lost is the velocity window (`window`, `last_unix_s`) and `last_cum_fee`, i.e. the
   rate limit restarts. Separately, `last_cum_fee` and `window` are not covered by the WAL cross-check at all: editing
   only those two JSON fields is undetected.
   `used_commitments` (single-use ZK key commitments) lives in the unauthenticated `passkeys/<root>.json`
   (`channel_vault.rs:585-601`); rolling that file back re-opens a consumed commitment, though replay still needs an
   epoch above the tab's current `policy_version`.

8. **What `ChannelPolicy` enforces on a tick release, and what it cannot see.** CONFIRMED (`channel.rs:564-681`,
   `channel_vault.rs:2048-2187`).
   Enforced: caller uid equals `agent_uid`; `tab_id` match; `settled_freivalds_ok == 1`; `tick > last_tick`;
   `tick <= max_ticks`; `delta_ticks == tick - last_tick` and `<= 4096`; `delta_fee == delta_ticks * unit_price` and
   `<= max_fee_per_prompt`; `cum_fee == last + delta_fee` and `<= deposit_cap`; sliding-window sum `<= window_fee_cap`
   on the broker's clock (64 buckets, clock never runs backwards).
   Not seen: the destination (there is no allow-list; the worker is fixed only inside `chain_id`, which the policy stores
   as an opaque 32 bytes and re-derives only in `authorize_open_pq_tab`, a function the release path never calls);
   whether an escrow exists on chain or what it has settled; whether any inference happened (`settled_freivalds_ok` is
   the caller's own bit); expiry (finding 2); which process under `agent_uid` is asking.
   Doc disagreement: the spec says `deposit_cap >= max_ticks * unit_price` (`SPEC.md` section 1.7 "Policy");
   `ChannelPolicy::validate` has no such check and the field comment says it "may attenuate below" (`channel.rs:222`).
   Also note `max_fee_per_prompt` and `window_fee_cap` have no lower bound: a policy with either at `0` installs and can
   never release.

9. **AEAD nonces.** CONFIRMED by reading every `seal` call.
   - `CHANWRAP` (`chan.rs:975-987`), `DRGSNAP1` (`:1832-1866`) and `vault_seal` (`:2030`) take the 12-byte nonce from the
     host. `wrap_key` and `vault_key` depend only on the `prf` output, which is identical on every device that syncs the
     passkey and across all epochs. The construction is therefore random-nonce AES-GCM under one long-lived key with
     the randomness supplied by untrusted JavaScript; a host that repeats a nonce (or two devices with a weak generator)
     breaks confidentiality and authenticity of everything under `vault_key`. `vault_seal` also lets the host pick the
     AAD, including the snapshot AAD.
   - `BELT-WAL` nonce is synthetic: a keyed BLAKE3 of the plaintext truncated to 96 bits (`chan.rs:1128-1137`). Equal
     plaintexts give equal ciphertexts (acceptable, and idle states are low-entropy counters so equality leaks);
     distinct plaintexts collide only at the 2^48 birthday bound. No reuse risk found.
   - `DRGSNAP2/NONCE` is deterministic in `(retry_salt, chan_nym, epoch, msg_digest)` (`chan.rs:1269-1289`). `msg_digest`
     commits to hashes the HOST supplies (`mmr_root`, `steering_hash`, `kv_hash`, `prev_tag`), not to the bytes later
     sealed. Because the nonce is handed back to the host and sealing is a separate host call, an idempotent retry that
     seals different plaintext under the same returned nonce is a GCM nonce reuse under `vault_key`. SUSPECTED as an
     attack (no in-tree sealer exists to exhibit it; the test at `tests/chan.rs:1042,1165` seals identical bytes).
   - keygate `derive_belt_aead_nonce` (`channel_vault.rs:340-357`) is computed and returned in
     `LatchedTabReleaseAttempt.aead_nonce`, but nothing in `channel_vault.rs` encrypts with it. It is an output with no
     consumer in the files read.
   - `retry_salt` is returned to the host in the clear (`lib.rs:1393`) although the export comment states the vault
     never exposes it (`chan.rs:1197-1199`).

10. **A single misbehaving quorum key can brick, and two stale ones can roll back, the `DRGSNAP2` floor.** CONFIRMED.
    `verify_quorum_floor` returns the MAXIMUM epoch over valid attestations (`chan.rs:350`). One pinned key answering
    `u64::MAX` (with any second vendor answering honestly) makes `epoch <= floor_quorum` true forever (`:1392`) and
    `sync_superseded_belt` overflow (`:1472-1474`). Conversely the floor is only as fresh as the two answers supplied:
    the host chooses which attestations to pass, so withholding the up-to-date vendor yields a lower floor, as the
    function's own note concedes (`:312-315`). All attestations are Ed25519; a quantum forger of two pinned keys controls
    the floor outright. The pinned set is whatever the host passes to `pin_quorum_enclaves` with no attestation evidence
    (`:998-1021`), and it resets on reload.

11. **Challenge freshness after reload rests on host entropy.** CONFIRMED.
    `nonce_counter` restarts at `0` in `restore_raw` (`chan.rs:1612`) and `nonce_seed` is a pure function of
    `(epoch, prf)` there (`:1601`), so the floor challenge after a reload is fresh only if `host_entropy` is
    (`:1053`). A host that replays its entropy gets the same challenge and can replay a recorded quorum answer. The same
    label is derived from a different input in `Session::new` (`:902`), so the two constructors disagree.

12. **Browser pseudonym key disagrees with the pool-scoped key used when building pool leaves.** SUSPECTED (no
    production prover for pool bundles exists in the tree to confirm which one a deployment uses).
    `Session` derives `nk` with `derive_nullifier_key(prf)` (`chan.rs:982,1609`), while every pool-bundle fixture derives
    it with `derive_pool_nullifier_key(prf, pool_id)` (`keygate-solana-policy/src/passkey.rs:1459`,
    `dreggference-node/src/http_node.rs:4471`). `chan_nym` keys the belt latch and the quorum floor in the browser
    (`chan.rs:990`); if the deposit used the pool-scoped key, the browser's `chan_nym` is not the tab's on-chain
    `allowance_id`, and floors are tracked under an identifier no other party knows.

13. **Direct-assertion path ignores the signature counter and parses JSON loosely.** CONFIRMED.
    `verify_passkey_delegation` reads flags at byte 32 and never looks at bytes 33..37 (`passkey.rs:485-497`); there is no
    stored counter in the pin. Replay is bounded only by `policy_version` monotonicity. `clientDataJSON` is parsed with
    serde into four named members, unknown members ignored (`:443-451`, `:498`), unlike the fixed template enforced in
    the ZK path. In the ZK pinned path `stored_sign_count` is taken from the bundle and never compared to anything
    (`:525-593`); only the pool path pins it to `0` (`:650`).

14. **`DRGSLSH1` evidence is classical and deployment-agnostic.** CONFIRMED.
    Ed448 only (`slash.rs:174-181`); `pq_root` participates solely in `OperatorId::derive` (`:247`). An adversary able to
    forge Ed448 can manufacture an equivocation pair against any operator whose public key is known and have it slashed;
    the hybrid identity gives no protection here. No cluster or program binding (see the map above).
    `FraudProofEnvelope::from_bytes` bounds `aux_len` at 16 MiB and checks it against the remaining input before
    allocating (`:409-415`), so there is no unbounded allocation; `aux_evidence` is neither signed nor interpreted, so a
    relay can swap it freely.

15. **`pk_chan` doubles as a Solana refund address.** CONFIRMED at `dreggference-node/src/channel.rs:1712-1722`.
    The worker requires `pk_chan` to be a valid Ed25519 point and uses it as `refund_owner` when none is given. Unclaimed
    deposit therefore returns to a classical key, independent of how the open was authorised.

16. **Allocation bounds on attacker-controlled lengths: none found unbounded.** After reading the `DRGDEL02` decoders
    (`take_bytes` checks length against the remaining slice before copying, `delegation.rs:381-394`; callers cap input at
    768 KiB, `keygate-solana-policy/src/passkey.rs:534,632`, `dreggference-node/src/channel.rs:1598-1601`), the `DRGSNAP1`
    decoder (all counts bounded, `chan.rs:759-829`), the nullifier log (256 MiB cap, `channel_vault.rs:74`), and the
    `DRGENV01` decoder. The wasm verifier entry points (`lib.rs:1051`, `:1462`) apply no size cap of their own, but they
    decode from a buffer the host already holds.


---

## Layer 5: Spine, Object Host and Proofs

Scope read: `panzk/crates/panzk-zkvm/src/{bushel_host.rs, spined.rs, settlement_wire.rs, layerless_spine.rs, co_receipt.rs, zklean.rs,
zkhol_circuit.rs, floor_hol.rs, floor_checker.rs, residual_membrane.rs, zktls_oracle.rs}`,
`panzk/crates/panzk-zktls/src/{lib.rs, provenance.rs, session.rs}`, `dsig-v2/crates/dsig-slab/src/slab_circuit.rs`,
`dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs` (re-exported as `panzk_zkvm::sorted_gap_nft`),
`dsig-v2/crates/dsig-solana-wire/src/wire.rs`,
`dsig-v2/crates/dsig-compress/src/{slab_circuit_slbz.rs, labinius71.rs}`, `dsig-v2/crates/dsig-binfield/src/transcript.rs`,
`qsag/crates/qsag-cred/src/{tab.rs, cap_fold.rs}`, `hfhss/crates/dark-pouw/src/chain.rs` (checkpoint rule),
`hfhss/crates/hfhss-wire/src/pouw.rs` (bundle codec), `identity/crates/dregg-tab/src/lib.rs` (voucher frame), and the Lean
files `panzk/lean/PanZk/Bushel/{TabRefinement, TabFloorInstance, SaltedLeafSlab}.lean`,
`panzk/lean/PanZk/Layerless/{DpwtForkChoice, PermutedConservationSlab}.lean`, `panzk/lean/PanZk/Authmesh/*.lean`,
`panzk/lean/PanZk/Zkvm/SortedGapNftSlabEmit.lean`, `panzk/lean/{ZkvmEmit, ZkLeanUpgradeEmit, ZkHolSlabEmit}.lean`,
`dsig-v2/lean/Dsig/Compiler/{SlabCircuit, SlabCircuitCodec, SlabPiopSound}.lean`.

Landed synchronization note (2026-12-08). `sorted_gap_nft.rs` lives in `dsig-v2/crates/dsig-sheetpan/src/`; the `panzk-zkvm` module path is a compatibility re-export, not a second implementation. New spine state files use tagged `DRGSPNJ2` frames (legacy `DRGSPNJ1` remains readable). The live zkTLS wire includes `ZTL3` bidirectional exchange transcripts and handshake-bound `PZKTLS/SESSION/v1` response attestations; `PZKTLS01` remains retired.

Depth note. The Rust files above were read at the encoder, decoder, verifier and state-transition sites cited below;
the large test modules and the witness fillers were skimmed. The other files of `panzk/lean/PanZk/Zkvm/` were scanned
for tags and for `sorry`/`axiom` only (none found; the three hits of "sorry" are prose saying "0 sorry"). Every cell
below is from code; a `?` says what was not read.

Conventions: all integers little-endian unless stated. `Digest50` = 50-byte TurboSHAKE256 output. `digest50(label, parts)`
is `TurboSHAKE256( u64le(|label|) || label || for each part: u64le(|p|) || p , domain byte 0x1F ) -> 50 B`
(`panzk/crates/panzk-zkvm/src/bushel_host.rs:116-127`). `digest50_tagged` in `layerless_spine.rs:122-134` is the
spine's twin of it (same domain byte `0x1F`, `layerless_spine.rs:93`).

### 1. Registry: magics, file formats, frames

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `PQMMRA02` (8 B ASCII) | on-chain account: `StatementMmrAccumulator`, PDA `["pq-zk-mmr", authority, namespace, pinned_vk_digest]` | `MMR_BYTES = 1,680 B`: `magic(8) ‖ authority(32) ‖ namespace(32) ‖ pinned_vk_digest(32) ‖ leaf_count u64(8) ‖ mmr_root(32) ‖ peaks(32 x 32) ‖ recent_ring(16 x 32)`. `pinned_vk_digest` is nonzero and committed by the PDA address; only statements verified under that VK may append. The authority (the initializing signer) is part of the address and alone may close it (`OP_CLOSE_MMR = 13`); a VK's writer alone may close the VK (`OP_CLOSE_VK = 12`). `OP_INIT_MMR = 9`, `OP_FINALIZE_APPEND_MMR = 10`, `OP_VERIFY_MMR_INCLUSION = 11`; `MAX_PROOF_BYTES = 655,360` (`640 KiB`) | statement MMR over verified statements | append requires the finalized stage's verified proof and matching pinned VK | PQ (hash-based proof and MMR) | `dsig-v2/crates/dsig-solana-wire/src/wire.rs:16,30-35,50-53,129-141` -> `dsig-solana-sbf` finalize/append and inclusion handlers | [Unmodeled] for this account | Canonical |
| `SLBC` (4 B ASCII, offset 0) followed by `u32` version `1` or `2` | file format: circuit descriptor (NOT a proof) | Header v1 = 32 B: magic(4), version(4), `numWords`(4), `nPub`(4), `nAnd`(4), `nMul`(4), `nTables`(4), `nReads`(4); v2 = 36 B, adds `nBlocks`(4) and must have `nBlocks >= 1`. Body, in order: `nPub` x `u32` word index; `nAnd` x 3 linear forms; `nMul` x 4 linear forms; `nTables` x (`addrBits` u32, `tupleWords` u32, `kind` u8, then kind 0: `2^addrBits * tupleWords` x `u64` constants, kind 1: `u32` witness offset); `nReads` x (`table` u32, `nVals` u32, addr form, `nVals` forms); v2: `nBlocks` x (`count`, `idxBase`, `nRefs`, `nAnd`, `nReads` each u32; refs: tag u8 `0` + `off` u32 + `stride` u32, or tag `1`; template AND rows; template reads). Linear form = `u64` constant, `u32` n, n x (`u32` index, `u8` op 0..7, `u8` amount) = `12 + 6n` B. Trailing bytes rejected. `dsig-v2/crates/dsig-slab/src/slab_circuit.rs:361-428` | `TurboSHAKE256(bytes, domain 0x22) -> 50 B` circuit digest (`slab_circuit.rs:476`); artifacts additionally pinned by SHA-256 of the file at each embed site | none on the file; integrity = SHA-256 pin compiled into the consumer, and the 50-byte digest is absorbed in every proof statement | PQ (pure hash) | Lean `encodeSlabCircuitSlbc` (`dsig-v2/lean/Dsig/Compiler/SlabCircuit.lean:416-430`) via `panzk/lean/ZkvmEmit.lean:166-236`, `panzk/lean/ZkLeanUpgradeEmit.lean:94`, `panzk/lean/ZkHolSlabEmit.lean:6` -> `LoadedSlabCircuit::from_slbc_bytes` (`slab_circuit.rs:361`); embed sites: `layerless_spine.rs:84,167`, `bushel_host.rs:3922,3945`, `co_receipt.rs:142,152`, `zklean.rs:535`, `zkhol_circuit.rs:753`, `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs:627`, `residual_membrane.rs:1002`, `qsag/crates/qsag-cred/src/cap_fold.rs:532`, `onion/crates/dregg-onion/src/stamps.rs:220`, `dsig-v2/crates/dsig-certs/src/{ranked_reasons_zk.rs:399,410, symbolic_bisim_zk.rs:335}`, `dsig-v2/crates/dsig-sheetpan/src/receipt_step.rs:490,508` | [Mechanized] `dsig-v2/lean/Dsig/Compiler/SlabCircuitCodec.lean:decodeSlabCircuitSlbc_encode` (decode after encode is identity under `FitsU32`), `toL_encode`; proof-system side `dsig-v2/lean/Dsig/Compiler/SlabPiopSound.lean:slabSpine_sound` | Canonical. Duplicated/Fragmented: a second hand-written v1-only parser lives in `panzk/crates/panzk-zkvm/src/zkhol_circuit.rs:583-600` (prover-side witness solver) |
| `SLP1` (4 B ASCII, offset 0) | wire frame: hash-based proof of one `SLBC` circuit | `SLP1`(4) + coprocessor proofs + `u32` opening length + opening. Coprocessor proofs = AND proof (sumcheck, 3 ext, sumcheck, 1 ext), `u8` has-mul flag (+ multiplication proof), `u32` n + n lookup proofs, wiring proof (sumcheck, ext). Sumcheck = ext, `u32` rounds, per round (`u32` n + n ext), `u32` n + n ext. One ext = `BIN_EXT_BYTES` (GF(2^320), 40 B). Variable total. `slab_circuit.rs:1348-1393,1451-1481` | Fiat-Shamir: `BinTranscript` = TurboSHAKE256 sponge, domain `0x1C`, protocol label `dsig-v2/bin-transcript` + `dsig-slab/slab-circuit/transcript/v1` (`dsig-v2/crates/dsig-binfield/src/transcript.rs:13-15`, `slab_circuit.rs:61,1012`) | ZK argument (sumcheck + GKR over binary fields, Ligero or coset-BaseFold opening). Statement absorbed before the first challenge: `"dsig-slab/slab-circuit/statement/v1" || circuit digest50 || u32 nPub || pub_io words || u32 |context| || context` (`slab_circuit.rs:872-883`) | PQ (pure hash) at `Standard128`; `Everyday80` is the weaker profile and is the one hard-coded for the upgrade-floor proofs (see Findings 6, 7) | `prove_slab_circuit` (`slab_circuit.rs:999`) -> `verify_slab_circuit` (`:1033`); byte form `SlabCircuitProof::to_bytes/from_bytes` (`:1454,1470`); byte-form consumer: `FloorCert::from_bytes` (`panzk/crates/panzk-zkvm/src/floor_checker.rs:222-246`) | [Mechanized] statement only: `SlabPiopSound.lean:slabSpine_sound`. Byte codec of `SLP1`: [Unmodeled] | Canonical. The magic itself is not in the transcript (harmless: the body is) |
| `SLZ2` (4 B ASCII, offset 0) + `u8` tier | wire frame: lattice-compressed proof of one `SLBC` circuit | `SLZ2`(4), tier(1), coprocessor proofs (same encoding as `SLP1`), `u32` opening length, opening = one `SLBZ` blob. `dsig-v2/crates/dsig-compress/src/slab_circuit_slbz.rs:129-165` | same sponge; label `dsig-slab/slab-circuit/transcript/v1`, then absorb `"dsig-compress/slab-circuit-slbz/v2"` with `[tier]` (`slab_circuit_slbz.rs:202-203,279-280`) | ZK argument; same statement bytes as `SLP1`; opening is `SLBZ` v2 | NOT pure hash: soundness rests on Module-SIS/LWE style lattice assumptions (`Ring243`, `Ring71`). Conjectured PQ, not hash-only. The spine refuses it unless `SpineProofPolicy::AllowLatticeTransport` (`layerless_spine.rs:2512-2515`) | `prove_slab_circuit_slbz_v2` (`slab_circuit_slbz.rs:186`) -> `verify_slab_circuit_slbz_v2` (`:263`); callers `layerless_spine.rs:1701,1724`, `zklean.rs:606-650`, `zkhol_circuit.rs:817-832`, `cap_fold.rs:677-731` | [Unmodeled] for the frame. Lean files `dsig-v2/lean/Dsig/Crypto/{TailExtraction, OuterLabHvzk}.lean` mention SLBZ (not read end to end) | Canonical. Naming collision: the frame says `SLZ2`, the docs and types say "SLBZ v2" |
| `SLBZ` (4 B ASCII, offset 0) + `u8` wire version `2` | wire frame: lattice opening | magic(4), version(1), root commitment, optional coprocessor-mask commitment, mask commitment, batch mask sum (1 ext), `2*bit_vars` ext, `R243_LEAF_BITS` ext, packed GF(2^162) vector, packed signed parity vector, `LNP-Lite` proof. Every length is a function of the parameters (`bit_vars`, `m_rows`, `kappa_root`, `parity_bits`); no length field is read from the wire. `dsig-v2/crates/dsig-compress/src/labinius71.rs:3900-3990` | transcript absorbs `"dsig-compress/labinius71-zk/params"` with a descriptor = magic, 32-byte CRS seed `dsig-compress/labinius71-zk/v2\0\0`, tier, 12 shape words, two bounds, wire version, optional mask length, inner shape (`labinius71.rs:3768-3797,4161`), then the statement and layout descriptor (`:6119-6120`) | lattice commitment opening | lattice assumption (see `SLZ2`) | `SlabLaBinius71ZkProof::to_bytes` (`labinius71.rs:3900`) -> `from_bytes` (`:3933`) | [Unmodeled] (codec) | Canonical. Sister magics in the same file: `SLB1` (non-ZK opening, `labinius71.rs:93`), `SLBA` (aggregated opening, `:6642`); neither is consumed in this layer |
| `ZKFC` (4 B ASCII, offset 0) | wire frame: upgrade-floor certificate | `ZKFC`(4), `u32` n, n x 60 B method entry (`selector` u64, `circuit` 50 B, `confluent` u8, `reads_era` u8), then one `SLP1` proof. `panzk/crates/panzk-zkvm/src/floor_checker.rs:203-246` | table digest `digest50("bushel.meta.table", [entries])` (`bushel_host.rs:801-810`) | `SLP1` proof under context `panzk-zklean/floor-v1` or `panzk-zkhol/floor-v1` (`floor_checker.rs:41,43`), profile `Everyday80` | PQ (pure hash), 80-bit profile | `ZkLeanFloor::certify` (`floor_checker.rs:339`), `ZkHolFloor::certify` (`:425`) -> `FloorChecker::check` (`:382,459`), called from `BushelHost::submit` Register / UpgradeVk (`bushel_host.rs:2109`) | [Unmodeled] for the frame; the abstract gate is `PanZk/Bushel/TabFloorInstance.lean:tabFloorTheory` (see Findings 9) | Canonical |
| `ZHSH` (4 B ASCII) + `u32` version `1` | file format: public shape of a HOL proof DAG | `ZHSH`(4), version(4), name table, string table, public term arena, capacities, rule tape (length-prefixed lists; `zkhol_circuit.rs:126-`) | SHA-256 pin of the file (`zkhol_circuit.rs:41-43`); also `digest50("bushel.floor.zkhol", [sha256(slbc), shape])` (`floor_checker.rs:392`) | none | PQ (pure hash) | `Shape::to_bytes` (`zkhol_circuit.rs:127`) -> Lean `PanZk.ZkHol.Slab.decodeShape` via `panzk/lean/ZkHolSlabEmit.lean:6`; Rust `ZkHolCircuit::pinned` (`zkhol_circuit.rs:746`) | `?` (the Lean decoder file `PanZk/ZkHol/SlabEmit.lean` was not read) | Canonical |
| `WPRG` (4 B ASCII) | file format: word-program circuit bundle (`tab_escrow.wprog`, `conservation_k4.wprog`) | `?` (decoder is `WordCircuitBundle` / `WordSystem::from_bytes` in `dsig-slab`, not read) | SHA-256 pin (`bushel_host.rs:1379-1383`, `layerless_spine.rs:76-81`) | none | PQ (pure hash) | Lean `panzk/lean/ZkvmEmit.lean:210` -> `TabCircuit::from_wprg_bytes` (`bushel_host.rs:1435`), `pinned_conservation_k4_bundle` (`layerless_spine.rs:137`) | `?` | Canonical |
| `ZLPROG` v2, `ZLWIT` v1, `ZLPUB` v1, `ZLFACE` v1 (ASCII text headers) | file formats (text) for the Lean-kernel-in-ZK circuit | whitespace token streams (`zklean.rs:230,277,302`; `floor_checker.rs:143`) | SHA-256 pins (`zklean.rs:56-77`) | none | PQ (pure hash) | Lean `panzk/lean/ZkLeanUpgradeEmit.lean:94-112` -> `ZkLeanCircuit::pinned` (`zklean.rs:530`) | `?` | Canonical |
| `DRGSPNJ2` (8 B ASCII; `DRGSPNJ1` accepted as legacy) | journal | New files are `DRGSPNJ2`(8), then `u32 LE body_len ‖ body ‖ tag(50)`, with `body_len <= MAX_FRAME_BYTES = 16 MiB`. Frame 0 is genesis; every later frame is a state-changing request in accepted order. `tag = digest50_framed("panzk-spined/journal-frame/v2", [previous_tag, body])`, genesis previous tag `0^50`; `Spined::journal_head` is the last tag. Legacy `DRGSPNJ1` retains untagged `u32 length ‖ body` frames | TurboSHAKE256 `digest50` chain per frame for v2; v1 has none | local-file integrity chain, not a signature; genesis still contains principal MAC keys | v2 detects damage before the last frame and truncates an unacknowledged torn tail; v1 remains unauthenticated | `Spined::create` (`spined.rs:1533`) -> `journal_frame`, `journal_frame_tag` (`:1295-1313`), `Spined::open` replay (`:1549`) | [Unmodeled] | Canonical v2; legacy v1 read compatibility |
| (untagged) spine daemon RPC | wire frame, TCP | `u32` length + body. Request body = opcode u8: `1` QUERY_STATE; `2` MMR_PEAKS; `3` SUBMIT_TURN + encoded `SignedCall`; `4` SETTLE_PAYWORD_VOUCHER + `bushel_id` u64 + `instance_id` u64 + 108 B voucher = 125 B; `5` QUERY_TAB + 2 x u64 = 17 B. Response = status u8 (`0` ok / `1` error + UTF-8). QUERY_STATE payload = 356 B (2 x u64, u128, i64, u64, 6 x 50 B, u64). QUERY_TAB payload = 1 B (absent) or 74 B, or 122 B with a PayWord anchor (`spined.rs:58-62,541-558,1148-1194`) | none | transport: none (plain TCP, no TLS, no peer authentication). Opcode 3 carries a per-call MAC; opcodes 1, 2, 4, 5 are unauthenticated | unauthenticated transport; calls are `symmetric only` | `SpineRpcClient` (`spined.rs:1201-1300`) -> `Spined::serve_connection` (`:1071-1086`) | [Unmodeled] | Canonical |
| `DVCH0001` (8 B ASCII, offset 0), host side | wire frame: aggregated PayWord voucher | exactly 108 B: magic(8), `tab_id`(32), `allowance_id`(32), `tick` u32 LE, `preimage`(32) (`identity/crates/dregg-tab/src/lib.rs:58,64,486-496`) | Keccak-256 chain `H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x)`, 104 B input (`dregg-tab/src/lib.rs:345-355`) | hash-chain preimage only: `H^(tick - settled_ticks)(preimage) == last_tip`. No signature, no MAC, no caller identity (`bushel_host.rs:2351-2371`) | PQ (pure hash) as a preimage argument; it is a bearer token (Findings 1, 2, 3) | payer/worker: `CheckpointedTabPayer`, `TabTickVerifier::current_voucher` (`dregg-tab`) -> `BushelHost::settle_payword_voucher` (`bushel_host.rs:2305`), `HostOp::SettlePaywordVoucher` (`:2243`), spine `TurnProof::PaywordTab` (`layerless_spine.rs:2677-2742`), daemon opcode 4 (`spined.rs:1109-1124`) | [Unmodeled] on the host side: no Lean file states the host's PayWord step. (`panzk/lean/PanZk/Passkey/Delegation.lean` models a different, 184-byte passkey binding object) | Canonical frame; second verifier beside the on-chain and node verifiers owned by the payment layer |
| `DTABPW01` (8 B ASCII, first word of the hash input) | hash domain | 104 B input: tag(8), `tab_id`(32), `chain_id`(32), value(32) | Keccak-256 | n/a | PQ (pure hash) | `payword_iterate` (`dregg-tab/src/lib.rs:355`) -> same | [Unmodeled] here | Canonical (shared core) |
| `DRGTAB/BUSHEL/v1` (16 B ASCII prefix) | hash domain: PayWord `chain_id` for a host escrow | 112 B preimage: tag(16), `bushel_id` u64, `instance_id` u64, `payword_id`(32), `allowance_id`(32), `payer` u64, `worker` u64 (`bushel_host.rs:1018-1035`) | SHA-256 | n/a | PQ (pure hash) | `bushel_tab_chain_id` (`bushel_host.rs:1018`) -> no enforcing consumer: `PinPayword` only checks `chain_id != 0` (`bushel_host.rs:2213-2216`); used by tests | [Unmodeled] | Canonical but advisory (Findings 2) |
| `DPWT` (4 B ASCII, offset 0) | wire frame: winning-tile dispute bundle | fixed prefix 103 B: magic(4), `sigma`(32), `eta` u64, `root`(32), `m`,`k`,`n`,`r` u32 x 4, `num_primes` u8, `digest_mode` u8, `target` u64, has-proof u8. If proof: `t`,`i`,`l`,`j` u16 x 4, `su` u8, `sv` u8, `m_sub`(256), `u32` len + a-strip, `u32` len + b-strip, `u8` n + n x 32 B, `u8` n + n x 32 B. Then opening kind u8 (`0` PTQ1, `1` registered, `2` inadmissible block) + opening (`hfhss/crates/hfhss-wire/src/pouw.rs:32,1076-1150`) | bundle digest = TurboSHAKE (audit domain) of `"hfhss/bonsai-audit/tile/v1" || u64 len || bytes` (`hfhss/crates/dark-pouw/src/pouw_receipt.rs:102-108`) | none on the bundle; it is self-verifying work evidence (Merkle openings + target check) | PQ (pure hash) | `encode_tile_dispute_bundle_ptq1` (`pouw_receipt.rs:188`) -> `TileDisputeBundle::from_bytes` (`pouw.rs:1152`), `decode_tile_dispute_bundle_ptq1` (`pouw_receipt.rs:227`). Not parsed anywhere in `panzk-zkvm` | [Unmodeled] for the bytes; work rule modelled (next row) | Canonical. Owned by the proof-of-work layer; listed here because the spine uses the name |
| (untagged) `DpwtCheckpointBlock`; signature domain `dark-pouw/dpwt-checkpoint-sig/v2`, ML-DSA context `dark-pouw/dpwt-checkpoint` | in-memory consensus object; no byte form in this layer (`spined.rs:15-17` says so) | fields: ticket kind, proof payload, registered weight, weight Merkle proof, Ed448 signature, ML-DSA-44 key (1312 B) and signature (2420 B) (`hfhss/crates/dark-pouw/src/chain.rs:1329-1339`) | TurboSHAKE leaf-domain digest of `tag || chain_id || mldsa_pk_hash || block_hash || weight.root || k || n || kind byte || (job_id || payload_digest)? || miner_pk` (`chain.rs:1376-1399`) | Ed448 AND ML-DSA-44, both required (`chain.rs:1464-1477`); bonded-key check (`:1487-1489`); work proof | PQ (ML-DSA-44) with a classical co-signature; a quantum adversary still needs the ML-DSA key. How the ML-DSA key hash enters `BondedWorkerSet` was not read (`?`) | `sign_dpwt_checkpoint` (`chain.rs:1404`) -> `verify_dpwt_checkpoint_block` (`:1439`), called by `LayerlessSpineHost::apply_block` (`layerless_spine.rs:2379-2388`) | [Mechanized] work and fork-choice rule only: `panzk/lean/PanZk/Layerless/DpwtForkChoice.lean:checkpointWork`, `checkpointWork_le_blockWork`, `checkpointWork_unpaid_eq_idle`, `dpwtSpineStep_cumWork_strict_mono`, `prefersChain_*`. Signatures are not in the model (`acceptOnePass`, line 158, checks `eta = 0` and worker eligibility only) | Canonical |
| `PZKTLS01` (8 B ASCII) | retired zkTLS receipt magic | old XOR/AND receipt; no live Rust producer or consumer | old `panzk-zktls/zk-spine/v1` sponge | none live | n/a | none | [Unmodeled] | Legacy/Retired: current receipts use `PWCP0001`, `ZTL3`, `PZKTLS/EXCH/v1` and `PZKTLS/SESSION/v1` |
| `PWCP0001` (8 B ASCII, offset 0) | wire frame: word-level ChaCha20-Poly1305 record receipt | magic(8), word proof, integer-multiplication proof, wiring proof and opening; bounded vectors and no trailing bytes. `WordChaChaPolyReceipt::to_bytes/from_bytes` is the canonical record codec | `panzk-zktls/word-chacha-poly/v1`; statement binds nonce, AAD, ciphertext, tag, plaintext length, revealed slices and optional provenance | ZK opening under a hidden key; provenance is supplied by the enclosing notarized exchange/session object | PQ (pure hash) | `panzk-zktls` prover/verifier -> `ZTL3` embeds one request and one response `PWCP0001` blob (`settlement_wire.rs:624-688`) | [Mechanized] Lean-emitted word spine; byte codec unmodeled | Canonical; byte codec is live in `ZTL3` |
| `ZTL3` (4 B ASCII, offset 0) | wire frame: bidirectional notarized HTTP/TLS exchange transcript | request nonce(12), `u32`-length request ciphertext, request tag(16), response nonce(12), `u32`-length response ciphertext, response tag(16); blobs for notary ML-DSA-44 key/SNI/signature, timestamp and request/response record sequence numbers, request header window and redaction ranges, response header window, then request/response `PWCP0001` blobs. Canonical decode rejects trailing bytes (`settlement_wire.rs:624-700`) | `PZKTLS/EXCH/v1` notary transcript plus the two word-record transcripts | ML-DSA-44 `ProxyExchangeAttestation` and two ZK record openings; private request/response header values stay hidden | PQ (ML-DSA-44 + hash-based proof) | `ZkTlsTranscript::to_wire_bytes` -> `from_wire_bytes`; consumed by `panzk-zkvm` zkTLS discharge | [Unmodeled] for the outer byte codec | Canonical |
| `PZKTLS/SESSION/v1` (17 B ASCII; also ML-DSA context) | signature domain: handshake-bound notarized TLS 1.3 response record | `tag ‖ len16(sni) ‖ sni ‖ timestamp u64 ‖ direction(1) ‖ hello_hash(32) ‖ handshake_hash(32) ‖ SHTS(32) ‖ record_seq u64 ‖ record_digest(50)`; record digest domain is `PZKTLS/SESSION/v1/record`, transcript digest `.../transcript`. No client-chosen nonce | TurboSHAKE256 `digest50`; TLS 1.3 HKDF-SHA256 key schedule binds `SHTS` and handshake hash to the record key/nonce | ML-DSA-44 notary attestation plus one `SessionResponseReceipt` word-spine proof; HTTP private headers and JSON string bytes have enforced redaction classes | PQ (ML-DSA-44 + hash-based proof) | `panzk-zktls/src/session.rs:64-92,120-184` -> `prove_session_response` / `verify_session_response` | [Mechanized] TLS 1.3 key schedule and HTTP/JSON circuits; outer attestation unmodeled | Canonical |
| `PZKTLS/PROXY/v1` (15 B ASCII; also the ML-DSA context string) | signature domain: proxy attestation of one relayed server record | signed message = tag(15), `u16` len + SNI (<= 253 B, lowercase canonical), `timestamp_unix_s` u64, `record_seq` u64, record digest(50) = `83 + |sni|` B (`provenance.rs:94-108`). Record digest = `digest50("PZKTLS/PROXY/v1/record", [nonce, aad, ciphertext, tag])`; key hash = `digest50("PZKTLS/PROXY/v1/key", [pk])`; transcript digest = `digest50("PZKTLS/PROXY/v1/transcript", [message])` (`provenance.rs:74-81,166-196`) | TurboSHAKE256 (domain `0x1F`) | ML-DSA-44 signature by one pinned proxy key (1312 B key, 2420 B signature) | PQ (ML-DSA-44) | `ProxyTranscriptAttestation::issue` (`provenance.rs:129`) -> `verify` (`:179`), `ProxyProvenancePolicy::admits` (`:227`), `verify_notarized_oracle_response` (`:327`), `zktls_oracle::verify_zktls_discharge` (`panzk/crates/panzk-zkvm/src/zktls_oracle.rs:141`) | [Unmodeled] | Canonical (new) |
| `DTAB0002` (8 B) | file format: payer-side issuer snapshot | magic(8), `tab_id`(32), verifier key (33 B hypertree, or 1+2+1312 B ML-DSA-44), `total_budget` u64, `era_expiry` u64, ceiling (variable), `next_offset` u64, `next_seq` u64, `u32` n <= 65536 + n x 32 B sorted ids (`qsag/crates/qsag-cred/src/tab.rs:66,2625-2670`) | none | none (local snapshot) | unauthenticated | `Tab::to_wire` -> `Tab::from_wire` | [Unmodeled] in the Lean roots of this layer (`Qsag.Cred.TabAllowance` is named by `TabRefinement.lean` but is not imported by it) | Canonical |
| `DALW0002` (8 B) | wire frame: signed allowance | magic(8), allowance = 5 x 32 B ids, `u16` len + prefix (<= 256), `u8` n + n x (`u8` len + tool), `unit_price` u64, `max_ticks` u32, `era_ttl` u64, `cap` u64, `claim_grace` u64, `pay_root`(32), `seq` u64, `budget_offset` u64, `lease_epoch` u64; then verifier key; then signature (hypertree: 1+1+32+2 x 4325 = 8684 B; ML-DSA-44: 1+2+2420 = 2423 B) (`tab.rs:69,1681-1689,3821-3838,3669-3679,3705-3720`) | cSHAKE256 framed, customization `QSAG.TAB.GRANT.ALLOWANCE/v2`, over id + every field (`tab.rs:1446-1481,1634`) | constant-sum WOTS+C two-level hypertree (SHAKE256) or ML-DSA-44 | PQ (pure hash) or PQ (ML-DSA-44) | `Tab` issue path (`tab.rs:2482`) -> `SignedAllowance::from_wire` + `verify` (`:1691,1666`), `TabEscrowState::register_allowance` (`:3098`) | [Unmodeled] here | Canonical |
| `DSUB0002` (8 B) | wire frame: signed sub-tab grant | magic(8), 3 x 32 B ids, child key, `budget`, `budget_offset`, `era_expiry`, `claim_grace` u64 x 4, ceiling, `seq` u64, parent key, signature (`tab.rs:75,1785-1792,3879-3890`) | cSHAKE256 `QSAG.TAB.GRANT.SUBTAB/v2` | same schemes | PQ (pure hash) or PQ (ML-DSA-44) | `tab.rs:2547` -> `:1794,1770` | [Unmodeled] here | Canonical |
| `DECR0002` (8 B) | wire frame: early-close receipt | magic(8), `tab_id`(32), `allowance_id`(32), `final_tick` u32, `final_preimage`(32), payee key, payee signature, flag u8, optional worker key + signature (`tab.rs:72,1926-1944`) | cSHAKE256 `QSAG.TAB.EARLY_CLOSE.PAYEE/v1` over (tab_id, allowance_id, tick, preimage); the worker co-signs the same digest under `QSAG.TAB.EARLY_CLOSE.WORKER/v1` (`tab.rs:1893-1903,1921`) | same schemes | PQ (pure hash) or PQ (ML-DSA-44) | `sign_early_close` (`tab.rs:2170`) -> escrow close path (`:3290-3298`) | [Unmodeled] here | Canonical |
| `DESC0001` (8 B) | file format: escrow state snapshot | magic(8) + recursive body, nesting <= 8, maps <= 65536 entries (`tab.rs:78,3524-3541,3917-`) | none | none; decoder re-checks signature-independent invariants only (`tab.rs:3531-3541`) | unauthenticated | `TabEscrowState::to_wire` -> `from_wire` | [Unmodeled] here | Canonical |
| `DRGBLT2\0` (8 B, 7 ASCII + NUL) | file format: sealed client write-ahead record | 117 B idle or 193 B latched: magic(8), `chan_nym`(32), nonce(12), ciphertext(49 or 125), tag(16) (`panzk/crates/panzk-passkey-wasm/src/chan.rs:73,86-91`) | nonce derived from key, `chan_nym` and plaintext, re-derived and compared on open (`chan.rs:1184-1192`) | AES-256-GCM, key from HKDF info `DRGSNAP2/BELT-WAL-KEY/v1`, AAD bound to `chan_nym` | symmetric only | `chan.rs:1150-1161` -> `unseal_belt_state` (`:1163-1195`) | [Unmodeled] | Canonical. Not consumed by spine or host code; belongs to the passkey client |
| `DRGFBA02` | none found in code | no byte literal exists in any Rust, C++, GLSL or JS source; it appeared only in prose of `dsig-v2/lean/Dsig/DarkCoord/ShieldedFbaSound.lean`, removed 2026-12-08 | n/a | n/a | n/a | no producer, no consumer | none | Retired (Findings 14) |
| `DRGMAN/LEAF/v1`, `DRGMAN/NODE/v1` (14 B each) | hash domains: model-manifest Merkle tree | leaf = tag, `matrix_idx`, `dim_k`, `dim_n` (LE), 32 B root; node = tag, left, right (`dreggference/crates/dreggference-wire/src/receipt.rs:62-63,266-279`) | SHA-256 (via the `Hashv` callback) | n/a | PQ (pure hash) | `receipt.rs` only. Not referenced by any file of this layer | [Unmodeled] here | Canonical; out of this layer |
| `DRGPOOL2/ZK_SPEND/v1` (20 B) | hash domain prefix | `dreggference/crates/dreggference-wire/src/anon_pool.rs` | Keccak-256 | none | n/a (hash) | not consumed anywhere in `panzk-zkvm`, `panzk-zktls`, `qsag-cred` or the Lean files of this layer | n/a | out of this layer |

### 2. Domain separators (grouped under their parent)

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `bushel.authmesh.mac` | MAC | tag = first 32 B of `digest50(label, [key32, message])` | TurboSHAKE256 | keyed hash; the host holds every principal's key | symmetric only | `MacKeyring::tag` (`bushel_host.rs:439-442`) -> `MacKeyring::verify` (`:452-458`) | [Unmodeled] (Lean `AuthCtx` assumes a verified context) | Canonical |
| `bushel.authmesh.call` | signed-message digest | parts: 5 x u64 (`caller, root, bushel_id, instance_id, seq`), authority bytes, evidence bytes, op bytes (`bushel_host.rs:1209-1225`) | TurboSHAKE256 | MAC by caller | symmetric only | `SignedCall::message` -> `authenticate_at_era` (`:1961`) | [Unmodeled] | Canonical |
| `bushel.authmesh.call_action` | binding digest | 5 x u64 + op bytes (`:1201-1206`) | TurboSHAKE256 | n/a | PQ (pure hash) | discharge `call_bind` | [Unmodeled] | Canonical |
| `bushel.authmesh.link`, `.rule`, `.discharge`, `.discharge.zktls.v2`, `.zktls_caveat.v2` | signed-message digests | link: parent grant bytes, child grant bytes (`:403-405`); rule: 4 x u64 (`:351-353`); discharge: token bytes (`:247-249`); zkTLS variants in `zktls_oracle.rs:65-83,119-121` (the caveat digest covers notary, caveat_id, proxy key hash, SNI, timestamp window, slice offset, slice, profile byte) | TurboSHAKE256 | MAC by issuer / root / verifier / notary | symmetric only | `walk_chain` (`:2052-2064`), `authenticate_at_era` (`:1999-2044`) | `panzk/lean/PanZk/Authmesh/CapFoldSlabEmit.lean` models the folded variant, not these MAC links | Canonical |
| `bushel.state`, `bushel.vacant` | state commitment / nullifier | `[3 x u64 (bushel, instance, seq), state bytes]`; `[2 x u64]` (`:1359-1366`) | TurboSHAKE256 | n/a | PQ (pure hash) | host | `H (n, s)` of `BushelSpec.trace` (file not in this layer's list) | Canonical |
| `bushel.log.accepted`, `.refused`, `.cap_turn`, `.chain` | in-memory receipt log hash chain | `head' = digest50("bushel.log.chain", [head, entry digest])` (`:1323-1356,1915-1920`) | TurboSHAKE256 | none (unsigned head) | unauthenticated | `append` -> `verify_log` (`:1904-1913`) | [Unmodeled] | Canonical. Never persisted: neither `DRGSPNJ2` nor legacy `DRGSPNJ1` stores it |
| `bushel.meta.table`, `bushel.class_turn.v1`, `bushel.floor.zklean`, `.zklean.face`, `.zklean.code`, `.zklean.single`, `bushel.floor.code`, `bushel.floor.zkhol`, `.zkhol.code` | class / floor digests and class-turn transcript context | `class_turn_context` = tag, 2 x u64, `under_vk`(50), `method_circuit`(50), `nullifier`(50), `next_commit`(50) (`:951-968`) | TurboSHAKE256 (+ SHA-256 of artifacts) | n/a | PQ (pure hash) | `floor_checker.rs:47-58,105,292,392,409` | `TabFloorInstance.lean` abstracts all of them as `R.decode`, `R.tableDigest` | Canonical |
| `bushel.offspine.settlement`, `.chain`, `.fill`, `bushel.migrate.snapshot`, `bushel.peer.checkpoint`, `.open`, `.params`, `bushel.cap.slot`, `.turn`, `.table`, `bushel.cell.leaf`, `.node` | co-signed messages and commitments | preimages at `bushel_host.rs:2568-2581,2766-2768,2616-2623,4361-4373,4400,4648-4650,4751-4753,4828-4839,3339-3346` | TurboSHAKE256 | MAC by each party / cohort member / actor | symmetric only | host | Bushel Lean files outside this layer's list | Canonical |
| `bushel.sparse.zk.v1`, `bushel.salted.sparse.zk.v1`, `SPARSE_SALT_LEAF_V1` | transcript contexts and salted-leaf preimage tag | salted leaf = `TurboSHAKE256("SPARSE_SALT_LEAF_V1" || u64 value || salt32, 0x1F)` (`:3917,3951-3965`) | TurboSHAKE256 | `SLP1` proofs | PQ (pure hash) | `:3565-3585,4244-4270` | [Mechanized] `panzk/lean/PanZk/Bushel/SaltedLeafSlab.lean:cellOpLeg_sound`, `cellOpTurn_sound`, `sparseSaltLeafTag` | Canonical |
| `bushel.co_receipt.v1`, `.assembled.v1`, `.cap_handoff.v1`, `bushel.batch_co_receipt.v1`, `.edges.v1`, `.dark_fba.v1`, `.matcher_fee.v1`, `.pad.nf`, `.pad.cm`, `panzk-zkvm/co-receipt/leg-a/v2`, `.../leg-b/v2`, `BLIND_PORT_CAP_HANDOFF_V1` | digests and transcript contexts of two-party and batch turns | `co_receipt.rs:280,311,439,485,532,576,1420,1440,1447,1481-1491` | TurboSHAKE256 | `SLP1` proofs per leg | PQ (pure hash) | `co_receipt.rs` -> `BushelHost::accept_co_receipt` (`bushel_host.rs:2884`), `accept_batch_co_receipt` (`:3011`) | Bushel Lean files outside this layer's list | Canonical |
| `layerless.proof.conservation_k4`, `.permuted_conservation_k4`, `.permuted_conservation_k4.batch`, `.permuted_conservation_k4.slbz`, `.bushel_tab`, `.payword_tab`, `layerless.block.proof_fold.v1`, `.proof_fold.batch.v1`, `layerless.spine.tip.v1`, `layerless.mortal_ring.commit.v1` | proof digests, block certificate fold, tip hash | `layerless_spine.rs:1019,1051,1086,1112,1135,1630,2436,2849,2006,319` | TurboSHAKE256 | n/a | PQ (pure hash) | spine host | `PanZk.Layerless.Spine` (outside this layer's list) | Canonical |
| `panzk-zkvm/layerless-conservation-k4/v1` (sponge label), `panzk-zkvm/layerless-permuted-conservation-k4/v1` (context prefix), `panzk-zkvm/residual-membrane/v2`, `panzk-zkvm/sorted-gap-nft/v2`, `panzk-zklean/slab-v1`, `panzk-zkhol/slab-v1`, `panzk-zklean/floor-v1`, `panzk-zkhol/floor-v1`, `qsag-cred/cap-fold/v1` | Fiat-Shamir labels / contexts | `layerless_spine.rs:91-92`, `residual_membrane.rs:35`, `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs:72`, `zklean.rs:45`, `zkhol_circuit.rs:34`, `floor_checker.rs:41,43`, `cap_fold.rs:74` | TurboSHAKE256 sponge | ZK | PQ (pure hash) | as cited | [Mechanized] circuits: `PermutedConservationSlab.lean:permutedConservationSlab_sound`, `permutedConservationSlab_roundtrip`; `CapFoldSlabEmit.lean:capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation`, `capFold_registry_sound`; `OnionStampSlabEmit.lean:onionStampSlabCircuit_sat_implies_member`; `SortedGapNftSlabEmit.lean` update soundness | Canonical |
| `RHO`, `NF`, `EPH_NOTE_V1`, `NFT_STATE_V1`, `MEMBRANE_V1` | note / nullifier / state preimage tags | `rho = H("RHO" || nf0(50) || j)` 54 B; `nf = H("NF" || nk(50) || rho(50))` 102 B; ephemeral note 109 B = tag(11), asset u64, amount u64, nf(50), salt(32); NFT state 70 B = tag(12), root(50), next_free u64 (domain `0x28`); membrane = tag(11), hidden words, salt(32) (domain `0x29`) (`layerless_spine.rs:94-98,621-680`, `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs:61-63`, `residual_membrane.rs:38-42,515-533`) | TurboSHAKE256 | n/a | PQ (pure hash) | spine host | `panzk/lean/PanZk/Zkvm/SortedGapNft.lean` (scanned, not read end to end) | Canonical |
| `QSAG.TAB.*` (19 customization strings: `WOTSC.SKSEED/v2`, `WOTSC.PKSEED/v2`, `WOTSC.SIGN/v1`, `WOTSC.SUBTREE.CERT/v1`, `WOTSC.TREE.ID/v1`, `MLDSA44.ID/v1`, `ESCROW.ID/v1`, `ALLOWANCE.ID/v2`, `PAYWORD.DOMAIN/v1`, `SUBTAB.ID/v2`, `TOOLS/v1`, `CEILING/v1`, `GRANT.ALLOWANCE/v2`, `GRANT.SUBTAB/v2`, `EARLY_CLOSE.PAYEE/v1`, `EARLY_CLOSE.WORKER/v1`, `LEASE.PROGRESS/v1`, `ESCROW.REVOKE/v1`, `ESCROW.SUBTAB.RELEASE/v1`) | cSHAKE256 customization strings | length-framed inputs (`tab.rs:128-146`) | cSHAKE256 -> 32 B | hypertree or ML-DSA-44 signatures | PQ | `tab.rs` | [Unmodeled] here | Canonical. `v1`/`v2` mix is per-string, no coexisting twins |
| `DTABWPRF`, `DTABWCHN`, `DTABWGRD`, `DTABWLEF`, `DTABWMRK`, `DTABWPK1` (8 B each) | SHAKE256 single-block tags of the one-time signature | `tab.rs:120-125` | SHAKE256 | n/a | PQ (pure hash) | `tab.rs:416-537,845-903` | [Unmodeled] here | Canonical |
| `QSAG.CAPFOLD/v1`, `QSAG.CAPREG.LEAF/v1`, `QSAG.CAPREG.NODE/v1` (TurboSHAKE256 preimage prefixes, domain `0x1F`); `QSAG.CAPFOLD.GRANT/v1`, `.REVOKE/v1`, `.PRESENT/v1` (signature domains) | capability digests, registry tree, signatures | presentation digest = `u64 |context| || context || public words` (`cap_fold.rs:480-490`) | TurboSHAKE256 / cSHAKE256 | hypertree or ML-DSA-44 signature by the leaf holder + `SLP1` or `SLZ2` proof | PQ (ML-DSA-44 or hash) | `cap_fold.rs:341-405,617-731` | [Mechanized] `panzk/lean/PanZk/Authmesh/CapFoldSlabEmit.lean` (theorems above) | Canonical |
| `dsig-slab/slab-circuit/statement/v1`, `.../transcript/v1`, `.../batch-statement/v1`, `.../batch-transcript/v1`, `dsig-compress/slab-circuit-slbz/v2`, `dsig-compress/labinius71-zk/*` (22 labels), `dsig-v2/bin-transcript` | Fiat-Shamir labels | `slab_circuit.rs:60-61,1067-1068`, `slab_circuit_slbz.rs:32`, `labinius71.rs:3005-3026` | TurboSHAKE256 | n/a | n/a | as cited | `SlabPiopSound.lean` | Canonical |
| `dark-pouw/dpwt-checkpoint-sig/v2`, `dark-pouw/dpwt-checkpoint` | signature digest tag, ML-DSA context | `chain.rs:74,1384` | TurboSHAKE256 | Ed448 + ML-DSA-44 | PQ (ML-DSA-44) + classical | `chain.rs` | signatures not modelled | Canonical |

### Domain-separation map

Legend: C = spine `chain_id`, P = program / deployment id, E = epoch / era / slot, S = session / channel / object id, R = role.

| Domain | Ordered preimage | C | P | E | S | R |
|---|---|---|---|---|---|---|
| `bushel.authmesh.call` (`bushel_host.rs:1209-1225`) | caller, root, bushel_id, instance_id, seq, authority, evidence, op | no | no | no (seq only) | yes (bushel, instance, seq) | op tag byte |
| `bushel.authmesh.link` (`:403-405`) | parent grant, child grant (root, holder, ops_mask, offset, cap, expiry_era, scope, caveats) | no | no | expiry_era | scope (may be `Any`) | ops_mask |
| `bushel.authmesh.rule` (`:351-353`) | root, sealer, unsealer, yields | no | no | no | no | no |
| `bushel.authmesh.discharge` (`:232-249`) | verifier, caveat_id, subject, nonce, expiry_era, scope, optional call_bind | no | no | expiry_era | scope + nonce | no |
| `bushel.cap.turn` (`:4751-4753`) | actor, seq, turn body | no | no | no | actor seq | turn tag |
| `bushel.offspine.settlement` (`:2568-2581`) | bushel, instance, base_seq, turns, nullifier, next_commit, final cells, deltas, chain | no | no | no | yes | no |
| `bushel.peer.checkpoint` / `.open` (`:4361-4373`) | bushel, instance, seq, root (+ params) | no | no | no | yes | no |
| `DRGTAB/BUSHEL/v1` (`:1018-1035`) | bushel_id, instance_id, payword_id, allowance_id, payer, worker | no | no | no | yes | payer/worker order |
| `DTABPW01` chain | tab_id, chain_id, x | only through the caller-supplied `chain_id` | same | no | tab_id | no |
| conservation / permuted statement (`layerless_spine.rs:1215-1243,1297-1314,1560-1573`) | (circuit hash), anchor_tct_root, era_idx, bucket, expiry flag + era, nfs, cms, public words | no | circuit hash only | era_idx (1 byte tag) | anchor root | bucket |
| `layerless.spine.tip.v1` (`:2003-2020`) | work block hash, tct_root, nft_root, next_free, era, fee_excess, height, cum_work, weight_registry_root, mortal ring digest | indirectly (work block hash chain) | no | era, height | n/a | n/a |
| `dark-pouw/dpwt-checkpoint-sig/v2` (`chain.rs:1376-1399`) | chain_id, mldsa pk hash, block hash, weight root, k, n, kind, (job_id, payload_digest), miner_pk | yes | no | via block hash | job_id | kind byte |
| `bushel.class_turn.v1` (`bushel_host.rs:951-968`) | bushel, instance, under_vk, method_circuit, nullifier, next_commit | no | under_vk | no | yes | no |
| word-record statement (`panzk-zktls/src/lib.rs:964-998`) | nonce, aad, ciphertext, tag, pt_len, reveals, provenance suffix (proxy key hash, SNI, timestamp, record_seq, transcript digest) | no | no | attested timestamp | record digest + record_seq | no |
| `PZKTLS/PROXY/v1` (`provenance.rs:94-108`) | SNI, timestamp, record_seq, record digest | no | no | timestamp | record | proxy only |
| `QSAG.TAB.ESCROW.ID/v1` (`tab.rs:1402-1420`) | principal id, escrow_nonce, total_budget, slashing_reserve, open_era, era_expiry | no | no | open_era, era_expiry | nonce | no |
| `QSAG.TAB.PAYWORD.DOMAIN/v1` (`tab.rs:1424-1445`) | tab_id, principal_id, seq, worker_id, payee_id, budget_offset, lease_epoch | no | no | lease_epoch | tab_id, seq | worker / payee positions |
| `QSAG.CAPFOLD.PRESENT/v1` (`cap_fold.rs:480-490`) | verifier context, public statement words | only if the verifier puts it in `context` | same | expiry_era in statement | context | no |

Omissions that allow replay:

1. Closed 2026-12-08 (see Deployment binding above): every tag the host checks is over `host_bound_message(host_id, message)`.
   Before: no message of the authmesh family bound the spine `chain_id` or any host identity (`bushel_host.rs:1209-1225,403-405,351-353,232-249,4751-4753`).
   Two hosts that enrol the same principal key accept each other's tagged calls at equal `(bushel_id, instance_id, seq)`, and
   delegation links and rule tags (which carry no sequence number at all) on every such host forever. `SpinedGenesis.chain_id`
   exists (`spined.rs:699`) but never reaches `BushelHost`.
2. Closed 2026-12-08: the domain is `DRGTAB/BUSHEL/v2`, its preimage starts with the 32 B `host_id`, and `PinPayword`
   recomputes it. Before: `DRGTAB/BUSHEL/v1` omitted the spine `chain_id`, and the host did not recompute it (Findings 2).
3. Conservation statements do not bind `chain_id`; they bind `anchor_tct_root`. Two spines that share a pinned root (for
   example two forks of one history, or two deployments at the empty root) accept the same turn proof
   (`layerless_spine.rs:1215-1243`).
4. `derive_tab_id` (`tab.rs:1402-1420`) has no deployment or chain term: the same principal key, nonce and terms give the
   same escrow id under every adjudicator instance.
5. Neither the proxy attestation nor the word-record statement names a verifier, a chain or a caveat. One attested
   record discharges every caveat whose terms it meets; single use is entirely the discharge nonce of the surrounding
   token (`bushel_host.rs:2039-2042`) plus the caveat's timestamp window. `record_seq` is signed but no policy field
   constrains it (`provenance.rs:214-240`).

### Cross-crate call graph

- Lean -> bytes -> Rust: `dsig-v2/lean/.../SlabCircuit.lean:encodeSlabCircuitSlbc` -> `*.slbc` artifacts -> `dsig-slab::LoadedSlabCircuit::from_slbc_bytes`
  -> `prove_slab_circuit` / `verify_slab_circuit` (hash) or `dsig-compress::{prove,verify}_slab_circuit_slbz_v2` (lattice).
  Consumers: `panzk-zkvm` (spine conservation, salted cell op, co-receipt legs, zkLean, zkHOL, sorted-gap NFT, membrane),
  `qsag-cred::cap_fold`, `dregg-onion::stamps`, `dsig-certs`, `dsig-sheetpan`.
- Voucher: `dregg-tab` (frame + Keccak chain) -> `qsag-cred::tab` (allowance, adjudicator) and -> `panzk-zkvm::bushel_host`
  (`PinPayword`, `settle_payword_voucher`) -> `panzk-zkvm::layerless_spine` (`TurnProof::PaywordTab`) and `panzk-zkvm::spined`
  (opcode 4). The on-chain and node verifiers of the same frame are in the payment layer.
- Work checkpoint: `dark-pouw::chain::{sign,verify}_dpwt_checkpoint` -> `layerless_spine::apply_block`; the block's burned fee is
  computed by the spine (`layerless_spine.rs:2374-2378`) and handed to `dark-pouw` (`chain.rs:1537`), which applies the cap
  (`chain.rs:126-141`).
- Floor: Lean `ZkLeanUpgradeEmit` / `ZkHolSlabEmit` -> pinned artifacts -> `floor_checker::{ZkLeanFloorChecker, ZkHolFloorChecker}` ->
  `BushelHost::submit` (Register, UpgradeVk) -> `spined::SharedZkLeanFloors`.
- zkTLS: proxy (`panzk-zktls::provenance::ProxyTranscriptAttestation`, ML-DSA-44 via `dreggference-wire::mldsa44`) + prover
  (`prove_notarized_oracle_response`) -> `panzk-zkvm::zktls_oracle::verify_zktls_discharge` -> `BushelHost::authenticate_at_era`
  (`bushel_host.rs:2018-2035`). `panzk-zktls::provenance` carries a third private copy of the `digest50` framing
  (`provenance.rs:56-67`).

Same bytes encoded by hand in more than one place:

- `SLBC` v1: `dsig-slab/src/slab_circuit.rs:361-428` (v1 + v2) and `panzk-zkvm/src/zkhol_circuit.rs:583-600` (v1 only), plus
  the Lean encoder/decoder. The Rust v2 loader adds limits that Lean does not have (`slab_circuit.rs:34-37`).
- Sumcheck / extension-vector proof encoding: `dsig-slab/src/slab_circuit.rs:1257-1344` (`WireOut`/`WireIn`) and
  `panzk-zktls/src/lib.rs:193-290` (`write_zk_sumcheck`/`read_zk_sumcheck`) are two hand-written codecs for the same
  `ZkSumcheckProof` and `WiringZkProof` types.
- `digest50` framing: `bushel_host.rs:116-127`, `layerless_spine.rs:122-134` and `panzk-zktls/src/provenance.rs:56-67` (three copies, same domain byte `0x1F`).
- `SignedCall`: canonical wire bytes in `spined.rs:470-492` versus the tagged message in `bushel_host.rs:1209-1225` (two
  independent serialisations of one struct; the tag is over the second, the journal stores the first).
- `HostOp`: `spined.rs:374-433` (wire) versus `HostOp::bytes` in `bushel_host.rs:1146-1161` (tag). They differ on
  `UpgradeVk` (wire carries the table, the tag carries its digest) and must be kept in step by hand.
- Tab step: Rust `tab_step` (`bushel_host.rs:728-775`), the Lean-emitted `tab_escrow.wprog`, and Lean `tabStep`. The host
  cross-checks the first two at run time (`checked_tab_step_on`, `bushel_host.rs:2689`).
- Work rule: Rust `checkpoint_block_work` (`chain.rs:126-141`) versus Lean `checkpointWork` (`DpwtForkChoice.lean:191-194`).
  They differ: Rust clamps the idle base to at least 1 and `target_work` to at least 1; Lean has no clamp.

### Collisions, duplicates and dead weight

- `SLBC` v1 and v2 coexist by design (a v1 file is a v2 circuit with no blocks; a v2 header with zero blocks is rejected,
  `slab_circuit.rs:374-376`). No version field is outside the hashed bytes.
- Four proof-container magics for one family: `SLP1` (hash), `SLZ2` (outer lattice frame), `SLBZ` (inner lattice opening),
  plus `SLB1` and `SLBA` in the same crate. Prose and type names call `SLZ2` "SLBZ v2"; a reader of bytes sees `SLZ2`
  first and `SLBZ` at an offset that depends on the circuit.
- `PZKTLS01` is retired and has no live producer or consumer. `PWCP0001`'s byte codec is live: `ZTL3` carries one request and one response `PWCP0001` blob, and `settlement_wire.rs` is the canonical daemon exchange codec.
- The `PZKTLS` prefix names distinct object classes: retired `PZKTLS01`, live `ZTL3`, and the signature domains `PZKTLS/PROXY/v1`, `PZKTLS/EXCH/v1` and `PZKTLS/SESSION/v1`; they are not successive versions of one frame.
- `DRGTAB/BUSHEL/v1`: defined, used by tests, enforced nowhere.
- `DRGFBA02`: prose only; the crate it cites is absent.
- `DRGMAN/*`, `DRGPOOL2/ZK_SPEND/v1`, `DRGBLT2\0`: not consumed by any file of this layer.
- `CallAuthority::Folded` has wire tag `1` reserved in the tagged message (`bushel_host.rs:1218`) but the daemon decoder
  rejects it (`spined.rs:497-501`) and the daemon's authenticator cannot construct one (`Infallible`).
- Three tab specifications exist (`TabRefinement.lean:5-10` says so): the host's amount-based escrow, the `qsag-cred`
  tick-based adjudicator, and the on-chain escrow. Only the first is related by theorem to the abstract adjudicator.

### Findings

1. **PayWord payout is not bound to the worker on the spine.** CONFIRMED (read `layerless_spine.rs:2677-2742`,
   `bushel_host.rs:2305-2426`, test at `layerless_spine.rs:5080-5140`). `TurnProof::PaywordTab` carries only the 108-byte
   voucher and a conservation proof. The host checks that some public input leg has `amount == payout`
   (`layerless_spine.rs:2715-2727`) and that `nfs[0]/cms[0]` equal the receipt. The output commitments `cms[1..]` are free
   50-byte values chosen by whoever assembles the turn; nothing ties them to `anchor.worker`, and
   `settle_payword_voucher` takes no caller. Attack: any party that sees a voucher in transit (a relay, a block producer,
   a daemon peer) submits the turn first with its own output commitment and takes `delta * fee_per_tick`; the worker's
   later submission is refused as stale.
2. **The host never checks the PayWord `chain_id`; cross-host and cross-ledger voucher replay.** CONFIRMED
   (`bushel_host.rs:2213-2225,2368`). `PinPayword` accepts any non-zero `chain_id`; `bushel_tab_chain_id` is not called by
   the host, and its preimage has no spine `chain_id` anyway (`:1018-1035`). The doc comment at `:1016-1017` invites pinning
   the on-chain `DRGTAB/CHAIN/v1` id. Attack: an escrow pinned with the on-chain id (or two hosts with equal
   bushel/instance/principal numbers) lets one stream of preimages be settled once per ledger, drawing each escrow for
   the same work.
3. **`allowance_id` is not inside the hash chain.** CONFIRMED (`identity/crates/dregg-tab/src/lib.rs:345-355`,
   `bushel_host.rs:2357`). It is compared as a plain field only; the chain commits to `(tab_id, chain_id)`. Two allowances
   that share those two values and a `pay_root` are interchangeable at the hash level; separation depends on every issuer
   deriving a fresh `chain_id` per allowance, which Findings 2 shows the host does not enforce.
4. **Escrow state is not reconciled with any funded balance.** CONFIRMED for the daemon (`spined.rs:1118-1128`,
   `bushel_host.rs:2135-2160`); CONFIRMED for the spine as far as `apply_block` (`layerless_spine.rs:2563-2572` accepts only
   `HostOp::Tab` in a `BushelTab` turn). `OpenTab` creates `TabState { budget }` and journals a `+budget` delta; no note is
   consumed and no on-chain account is read. The spine has no turn kind that carries `OpenTab` with a matching output leg,
   so an escrow is opened through `bushel_host_mut()` or daemon opcode 3 unfunded, and its later payouts enter the note
   set as conservation input legs. Scenario: a payer opens a budget of any size below 2^63 and a colluding payee settles
   it into spendable notes.
5. **Conservation turns prove arithmetic over public legs, not note ownership.** CONFIRMED for `ConservationK4`,
   `PermutedConservationK4`, `PureHashSlabBatch`, `PermutedConservationK4Slbz` (`layerless_spine.rs:2465-2562`,
   `2149-2176`, `1382-1430`, `1601-1616`). The checks are: anchor root equals the pinned root, native asset, mint word is
   zero, fee equals the era fee, and a proof that the public `(asset, amount, is_output)` legs balance. There is no
   membership proof of an input commitment under `anchor_tct_root`, no opening of `cms` to the leg amounts, and no
   derivation check of `nfs` from a spending key (`nf_of`/`rho_of` are defined at `:621-657` but not called by
   `apply_block`; `ephemeral_note_cm` is checked only for intra-block links, `:835`). Scenario: a block producer includes
   a turn with fresh random `nfs`, an input leg of any amount, and its own `cms`. The amounts are also public, so the
   turn hides nothing. If a stronger note circuit is meant to wrap this kernel, it is not wired into the host that was
   read.
6. **`ClassTurn` lets the prover choose the proof profile.** The profile half is closed 2026-12-08: `accept_class_turn`
   refuses a turn whose `profile` is not the host's (`ClassTurnRefusal::ProfileMismatch`) and verifies at the host's;
   `accept_co_receipt`, `accept_batch_co_receipt` and off-spine step proofs do the same. `mode` is still the turn's, and
   the nullifier observation below stands. As found: CONFIRMED (`bushel_host.rs:935-946,2986-2989`). `profile` and
   `mode` are fields of the submitted turn and are passed straight to `verify_slab_circuit`. Attack: every class turn can
   be proved at `Everyday80` even on a host whose spine runs `Standard128`. The same function takes `nullifier`,
   `next_commit` and `pub_io` from the turn without comparing `nullifier` to any commitment the host holds; only reuse is
   refused (`:2983-2985`). SUSPECTED consequence (the method circuits were not read): a class turn can name a pre-state
   that never existed unless the circuit itself pins it.
7. **Closed 2026-12-08: upgrade-floor certificates verify at `Standard128`**, as do the bare `prove` / `verify` of both
   circuits (`PROFILE` in `zklean.rs` and `zkhol_circuit.rs`). As found: CONFIRMED (`zklean.rs:46`, `zkhol_circuit.rs:35`,
   `floor_checker.rs:354,431`). `PROFILE = BinZkProfile::Everyday80` is a constant for both floor checkers, while
   `SpinedGenesis` fixes the spine at `Standard128` (`spined.rs:784`). The gate that decides which code a class may install
   is therefore the weakest proof in the system (documented by its own crate as about 91 bits against a quantum
   adversary, `dsig-v2/crates/dsig-binfield/src/zk_ligero.rs:11-13`).
8. **The on-spine tab path ignores the class's installed method table.** CONFIRMED (`bushel_host.rs:2254-2270,2689`).
   `HostOp::Tab` always runs the built-in `tab_step` cross-checked against the pinned `tab_escrow.wprog`, whatever `vk` the
   class holds. A certified upgrade changes what `accept_class_turn` and the co-receipt paths admit, not what
   `Settle`/`Roll`/`Expire` do. A reader of the upgrade theorems should not assume that an upgraded class changes tab
   behaviour on this host.
9. **Lean: what the tab theorems say, and what they do not.** CONFIRMED by reading the statements.
   - `TabRefinement.lean:545` `tab_no_overpay`: for every journal `xs`, `(fold p (init p) xs).settled.toNat <= p.budget.toNat`.
     No overdraft. Hypothesis `hg : m + 1 <= p.grace.toNat`.
   - `:553` `tab_refund_conservation`: if the journal ends closed, the abstract record has `refunded = some r` and
     `settled + r = budget`.
   - `:567` `tab_monotone_watermark`: `settled` after `xs` is at most `settled` after `xs ++ ys`. Monotone settle.
   - `:596` `tab_closed_run_pays_out_budget`: the deltas of a closed run sum to `-budget` on the escrow asset;
     `:611` `tab_open_run_pays_out_settled`: an open run sums to `-settled`.
   - `:583` `tab_public_challenge_window_before_reclaim`: existence of `t0, now` with `expiry + (grace - (m+1)) < t0`,
     `t0 + m <= now`, `expiry + grace <= now`. The witness `t0 = verifiedEra - m` is invented by the abstraction
     (`absActions`, `:365-368`): the host closes in ONE call, so no initiation is ever visible to the payee. The only
     operational content is `expiry + grace <= now`; the "public challenge window" of the two-phase adjudicators is not a
     property of this host.
   - All five transfer theorems need `m + 1 <= grace`. The Rust `OpenTab` accepts `grace = 0`
     (`bushel_host.rs:2144-2156`); for such an escrow no `m` exists and the transfer theorems say nothing.
   - `TabFloorInstance.lean:173` `tab_refines : CodeRefines tabStep := fun _ h => h` is `P -> P` by construction (the floor
     IS `tabStep`). It is only the base case; the non-trivial instances are `capped_refines` (`:233`) and
     `tab_upgrade_stays_tab` (`:472`).
   - `:181` `tab_spent_unexpirable_stuck` and `:206` `open_is_not_movable` are honest negative results: an open escrow with
     the budget drawn and `expiry + grace >= 2^64` can never be closed.
   - `tabFloorTheory.check` (`:375`) is `decide (vk = cert.vk) && decide (floor = R.floor)` where `cert` is a Lean structure
     that already contains proofs of `CodeRefines` and `CodeLive`, and `R.decode : Digest50 -> TabCode` is an uninterpreted
     function. The Rust `FloorChecker::check(vk, floor, cert_bytes)` (a `ZKFC` frame verified at 80 bits) is the bridge
     and is not modelled; neither is the claim that a 50-byte digest determines code.
   - Not covered by any theorem read: PayWord pinning and voucher settlement (`bushel_host.rs:2193-2426`, including the
     synthetic grant built at `:2383-2401`), `Hold` and off-spine sessions, peer cohorts and `PeerExit`, `Freeze` and
     migration, MAC authentication and delegation walking, discharge replay, worker binding, pool funding, disputes, and
     any link between `AssetDelta` and real value. Era is an argument of the model; in the daemon it is a constant
     (Findings 10).
10. **In the daemon, the era never advances.** CONFIRMED (`spined.rs:914`, `layerless_spine.rs:2064`; no call to
    `set_anchor` or `apply_checkpoint_block` in `spined.rs` or `bin/panzk-spined.rs`; a checkpoint block has no wire form,
    `spined.rs:15-17`). The anchor stays `{root_era: 1, now_era: 1}`. Consequences: `Expire` requires
    `expiry <= era` (`bushel_host.rs:767-770`), so an escrow opened with `expiry > 1` can never be reclaimed by the payer
    through the daemon; grants and discharges with `expiry_era >= 1` never expire.
11. **`DRGSPNJ2` integrity and crash behaviour.** Updated for the landed tagged journal (`spined.rs:39-49,1286-1313,1533-1609`).
    - New files chain a 50-byte `digest50_framed("panzk-spined/journal-frame/v2", [previous_tag, body])` tag into every frame. Damage to a non-final frame is detected on open instead of silently dropping its acknowledged suffix; a torn or badly tagged final frame is treated as unacknowledged and cut off.
    - Crash ordering remains append + `sync_data` before apply. A failed append or a panic during apply rolls the file back and poisons the daemon against later appends; replay starts from genesis onto fresh state.
    - Legacy `DRGSPNJ1` files remain readable with their original untagged frames. The former "bit-flipped length erases the suffix" finding applies only to that legacy format, not to newly created `DRGSPNJ2` files.
    - Separate operational concerns remain: creation syncs the file rather than its directory, the genesis contains principal MAC keys in clear, and unauthenticated request surfaces can still cause disk/CU work. Those are not frame-integrity claims.
12. **Oracle provenance rests on one proxy key and on a name the proxy cannot authenticate.** The working tree now binds
    each record proof to an ML-DSA-44 attestation (`provenance.rs:94-208,327-`), which removes the earlier gap where a
    prover who holds the session key could encrypt any response itself (still true of the committed `PZKTLS01` path).
    What remains, CONFIRMED from the signed message and the policy (`provenance.rs:94-108,214-240`): the proxy signs
    `(SNI, timestamp, record_seq, record digest)` and the policy pins exactly one proxy key hash; there is no threshold
    and no second attester. SUSPECTED (no proxy implementation is in the tree to read): in TLS 1.3 the server
    certificate is encrypted, so a relay that does not terminate TLS can attest only the server name the client put in
    `ClientHello` and the address it connected to, not that the peer proved that name. A client that steers the proxy to
    a host it controls obtains a genuine attestation for any SNI. Also CONFIRMED: the notary's tag on the discharge is
    checked first and is, with the default authenticator, a MAC whose key the host holds
    (`zktls_oracle.rs:141-152`, `bushel_host.rs:2024-2033`), and a caveat may itself name the 80-bit profile
    (`zktls_oracle.rs:58-59,66-69`).
13. **Authentication of every host call is a shared-key MAC.** CONFIRMED (`bushel_host.rs:422-458`, `spined.rs:693`). The
    daemon's only authenticator is `MacKeyring`; the host can forge any principal's call, link, rule or discharge, and
    receipts convince nobody else. Combined with the missing chain binding (Domain-separation map, item 1) a key shared
    by two deployments replays across them.
14. **Closed 2026-12-08: dead reference.** `DRGFBA02` and `dreggference/crates/dreggference-darkfba` were cited only by
    `dsig-v2/lean/Dsig/DarkCoord/ShieldedFbaSound.lean`, a model of the BLS12-381 shielded auction whose Rust was deleted.
    The module and its import in `Dsig.lean` are removed; `DarkFbaSound.lean` models the auction that is implemented.
15. **`SLBC` loader on untrusted input.** SUSPECTED (no caller that feeds attacker bytes was found; every site listed in
    the registry passes compiled-in bytes or bytes checked against a SHA-256 pin, except
    `residual_membrane.rs:1002`, `dsig-certs/src/ranked_reasons_zk.rs:399,410` and `symbolic_bisim_zk.rs:335`, whose callers
    were not traced). A v2 block's reads are unrolled per instance (`slab_circuit.rs:466-470`) under a bound of 2^32
    linear-form terms (`:431-436`), so a descriptor of a few hundred bytes with `count` near 2^30 and one read asks for
    tens of gigabytes. `num_words` up to 2^32 - 1 is accepted from the header. If a descriptor ever arrives from a peer,
    this is a memory exhaustion.
16. **Proof-container headers versus transcript.** CONFIRMED (`slab_circuit.rs:476,872-883`,
    `slab_circuit_slbz.rs:202-203`, `labinius71.rs:3768-3797,4161`, `panzk-zktls/src/lib.rs:964-998`). For `SLBC` every header
    field is inside the hashed bytes. For `SLP1`/`SLZ2` the statement absorbs the circuit digest, `u32` count + public
    words and `u32` length + context; the lattice frame also absorbs the tier, CRS seed, shape and wire version. Proof
    vector lengths on the wire are not absorbed as such but are fixed by the circuit plan and checked against it
    (`slab_circuit.rs:1042-1044`). The 4-byte magics `SLP1` and `SLZ2` are not absorbed (no consequence found). None
    found beyond Findings 6 and 7, where the profile itself is outside what the verifier pins.
17. **Work bonus: where the cap is, and what feeds it.** CONFIRMED (`hfhss/crates/dark-pouw/src/chain.rs:126-141,1537-1547`,
    `layerless_spine.rs:2374-2388`). There is no token named DPWT and no mint: the quantity created is consensus work.
    Every verified checkpoint earns `max(1, floor(gamma * W))`; a useful one adds
    `min(W - base, fee_burned * work_per_burned_unit)`; the `min` at `chain.rs:140` is the cap, and it is enforced inside
    `checkpoint_block_work`, called from `verify_dpwt_checkpoint_block`. `fee_burned` is the sum of the era-pinned fee of
    every turn in the block (`layerless_spine.rs:2374-2378`) and is computed before the turns are verified; a block whose
    turns fail returns an error and changes nothing. The rate comes from `BurnGovernor` (trailing average with a floor,
    `chain.rs:199-232`). The Lean model matches the cap (`DpwtForkChoice.lean:182-194`, `checkpointWork_le_blockWork`,
    `uncapped_bonus_lets_self_dealing_undercut_idle`) but not the clamps to 1. Given Findings 5, the fee "burned" by a
    turn is a public number in a turn that proves no ownership, so on this host a block producer can fill a block with
    fabricated turns and collect the full bonus without destroying any value: SUSPECTED as an end-to-end attack (it
    needs Findings 5 to hold in the deployed note circuit), CONFIRMED as far as the code read.
18. **Signed call is not bound to the turn that carries it.** CONFIRMED (`bushel_host.rs:1209-1225`,
    `layerless_spine.rs:1098-1116,2563-2676`). `SignedCall::message` has no envelope field. For a `BushelTab` turn the
    payee's tagged `Settle` can be lifted by a block producer and wrapped with a conservation proof whose output
    commitment is the producer's own; the tab proof needs only public inputs. Same shape as Findings 1, for the
    authenticated path.
19. **Doc versus code.** `layerless_spine.rs:19-21` describes the checkpoint as "strict Ed448 verification"; the verifier
    also requires ML-DSA-44 (`chain.rs:1464-1477`). `spined.rs:19-22` ("appended and synced before it is applied") matches
    the code. `bushel_host.rs:2299-2304` says the voucher path "emits the exact payout delta to `worker`"; the delta is a
    number in a receipt and no code credits the worker (Findings 1).


---

## Layer 6: Fountain, Dead-Drop and Storage

Scope: the `dragons-breath` row and column fountains, the strip-worker pool, the dead drop and its PIR
directories, the `share-fountain` committee, the custodian erasure receipt, and the sketch file formats.

What the cells below rest on:

- Read in full (non-test part): `dragons-breath/crates/dragons-breath-core/src/spray.rs`, `raa.rs`;
  `dragons-breath/crates/dragons-breath-condenser/src/dead_drop/discovery.rs`, `bin/dragon_worker.rs`,
  `bin/dragon_dead_drop.rs`; `hfhss/crates/share-fountain/src/roster.rs`;
  `dreggference/crates/dreggference-node/src/dsketch.rs` (lines 1-400).
- Read the sections that define or consume a tag, plus every decoder: `column_fountain.rs` (1-330, 1076-1994),
  `net_pool.rs` (1-610, 855-1175, 1305-1352, 1576-1600), `dead_drop_net.rs` (1-140, 155-784, 864-902, 1040-1700,
  1790-1860), `dead_drop.rs` (60-330, 476-580, 640-662, 790-822, 1684-1808), `share-fountain/src/cluster.rs`
  (1-70, 300-1000, 1095-1108, 1246-1316, 1450-1460, 1570-1660, 1700-1830, 1883-1892), `hfhss-wire/src/erasure.rs`
  (1-440), `dreggference-wire/src/ed448_slash.rs` (690-1133), `dreggference-node/src/inference.rs` (615-860),
  `worker_ed448.rs` (30-75, 380-520 and the journal call sites), `grid.rs` (360-436, 575-600), `engine.rs` (500-530),
  `identity/crates/dregg-id/src/slash.rs` (1-140).
- Outline plus tag search only, NOT read line by line: `dreggference-node/src/stream_failover.rs` and
  `stream_failover/colshard.rs` (header 1-80 read). Neither file defines a tag or a hash domain of its own
  (searched for byte-string literals and `DRG*`); they consume `WorkerQueryAuth` / `WorkerStreamReceipt` from
  `worker_ed448.rs`, which belong to the channel/receipt layer.
- Lean: `lean/Spec/DropletSrpm3.lean` (header, outline, statements of `cauchy_ramp_disjoint_t_privacy`,
  `postcommit_freivalds_soundness`, `postcommit_freivalds_soundness_m31`); `hfhss/lean/Hfhss/ErasureHonestModel.lean`
  (header, outline, statement of `signed_chained_erasure_blocks_lazy_and_stale`);
  `lean/Spec/PreDecryptSketch.lean:2006` (statement of `scrape_dual_screen_completeness_and_soundness`).
  No `sorry` or `axiom` hit in `DropletSrpm3.lean`; the proofs were not rebuilt (no builds were run).

Common facts used in several rows:

- `Xof::new(parts)` is SHAKE256 over `len_le64(part) || part` for each part
  (`dragons-breath/crates/dragons-breath-core/src/field.rs:987-995`).
- `FraudStatement` is 121 bytes: `"DRGSLSH1"(8) || kind u8 || epoch u64 LE || session_id[32] || round_or_step u64 LE ||
  accused_operator[32] || payload_digest[32]`, signed with Ed448 under context `DRGSLSH1`
  (`identity/crates/dregg-id/src/slash.rs:17,73-110`). It carries no chain id and no program id.
- Ed448 public key 57 B, signature 114 B.

### Tags

| Tag (exact bytes) | Kind | Size & layout | Hash | Auth / signature / ZK | PQ status | Producer -> Consumer | Lean | Status |
|---|---|---|---|---|---|---|---|---|
| `DRGBRTH1` (8 B ASCII, no padding, trailing `1` is the version digit; wire magic at offset 0) | wire frame (row-fountain droplet query / response) | `26 + 4*rows*cols` B: magic[8], `WIRE_VERSION`=1 u8, kind u8 (1 query, 2 response), id u64 LE, rows u32 LE, cols u32 LE, then `rows*cols` M31 words u32 LE, each `< 2^31-1` (`spray.rs:44-58,71-110`) | none in the frame (SHAKE256 only derives the encoder randomness) | nothing in the frame. A response is accepted by the client-private Freivalds probes (`Sieve::check`, `spray.rs:197`), error about `p^-probes` per row | `unauthenticated` (statistical check with client-secret probes; no signature) | `put_frame` via `Droplet::encode` / `encode_response` (`spray.rs:71,120,131`) -> `take_frame` via `Droplet::decode` / `decode_response` (`spray.rs:85,123,134`); live callers `dragons-breath-condenser/src/condenser_net.rs:1027-1028,1701` | `[Mechanized] lean/Spec/DropletSrpm3.lean:cauchy_ramp_disjoint_t_privacy` (mask algebra of the droplet for `m <= T` observed droplets only; the frame bytes, the LT draw and the sparse-noise term are not modeled) | Canonical for the condenser path. Duplicated/Fragmented: the strip-worker pool sends the same query matrix as an untagged `QUERY` body (`net_pool.rs:1099-1101`) instead of this frame |
| `DRGCFLT1` (8 B ASCII; witness magic at offset 0, variant byte at offset 8) | on-chain instruction payload (computational-fault witness for `OPEN_ED448_FRAUD_SLASH`, purpose 2) | max 600 B. Variant 1 `DROPLET_FREIVALDS`: `49 + 4L` B = magic[8], 0x01, session_context[32], spark_hint_eval u32 LE, strip_len u32 LE, L M31 words, `1 <= L <= 136`. Variant 2 `DROPLET_SIGNED_RESPONSE`: `59 + 4(rows*k + k*cols + rows*cols)` B = magic[8], 0x02, query_id u64 LE, worker_nonce[32], rows u16, k u16, cols u16, bad_flat u32, query words, strip words, response words. Variant 3 `FOUNTAIN_SCRAPE_PARITY`: magic[8], 0x03, degree_d u8, depth u8, n_points u16 LE, specs_digest[32], then depth 0: `m` u16 indices + `n_points` x (x u64, y u64); depth 1..4: `m` x (idx u16, x u64, y u64, `depth` x sibling[32]); `m = degree_d + 2` (`ed448_slash.rs:740-1133`, `column_fountain.rs:1651-1657,1958-1969`, `roster.rs:520-568`) | BLAKE3 (all `DRGCFLT1/*` domains); variant 2 also SHAKE256 for the query context | the witness is unsigned; it is bound to an accused-signed `FraudStatement` through `payload_digest` and `session_id`, and that statement carries conjunctive Ed448 and `DRGMLJF1` ML-DSA-44 signatures | PQ-conjunctive (Ed448 AND ML-DSA-44); `pq_root` also enters `OperatorId::derive` | Variant 1: `SignedResponse::to_onchain_freivalds_fault_witness` (`column_fountain.rs:1625`). Variant 2: `SlashCert::to_onchain_comp_fault_witness` (`column_fountain.rs:1898`). Variant 3: `SignedScrapeShareCommitment::encode_onchain_witness` (`roster.rs:496`). Shared `#![no_std]` builders in `dreggference-wire/src/ed448_slash.rs` -> `verify_comp_fault_witness` (`ed448_slash.rs:1119`), called by `dreggference-program/src/ed448_slash.rs:409` | `[Unmodeled]` as a byte object. Related algebra only: `lean/Spec/PreDecryptSketch.lean:scrape_dual_screen_completeness_and_soundness` (dual-code syndrome is zero on codewords) and `DropletSrpm3.lean:postcommit_freivalds_soundness_m31` (a different game, see Finding 5) | Canonical. All three producers call the shared wire encoders (closed 2026-12-08) |
| `DRGDRPL1` (8 B ASCII; magic at offset 0 of `aux_evidence`) | wire frame (off-chain evidence blob inside `FraudProofEnvelope.aux_evidence`) | `100 + 4n` B: magic[8], strips u32, max_errors u32, context[32], column u64, accused_task u32, strip_digest[32], rows u32, cols u32, `n = rows*cols` words (all LE) (`column_fountain.rs:1865-1878`) | none | none of its own; rides next to the accused's Ed448-signed statement | `CLASSICAL ONLY (Ed448)` (inherited) | `SlashCert::to_fraud_envelope` (`column_fountain.rs:1850`) -> no consumer: no parser of this layout exists in the tree | `[Unmodeled]` | Dead weight: produced, never parsed. Superseded in practice by `DRGCFLT1` variant 2 |
| `DRGSFRC1` (8 B ASCII; magic at offset 0) | wire frame (committee slash receipt, also the `aux_evidence` of committee envelopes) | variable: magic[8], tag u8 in 1..5, then body. 1 `HolderOffCodeword`: job u64, specs, contribution, arrivals. 2 `HolderEquivocation`: two contributions. 3 `KingForgedRoot`: king u64, round u64, specs_digest[32], root[32], sig[114], specs, arrivals. 4 `KingFalseAccusation`: king u64, sig[114], nested receipt (depth cap 5). 5 `ScrapeParityFault`: kind u8, signer u64, session_id[32], round u64, degree_d u8, depth u8, specs_digest[32], count u32, count x (x u64, y u64), shares_root[32], sig[114], ML-DSA pk[1,312] + sig[2,420]. Contribution = holder u64, round u64, specs_digest[32], count u32, values u64..., sig[114]; specs = count u32 x (deg u64, delivery tag u8 [+ shift u32]) (`cluster.rs:640-890`) | BLAKE3 (statement digests under `DRG-SF-CLUSTER-v1`) | Ed448 `FraudStatement` signatures of committee members, checked against a `HolderRoster`; `ScrapeParityFault` additionally requires its `DRGMLJF1` ML-DSA-44 attestation | `CLASSICAL ONLY (Ed448)` for tags 1..4; PQ-conjunctive for tag 5 | `SlashReceipt::to_bytes` (`cluster.rs:617`) -> `SlashReceipt::from_bytes` (`cluster.rs:626`), `from_fraud_envelope` (`cluster.rs:604`), `verify` (`cluster.rs:476`) | `[Unmodeled]` | Canonical. No network transport exists for it (the committee is one in-process `ClusterSession`) |
| `DRGERAS1` (8 B ASCII; NOT a wire magic: it is the RFC 8032 Ed448 context string) | signature domain for the custodian erasure receipt | receipt is `17 + 427N` B, `2 <= N <= 64`, no magic: realm u64 LE, target u64 LE, N u8, N x (commit[32], pi 4 x 40 B, transcript_tag[32]), then N x prev_commit[32], N x Ed448 pk[57], N x Ed448 sig[114] (`erasure.rs:39-48,317-436`) | TurboSHAKE256, domain byte 0x23 | N-of-N strict Ed448 over the 32-byte attestation digest; verifier must supply the expected committee and `prev_commits` (`erasure.rs:275-297`) | `CLASSICAL ONLY (Ed448)` | `erasure_sign` (`erasure.rs:134`), used by `hfhss/crates/dark-pcg-custody/src/verifiable_unlearn.rs` -> `ErasureReceipt::verify` / `verify_settlement` (`erasure.rs:275,300`); browser re-implementation `dreggference/docs/crypto.js:5` | `[Mechanized] hfhss/lean/Hfhss/ErasureHonestModel.lean:unsigned_erasure_receipt_forgeable, signed_chained_erasure_blocks_lazy_and_stale` (signature unforgeability is a hypothesis of the theorem, not proved) | Canonical |
| `DRGSKT04` (8 B ASCII; file magic at offset 0 AND as the last 8 B of the footer) | file format (indexed direct/packed sketch cache) | header 16 B; entry bodies; index entries carry name, kind (1 direct, 2 packed), offset, len and BLAKE3 digest; 64 B indexed footer. Caps: 65,536 entries, 1,024 B names, 256 MiB per entry (`dsketch.rs`) | BLAKE3 derive-key mode, contexts `DRGSKT04 entry v1`, `DRGSKT04 index v1` | unkeyed checksums; packed GGUF/layer parity and direct worker-layer equality are checked by consumers | `unauthenticated` local cache containing private probes | `build_dsketch_from_gguf` / `build_direct_dsketch_from_ptq1` -> `DsketchReader`; `bonsai-infer --dsketch[-cache]` and `query --dsketch`; failed cached sketches are zeroed by `retire_entry` | `[Unmodeled]` | Canonical production sketch cache |
| `DRGSKT03` (8 B ASCII; file magic at offset 0) | retired whole-model sketch fixture | legacy header/body layout in `inference.rs` | SHA-256 over `"DRGSKT03/SIGN/v1" || body` | optional, unpinned Ed25519 | `CLASSICAL ONLY (Ed25519)` when signed, `unauthenticated` otherwise | `cfg(test)` fixture builder -> `ModelSketchBundle::load_file`; no production producer or consumer | `[Unmodeled]` | Legacy/Retire: superseded by `DRGSKT04` |
| `DRGWSG01` (8 B ASCII; file magic at offset 0) | journal (worker anti-equivocation commitment log; not roster gossip) | header 105 B: magic[8], Ed448 pk[57], epoch u64 LE, pq_root[32]. Records 243 B each: payload 227 B (kind u8: 1 commitment, 2 retired; channel[32]; seq u64; issued_slot u64; y_root[32]; payload_digest[32]; signature[114]) + tag[16] (`worker_ed448.rs:45-51,465-492`) | BLAKE3 truncated to 16 B over `"DRGWSG01/rec" || payload` | none (unkeyed checksum; exclusive `flock` on the file) | `unauthenticated` (local file) | `encode_commitment_frame` / `encode_retired_frame` (`worker_ed448.rs:465,484`) -> `WorkerEd448Signer::open_persistent` replay (`worker_ed448.rs:617-790`) | `[Unmodeled]` | Canonical. Belongs to the worker-receipt layer; listed here because it was assigned to this layer |
| `DRGMAN/LEAF/v1`, `DRGMAN/NODE/v1` (14 B ASCII each; hash-domain prefixes) | hash domain (model-manifest Merkle tree) | matrix index, dimensions and PTQ1 root in leaves; pairwise nodes (`dreggference-wire/src/receipt.rs`) | SHA-256 | none | `PQ (pure hash)` | `manifest_root` / `manifest_tree` (`dreggference-wire/src/receipt.rs`) -> model registration and the legacy `DRGSKT03` test fixture | `[Unmodeled]` | Canonical; owned by the receipt layer |
| `DRGCSL01` | `?` | `?` | `?` | `?` | `?` | no producer and no consumer in Rust, C++, GLSL or Lean. Only hit: `panzk/docs/studio.js:668` (string compare next to `DRGSLSH1`) | `[Unmodeled]` | Dead weight (documentation-site string only) |
| `DRGWKR01` | - | - | - | - | - | not present anywhere in the tree (searched `*.rs, *.cpp, *.h, *.glsl, *.comp, *.lean, *.js, *.ts, *.py`) | - | Does not exist |

#### Untagged objects of this layer (no magic, no version byte)

| Object | Size & layout | Hash | Auth | PQ status | Producer -> Consumer |
|---|---|---|---|---|---|
| Strip-worker application frames, inside a `DRGNET01` channel | kind u8: 1 `WORKER_READY` (task u32), 2 `LOAD` (key u64, rows u32, cols u32, words), 3 `LOADED` (key u64), 4 `QUERY` (key u64, query_id u64, rows u32, cols u32, words), 5 `ANSWER`, 6 `ERROR` (context-or-key[32], text). Frame cap 16 MiB (`net_pool.rs:66-76`) | - | channel AEAD of `DRGNET01`; server-auth only by default | per the transport layer | `TcpStripPool::{load,fan_out,query_requests}` (`net_pool.rs:970,1097,1010`) <-> `serve_conn` (`net_pool.rs:415`) |
| `SignedResponse` (the `ANSWER` body) | `4,084 + 4n` B, or `7,966 + 4n` B with the Freivalds commitment: task u32, context[32], strip_digest[32], rows u32, cols u32, n words, sig[114], ML-DSA pk[1,312] + sig[2,420], signer_pk[57], epoch u64, session_id[32], pq_root[32], worker_nonce[32], flag u8, [f_session_id[32], spark_hint_eval u32, f_sig[114], f_ML-DSA_pk[1,312] + f_sig[2,420]] (`net_pool.rs:221-247`, `column_fountain.rs:1666-1684`) | BLAKE3 (payload, session, strip), SHAKE256 (context) | Ed448 + `DRGMLJF1` ML-DSA-44 `FraudStatement` (`CorruptDropletStrip`), one or two conjunctive signature pairs | PQ-conjunctive (Ed448 AND ML-DSA-44) | `SignedResponse::sign_for_epoch*` (`column_fountain.rs:1473,1499`) -> `SignedResponse::verify` (`column_fountain.rs:1578`), filtered by `Grid::accept` (`grid.rs:361-385`) |
| Dead-drop HTTP/1.1 routes | `GET /epoch-meta`, `POST /post`, `POST /rollover`, `POST /pir-dpf` (epoch u64, `DpfKey`), `POST /pir-dpf-batch` (epoch u64, Q u32, Q x (len u16, key)), `GET /hint-rlwe[?epoch=]`, `POST /pir-rlwe` (epoch u64, ksk_len u32, ksk, query), `POST /pir-xor[?epoch=]` (`dead_drop_net.rs:504-672`) | SHA-256 board digest | none: plain TCP, no TLS, no client or server authentication, no stamp | `unauthenticated` | `request` (`dead_drop_net.rs:752`) -> `Replica::route` (`dead_drop_net.rs:504`) |
| Onion gateway request (inside a sealed conveyor cell) | SURB envelope, stamp_len u32, stamp, op u8 (1 post, 2 PIR DPF, 3 PIR RLWE, 4 note deposit, 5 note PIR, 6 first-contact deposit, 7 first-contact PIR), body. Reply: status u8 (0..3) + body (`dead_drop_net.rs:1048-1059,1196-1221`) | - | hybrid sealed cell to the gateway key; one blind stamp (`StampTier::StatelessDeadDropPir`) spent per request | per the onion layer | `onion_roundtrip` (`dead_drop_net.rs:1367`) -> gateway closure (`dead_drop_net.rs:1161-1350`) |
| `Receipt` / `Ticket` | 48 B: epoch u64, slot u64, address[32]. Ticket 80 B: receipt + key[32] (`dead_drop.rs:103-121`, `dead_drop_net.rs:1827-1840`) | SHA-256 content address | hash preimage check on pickup (`open_slot`, `dead_drop.rs:208`) | `PQ (pure hash)` for integrity | `Board::post` -> `open_slot` |
| Board slot | `slot_bytes`: address[32], len u32 LE, payload, zero fill (`dead_drop.rs:81,163-178`) | SHA-256 | content address only | `PQ (pure hash)` | `Board::post` -> `open_slot`, `bucket_rows_of` |
| `DpfKey` | `18 + 17*depth` B, depth 1..24: depth u8, flags u8, root_seed[16], depth x (scw[16], bits u8) (`dead_drop.rs:498-562`) | AES-128 Davies-Meyer PRG | none | `symmetric only` (128-bit seeds) | `dpf_gen` (`dead_drop.rs:576`) -> `DpfKey::from_bytes` (`dead_drop.rs:517`), `dpf_answer_u64_batch` (`dead_drop.rs:793`) |
| Discovery note row | 256 B: salt[16], ciphertext[224], tag[16] (`discovery.rs:58-63,182-200`) | BLAKE3 keyed | ChaCha20-Poly1305, zero nonce, per-row key from (channel key, epoch, bucket, salt), AAD = epoch u64, bucket u32 | `symmetric only` | `BushelDiscoveryDrop::seal_row` -> `open_bucket` (`discovery.rs:182,204`) |
| First-contact row | 1,280 B: ML-KEM-768 ciphertext[1088], Decaf448 ephemeral[56], ciphertext[120], tag[16] (`discovery.rs:411-419,540-545`) | BLAKE3 keyed | ChaCha20-Poly1305 under the encapsulated key; AAD = recipient key hash[32], epoch, bucket. No sender authentication | `PQ-hybrid (ML-KEM-768 + Decaf448)` | `seal_first_contact` -> `open_first_contacts` (`discovery.rs:524,551`) |
| Sealed dead-drop result | nonce[12], ChaCha20-Poly1305 ciphertext, AAD = epoch u64 (`dead_drop_net.rs:1800-1818`) | - | AEAD under the ticket key | `symmetric only` | `seal` -> `unseal` |
| `HolderRoster` | in-memory only: epoch, directory_root, ordered members (operator id, Ed448 pk, pq_root, roles) (`roster.rs:33-47`) | - | derived from an `EpochDirectory` whose descriptors were verified on construction; the roster itself has no encoding and no signature | n/a | `HolderRoster::from_directory` (`roster.rs:52`) -> `verify_member` (`roster.rs:124`) |

#### Domain separators

| Parent | Domain string | Preimage after the string | Hash | Site |
|---|---|---|---|---|
| `DRGBRTH1` | `DRGBRTH1/R` | secret[32], label, t u64 LE -> mask block `R_t` | SHAKE256 (`Xof`) | `spray.rs:305` |
| `DRGBRTH1` | `DRGBRTH1/PROBE` | joint[32], label -> probe mixing coefficients | SHAKE256 | `spray.rs:307` |
| `DRGBRTH1` | `DRGBRTH1/LT` | entropy[32], label, id u64 LE -> degree, support, coefficients | SHAKE256 | `spray.rs:354` |
| `DRGBRTH1` | `DRGBRTH1/E` | secret[32], label, id u64 LE -> sparse noise | SHAKE256 | `spray.rs:376` |
| `DRGBRTH1` | `DRGBRTH1/RAA` | k u64, rep u64, seed -> two permutations | SHAKE256 | `raa.rs:41` |
| `DRGBRTH1` | `DRGBRTH1/BANK` | seed[32] -> secret probe bank | SHAKE256 | `raa.rs:217` |
| `DRGBRTH1` | `DRGBRTH1/PC/WITNESS` | seed -> random low-weight messages for a distance estimate (analysis tool, not protocol) | SHAKE256 | `positive_cryptanalysis.rs:119` |
| `DRGCFLT1` | `DRGCFLT1/M31/STRIP_VALUES/v1` | len u32 LE, values | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M31/COMMIT_HDR/v1` | session_id[32], task as u64 LE, session_context[32], strip_values_digest[32] | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M31/GAMMA/v1` | commitment_header[32], (idx/4) u32 LE; 64-bit word `idx%4` of the digest, reduced to `1 + w mod (p-1)` | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M31/PAYLOAD/v1` | commitment_header[32], spark_hint_eval u32 LE, strip_len u32 LE | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M61/SHARE_LEAF/v1` | idx as u32 LE, x u64, y u64 | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M61/SHARE_NODE/v1` | left[32], right[32] | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M61/SHARE_FLAT/v1` | count u32 LE, count x (x u64, y u64) | BLAKE3 | `ed448_slash.rs` |
| `DRGCFLT1` | `DRGCFLT1/M61/PAYLOAD/v1` | session_id[32], round u64, degree_d as u32, n_points u32, depth u8, specs_digest[32], shares_root[32] | BLAKE3 | `ed448_slash.rs` |
| column fountain | `dragons-breath/column-fountain/strip/v1` | rows u64, cols u64, values | BLAKE3 | `column_fountain.rs:1218`; re-encoded `ed448_slash.rs:865` |
| column fountain | `dragons-breath/column-fountain/context/v1` | id u64, rows u64, cols u64, values (no length framing of the string) | SHAKE256, 32 B out | `column_fountain.rs:1690`; re-encoded `ed448_slash.rs:857` |
| column fountain | `dragons-breath/column-fountain/session/v1` | context[32], strip_digest[32], worker_nonce[32] | BLAKE3 | `column_fountain.rs:1236`; `ed448_slash.rs:873` |
| column fountain | `dragons-breath/column-fountain/freivalds-session/v1` | same three fields | BLAKE3 | `column_fountain.rs:1252` |
| column fountain | `dragons-breath/column-fountain/response/v3` | task u32, context[32], strip_digest[32], rows u32, cols u32, values | BLAKE3 | `column_fountain.rs:1546`; `ed448_slash.rs:887` |
| column fountain | `dragons-breath/srpm3-remark2/postcommit/v1` | context, post_commit_entropy, secret_salt, count u64, per response (task, strip_digest, rows, cols, signature, values) | BLAKE3 XOF | `column_fountain.rs:1091` |
| column fountain | `dragons-breath/postcommit-fullwidth-freivalds/v1` | context, post_commit_entropy, query shape and values, responses as above | BLAKE3 XOF | `column_fountain.rs:1141` |
| column fountain | `dragons-breath/strip-spark-bank/v1`, `.../strip-spark-mix/v1` | probe_seed, k, n_cols, strips / probe_seed, mix_seed | BLAKE3 XOF | `column_fountain.rs:965,1039` |
| grid / engine | `dragons-breath/grid-droplet-postcommit/v1` (+ `-topup/v1`), `dragons-breath/stage-entropy/v2`, `dragons-breath/postcommit-entropy/v2` | post_commit_entropy, id / master_entropy, nonce, counter | BLAKE3 | `grid.rs:583,610`; `engine.rs:509,517` |
| worker key | `dragon-worker/ed448-seed/v1` | seed u64, task u32 -> 57 B Ed448 seed (test key derivation from a 64-bit CLI value) | BLAKE3 XOF | `bin/dragon_worker.rs:46` |
| committee | `DRG-SF-CLUSTER-v1` + `/specs`, `/contribution`, `/root`, `/accusation/v3`, `/leaf`, `/node`, `/common`, `/king-order`, `/latency`, `/scrape-dealing/v1`, `/scrape-dealing-specs/v1` | each starts with session_id[32] (except `/node`: two child hashes); `/specs`, `/contribution`, `/root`, `/leaf`, `/common` also bind round u64; `/contribution` and `/root` bind the member index | BLAKE3 (string and suffix concatenated without length prefix; the suffix set is prefix-free) | `cluster.rs:48,56,923,942,957,981,1252,1265,1309,1454,1735,1887` |
| committee | `DRG-SF-CLUSTER-session-id`, `DRG-SF-CLUSTER-holder-key` | keyed by session_seed; simulation-only key derivation | BLAKE3 keyed | `cluster.rs:1614,1618` |
| committee | `DRG-SCRAPE-FS-v1` + `/share-vec`, `/dealer-double`, `/xof`, `/cluster-king-batch`, and labels `/open`, `/king-broadcast`, `/king-arrivals`, `/cluster-zero-mask`, `/single`, `/single-batch`, `/mu-d`, `/mu-quot` | `?` for most (only `/cluster-king-batch` read: round, q, deg, l, m, points...) | BLAKE3 | `packed_pss.rs:293-348`; `cluster.rs:1101` |
| committee (simulation) | `DRG-SF-roster/x448/v1`, `/mlkem-d/v1`, `/mlkem-z/v1`, `/operator-tag/v1`, `/pq-root/v1` | 57 B seed | BLAKE3 derive-key | `roster.rs:177-184` |
| dead drop | `DRAGONSBREATH/DEADDROP/ADDR/v1` | epoch u64, len u64, payload | SHA-256 | `dead_drop.rs:87` |
| dead drop | `DRAGONSBREATH/DEADDROP/BOARD/v1` | epoch u64, n_slots u64, slot_bytes u64, all slot bytes | SHA-256 | `dead_drop.rs:182` |
| dead drop | `DRAGONSBREATH/DEADDROP/STREAM-REINSPIRE-PIR-SEED/v1` | epoch, n_slots, slot_bytes (public, deterministic) | SHA-256 | `dead_drop.rs:1688` |
| dead drop | `DRAGONSBREATH/DEADDROP/OSRNG/v1`, `.../PACKED-RLWE-A/v1` | OS seed / `?` | SHAKE256 / `?` | `dead_drop.rs:73,2656` |
| discovery | `DRAGONSBREATH/DISCOVERY/CHANNEL/v1` | keyed by shared secret; label_len u64, label | BLAKE3 keyed | `discovery.rs:149` |
| discovery | `DRAGONSBREATH/DISCOVERY/BUCKET/v1` | keyed by channel key; epoch u64 -> 128 bits mod n_buckets | BLAKE3 keyed XOF | `discovery.rs:158` |
| discovery | `DRAGONSBREATH/DISCOVERY/ROW_KEY/v1` | keyed by channel key; epoch u64, bucket u32, salt[16] | BLAKE3 keyed | `discovery.rs:167` |
| first contact | `DRAGONSBREATH/HANDSHAKE/RECIPIENT/v1` | ML-KEM-768 encapsulation key, Decaf448 public key | BLAKE3 | `discovery.rs:479` |
| first contact | `DRAGONSBREATH/HANDSHAKE/BUCKET/v1` | pk_hash[32], epoch u64 (public: anyone can compute a recipient's bucket) | BLAKE3 XOF | `discovery.rs:489` |
| first contact | `DRAGONSBREATH/HANDSHAKE/ROW_KEY/v1`, `.../CHANNEL_SECRET/v1` | keyed by the encapsulated session key; epoch u64, bucket u32 | BLAKE3 keyed | `discovery.rs:515,518` |
| erasure | `dreggference/erasure-attest/v5` | program[32], job_id u64, realm u64, target u64, N u64, prev_commits, commits, TurboSHAKE256(core) | TurboSHAKE256 (0x23) | `erasure.rs:24,109-131` |
| erasure | `hfhss/plastic-memory/erasure-tag/v4` | id u64, N u64, realm, target, prev_commits, commits, pi (unkeyed) | TurboSHAKE256 (0x23) | `erasure.rs:83` |
| erasure | `dreggference/settled-commits/v2` | N u64, commits | TurboSHAKE256 (0x23) | `erasure.rs:156` |
| sketch files | `DRGSKT04 entry v1`, `DRGSKT04 index v1` | entry body / index bytes | BLAKE3 derive-key | `dsketch.rs:51-52,108,178` |
| sketch fixture | `DRGSKT03/SIGN/v1` | legacy bundle body; no production consumer | SHA-256, then Ed25519 | `inference.rs` test fixture |
| journal | `DRGWSG01/rec` | 227 B record payload | BLAKE3, 16 B | `worker_ed448.rs:457` |

### Domain-separation map

Binding of each signed or committed domain to (chain id / program id / epoch-or-slot / session-or-channel / role):

| Domain | chain_id | program_id | epoch / slot | session / channel | role | Replay consequence where a field is missing |
|---|---|---|---|---|---|---|
| `FraudStatement` for `CorruptDropletStrip` (response/v3 payload, and the `DRGCFLT1/M31` payload) | no | no | epoch yes (from the worker's descriptor) | `session_id = H(context, strip_digest, worker_nonce)`; context binds query id and query bytes | task index in `round_or_step`; operator id binds pk and pq_root | A valid conviction is replayable against the same operator on any program or cluster that accepts the same Ed448 identity, because nothing in the 121 signed bytes names one (`slash.rs:73-110`). Whether it pays twice depends on the consuming program's job accounting, which this layer does not see |
| `DRGCFLT1/M61/PAYLOAD/v1` (`OffCodewordShare` / `ForgedKingRoot`) | no | no | epoch yes (roster epoch) | session_id (derived `/scrape-dealing/v1`), round | role enforced off-chain by `verify_member`; the on-chain variant 3 check accepts either kind without a role lookup in the witness verifier (`ed448_slash.rs:985-991`) | same cross-program / cross-cluster replay as above |
| `DRG-SF-CLUSTER-v1` `/contribution`, `/root`, `/accusation/v3` | no | no | epoch via the statement, not in the digest | session_id, round | member index in the digest; role by `verify_member` | `OffCodewordShare` and `ForgedKingRoot` are equivocation-eligible kinds (`slash.rs:60-68`). `new_m61_with_committee` takes a caller-chosen `session_id` (`cluster.rs:1652-1660`); `directory_root` is held by the roster (`roster.rs:45`) but is in no signed digest. Two runs that reuse (epoch, session_id) make an honest member sign two different round-0 statements for one slot, which is a self-proving equivocation (see Finding 13) |
| `dreggference/erasure-attest/v5` | no | yes | none | `job_id`, plus `prev_commits` chaining | custodian position by ordered key list | No cluster identifier: a receipt for (program, job_id) verifies on any deployment of the same program id whose settled `prev_commits` are equal. No epoch or expiry: freshness rests only on the `prev_commits` chain (`erasure.rs:109-131,262-271`) |
| `hfhss/plastic-memory/erasure-tag/v4` | no | no | no | realm, target | custodian index | unkeyed and scope-free by design; the code states it is not sufficient alone (`erasure.rs:217-218`) |
| `DRAGONSBREATH/DEADDROP/ADDR/v1`, `BOARD/v1` | no | no | board epoch | none | none | The board epoch is a per-replica counter that anyone can advance (Finding 1); no operator or deployment id is bound, so two independent drops that reach the same epoch number share addresses for equal payloads |
| `DRAGONSBREATH/DISCOVERY/*` | no | no | directory epoch | channel key and label | direction by label | AEAD binds (epoch, bucket) only. A row copied into the same bucket of the same epoch on the same or another directory still opens (duplicate delivery, bucket fill) |
| `DRAGONSBREATH/HANDSHAKE/*` | no | no | directory epoch | recipient key hash | none; KEM domain constant `0x48534B31` separates it from onion worker sessions (`discovery.rs:423`) | An offer is not bound to a directory or deployment: the same capsule row can be re-deposited in the same epoch number on any directory with the same `n_buckets` and will open again with the same channel secret |
| `DRGSKT03/SIGN/v1` | retired | retired | retired | legacy fixture only | none | no production replay surface |
| `DRGSKT04` digests | - | - | - | - | - | unkeyed; nothing to replay against |
| `DRGBRTH1/*` derivations | - | - | - | stage label + client entropy | - | client-private; reuse of `entropy` across stages breaks the masks (stated at `spray.rs:279`) and nothing in the type prevents it |

### Cross-crate call graph

- Row fountain: `dragons-breath-core::spray` (encode, check, decode) <- `dragons-breath-condenser::condenser_net`
  (frames droplets with `DRGBRTH1`) and `dragons-breath-core::grid` (feeds the column fountain). `hfhss/crates/bonsai-lora`
  uses the same `Sprayer` API (mentions of the tag there are prose and labels only).
- Column fountain: client `grid.rs` -> `net_pool::TcpStripPool` or `OnionWorkerPool` -> worker `serve_conn` ->
  `column_fountain::SignedResponse::sign_for_epoch*` -> client `Grid::accept` -> `ColumnFountain::decode*` -> `SlashCert`
  -> (a) `DRGDRPL1` envelope (no reader), (b) `DRGCFLT1` variant 1 or 2 -> `dreggference-sdk::ed448_slash::ix_open_ed448_comp_fault_slash`
  -> `dreggference-program::ed448_slash` -> `dreggference-wire::ed448_slash::verify_comp_fault_witness`.
- Committee: `share-fountain::cluster::ClusterSession` (holds every member's signing key in one process) ->
  `SignedContribution` / `SignedRoot` / `SignedAccusation` / `SignedScrapeShareCommitment` -> `SlashReceipt` (`DRGSFRC1`) ->
  `FraudProofEnvelope` or `DRGCFLT1` variant 3 -> same on-chain verifier. Exercised end to end only by
  `dreggference/crates/dreggference-sdk/tests/svm_e2e.rs:4527,4553`.
- Dead drop: CLI `dragon_dead_drop` -> `dead_drop_net::Replica` (HTTP) or `OnionDeadDropGateway` (stamped, sealed) ->
  `dead_drop::{Board, EpochBoardManager, dpf_answer*, StreamReinsPirePirServer}`; directories
  `dead_drop::discovery::{DeadDropPirDirectory, DiscoveryDirectoryManager}`.
- Erasure: `dark-pcg-custody::verifiable_unlearn` -> `hfhss-wire::erasure` -> `dreggference-wire`, WASM (`hfhss-wire/src/wasm_api.rs`)
  and `dreggference/docs/crypto.js`.
- Sketch files: `dreggference-node::dsketch` (`DRGSKT04`) produces and consumes direct/packed records for
  `query` and `bonsai-infer`; `dreggference-node::inference` retains the `DRGSKT03` codec only for test fixtures.

Closed 2026-12-08: all eight `DRGCFLT1/*` preimages and the three witness layouts are owned by
`dreggference/crates/dreggference-wire/src/ed448_slash.rs`. `dragons-breath-core` calls the M31
statement/witness builders, and `share-fountain` calls the M61 root, payload and witness helpers;
neither producer declares the magic or re-encodes a layout. The M31/M61 statements now also carry
producer-emitted `DRGMLJF1` attestations, and `AttestedCompFaultProof::verify` checks those with
Ed448 and the mathematical witness before `open_args` enters the on-chain driver.

Same bytes encoded by hand in more than one place:

1. The M61 syndrome routine is duplicated verbatim: `roster.rs:233-274` and `ed448_slash.rs:929-977`.
2. The four `dragons-breath/column-fountain/*` preimages (strip, context, session, response/v3) are re-typed inside the
   on-chain verifier (`ed448_slash.rs:857-896`), including the SHAKE256 context that has no length framing.
3. The droplet query has two encodings: the `DRGBRTH1` frame (`spray.rs:71`) and the pool `QUERY` body (`net_pool.rs:1099-1101`,
   `1307-1323` for the onion variant).
4. The erasure receipt is implemented in Rust (`erasure.rs`) and again in JavaScript (`dreggference/docs/crypto.js`).

### Collisions, duplicates and dead weight

- `DRGCFLT1` is one magic for three unrelated courts over two fields. Both field families are live and neither replaces
  the other: `M31/*` belongs to the strip-worker droplet court (variants 1 and 2), `M61/*` to the committee share court
  (variant 3). There is no `M31` share court and no `M61` droplet court. The variant byte, not the field name, selects
  the verifier.
- Comment and code disagree on naming: `roster.rs:23-25` calls variant 3 "`DRGCFLT1/M61`", and `ed448_slash.rs:419` exports
  `comp_fault::M61`, but no string `DRGCFLT1/M61` alone is ever hashed (the tag map entry for it is a doc-comment hit).
- `DRGSKT03` is retired from production. `DRGSKT04` is an unsigned per-entry cache whose
  "per-entry-authenticated" wording means checksum verification only: unkeyed digests are stored in the same file,
  while consumers separately enforce GGUF/layer parity and protect the client-private probes at rest.
- `DRGDRPL1`: produced, never parsed. `DRGCSL01`: a string in a documentation script only. `DRGWKR01`: absent.
- `DRGWSG01` is not a roster or gossip tag; it is a local signer journal.
- `DRGBRTH1/PC/WITNESS` is used by an analysis helper, not by the protocol.
- Header comment of `dead_drop_net.rs:2` names `DRGHOR01`; the comments at `dead_drop_net.rs:1045,1112` name `DRGHOR03`
  for the same transport. The code imports the transport by type, so this layer cannot say which magic is on the wire.
- `SignedResponse::sign` (`column_fountain.rs:1457`) signs with epoch 0, zero nonce and zero pq_root; with a zero nonce
  every answer to one (query, strip) shares one `session_id`. The pool worker uses the nonce source instead
  (`net_pool.rs:517`), and `WorkerConfig::default_descriptor` still pins epoch 0 and a zero pq_root (`net_pool.rs:352-367`).
- No roster, membership or cluster handshake tag exists in this layer. Membership is whatever `EpochDirectory` the caller
  supplies.

### Findings


1. **Unauthenticated `POST /rollover` destroys undelivered data.** `dead_drop_net.rs:540` routes it with no credential;
   `EpochBoardManager::rollover` keeps 4 frozen epochs and drops the oldest (`dead_drop.rs:292,318-331`), and the two
   directories roll with it (`dead_drop_net.rs:297-303`). Attack: five plain HTTP requests evict every epoch that held
   posted results or notes; every outstanding receipt then fails with "unknown epoch". The same call also resets the
   active board, so it is a free censorship primitive. CONFIRMED (read the code path end to end).

2. **Strip worker: two tiny frames force an arbitrarily large zeroed allocation.** `Rd::mat` accepts a zero dimension
   (`net_pool.rs:170-182`: `rows*cols = 0`, zero payload bytes). `LOAD` a strip with `rows = 0, cols = C`, then `QUERY`
   with `rows = R, cols = 0`: the width check `q.c != strip.r` passes (`net_pool.rs:501`), and `matmul` allocates
   `Mat::zeros(R, C)` (`field.rs:1101,1209`), after which the worker hashes and signs all `R*C` words. With
   `R = C = 100,000` that is 40 GB from about 40 request bytes. Non-degenerate shapes do the same within the 16 MiB frame
   cap (a `1 x 4,000,000` strip and a `4,000,000 x 1` query). The shipped binary accepts any client
   (`serve` -> `ServerClientPolicy::ServerAuthOnly`, `net_pool.rs:575-577`, `bin/dragon_worker.rs:72`). CONFIRMED by reading;
   the resulting out-of-memory kill or allocation panic was not executed.

3. **Strip worker: unbounded, shared, write-once strip store.** `Strips` is one map for all connections with no entry
   or byte cap and no eviction (`net_pool.rs:403,458-483,561`). (a) Any client fills RAM with 16 MiB strips under fresh
   keys. (b) Keys are a global namespace and a second `LOAD` with a different digest is refused (`net_pool.rs:469-476`), so
   an attacker who pre-loads garbage under the key a victim will use makes the victim's `load` fail
   (`net_pool.rs:991-996`). (c) One OS thread per connection, no connection limit (`net_pool.rs:563-570`). CONFIRMED.

4. **A strip worker's answer is bound to the strip the worker says it used, not to the public weight.** The signed
   payload carries `strip_digest` (`column_fountain.rs:1546-1556`); the client compares it to the expected digest only
   "when populated" (`grid.rs:376-378`, default empty at `grid.rs:215,303`). The on-chain variant 2 court recomputes the
   product against the challenger-supplied strip whose digest the worker signed (`ed448_slash.rs:864-911`). A worker
   that answers consistently from a wrong strip under that wrong strip's digest is therefore never convictable by
   variants 1 or 2; it is only filtered out off-chain when `strip_digests` is set. What a malicious storage node can do:
   pollute (caught by the client spark check or Reed-Solomon decoding up to the error budget), withhold selectively
   (it sees `query_id` and the query; there is no penalty for silence, `net_pool.rs:505-507` models it as a fault flag),
   and force decode stalls. CONFIRMED.

5. **`DRGCFLT1` variant 1 proves self-inconsistency only.** The court accepts iff the worker's signed
   `spark_hint_eval` differs from `<gamma, y>` where gamma is derived from the worker's own committed `y`
   (`ed448_slash.rs:740-803`). A worker that returns a wrong `y` and computes the hint honestly over that wrong `y` is
   untouched. The Lean theorem cited for post-commit soundness (`DropletSrpm3.lean:postcommit_freivalds_soundness`)
   models a verifier that samples gamma independently and compares against the true `X W`; that is the client-side check,
   not this court. The source comment at `ed448_slash.rs:731-738` states the limit, so this is a scope gap between the
   name and the guarantee, not a hidden bug. CONFIRMED.

6. **The single-transaction droplet courts cannot hold a production shape.** Variant 2 needs
   `59 + 4(rows*k + k*cols + rows*cols) <= 600`, i.e. at most 135 field words for query, strip and answer together
   (`column_fountain.rs:1953-1957`, `ed448_slash.rs:405`); variant 1 needs an answer of at most 136 words
   (`column_fountain.rs:1213`). The benchmark shape in the same crate has inner dimension 5,120
   (`dragons-breath-core/examples/hot_paths.rs:1`). For such shapes `to_onchain_comp_fault_witness` returns `Shape` and
   the only artifact is the `DRGDRPL1` envelope, which nothing parses. Failure scenario: a worker corrupts answers at a
   real model shape and no on-chain path in this layer can slash it. CONFIRMED for the arithmetic; whether another
   court covers droplet strips was not found in this layer.

7. **Variant 3 size limits: the Merkle mode is weaker than the flat mode, and both cap the committee.** Flat mode
   allows at most 32 points (`roster.rs:24`, `ed448_slash.rs:1010`). Merkle mode allows depth at most 4, i.e. 16 leaves
   (`roster.rs:26,324-326`), and each opened share costs `18 + 32*depth` B, so within 600 B it can open `m = degree_d + 2`
   of at most 11, 6, 4, 3 shares at depth 1, 2, 3, 4: depth 4 can only convict a degree-1 sharing. A committee above 32
   holders cannot produce a commitment at all (`compute_shares_root` returns `None`, `sign` fails, `roster.rs:311,367`).
   CONFIRMED by adding up the encoder.

8. **Committee control messages and the erasure receipt remain Ed448 only.** Closed for the comp-fault
   producers: `SignedResponse`, `SignedFreivaldsCommitment` and `SignedScrapeShareCommitment` now sign
   each statement with both Ed448 and ML-DSA-44 (`DRGMLJF1`), carry the attestation through their TCP
   or receipt codecs, and reject a missing or invalid attestation in off-chain verification. The live
   SVM producer test stages those exact attestations rather than synthesizing them from operator seeds.
   `SignedContribution`, `SignedRoot`, `SignedAccusation` and the erasure receipt still have no PQ leg;
   for the erasure receipt, an Ed448 break still lets an adversary forge all N custodian attestations.
   CONFIRMED for the remaining classical paths.

9. **Dead-drop payment exists only on the onion gateway; the HTTP replica has none.** The gateway spends one blind
   stamp per request (`dead_drop_net.rs:1241`). `Replica::route` has no stamp, no rate limit, no client identity and
   no TLS (`dead_drop_net.rs:504-722`), and the shipped CLI serves exactly that (`bin/dragon_dead_drop.rs:60-70`, default
   listen address loopback, any address via `--listen`). Anyone who reaches the port posts, rolls over and queries for
   free, bypassing the stamp economy. Related: the gateway spends the stamp before it validates the operation
   (`dead_drop_net.rs:1241-1252`), so a malformed or refused request (board full, unknown epoch) still burns it.
   CONFIRMED.

10. **Per-client RAM on the dead-drop server is bounded per request, not per client.** Each connection may allocate
    `max(2 MiB, 8 + 4*n_slots, slot_bytes)` before any byte of body arrives (`dead_drop_net.rs:684-690`), one thread per
    connection with a 60 s per-read timeout and no connection cap (`dead_drop_net.rs:710-720`). `/pir-dpf-batch` bounds
    the key count by body length only (`dead_drop_net.rs:613`); every key expands to `2^depth` selection bits plus two
    `2^depth`-entry seed vectors during expansion (`dead_drop.rs:646-655,813-818`), so a 2 MiB body of about 15,000 keys
    costs about `15,000 * n_slots / 8` bytes of bit vectors and the same number of full board scans. `/hint-rlwe` and
    `/pir-rlwe` on the active epoch rebuild the whole PIR server whenever `filled` changed (`dead_drop_net.rs:438-457`;
    the code comments put one precomputed block at 256 MiB), so alternating a free `/post` with a free `/hint-rlwe`
    forces repeated rebuilds. The optional query log appends every query to a file without a size limit
    (`dead_drop_net.rs:477-485`). CONFIRMED (sizes from code and its own comments; not measured).

11. **A single writer can desynchronise the two replicas and break every later pickup of that epoch.** Replication is
    done by the client (`post_replicated`, `dead_drop_net.rs:878-885`; `onion_directory_deposit_replicated`,
    `dead_drop_net.rs:1573-1596`). Slots are assigned in arrival order (`dead_drop.rs:163-178`). One post to only one
    replica shifts all later slot numbers there, so every later honest `post_replicated` returns `ReplicaMismatch`
    while leaving its payload stored at two different slots. For the directories, one row deposited on one replica
    changes that replica's frozen board digest, and `onion_directory_pickup` compares whole-board digests
    (`dead_drop_net.rs:1637-1639`), so every reader of that directory epoch fails, not only the readers of the polluted
    bucket. Cost: one HTTP request, or one stamp through the gateway. There is no reconciliation path. CONFIRMED.

12. **What the dead-drop servers learn, and targeted denial on first contact.** Per PIR query a replica sees the epoch
    number in clear plus one DPF share or XOR vector; privacy of the index holds only if the two replicas do not
    collude (the single-server RLWE mode avoids that assumption). The replica sees every posted payload and every
    deposited row in clear (confidentiality is the client's sealing), the per-bucket fill counts (`discovery.rs:277`),
    and, over HTTP, the client address. The first-contact bucket of a recipient is a public function of its key and
    the epoch (`discovery.rs:487-495`) and a bucket refuses rows once it holds `rows_per_bucket`
    (`discovery.rs:291-293`): an attacker with `rows_per_bucket` stamps fills a chosen recipient's bucket at the start
    of each epoch and nobody can reach that recipient. First-contact offers carry no sender authentication
    (`discovery.rs:430-434`), so the recipient cannot tell filler from real offers before decapsulating each row.
    CONFIRMED.

13. **Committee statements can become equivocation evidence across sessions.** `OffCodewordShare` and `ForgedKingRoot`
    are equivocation-eligible (`slash.rs:60-68`); the slot is (kind, epoch, session_id, round, operator). The honest
    contribution statement for round r uses the raw `session_id` (`cluster.rs:361-364`). `new_m61_with_committee` accepts
    any caller-supplied `session_id` (`cluster.rs:1652-1660`) and the statement binds neither the directory root nor
    any program. If a coordinator starts two sessions with the same id in one epoch, each honest holder signs two
    different round-0 contributions and can be slashed by the two-statement path. SUSPECTED: the uniqueness of
    `session_id` in a real deployment is outside the code read here, and no networked coordinator exists yet (the
    session object owns all keys, `cluster.rs:1584`).

14. **Roster membership has no object of its own.** `HolderRoster` is built locally from an `EpochDirectory` and an
    operator order (`roster.rs:52-75`); it has no wire encoding, no signature and no gossip. Who may join, what signs a
    descriptor (Ed448, with an ML-KEM key hash carried as data, `roster.rs:187-198`) and how directories are distributed
    are properties of the identity layer. Within this layer: role bits are checked (`roster.rs:60,128`), the statement
    must carry the roster epoch (`roster.rs:130`), and nothing rejects an old roster: a verifier handed last epoch's
    directory accepts last epoch's statements, since `directory_root` is not in any signed digest. The only committee
    constructor used outside tests derives every member key from one seed (`cluster.rs:1610-1631`). CONFIRMED for what
    the code does; the replay consequence depends on how callers pick the directory (SUSPECTED).

15. **Retired: `DRGSKT03` signature optional and never pinned.** Production no longer loads or generates the
    legacy bundle; its codec is confined to test fixtures. The replacement `DRGSKT04` cache is explicitly
    unauthenticated at rest, with consumer-side GGUF/layer parity checks and persistent retirement.

16. **`DRGSKT04`: private probes at rest, integrity by checksum only, retirement by overwrite.** The file "holds
    private probes" (`dsketch.rs:16`) with no encryption. Digests are unkeyed and live in the same file, so anyone who
    can write the file can substitute entries. `retire_entry` zeroes the body in place (`dsketch.rs:306-318`); a copy of
    the file taken earlier restores the retired sketch, and nothing (counter, external record) detects the rollback.
    A crash midway leaves a partly zeroed body that reads as `Corrupt`, not `Retired` (`dsketch.rs:278-283`), which fails
    closed. CONFIRMED for the code; the at-rest threat depends on the host.

17. **Public `Grid::decode_droplet` uses an all-zero post-commit entropy.** `grid.rs:389-396` passes `[0u8; 32]`. In
    the full-width mode the challenges are then a hash of the context, the query and the signed responses only
    (`column_fountain.rs:1133-1160`), with no client secret; the spark-hint mode still mixes a secret salt
    (`column_fountain.rs:1094`). The engine path draws OS entropy (`engine.rs:501-520`). A coalition that sees all
    answers before the client fixes the set could grind answers against the now-deterministic challenge. SUSPECTED:
    live callers of the zero-entropy entry point were not enumerated, and the grinding cost against four rounds over a
    31-bit field was not worked out.

18. **Naming and comment drift (no direct exploit).** `dsketch.rs:2` "per-entry-authenticated" (Finding 16);
    `dead_drop_net.rs:2` vs `:1045` transport tag name; `column_fountain.rs:1866` capacity hint lists a spare 8 B that the
    encoder does not write; `DropletSrpm3.lean` cites `spray.rs:351-352` for the Cauchy row, which is now at
    `spray.rs:347-349`. CONFIRMED.

None found after reading the decoders listed at the top:

- `take_frame` (`spray.rs:85-110`): checked multiplication, exact length match, canonical-field check. Sound.
- `decode_answer` (`net_pool.rs:249-300`), `SlashReceipt::from_bytes` (`cluster.rs:626-890`: every list length is capped by
  remaining input, nesting capped at 5), `DpfKey::from_bytes` (`dead_drop.rs:517-562`), `ErasureReceipt::from_bytes`
  (`erasure.rs:414-436`: N from one byte, exact total length), `DsketchReader::open` (`dsketch.rs:209-262`: index bounded by
  file size, entries contiguous), `verify_comp_fault_witness` (`ed448_slash.rs:1119-1133`: zero-alloc, all lengths checked
  against the 600 B cap). No allocation driven by an unchecked attacker length in these.
- No path was found by which a challenger-chosen witness convicts an honest signer in variants 1-3: each recomputes
  the signed `payload_digest` from the witness and the three payload domains are distinct strings from every honest
  per-round digest (`DRG-SF-CLUSTER-v1/...`, `response/v3`).
