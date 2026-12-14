#import "_style.typ": *
#import "_diagrams.typ": *

= Private Naming and Escrow-Free Post-Quantum Key Distribution

Private value transfers are only as private as the directory used to find a recipient's key. Classical on-chain naming systems leak plaintext names during registration and reveal social graphs during lookups, while classical identity-based encryption (IBE) places catastrophic master decryption power inside a trusted Private Key Generator (PKG). DreggOS replaces both with *1-step zero-reveal `ObliviousNaming`*, zero-leak *`EpochPIR`*, and a *four-regime escrow-free post-quantum encryption hierarchy* calibrated to `>= 129.8–132.5` bits ADPS16 quantum Core-SVP.

== 1-Step Zero-Reveal `ObliviousNaming` and `EpochPIR`

Conventional decentralized registries such as ENS force a two-round `Commit -> Reveal` protocol solely because on-chain validators insist on seeing the plaintext name to validate ASCII characters and length. That reveal step permanently publishes every registered name and its registration timestamp to the world.

`ObliviousNaming` eliminates the reveal step completely by proving name syntax in zero knowledge inside a single-source Lean-compiled circuit (`oblivious_name_v1.slbc`: `1,976` words, `33` public I/O words, `1,993` AND rows, `0` multiplication or Shout rows; `37.5 ms` prove / `6.0 ms` verify):

1. *SWAR ASCII syntax check:* Proves over a private 64-byte zero-padded buffer that length satisfies $3 <= L <= 63$, every active byte $i < L$ lies in `[a-z0-9-]` via SWAR bit-slices, `byte[0] != '-'`, `byte[L-1] != '-'`, and every trailing byte $i >= L$ equals `0x00`.
2. *Single-block commitments:* Derives the `50 B` directory key `name_key` via `TS256` over (`"DRGNAME/KEY/v1"`, `le8(L)`, `name64`) (`86 B <= 135 B`), authenticates the FaceID-PRF `owner_auth_root`, emits a single-use `fee_nullifier` (`"DRGNAME/FEENF/v1"`, `128 B`), and binds (`record_ct_digest`, `new_owner_auth_root`, `lease_era`, `action_kind ∈ {Register, Update}`) into `action_digest` (`"DRGNAME/ACT/v1"`, `126 B`).
3. *Constant-width `2,048 B` AEAD across four namespaces:* Every directory entry pads to exactly `2,048 B` (`RECORD_PLAINTEXT_BYTES`—comfortably holding a `1,568 B` FIPS 203 `ML-KEM-1024` encapsulation key, metadata, and either a `180 B` 1-MAC or `276 B` 2-MAC `AffineSurbEnvelope` with zero length leakage) encrypted under $K_"enc" = "TS256"("DRGNAME/AEAD/v1" || "le8"(L) || "name64")$. Four domain-separated namespaces coexist on one `ObliviousDirectory`: `ScopedSecret`, `ScopedPublic` (`ML-KEM-1024` reader-scoped), `WebAttested` (1-RTT `X25519MLKEM768` `pqtlsn` attestation of `github:handle`, ATProto PDS, or DNS TXT ownership), and `GlobalHandle`.
4. *Coordinator-free uniqueness, forced inclusion, and petnames:* A `SortedGapTree` enforces global `name_key` uniqueness with zero privileged coordinator; an L1 `forced_box` (`MAX_FORCED_BOX_LEN = 4,096`) blocks epoch advancement past `enqueuedSlot + forceWindow` while permitting permissionless draining. Locally, `PetnameBook` binds human-chosen petnames bidirectionally to `(owner_auth_root, name_key)` and refuses Unicode homograph skeletons or unexpected owner swaps.

=== Zero-Leak 2-Phase `BsgsSubringEngine` `EpochPIR`

To look up a name without revealing to a directory mirror *which* handle the user searched for—or even whether the lookup hit or missed—`ObliviousDirectory` partitions the 400-bit key space into $2^b$ contiguous prefix buckets and runs a two-phase Private Information Retrieval protocol on `BsgsSubringEngine` (`7.6–13.2 ms`):
- *Phase 1 (Bucket fetch & gap check):* Before touching any secret key, the client verifies a 3-probe `BsgsSubringSketch` against the mirror's committed epoch, fetches the target prefix bucket privately via `EpochPIR`, and verifies its `SortedGapTree` Merkle opening against `DirectoryRoot`—yielding either inclusion (`lo = name_key` at `slot_idx`) or cryptographic non-existence (`lo < name_key < hi`).
- *Phase 2 (Constant-shape slot fetch):* The client *always* issues a second `EpochPIR` query—fetching `slot_idx` on a hit, or dummy slot `0` on a miss—so mirror traffic patterns are statistically identical for hits and misses (`pir_query_zero_leak_pRHL`, `directory_zone_non_enumerable_pRHL`).

#spec-card(
  "1-Step Zero-Reveal ObliviousNaming & 2-Phase EpochPIR",
  tag: "DRGNREC1 / oblivious_name_v1.slbc / BsgsSubringEngine",
  purpose: [Register, update, and privately resolve human-readable names across four namespaces without plaintext reveals, zone enumeration, or lookup metadata leakage.],
  inputs: [Secret 64-byte name, `owner_auth_root`, `2,048 B` AEAD ciphertext, `SortedGapTree` gap witness (`Register`) or inclusion witness (`Update`), and `EpochPIR` queries.],
  outputs: [Updated `DirectoryRoot` with unique `50 B` `name_key`, or verified `2,048 B` record / non-existence gap `(lo < name_key < hi)` in `7.6–13.2 ms`.],
  law: [(1) `zero_reveal_name_syntax_and_gap_uniqueness_sound`; (2) `pir_lookup_gap_verifies_existence_and_nonexistence`; (3) `pir_query_zero_leak_pRHL` & `directory_zone_non_enumerable_pRHL`.],
  refusals: [Invalid ASCII character or hyphen placement, length outside `[3, 63]`, non-zero padding bytes, duplicate `name_key`, replayed `fee_nullifier`, failed 3-probe `BsgsSubringSketch`, or Unicode confusable petname collision.],
  proof: [Dreggference/ObliviousNaming.lean · dreggference-sdk/src/oblivious_naming.rs],
)

== The Four-Regime Escrow-Free Post-Quantum Encryption Hierarchy

No single encryption scheme simultaneously serves online registered recipients, zero-round multi-role subtree broadcasts, unregistered Web2 handles, and completely air-gapped offline senders. DreggOS organizes key distribution into four strictly ordered, escrow-free regimes—every one parameterized for `>= 129.8–132.5` bits ADPS16 quantum Core-SVP (`0.265 * beta >= 128`, verified live by `lwe_estimator.rs`) with zero persistent master-key escrow (@fig-authmesh-4regimes):

#manual-table(
  (76pt, 108pt, 96pt, 84pt, 1fr),
  [*Regime*], [*Target Audience*], [*Trust / Setup*], [*Wire / L1 Cost*], [*Key Mechanism & Soundness*],
  [`DRGDISC2`], [Registered online recipient (`EpochPIR`)], [Zero PKG, zero committee], [`2,126 B` fixed (`512 B` bucket)], [FIPS 203 `ML-KEM-1024` (`1.6 KB` ct) + `2 B` ephemeral blinded FMD hint (`99.9985%` skip rate, `0` cleartext `dir_id`).],
  [`DRGRABE1`], [$S in [1, 12]$ self-custodied roles / `Umem` subtree], [Zero PKG, zero committee, 0-round], [`2,158–3,940 B` (`<= 4,096 B`)], [Shared-`U` (`1,408 B`) `ML-KEM-1024` header + `162 B`/role slot (`2 B` hint + `160 B` $v_"ct"$); `32 B` SIV key-committing tag.],
  [`DRGWIBE1`], [Unregistered handle (`github:`, DNS, PDS) or `SemVmBook` policy], [Dealer-free `(t, N)` `SEC` committee; $Q = infinity$], [`18,212 B` ct,\ `64 B` L1 / slash], [1-col `Ring71` ($k=43, beta=500$, `132.5b`) + `Phi71LnpLiteZk` $Pi_"wf"$ + `ML-KEM-1024` share blind + `64 B` `seed_i` slash; graduates to `DRGDISC2`.],
  [`DRGBLE1`], [Registered user, air-gapped sender (`0` PIR)], [Transparent 3-choice Cuckoo curator, `0` PKG], [`96 B` L1 anchor,\ `6,062 B` `PikkuFold`], [Ternary depth-12 `Ring71` Module-BLE (`3^(12)` slots, `3.12 ms` decrypt) on `TensorZoda` DA + hiding $Pi_"wf"$ + unit roommate isolation.],
)

#figure(
  diagram(
    spacing: (12pt, 22pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((1, 0), fill: rgb("#eaf0f6"), inset: 6pt, corner-radius: 4pt, width: 175pt)[
      #set par(justify: false, leading: 0.42em)
      *Sender Needs to Encrypt to Target*\
      #text(size: 7.2pt)[Is recipient registered in `ObliviousDirectory`?]
    ],
    node((0, 1), fill: rgb("#fcf6f6"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *Regime 3: `DRGWIBE1`*\
      #text(size: 7.1pt)[Unregistered (`github:`, PDS, DNS)\ or `SemVmBook` policy gate;\ `(t, N)` blind shares (`64 B` slash)]
    ],
    node((2, 1), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 146pt)[
      #set par(justify: false, leading: 0.42em)
      *Registered Recipient*\
      #text(size: 7.1pt)[Can sender run `EpochPIR`, or\ is sender completely air-gapped?]
    ],
    edge((1, 0), (0, 1), "->", label-side: left, label: text(size: 7.0pt)[No / policy]),
    edge((1, 0), (2, 1), "->", label-side: right, label: text(size: 7.0pt)[Yes]),
    node((0, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 130pt)[
      #set par(justify: false, leading: 0.42em)
      *Regime 1: `DRGDISC2`*\
      #text(size: 7.1pt)[Online `EpochPIR` $->$ `ML-KEM-1024`\ `2,126 B` stealth + `2 B` FMD hint\ (`0` committee)]
    ],
    node((1.15, 2), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *Regime 2: `DRGRABE1`*\
      #text(size: 7.1pt)[$S = 1..12$ roles / subtree;\ Shared-`U` `ML-KEM-1024`\ `<= 3,940 B` (`0` PKG, `0`-RTT)]
    ],
    node((2.3, 2), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 130pt)[
      #set par(justify: false, leading: 0.42em)
      *Regime 4: `DRGBLE1`*\
      #text(size: 7.1pt)[Air-gapped (`0` PIR): 3-choice\ Cuckoo ternary `Ring71` +\ `TensorZoda` DA (`96 B` L1)]
    ],
    edge((0, 1), (0, 2), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: left, label: text(size: 6.9pt, fill: rgb("#2f6b3c"))[1st-claim\ graduation]),
    edge((2, 1), (0, 2), "->", label-side: right, label-pos: 0.30, label: text(size: 6.8pt)[1-to-1 PIR]),
    edge((2, 1), (1.15, 2), "->", label-side: left, label-pos: 0.55, label: text(size: 6.8pt)[multi-role]),
    edge((2, 1), (2.3, 2), "->", label-side: right, label: text(size: 6.8pt)[air-gapped]),
  ),
  caption: [Four-regime escrow-free post-quantum key-distribution hierarchy and automatic first-claim graduation. Pre-onboarding `DRGWIBE1` recipients register into `ObliviousDirectory` on their very first claim so all subsequent messages run committee-free.],
) <fig-authmesh-4regimes>

=== Regime 1 (`DRGDISC2`) and Regime 2 (`DRGRABE1`)

For registered online recipients, *`DRGDISC2`* resolves the target's `ML-KEM-1024` key via `EpochPIR` and seals notes into fixed `512 B`-bucketed envelopes (`2,126 B` total wire length covering standard `151 B` notes, `247 B` PayWord memos, and `431–463 B` `CoReceipt` memos, eliminating memo-kind fingerprinting). A `2 B` ephemeral blinded FMD hint tag (`"DRGPOOL5/DISCOVER-HINT/v2"`) allows scanning clients to skip `99.9985%` of unrelated envelopes before running `ML-KEM-1024` decapsulation without exposing any static `dir_id`.

For offline multi-role broadcasts or `PrefixRadixUmem` subtree keys shared across $S in [1, 12]$ self-custodied roles, *`DRGRABE1`* eliminates any PKG or online round trip by reusing one deterministic `ML-KEM-1024` matrix $A$ and one `1,408 B` ciphertext vector $U$ across all $S$ role keys, appending only `162 B` (`2 B` FMD hint + `160 B` $v_"ct"$) per role plus a `32 B` key-committing SIV tag. Lean proves exact wire widths `2,158 / 2,644 / 3,292 / 3,940 B` for $S = 1, 4, 8, 12$ (`rabe1_wire_bytes_exact_and_le_4096`) while rejecting a 13th slot that would exceed `4,096 B` (`tooth_rabe1_slot_13_exceeds_4096`).

=== Regime 3: Unbounded-$Q$ Threshold Blind Witness-KEM (`DRGWIBE1`)

When paying an unregistered identity (`github:handle`, ATProto PDS, or DNS domain later verified via 1-RTT `pqtlsn`)—or locking funds behind an arbitrary-depth `SemVmBook` / `.zolean` policy with constant $O(1)$ lattice noise—*`DRGWIBE1`* runs a dealer-free `(t, N)` threshold committee using linear `SEC` everywhere-short sharing over `Ring71` (`k = 43, eta = 4, beta = 500`, `132.5b` ADPS16 Q-Core-SVP) with a *single* master public key column (`22,984 B` `mpk`, `18,212 B` ciphertext via `Compress(48, 10)`).

Four safeguards close every classical threshold-IBE attack:
1. *Unbounded $Q = infinity$ smudged per-ciphertext extraction:* Naive $m_s$-column noise-free linear extraction suffers full master-secret recovery after $m_s$ linearly independent Sybil queries (`tooth_noisefree_projection_sybil_matrix_recovery`). `DRGWIBE1` instead computes fresh-syndrome smudged per-ciphertext partial decryptions with 4-bit nibble encoding (`> 60x` deterministic margin at `(2, 3)` and `> 40x` at `(3, 5)`, `shipped_wibe1_ring71_noise_lt_p61_div_32`).
2. *Ciphertext well-formedness ($Pi_"wf"$):* Every sender attaches a `Phi71LnpLiteZk` proof certifying honest short randomness, closing chosen-$U$ decryption-oracle attacks.
3. *Recipient-blinded shares & `64 B` zero-NIZK court slashing:* Each committee seat encrypts its `2,170 B` partial share under a one-time recipient `ML-KEM-1024` key `eph_root`. If a seat returns a corrupted share, the claimant submits a `64 B` deterministic fault proof (`seed_i`) that convicts dishonest seats with certainty while never framing an honest seat (`honest_seat_never_slashed`, `bad_share_deterministically_convicted`, `fault_seed_isolation`).
4. *Automatic first-claim graduation:* Upon claiming their very first `DRGWIBE1` payment, the claimant atomically registers their `ML-KEM-1024` key into `ObliviousDirectory`, graduating permanently into committee-free `DRGDISC2`.

=== Regime 4: Air-Gapped 3-Choice Cuckoo Ternary Module-BLE (`DRGBLE1`)

When a sender is completely air-gapped—holding only the succinct `(crs_seed, root_y)` accumulator root with *zero* PIR queries and *zero* threshold committee—*`DRGBLE1`* provides grief-free Registration-Based Encryption (RBE). Users register ordinary normal-form Module-LWE public keys $p k_"id" = B s_"id" + e_"pk" mod p_(61)$ into a transparent depth-12 ternary 3-choice Cuckoo tree ($3^(12) = 531,441$ slots, `> 90%` load factor, transactional kick rollback, `384`-bit identity tag).

Ternary arity ($k = 3$) is not arbitrary: Lean proves $k = 3$ globally minimizes path column blocks (`486` blocks vs. `512` for binary trees, while naive 256-ary Verkle trees blow up `16.85x` to `8,192` blocks: `ble_arity_cost_minimized_at_ternary`, `tooth_arity256_blows_up_16x`). Internal levels compress via an approximate drop-36 gadget ($G_"int" = 2^(36) I_kappa$), while every leaf explicitly binds *both* the user's identity tag and public key (@fig-ble1-cuckoo-tree):
$ y_"leaf" = A_"tag" G_"tag"^(-1)("tag") + A_"pk" G_"leaf"^(-1)("pk") mod p_(61). $
Because $"Ring"_(71) tilde.equiv FF_(p_(61)^(70))$ is a prime-extension *field*, whenever a corrupted Cuckoo roommate `"bob"` occupies one of Alice's three candidate slots $h_0("alice")$, their tag difference $Delta_g != 0$ is an invertible unit in $"Ring"_(71)^times$, yielding an exact `0`-loss `pRHL` roommate isolation hop (`ble_leaf_corrupted_roommate_hop`).

To prevent off-chain griefing (sending an undecryptable `1.75 MiB` ciphertext), `DaIntermediatedBleEscrow` posts only a `96 B` `OnChainBleAnchor = (cm_note_48B, da_root_48B)` over `TensorZoda` erasure-coded DA paired with a hiding `Phi71LnpLiteZk` decryptability proof (`6,062 B` `PikkuFoldKeccak` proof, `139.97 ms` prove / `9.31 ms` verify; recipient decrypts in `3.12 ms`).

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Root
    rect((3.3, 5.40), (12.5, 6.12), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.9, 5.76), text(size: 8.1pt, weight: "bold")[Ternary Cuckoo `root_y` (Depth `12`, $3^(12) = 531,441$ slots)])

    // Internal depth-1..11 ternary nodes
    let mids = (
      (2.6, "Subtree h_0(alice)", rgb("#fcf6f6"), rgb("#8a2424")),
      (7.9, "Subtree h_1(alice)", rgb("#f3faf4"), rgb("#2f6b3c")),
      (13.2, "Subtree h_2(alice)", rgb("#f5f8fc"), rgb("#1f4e78")),
    )
    for m in mids {
      let cx = m.at(0)
      line((7.9, 5.40), (cx, 4.42), stroke: 0.85pt + m.at(3), mark: (end: ">", fill: m.at(3)))
      rect((cx - 2.25, 3.60), (cx + 2.25, 4.42), radius: 0.10, fill: m.at(2), stroke: 0.75pt + m.at(3))
      content((cx, 4.14), text(size: 7.6pt, weight: "bold", fill: m.at(3))[#m.at(1)])
      content((cx, 3.80), text(size: 6.8pt, fill: luma(60))[$G_"int" = 2^(36) I_kappa$ (3-ary path)])
    }

    // Dotted depth-12 connectors
    line((2.6, 3.60), (2.6, 2.65), stroke: (paint: rgb("#8a2424"), thickness: 0.85pt, dash: "dashed"), mark: (end: ">", fill: rgb("#8a2424")))
    line((7.9, 3.60), (7.9, 2.65), stroke: (paint: rgb("#2f6b3c"), thickness: 0.95pt), mark: (end: ">", fill: rgb("#2f6b3c")))
    line((13.2, 3.60), (13.2, 2.65), stroke: (paint: rgb("#1f4e78"), thickness: 0.85pt, dash: "dashed"), mark: (end: ">", fill: rgb("#1f4e78")))

    // Leaf 0: Corrupted roommate "bob" at h_0(alice)
    rect((0.10, 0.70), (5.10, 2.65), radius: 0.12, fill: rgb("#fcf6f6"), stroke: 0.85pt + rgb("#8a2424"))
    content((2.6, 2.34), text(size: 7.5pt, weight: "bold", fill: rgb("#8a2424"))[Slot $h_0$ — Corrupted `"bob"`])
    line((0.35, 2.08), (4.85, 2.08), stroke: 0.35pt + rgb("#e0b8b8"))
    content((2.6, 1.38), box(width: 4.55cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.9pt)
      [
        Leaf binds $A_"tag" G^(-1)(H("bob"))$.\
        Difference $Delta_g in "Ring"_(71)^times$ is a *unit*\
        $->$ `0`-loss `pRHL` isolation!
      ]
    })))

    // Leaf 1: Alice's active slot h_1(alice)
    rect((5.40, 0.70), (10.40, 2.65), radius: 0.12, fill: rgb("#f3faf4"), stroke: 0.95pt + rgb("#2f6b3c"))
    content((7.9, 2.34), text(size: 7.5pt, weight: "bold", fill: rgb("#1e4d28"))[Slot $h_1$ — Alice's Active Key])
    line((5.65, 2.08), (10.15, 2.08), stroke: 0.35pt + rgb("#b3d4b8"))
    content((7.9, 1.38), box(width: 4.55cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.9pt)
      [
        $y_"leaf" = A_"tag" G^(-1)(H("alice"))$\
        $+ A_"pk" G^(-1)("pk"_"alice")$\
        Alice decrypts in `3.12 ms` (`0` PIR).
      ]
    })))

    // Leaf 2: Candidate slot h_2(alice)
    rect((10.70, 0.70), (15.70, 2.65), radius: 0.12, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((13.2, 2.34), text(size: 7.5pt, weight: "bold", fill: rgb("#163857"))[Slot $h_2$ — Candidate Slot])
    line((10.95, 2.08), (15.45, 2.08), stroke: 0.35pt + rgb("#c5d5e6"))
    content((13.2, 1.38), box(width: 4.55cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.9pt)
      [
        Unused or unrelated roommate;\
        sender encrypts all 3 paths,\
        anchored by `96 B` `(cm, da_root)`.
      ]
    })))

    // Footer bar
    content((7.9, 0.25), text(size: 7.3pt, style: "italic", fill: luma(65))[
      3-choice Cuckoo (`> 90%` load factor) + `TensorZoda` DA + hiding `Phi71LnpLiteZk` (`6,062 B` `PikkuFold`)
    ])
  }),
  caption: [`DRGBLE1` depth-12 ternary 3-choice Cuckoo tree. Encrypting to Alice's three candidate paths `{h_0(alice), h_1(alice), h_2(alice)}` isolates any corrupted roommate `"bob"` at `h_0(alice)` via the invertible prime-field unit $Delta_g in "Ring"_(71)^times$.],
) <fig-ble1-cuckoo-tree>

#spec-card(
  "Threshold Witness-KEM (DRGWIBE1) & Air-Gapped Module-BLE (DRGBLE1)",
  tag: "DRGWIBE1 (64 B L1) · DRGBLE1 (96 B L1 / 6,062 B PikkuFold)",
  purpose: [Encrypt post-quantum payloads to unregistered handles, `SemVmBook` policies, or air-gapped registered users without persistent PKG escrow.],
  inputs: [`DRGWIBE1`: handle/policy + `Phi71LnpLiteZk` $Pi_"wf"$ + recipient `eph_root`; `DRGBLE1`: air-gapped `(crs_seed, root_y)` + target identity tag + `TensorZoda` DA root.],
  outputs: [`DRGWIBE1`: `ML-KEM-1024`-blinded `(t, N)` shares + `64 B` fault slash + 1st-claim directory graduation; `DRGBLE1`: `96 B` `(cm, da_root)` anchor decrypted in `3.12 ms`.],
  law: [(1) `shipped_wibe1_ring71_noise_lt_p61_div_32` & `honest_seat_never_slashed`; (2) `cuckoo_ble_ind_cpa_security_bound` (multi-hop `CountingGame`/`pRHL` across all 3 paths and depth 12); (3) `cuckoo_tree_binding_extracts_short_msis`; (4) `da_proof_intermediated_ble_grief_free_sound`.],
  refusals: [Invalid `Phi71LnpLiteZk` $Pi_"wf"$, corrupted partial share (slashed via `64 B` `seed_i`), invalid `TensorZoda` DA proof, or 13th slot in `DRGRABE1`.],
  proof: [Dsig/Crypto/{SecGatedRelease,WitnessKemAndPolicyRabe,CuckooModuleBleRbe}.lean],
)

#tooth-box(
  "Four Key-Distribution Counterexamples Refuted",
  [1. `tooth_noisefree_projection_sybil_matrix_recovery`: noise-free linear WIBE extraction loses the master secret after $m_s$ Sybil queries (closed by smudged per-ciphertext extraction).\
  2. `tooth_missing_leaf_tag_lets_cuckoo_roommate_decrypt`: omitting $A_"tag" G_"tag"^(-1)("tag")$ lets a corrupted Cuckoo roommate decrypt with advantage `1` (closed by prime-field unit isolation).\
  3. `tooth_arity256_blows_up_16x`: 256-ary Verkle arity inflates BLE path columns `16.85x` to `8,192` blocks vs. `486` at ternary $k = 3$.\
  4. `tooth_rabe1_slot_13_exceeds_4096`: adding a 13th role slot pushes `DRGRABE1` past its `4,096 B` packet ceiling.],
  src: "Dsig/Crypto/{WitnessKemAndPolicyRabe,CuckooModuleBleRbe}.lean",
)
