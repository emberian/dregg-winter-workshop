#import "_style.typ": *
#import "_diagrams.typ": *

#let dm(s) = text(font: "DejaVu Sans Mono", size: 6.5pt, s)
#show figure.caption: set par(justify: false)

// Byte ruler with hand-set display widths, for frames whose small fields would vanish at true scale.
#let fixed-ruler(fields) = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let x = 0.0
  let h = 1.15
  content((0, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[0])
  for f in fields {
    let (w, lbl, sub, col, endu) = f
    rect((x, 0), (x + w, h), fill: col, stroke: 0.6pt + luma(60))
    content((x + w / 2, h * 0.63), text(size: 7.7pt, weight: "bold")[#lbl])
    content((x + w / 2, h * 0.24), text(size: 6.9pt, fill: luma(65))[#sub])
    x = x + w
    line((x, h), (x, h + 0.1), stroke: 0.45pt + luma(90))
    content((x, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[#endu])
  }
})

= Private naming and key distribution <ch-naming>

Alice wants to pay Bob before he has a wallet. All she has is `github:bob`. Later, Bob will ask an auditor to read the terms of a grant and a worker to exercise it. Follow three questions through these exchanges. How does Alice find the right key? Who can open the envelope? Whose signature will the object accept?

The directory lets the sender check a binding at a particular epoch. The delivery scheme decides who can recover the plaintext. A scoped name also resolves to an Authmesh principal, the hash of an ML-DSA-44 verifying key, so a grant can be issued to or by "whoever `bob` names", and the one Authmesh verifier checks it afresh when someone tries to use it, whether the object is a Bushel or the name itself. Each decision can outlive the people who made the previous one.

== What public naming leaks

Consider a commit-and-reveal directory. The registration commitment hides a bid for `bob` until the reveal publishes the name and the time. A later lookup through a public endpoint gives its operator the queried name and the client's address. A shielded transfer can hide the input note while leaving both observations intact.

A private directory can check syntax on a hidden name and enforce uniqueness on a derived key. A two-stage private lookup can hide both the query and which table the client needs next. The distinction between a secret and a guessable handle survives all three changes. Anyone who guesses `bob` can try the public key derivation.

== One-step registration without a reveal

`ObliviousNaming` registers a name with one zero-knowledge proof. The circuit, `oblivious_name_v1.slbc`, is compiled from a single Lean source and pinned by its SHA-256 digest. It has `1,976` witness words and `33` public words, and the Rust documentation counts `1,993` AND rows. The Lean theorem `obliviousNameCircuit_shape` counts `33` public words, zero multiplication rows and zero lookup tables. The following character test explains the work those rows perform. The private input is the name, zero-padded to 64 bytes and packed into eight little-endian 64-bit words.

=== Checking characters in bit planes

A name may contain only `[a-z0-9-]`. Checking each byte with a comparison would cost a range check per byte. The circuit instead treats each 64-bit word as eight byte lanes and slices it into eight *bit planes*. The expression $q_k = (x >> k) \& "0x0101010101010101"$ holds bit $k$ of every byte in that byte's lowest bit, and $not q = q xor "0x0101...01"$. A character class is then a Boolean formula over the planes, evaluated on all eight lanes at once. Using AND and XOR gives
$ "digit" &= not q_7 and not q_6 and q_5 and q_4 and not (q_3 and not(not q_2 and not q_1)), \
  "lower" &= not q_7 and q_6 and q_5 and not("bad60" xor "bad7x"), \
  "hyphen" &= not q_7 and not q_6 and q_5 and not q_4 and q_3 and q_2 and not q_1 and q_0, $
where `bad60` rejects the backtick `0x60` (bit 4 clear and low nibble zero) and `bad7x` rejects `0x7B` to `0x7F` (bits 4 and 3 set and the low three bits above `010`). A byte is valid when `digit xor lower xor hyphen` is set. At most one class can hold, so XOR acts as OR. The byte-level formula is proved equivalent to the character set on all 256 byte values (`swarByte_equiv_all256`).

#example-box([Checking the bytes of `bob-9`, and two near misses])[
  The byte `b` is `0x62` = `0110 0010`. Bits 7, 6, 5 are `0, 1, 1`, the lowercase prefix. Bit 4 is `0` but the low nibble is `2`, so `bad60 = 0`. Since `bad7x` needs bit 4 set, it also gives `0`. The lane is lowercase. The byte `o` (`0x6F`) passes the same way.

  The hyphen `-` is `0x2D` = `0010 1101` and matches the hyphen pattern bit for bit. The digit `9` is `0x39` = `0011 1001`. Its bits 7 to 4 are `0, 0, 1, 1`. Bit 3 is set, and since bits 2 and 1 are both clear the inner term $not q_2 and not q_1$ is `1`, so $q_3 and not(1) = 0$ and the digit test passes. The colon `:` (`0x3A`) differs only in bit 1, which makes the inner term `0` and the digit test fail, so `9` is the last digit admitted.

  The backtick (`0x60`) has the lowercase prefix with bit 4 clear and a zero low nibble, so `bad60 = 1` and it is refused. The brace `{` (`0x7B` = `0111 1011`) has bits 4 and 3 set and low bits `011`, giving $not(not q_2 and not(q_1 and q_0)) = not(1 and 0) = 1$, so `bad7x = 1` and it is refused, while `z` (`0x7A`, low bits `010`) gives `0` and passes. All eight lanes of a word go through these formulas together, so the five bytes of `bob-9` and the three zero bytes after them are checked in one pass over the first word.
]

Length and padding use the same lanes. The prover supplies per-word *active masks*, one bit per byte, constrained to be monotone (active bytes form a prefix). The first word's mask must contain `0x010101`, so bytes 0 to 2 are active and $L >= 3$. Bit 56 of the last word's mask must be clear, so byte 63 is inactive and $L <= 63$. Every active lane must pass the class test, and every inactive byte must be `0x00`, which stops a prover from hiding a second name in the padding. The last active lane is located from the unique "last" bit of the masks, and it may not be a hyphen. A separate row forbids a hyphen in byte 0.

The remaining rows evaluate five `Keccak-p[1600, 12]` permutations, one for each derived value. The directory key is the 400-bit
$ "name_key" = "TS256"("DRGNAME/KEY/v1" || "le8"(L) || "pad64"("name"))_[0..50], $
which never appears with the name itself. The circuit also derives the owner's `pk_prf` and `owner_root` from the spending secret (the same two-branch root as a shielded note, Chapter 2), a single-use fee nullifier $"TS256"("DRGNAME/FEENF/v1" || "sk_spend" || "directory_scope" || "name_key"_[..32] || "fee_nonce" || "action_kind")$, and an action digest that binds the encrypted record, the new owner root, the fee nullifier, the lease era, and the action kind (`Register = 0`, `Update = 1`). For a registration the new owner must equal the authenticated owner, so nobody can register a name directly into someone else's custody.

=== Records, namespaces, and uniqueness

A global handle uses an encryption key derived from the name, $K_"enc" = "TS256"("DRGNAME/AEAD/v1" || "le8"(L) || "pad64"("name"))$, with a 24-byte nonce and a 32-byte tag, and every plaintext is padded to exactly `2,048 B`. The largest record holds an 8-byte header, a `1,568 B` `ML-KEM-1024` encapsulation key, two 32-byte roots, two 8-byte counters (the lease era and a record sequence number), a flag, a length, and a `276 B` two-MAC reply envelope, `1,935 B` in total. A compile-time assertion keeps it below `2,048`. Since every record has the same length, a mirror cannot tell a record with a one-MAC envelope (`180 B`) from one with a two-MAC envelope.

Four namespaces share the directory, each with its own key derivation. A `GlobalHandle` uses the plain `name_key`. A `WebAttested` name is a domain (4 to 253 bytes, labels of 1 to 63 bytes) proved through a `pqtlsn` attestation, keyed under `"DRGNAME/WEB-ATTESTED-KEY/v1"`. A `ScopedPublic` name is keyed under the owner's root and sealed to a reader's `ML-KEM-1024` key. A `ScopedSecret` name mixes a non-zero 32-byte secret salt into its key. The difference matters for enumeration. A global key is a hash of the name alone, so anyone can hash a dictionary of likely names and test which keys exist. Only `ScopedSecret` keys resist that offline dictionary attack, and the non-enumerability theorem below is stated for that namespace only.

The `SortedGapTree` represents the directory as a sorted list of keys whose Merkle leaves are the gaps between consecutive keys. A registration proves that its key lies between the two endpoints of an existing gap, $"lo" < "name_key" < "hi"$, and splits it in two. A duplicate key has no gap to fall into (`zero_reveal_name_syntax_and_gap_uniqueness_sound`). Two registrations can both start from the same gap. Ordering determines which runs first. Once the first split is accepted, the old witness is stale. The directory model also includes a *forced box* of at most `4,096` pending items. Anyone may enqueue a registration there, `finalizeEpoch` refuses to advance past an epoch while any queued item is older than `forceWindow` slots, and anyone may drain the box one item at a time, so a directory operator who ignores a registration stalls the whole directory instead of quietly dropping it.

On the user's device, `PetnameBook` maps human-chosen petnames to `(owner_root, name_key)` pairs. Before pinning a petname it computes a confusable skeleton. The normalization rejects control, bidirectional-override, and zero-width characters, folds fullwidth forms, Cyrillic and Greek lookalikes, and digit lookalikes (`0` to `o`, `1` and `l` to `i`, `5` to `s`), and collapses `rn` to `m` and `vv` to `w`. A new petname whose skeleton, owner, or key collides with an existing one is refused, so `paypa1` cannot sit next to `paypal` in Alice's contacts.

=== A scoped name is a principal

An Authmesh principal is the commitment of a verifying key (`PrincipalGenesis::of_key`): a 50-byte TurboSHAKE256 digest under `"bushel.id.principal.v1"` of the key's own digest under `"bushel.id.principal.key.v1"`. Its 64-bit `PrincipalId` is the first eight bytes. A `ScopedSecret` or `ScopedPublic` record stores the first 32 bytes of that commitment for an ML-DSA-44 key in the field the code calls `owner_cap_commit`. A reader who has resolved the name therefore knows the principal's id with no key at all, and when someone presents a key, `ResolvedNameRecord::enroll` admits it to an `Mldsa44Keyring` only if its commitment starts with all 256 pinned bits. From then on the name is an ordinary principal. Alice can write a grant whose holder is the principal `bob` resolves to and tag its delegation link, and a verifier who knows only the two names, the directory root and the presented keys can check Bob's call with `Verifier::authorize`, the same function a Bushel host calls. The billing key of a named invoice and the endorsing key of a named solver are such principals.

The directory itself cannot open a scoped record, so each scoped entry also publishes a *controller*, $"TS256"("DRGNAME/CONTROLLER/v1" || "directory_scope" || "name_key" || "pin")_[0..32]$. Mixing in the name key keeps two names of one owner from publishing the same value. A resolver refuses an entry whose controller its record does not pin. A scoped record is replaced through `update_scoped`, which enrolls the presented keys, takes as owner the one whose pin matches the controller, and runs the Authmesh verifier on the update. The name is the object `(NAMING_BUSHEL, first 8 bytes of name_key)` and the directory scope is the verifier's deployment, so a tag made for one directory is not a tag in another. Replacing the record needs operation `NAME_UPDATE` done for the controller. Changing the controller, which is how a key is rotated or a name handed over, needs `NAME_ROTATE`. The owner acting alone presents an empty chain. A delegate presents the owner's link, and also needs the name's opening secret to seal the new record. The record sequence must be the current one, so a presentation is good once. After a rotation, links from the old key no longer reach the name, and a grant issued to the old key is not the new principal's.

The other namespaces name no principal. A global handle's `owner_cap_commit` is the guardian policy root inside its `owner_root`, and its registration and every update are authorized by the zero-knowledge proof of the owner's spending secret against the pinned circuit. A web-attested domain is authorized by its `pqtlsn` attestation, and a graduated gate by its escrow. No grant governs who may resolve a name: a `ScopedSecret` name is readable by whoever holds its salt, and the mirror cannot tell which name a query asks for. A graduated gate's record is readable by whoever knows the gate's condition: its directory key and record key come from the condition, not from the public `gate_id` that heads every `DRGWIBE1` ciphertext. Registration of a scoped name is first come, checked only by its fee nullifier. What the reader still trusts is its own: the `DirectoryRoot` it resolves against, the era it passes as the clock for leases and grant expiry, and its `PetnameBook`, whose minimum sequence and epoch make it refuse a name resolved at a root older than one it has already seen.

#spec-card(
  "One-step zero-reveal ObliviousNaming",
  tag: "oblivious_name_v1.slbc · DRGNAME/*",
  purpose: [Check a canonical handle and authenticate its registration or update while keeping the padded name and spending secret private.],
  inputs: [Private 64-byte padded name, `sk_spend`, fee nonce, `2,048 B` encrypted record, gap witness (register) or inclusion witness (update), lease era.],
  outputs: [Public `name_key` (`50 B`), current and proposed owner roots, directory scope, fee nullifier, record digest, lease era, action kind and action digest. The directory verifies the action and updates its root.],
  law: [`swarByte_equiv_all256`, `obliviousNameCircuit_shape`, `zero_reveal_name_syntax_and_gap_uniqueness_sound` (duplicate refused, overdue forced item blocks finalization, permissionless drain progresses), `addPetname_preserves_all_three_unique`.],
  refusals: [Character outside `[a-z0-9-]`, leading or trailing hyphen, $L < 3$ or $L > 63$, non-zero padding, duplicate key, replayed fee nullifier, registration into another owner's root, confusable petname.],
  proof: [Dreggference/ObliviousNaming.lean · dreggference-sdk/src/oblivious_naming.rs],
)

== Looking a name up without saying which

Compare three ways to fetch a record from a mirror. Asking for the key tells the mirror the key. Downloading the entire directory hides the query but costs bandwidth proportional to the directory. A single private-information-retrieval (PIR) query for the right bucket hides the key, but the client's *next* action can reveal the answer. A client that found a record goes on to fetch it, and a client that found nothing stops.

`ObliviousDirectory` splits the 400-bit key space into $2^b$ prefix buckets and looks up in two phases. In phase 1 the client checks a three-probe `BsgsSubringSketch` against the mirror's committed epoch before using any secret key, fetches the bucket selected by the top $b$ bits of `name_key` through `EpochPIR`, and verifies the bucket's `SortedGapTree` opening against `DirectoryRoot`. The opening is either an inclusion proof (`lo = name_key`, at some `slot_idx`) or a non-existence proof (`lo < name_key < hi`). In phase 2 the client *always* makes a second PIR query against the record table, using `slot_idx` on a hit, slot `0`, the sentinel gap row, on a miss. The mirror sees two PIR queries of the same shape in every lookup.

The Lean result `pir_lookup_gap_verifies_existence_and_nonexistence` establishes the answer relative to the supplied root. Authenticate that root separately. In the ideal query model `pir_query_zero_leak_pRHL` uses a modular-shift bijection to equate the distributions seen by the mirror. The scoped-secret result `directory_zone_non_enumerable_pRHL` depends on the hidden salt. These theorems concern the model's observations. A browser that passes the name to a remote PIR client has already shown that client the name.

=== Following a name to a wallet

The browser Lab sends the name and mode to the daemon. The daemon constructs both the PIR client and a mirror. Use example names there. In Send, paste a receiving descriptor, choose *Review and pin*, then compare the owner fingerprint and directory ID over an independent channel. A changed descriptor blocks a pinned send. Local aliases last until lock or reload. #link(<ch-browser>)[Chapter 19] follows the wallet.

The SDK's `UnifiedAddressResolver` checks a verified hit against any existing pin before sealing a direct envelope. An eligible web domain can select DNS-origin witness encryption after a verified gap and with a supplied fallback policy. A timeout supplies no gap proof. The GitHub example below supplies a gate explicitly. Offline operation needs its own accumulator and delivery context.

For a known contact, use the stricter `named_recipient` path. Supply the exact petname, authenticated directory scope, discovery key ID, guardian root and trusted era. A missing entry, expired lease or unconfirmed owner change stops delivery. Store the updated `PetnameBook` privately after advancing the minimum sequence and epoch. Keep its latest digest and the delivery key pins independently. Restoring an old book together with its old digest loses the evidence of a newer binding.

== Calibrating post-quantum security

The workshop uses `lwe_estimator.rs` to estimate the cost of a particular lattice attack. It models the primal attack in the ADPS16 "core-SVP" style. An LWE instance is embedded into a lattice that contains an unusually short vector, the secret and error, and the attack succeeds once BKZ with block size $beta$ is strong enough to expose that vector. The cost of one call to a $beta$-dimensional SVP oracle is taken as $2^(0.265 beta)$ for a quantum adversary. A parameter set meets the `Standard128` tier if the smallest $beta$ at which the attack succeeds satisfies $0.265 beta >= 128$, that is $beta >= 484$. The `Everyday80` tier needs $beta >= 302$. Callers add margin, requiring $beta >= 490$ for `Standard128`. The estimator is calibrated against published sets. It places Kyber-512 at $beta$ between 395 and 415 (within `Everyday80`), and Kyber-768 between 620 and 680.

#counterexample-box(
  "A 61-bit modulus with dimension 560 and small noise",
  [The estimator's test suite includes a parameter set with dimension 560, the NTT-friendly prime $p_(61) = 2^(61) - 2^(54) + 1$, and secrets and errors drawn with $eta = 2$ (standard deviation about $sqrt(2)$). It looks generous—a 61-bit modulus—and it fails both tiers, with the attack succeeding at $beta < 30$. The reason is the ratio of modulus to noise. The primal attack wins when the hidden vector, of length about $sigma sqrt(d)$, is shorter than what BKZ-$beta$ finds in a lattice whose volume grows like $q^(m slash d)$. With $q approx 2^(61)$ and $sigma approx 1.4$, the hidden vector is extraordinarily short relative to that volume, and even a weak reduction exposes it. A large modulus calls for a large dimension. The shipped `DRGWIBE1` profile uses $k = 43$ columns of the 70-coefficient ring $"Ring"_(71)$, 3,010 dimensions, with $eta = 4$, and needs $beta = 500$, which gives $0.265 dot 500 = 132.5$ bits.],
  src: "dsig-dark-coord/src/lwe_estimator.rs · dsig-dark-coord/src/sec_gated_release.rs",
)

The two ML-KEM-based regimes inherit FIPS 203 `ML-KEM-1024` (NIST category 5). The two ring-based regimes run over $"Ring"_(71) = FF_(p_(61))[X] slash (Phi_(71)(X))$. Since $p_(61)$ has multiplicative order 70 modulo 71, the cyclotomic polynomial $Phi_(71)$ stays irreducible and the ring is the field $FF_(p_(61)^(70))$ (#link(<appC-cyclotomics>)[Appendix C.1]), a fact the Cuckoo construction below relies on.

== Four ways to deliver a secret

Choose the envelope separately from the namespace (@fig-authmesh-4regimes). A verified public key suffices for direct delivery. Several roles may need a copy. A sender with no recipient key may rely on a committee to release a secret under a condition. An offline sender can use an authenticated accumulator. The committee route adds two practical questions. Who generated the escrow secret, and who actually operates the seats?

#block(breakable: false, manual-table(
  (66pt, 104pt, 92pt, 74pt, 1fr),
  [*Regime*], [*Recipient*], [*Setup*], [*Size*], [*Mechanism*],
  [`DRGDISC2`], [Registered, sender online], [None beyond the directory], [`2,126 B`], [`ML-KEM-1024` envelope with a 2-byte ephemeral discovery hint and a `512 B` padded body.],
  [`DRGRABE1`], [1 to 12 roles of one owner], [None, zero rounds], [`2,158` to `3,940 B`], [One shared `ML-KEM-1024` matrix and `1,408 B` vector $U$, `162 B` per role, `32 B` key-committing SIV tag.],
  [`DRGWIBE1`], [Unregistered handle, or a policy], [Dealer-free $(t, N)$ committee], [`18,212 B` header, `64 B` on L1], [One-column $"Ring"_(71)$ threshold witness encryption, smudged partial decryptions, blinded shares, deterministic fault proofs.],
  [`DRGBLE1`], [Registered, sender air-gapped], [Transparent Cuckoo registry], [`96 B` on L1], [Depth-12 ternary 3-choice Cuckoo Module-BLE over $"Ring"_(71)$ with erasure-coded availability.],
))

#figure(
  kind: image,
  supplement: [Figure],
  diagram(
    spacing: (12pt, 22pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((1, 0), fill: rgb("#eaf0f6"), inset: 6pt, corner-radius: 4pt, width: 175pt)[
      #set par(justify: false, leading: 0.42em)
      *Sender has a payload*\
      #text(size: 7.2pt)[Is the target registered in the directory?]
    ],
    node((0, 1), fill: rgb("#fcf6f6"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGWIBE1`*\
      #text(size: 7.1pt)[unregistered handle or policy\ $(t, N)$ blinded shares,\ 64 B L1 anchor]
    ],
    node((2, 1), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 146pt)[
      #set par(justify: false, leading: 0.42em)
      *Registered recipient*\
      #text(size: 7.1pt)[sender online, several roles,\ or fully air-gapped?]
    ],
    edge((1, 0), (0, 1), "->", label-side: left, label: text(size: 7.0pt)[no / policy]),
    edge((1, 0), (2, 1), "->", label-side: right, label: text(size: 7.0pt)[yes]),
    node((0, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 130pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGDISC2`*\
      #text(size: 7.1pt)[PIR lookup, then\ `ML-KEM-1024` envelope,\ 2,126 B, no committee]
    ],
    node((1.15, 2), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGRABE1`*\
      #text(size: 7.1pt)[1–12 roles, shared $U$,\ at most 3,940 B, 0 rounds]
    ],
    node((2.3, 2), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 130pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGBLE1`*\
      #text(size: 7.1pt)[air-gapped, no PIR\ ternary Cuckoo tree,\ 96 B L1 anchor]
    ],
    edge((0, 1), (0, 2), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: left, label: text(size: 6.9pt, fill: rgb("#2f6b3c"))[first claim\ graduates]),
    edge((2, 1), (0, 2), "->", label-side: right, label-pos: 0.30, label: text(size: 6.8pt)[online]),
    edge((2, 1), (1.15, 2), "->", label-side: left, label-pos: 0.55, label: text(size: 6.8pt)[roles]),
    edge((2, 1), (2.3, 2), "->", label-side: right, label: text(size: 6.8pt)[air-gapped]),
  ),
  caption: [Choosing a key-distribution regime. The daemon can register a gate during a successful sweep and then use `DRGDISC2` for a later payment to that gate.],
) <fig-authmesh-4regimes>

=== Direct delivery with DRGDISC2

The simplest case is a registered recipient and an online sender. The sender resolves the recipient's `ML-KEM-1024` key with the two-phase lookup and seals the note into a `DRGDISC2` envelope (@fig-disc2). The body is always padded to a `512 B` bucket, which covers a standard `151 B` note memo, a `247 B` PayWord memo, and `CoReceipt` memos, so an observer cannot tell which kind of note was sent.

#figure(
  kind: image,
  supplement: [Figure],
  fixed-ruler((
    (1.7, [`magic`], [8 B], rgb("#eaf0f6"), 8),
    (1.3, [`hint`], [2 B], rgb("#fdf8f2"), 10),
    (5.6, [`kem_ct`], [ML-KEM-1024 · 1,568 B], rgb("#eef4fa"), 1578),
    (1.5, [`mac`], [32 B], rgb("#f6f2fa"), 1610),
    (1.3, [`len`], [4 B], rgb("#f1f5f9"), 1614),
    (4.4, [`ciphertext`], [512 B bucket], rgb("#f3f7ee"), 2126),
  )),
  caption: [The `2,126 B` `DRGDISC2` envelope (display widths not to scale). The 2-byte hint is recomputed per envelope from the recipient's directory identifier and the fresh KEM ciphertext.],
) <fig-disc2>

A recipient must find their envelopes among everyone's. Trial-decapsulating every envelope costs an `ML-KEM-1024` decapsulation each. A static recipient tag in the clear would make scanning cheap and also link every envelope to its recipient. The sender derives a fresh hint for each ciphertext using
$ "hint" = "TS256"("DRGPOOL5/DISCOVER-HINT/v2" || "dir_id" || "kem_ct")_[0..2]. $
Because `kem_ct` is fresh for every envelope, two hints to the same recipient are unrelated, and the recipient decapsulates only envelopes whose hint matches, skipping $1 - 2^(-16) approx 99.9985%$ of the rest. The hint is not free of leakage. An observer who already suspects a particular recipient and knows their public `dir_id` can test envelopes against that candidate, with false positives at the $2^(-16)$ rate. The code recommends decoy traffic when hiding *who might be a recipient* matters.

=== Several readers with DRGRABE1

An owner who controls several roles—a treasury, an auditor, and a signer, say, or several keys of one `PrefixRadixUmem` subtree—should not need separate envelopes per role. `DRGRABE1` encrypts to up to twelve role keys at once with no online round. All slots share one deterministic `ML-KEM-1024` matrix $A$ and one `1,408 B` ciphertext vector $U$. Each role adds only its `160 B` compressed value $v$ and a 2-byte hint. Together with a `44 B` fixed header and a 32-byte key-committing SIV tag (domain `"DRG/RABE/SIV/v1"`), the base is `1,484 B` and each slot adds `162 B`. With the `512 B` payload, Lean gives exact wire sizes of `2,158`, `2,644`, `3,292`, and `3,940 B` for 1, 4, 8, and 12 roles (`rabe1_wire_bytes_exact_and_le_4096`). A thirteenth slot would exceed the `4,096 B` packet ceiling and is refused. The SIV tag commits to the key, so a malicious sender cannot craft one ciphertext that decrypts to different plaintexts for different roles.

=== Conditional release with DRGWIBE1

A conventional identity-based scheme lets Alice encrypt to a string and trusts a master key generator to release the decryption key. `DRGWIBE1` distributes one master-key column over $"Ring"_(71)$ across a $(t, N)$ committee. The Standard128 parameters use $k = 43$, $eta = 4$ and estimated $beta = 500$. The master public key takes `22,984 B` and the compressed ciphertext header `18,212 B`. A `GateCondition` can refer to a GitHub handle, DNS or PDS identity, or an Authmesh policy. For an identity, the custodian checks the supplied witness against a pinned anchor, and the application must decide which evidence that anchor authenticates. For an Authmesh policy, each seat verifies a presented grant (#link(<sec-mesh-release>)[below]).

Four attacks shape the construction (#link(<appC-threshold-lwe>)[Appendix C.3]).

The first is Sybil key extraction. If committee members answered each claim with a noise-free projection of their secret onto the claimant's identity, $S dot phi("id")$, then a claimant who registered enough fake identities could solve the resulting linear system. With an invertible selection of $m_s = 256$ queries, the answers reveal $Delta dot S$, the whole master secret. `WitnessKemAndPolicyRabe.lean` proves this recovery as a counterexample theorem. An earlier design limited the damage by capping claims at 25. `DRGWIBE1` instead answers every claim with a partial decryption of that specific ciphertext's fresh syndrome, $d_i = chevron.l s_i, hat(U) chevron.r + p_"dec,i"$, plus smudging noise at a certified ratio of 64 to the decryption noise. The per-ciphertext construction drops the earlier fixed query cap. Its privacy argument depends on the distribution of the syndromes and the smudging assumption. The noise budget is proved to stay below $p_(61) slash 32$ for committees $(2, 2)$, $(2, 3)$, $(3, 5)$, and $(5, 8)$ (`shipped_wibe1_ring71_noise_lt_p61_div_32`).

The second is a chosen-ciphertext oracle. If a sender could submit an arbitrary $hat(U)$, the committee's partial decryptions would become an oracle on chosen inputs. Every ciphertext therefore carries a `Phi71LnpLiteZk` well-formedness proof $Pi_"wf"$ that $hat(U) = A^T r_c + e_"eff"$ for short $r_c$ and $e_"eff"$.

The third is a share thief. Partial decryptions travel through relays and the settlement daemon. If they travelled in the clear, any relay could combine them and take the payment. Each seat instead encrypts its `2,170 B` share to a one-time `ML-KEM-1024` key that the claimant derived for that seat from their passkey using a per-seat 64-byte seed under `"DRG/WIBE/EPH/v1"`, committed together as `eph_root`.

The fourth is a lying seat. A seat that returns garbage would block the claim, and a claimant who could accuse seats freely could frame honest ones. When a share fails to decrypt or verify, the claimant publishes that seat's 64-byte KEM seed, `seed_i`. Anyone can then re-derive the seat's key, decapsulate its ciphertext, and check its share against the seat's commitment, with no zero-knowledge proof involved. The check convicts a bad share or a bad encapsulation with certainty (`bad_share_deterministically_convicted`, `bad_kem_deterministically_convicted`), never convicts an honest seat (`honest_seat_never_slashed`), and reveals nothing about the other seats' keys (`fault_seed_isolation`). A seat that withholds its opening is not exonerated by silence (`missing_opening_never_exonerates`).

#example-box([Alice pays `github:bob` before Bob enrolls])[
  *Deposit.* Alice submits a GitHub condition to `/v1/wibe/deposit`. For a new gate the daemon draws `claim_seed`, derives the escrow spending key, creates a Pool5 escrow note and encrypts the recovery data under `DRGWIBE1`. The reported `64 B` footprint counts the note commitment and memo hash. The ciphertext and its proof need separate storage.

  *Release.* Bob derives three one-time seat keys from his passkey and supplies their root with the attested handle. At `/v1/wibe/claim` the action `extract_blinded_shares` requests two shares. The daemon test signs a sample transcript with a fixture key. It runs all three Standard128 seats locally and creates the escrow secret itself. Independent custody and live account verification require separate evidence.

  *Pickup.* The compact reply cell holds at most `2,048 B`. Even one `2,170 B` share exceeds it. The daemon returns a pickup token for the larger response in its memory cache. Bob needs to retrieve the ciphertext, signed shares and escrow opening while they are available. A direct pickup also reveals the connection to the daemon.

  *Sweep.* Bob verifies the share signatures, unblinds the shares and recovers the note. He submits `sweep_and_graduate` with a Standard128 JoinSplit. The fixture checks the escrow nullifier, asset and amount, refuses an unrelated spend and a lower profile, and registers the gate. The output goes to the Layerless Spine tree. The test checks its opening with chain submission disabled.

  *Next payment.* After a directory reload, a sender can use the same gate to obtain a direct `DRGDISC2` envelope. Bob still needs the right tree, a current opening and a supported spend path for the earlier note.
]

#figure(
  kind: image,
  supplement: [Figure],
  sequence-ladder(
    (
      ("Alice", "sender", rgb("#eef4fa")),
      ("Daemon", "escrow + directory", rgb("#fdf8f2")),
      ("Committee", "(2, 3) seats", rgb("#f6f2fa")),
      ("Bob", "new passkey", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, "1. deposit to github:bob", "64 B anchor, 18,212 B header"),
      ("note", 3, "PRF -> keys, eph_root\nsigned fixture receipt"),
      ("msg", 3, 1, "2. claim over blind SURB", "receipt + eph_root"),
      ("msg", 1, 2, "3. extract blinded shares", "seats 0 and 2"),
      ("msg", 2, 1, "4. two sealed shares", "2,170 B each"),
      ("msg", 1, 3, "5. pickup token", "retrieve cached response"),
      ("msg", 3, 1, "6. sweep_and_graduate", "join-split + register_wibe_graduated"),
      ("msg", 0, 3, "7. direct DRGDISC2", "2,126 B, no committee"),
    ),
    col-spacing: 3.9,
    row-step: 0.92,
  ),
  caption: [The daemon's local GitHub fixture with Bob as claimant. The seat column identifies a protocol role. All three seats run in the daemon. The compact return path carries a locator for the full response.],
) <fig-wibe-claim>

=== Reading an encrypted grant and exercising it <sec-mesh-release>

Suppose the payload is a grant to settle up to 500 units on tab `(71, 42)` through era 50. Alice wants an auditor to read it. She wants only the payee to settle. The SDK test `mesh_release.rs` seals the payer's instruction, a settle call for tick 350 without its authority or the caller's signature. The payee holds the payer's tagged delegation link separately: a `2,420 B` ML-DSA-44 tag beside the call would not fit the `4,096 B` envelope.

The auditor opens a `DRGRABE1` role slot. The payee obtains the fallback secret through seats 0 and 2 of a three-seat `DRGWIBE1` committee. Both recover exactly the same bytes. The role policy ID binds the root, canonical region, operation mask and expiry. The WIBE gate pins the commitment of the payer's ML-DSA-44 key, the host's deployment id, the tab as its scope, the settle operation and a last era. The payee claims with the payer's tagged link and tags a message that names the gate, the ciphertext and the root of its one-time seat keys, so a claim made for one ciphertext or one key root is not a claim for another. Each seat checks the claim with `Verifier::authorize` of `dregg-authmesh` at the seat's own era, decides it with `PolicyGate::admits`, and consumes the one-shot discharges the claim uses once per seat. These are the compiled decisions of `PanZk.Authmesh.Decision`.

#block(breakable: false, manual-table(
  (130pt, 114pt, 1fr),
  [*Submission*], [*Verdict*], [*Reason*],
  [Auditor claims a share], [Seat: `BadLinkTag`], [The payer's link names the payee.],
  [Payee claims with the auditor's link], [Seat: `BadLinkTag`], [That grant is the auditor's.],
  [Claim tagged for another key root], [Seat: `BadCallTag`], [The tag covers the keys the share is sealed to.],
  [Link without the settle bit], [Seat: policy not satisfied], [The gate requires settlement for the payer.],
  [Claim at a seat in era 51], [Seat: `GrantExpired`], [Each seat checks at its own era.],
  [Auditor signs as caller], [Host: `BadLinkTag`], [The payer authorized the named payee.],
  [Payee sends the draft], [Host: `BadCallTag`], [The holder must authenticate this call.],
  [Payee signs tick 501], [Host: `BudgetExceeded`], [The grant caps settlement at 500.],
  [Payee signs tick 350], [Host: accepted once], [A retry has the old sequence.],
  [Payee signs tick 400 at era 51], [Host: `GrantExpired`], [The grant ended at era 50.],
))

This test uses ML-DSA-44 keys, a test floor and an explicit link. A gate must require at least one operation: one with an empty mask would admit a context whatever its root (`satisfiedBy_root_irrelevant`), so `GateCondition::validate` refuses it through the compiled `gateRequiresOps64`. The daemon's `auth_grant_b64` test transports example bytes.

A claimant can also show no chain at all. In `a_folded_claim_releases_through_two_seats_without_showing_its_chain` the payer's root capability reaches the payee through an intermediate holder, and every grant is admitted to the capability registry on its grantor's signature. The payee presents a `CapPresentation` instead of links: one proof, from the circuit Lean emits for `capFold_registry_sound`, that the payer's root reaches a leaf the payee holds through registered, unrevoked, attenuating grants, made over the message the payee tags. It reaches the seats in its wire form (`QCAPPRS1`). Each seat checks it with its own `ZkCapFoldAuthenticator`, which holds the payer's key at the index the key names, the payer's root capability and the registry root the seat currently accepts. The gate asks that authenticator which key stands at its root index (`CallAuthenticator::key_commit`), so the pin is the same as for a chain. The seats learn the payer, the payee and the leaf's budget, operations and expiry. They do not learn the intermediate holder or the number of hops.

#block(breakable: false, manual-table(
  (130pt, 114pt, 1fr),
  [*Folded claim*], [*Seat verdict*], [*Reason*],
  [Auditor shows the payee's proof], [`BadAuthorityProof`], [The proven leaf is held by another key.],
  [Tag for another key root], [`BadCallTag`], [The tag covers the keys the share is sealed to.],
  [Proof made for another key root], [`BadAuthorityProof`], [The proof is bound to the tagged message.],
  [Leaf that may only expire], [Policy not satisfied], [The gate requires settlement for the payer.],
  [Discharge beside the proof], [Policy not satisfied], [A folded grant has no caveat for it to answer.],
  [Seat in era 51], [`GrantExpired`], [The leaf ended at era 50.],
  [Seat without the payer's key], [Root key not pinned], [The gate pins the payer's key commitment.],
  [Leaf revoked, registry root moved], [`BadAuthorityProof`], [The proof names the old registry root.],
))

Two seats release, a third request at seat 0 is a duplicate query, and the two shares open the payload. Because the folded grant carries no caveats, the folded path has no one-shot discharge to consume. #link(<ch-qsag>)[Chapter 12] follows a host call made the same way. In every case the recipient can keep a copy after the owner rotates keys. A rotated key changes future delivery. The object decides which future actions are valid.

=== Offline senders with DRGBLE1

The last case is a registered recipient and an offline signer who cannot run PIR. Registration-based encryption (#link(<appC-rbe-ble>)[Appendix C.4]) fits. Users register ordinary Module-LWE public keys $"pk"_"id" = B s_"id" + e_"pk" mod p_(61)$ with a transparent curator, who folds them into an accumulator. The sender holds only the accumulator root and a public seed, `(crs_seed, root_y)`, and can encrypt to any registered identity.

`DRGBLE1` organizes the registry as a depth-12 ternary tree ($3^(12) = 531 thin 441$ slots) filled by 3-choice Cuckoo hashing. Each identity has three candidate slots $h_0, h_1, h_2$. An insertion that finds all three full evicts an occupant to one of its other candidates, up to `512` kicks, and a failed insertion rolls back completely. The documented load factor exceeds 90%, and the test suite exercises 88.5% on a $3^5$-slot tree. Arity 3 minimizes the cost of a path at `486` column blocks, against `512` for a binary tree and `8,192` for a 256-ary Verkle-style tree (`ble_arity_cost_minimized_at_ternary`). Internal levels compress through an approximate gadget that drops 36 low bits, $G_"int" = 2^(36) I_kappa$, and every leaf binds both a 384-bit identity tag and the public key as in @fig-ble1-cuckoo-tree with
$ y_"leaf" = A_"tag" G_"tag"^(-1)("tag") + A_"pk" G_"leaf"^(-1)("pk") mod p_(61). $
Since the sender does not know which of the three candidate slots holds the recipient, it encrypts along all three paths.

The tag term closes a roommate attack. Without it, a leaf commits only to a public key, and a corrupted user `carol` who occupies one of Bob's candidate slots holds a valid secret key for that path. She decrypts the copy of Bob's ciphertext sent along her slot with advantage 1. With the tag term, the leaf value differs by $A_"tag" G_"tag"^(-1)("tag"_"carol") - A_"tag" G_"tag"^(-1)("tag"_"bob")$, which is non-zero whenever the tags differ (`gadget_diff_nonzero_of_tag_ne`). The Lean proof of the roommate hop (`ble_leaf_corrupted_roommate_hop`) argues over a scalar prime modulus. The deployed ring is the field $FF_(p_(61)^(70))$, where every non-zero difference is invertible, and the implementation forces the tag's low bit to `1` so that no tag is zero.

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    rect((3.3, 5.40), (12.5, 6.12), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.9, 5.76), text(size: 8.1pt, weight: "bold")[Ternary Cuckoo root (depth 12, $3^(12)$ slots)])
    let mids = (
      (2.6, [Path to $h_0("bob")$], rgb("#fcf6f6"), rgb("#8a2424")),
      (7.9, [Path to $h_1("bob")$], rgb("#f3faf4"), rgb("#2f6b3c")),
      (13.2, [Path to $h_2("bob")$], rgb("#f5f8fc"), rgb("#1f4e78")),
    )
    for m in mids {
      let cx = m.at(0)
      line((7.9, 5.40), (cx, 4.42), stroke: 0.85pt + m.at(3), mark: (end: ">", fill: m.at(3)))
      rect((cx - 2.25, 3.60), (cx + 2.25, 4.42), radius: 0.10, fill: m.at(2), stroke: 0.75pt + m.at(3))
      content((cx, 4.14), text(size: 7.6pt, weight: "bold", fill: m.at(3))[#m.at(1)])
      content((cx, 3.80), text(size: 6.8pt, fill: luma(60))[$G_"int" = 2^(36) I_kappa$, 3-ary levels])
    }
    line((2.6, 3.60), (2.6, 2.65), stroke: (paint: rgb("#8a2424"), thickness: 0.85pt, dash: "dashed"), mark: (end: ">", fill: rgb("#8a2424")))
    line((7.9, 3.60), (7.9, 2.65), stroke: (paint: rgb("#2f6b3c"), thickness: 0.95pt), mark: (end: ">", fill: rgb("#2f6b3c")))
    line((13.2, 3.60), (13.2, 2.65), stroke: (paint: rgb("#1f4e78"), thickness: 0.85pt, dash: "dashed"), mark: (end: ">", fill: rgb("#1f4e78")))
    let leaf(x0, x1, title, body, fillc, strokec) = {
      rect((x0, 0.70), (x1, 2.65), radius: 0.12, fill: fillc, stroke: 0.85pt + strokec)
      content(((x0 + x1) / 2, 2.34), text(size: 7.5pt, weight: "bold", fill: strokec)[#title])
      line((x0 + 0.25, 2.08), (x1 - 0.25, 2.08), stroke: 0.35pt + luma(200))
      content(((x0 + x1) / 2, 1.38), box(width: 4.55cm, align(center, {
        set par(justify: false, leading: 0.42em)
        set text(size: 6.9pt)
        body
      })))
    }
    leaf(0.10, 5.10, [Slot $h_0$: corrupted carol], [
      Leaf binds $A_"tag" G^(-1)("tag"_"carol")$.\
      Tag difference is non-zero,\
      so carol's key fails on Bob's copy.
    ], rgb("#fcf6f6"), rgb("#8a2424"))
    leaf(5.40, 10.40, [Slot $h_1$: Bob's key], [
      $y_"leaf" = A_"tag" G^(-1)("tag"_"bob")$\
      $+ A_"pk" G^(-1)("pk"_"bob")$\
      Bob decrypts this copy.
    ], rgb("#f3faf4"), rgb("#2f6b3c"))
    leaf(10.70, 15.70, [Slot $h_2$: other occupant], [
      Empty or unrelated slot\
      the sender encrypts on all 3 paths\
      and anchors 96 B on L1.
    ], rgb("#f5f8fc"), rgb("#1f4e78"))
    content((7.9, 0.25), text(size: 7.3pt, style: "italic", fill: luma(65))[
      3-choice Cuckoo, 512 kicks with rollback · erasure-coded availability · hiding decryptability proof
    ])
  }),
  caption: [`DRGBLE1` depth-12 ternary 3-choice Cuckoo tree. The sender encrypts along all three of Bob's candidate paths. The tag term in each leaf keeps a corrupted roommate from opening the copy sent along its slot.],
) <fig-ble1-cuckoo-tree>

The security proof is a chain of $3 L + 5$ hybrids that telescopes from the root down. Each of the $3 L$ internal-level hops (three paths, $L$ levels) replaces one level's encryption by uniform, at the cost of one Module-LWE advantage and one smudging term (`ble_level_hop_reduces_to_mlwe_and_smudge`, summed by `ble_internal_telescoping_sum`). One further hop handles the public-key Module-LWE assumption, and three leaf hops handle the empty slots, corrupted roommates and the uncorrupted target. The final game is ideal and uniform, and the bound is doubled for the two challenge messages (`cuckoo_ble_ind_cpa_security_bound`). The decryption noise is proved below $p_(61) slash 32$ for depths 6, 8, 10, and 12 (`shipped_ring71_cuckoo_ble_noise_lt_p61_div_32`).

An air-gapped ciphertext along three depth-12 paths is large, and a sender could grief a recipient by posting one that does not decrypt. `DRGBLE1` therefore puts only a `96 B` `OnChainBleAnchor` on chain, a 48-byte note commitment and a 48-byte data-availability root, keeps the ciphertext in `TensorZoda` erasure-coded storage, and attaches a hiding `Phi71LnpLiteZk` proof that the stored ciphertext decrypts correctly for the registered recipient.

#spec-card(
  "Threshold witness encryption (DRGWIBE1) and air-gapped Module-BLE (DRGBLE1)",
  tag: "DRGWIBE1 · 64 B L1 / DRGBLE1 · 96 B L1",
  purpose: [Encrypt to unregistered handles, policies, or registered users reached by an air-gapped sender, under a threshold or accumulator policy.],
  inputs: [`DRGWIBE1` takes a gate condition, $Pi_"wf"$, claimant receipt with `eph_root`. `DRGBLE1` takes `(crs_seed, root_y)`, recipient identity, availability root.],
  outputs: [`DRGWIBE1` yields blinded `2,170 B` shares, combined claim, directory graduation. `DRGBLE1` yields a three-path ciphertext with `96 B` anchor.],
  law: [`shipped_wibe1_ring71_noise_lt_p61_div_32`, `honest_seat_never_slashed`, `bad_share_deterministically_convicted`, `fault_seed_isolation`, `cuckoo_ble_ind_cpa_security_bound`, `ble_arity_cost_minimized_at_ternary`.],
  refusals: [Missing or invalid $Pi_"wf"$, corrupted share (convicted via `seed_i`), graduation to a different root, repeated graduation of one gate, Cuckoo insertion beyond 512 kicks (rolled back), invalid availability proof.],
  proof: [Dsig/Crypto/{SecGatedRelease,WitnessKemAndPolicyRabe,CuckooModuleBleRbe}.lean · dsig-dark-coord/src/{sec_gated_release,cuckoo_module_ble}.rs],
)
