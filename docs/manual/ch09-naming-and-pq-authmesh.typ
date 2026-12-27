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

The `ObliviousNaming` circuit for a global handle registers a name with one zero-knowledge proof. The circuit, `oblivious_name_v1.slbc`, is compiled from a single Lean source and pinned by its SHA-256 digest. It has `1,976` words, `33` of them public, and the Rust documentation counts `1,993` AND rows. The Lean theorem `obliviousNameCircuit_shape` counts `33` public words and no lookup tables or reads. A separate Lean guard checks that there are no multiplication rows. The following character test explains the work those rows perform. The private input is the name, zero-padded to 64 bytes and packed into eight little-endian 64-bit words.

=== Checking characters in bit planes

A name may contain only `[a-z0-9-]`. Checking each byte with a comparison would cost a range check per byte. The circuit instead treats each 64-bit word as eight byte lanes and slices it into eight *bit planes*. The expression $q_k = (x >> k) \& "0x0101010101010101"$ holds bit $k$ of every byte in that byte's lowest bit, and $not q = q xor "0x0101...01"$. A character class is then a Boolean formula over the planes, evaluated on all eight lanes at once. Using AND and XOR gives
$ "digit" &= not q_7 and not q_6 and q_5 and q_4 and not (q_3 and not(not q_2 and not q_1)), \
  "lower" &= not q_7 and q_6 and q_5 and not("bad60" xor "bad7x"), \
  "hyphen" &= not q_7 and not q_6 and q_5 and not q_4 and q_3 and q_2 and not q_1 and q_0, $
where `bad60` rejects the backtick `0x60` (bit 4 clear and low nibble zero) and `bad7x` rejects `0x7B` to `0x7F` (bits 4 and 3 set and the low three bits above `010`). A byte is valid when `digit xor lower xor hyphen` is set. At most one class can hold, so XOR acts as OR. The byte-level formula is proved equivalent to the character set on all 256 byte values (`swarByte_equiv_all256`).

#example-box([Checking the bytes of `bob-9`, and three near misses])[
  The byte `b` is `0x62` = `0110 0010`. Bits 7, 6, 5 are `0, 1, 1`, the lowercase prefix. Bit 4 is `0` but the low nibble is `2`, so `bad60 = 0`. Since `bad7x` needs bit 4 set, it also gives `0`. The lane is lowercase. The byte `o` (`0x6F`) passes the same way.

  The hyphen `-` is `0x2D` = `0010 1101` and matches the hyphen pattern bit for bit. The digit `9` is `0x39` = `0011 1001`. Its bits 7 to 4 are `0, 0, 1, 1`. Bit 3 is set, and since bits 2 and 1 are both clear the inner term $not q_2 and not q_1$ is `1`, so $q_3 and not(1) = 0$ and the digit test passes. The colon `:` (`0x3A`) changes the low pair from `01` to `10`, which makes the inner term `0` and the digit test fail, so `9` is the last digit admitted.

  The backtick (`0x60`) has the lowercase prefix with bit 4 clear and a zero low nibble, so `bad60 = 1` and it is refused. The brace `{` (`0x7B` = `0111 1011`) has bits 4 and 3 set and low bits `011`, giving $not(not q_2 and not(q_1 and q_0)) = not(1 and 0) = 1$, so `bad7x = 1` and it is refused, while `z` (`0x7A`, low bits `010`) gives `0` and passes. All eight lanes of a word go through these formulas together, so the five bytes of `bob-9` and the three zero bytes after them are checked in one pass over the first word.
]

Length and padding use the same lanes. The prover supplies per-word *active masks*, one bit per byte, constrained to be monotone (active bytes form a prefix). The first word's mask must contain `0x010101`, so bytes 0 to 2 are active and $L >= 3$. Bit 56 of the last word's mask must be clear, so byte 63 is inactive and $L <= 63$. Every active lane must pass the class test, and every inactive byte must be `0x00`, which stops a prover from hiding a second name in the padding. The last active lane is located from the unique "last" bit of the masks, and it may not be a hyphen. A separate row forbids a hyphen in byte 0.

The remaining rows evaluate five `Keccak-p[1600, 12]` permutations, one for each derived value. The directory key is the 400-bit
$ "name_key" = "TS256"("DRGNAME/KEY/v1" || "le8"(L) || "pad64"("name"))_[0..50], $
which never appears with the name itself. The circuit also derives the owner's `pk_prf` and `owner_root` from the spending secret (the same two-branch root as a shielded note, Chapter 2), a single-use fee nullifier $"TS256"("DRGNAME/FEENF/v1" || "sk_spend" || "directory_scope" || "name_key"_[..32] || "fee_nonce" || "action_kind")$, and an action digest that binds the encrypted record, the new owner root, the fee nullifier, the lease era, and the action kind (`Register = 0`, `Update = 1`). For a registration the new owner must equal the authenticated owner, so nobody can register a name directly into someone else's custody.

=== Records, namespaces, and uniqueness

A global handle uses an encryption key derived from the name, $K_"enc" = "TS256"("DRGNAME/AEAD/v1" || "le8"(L) || "pad64"("name"))$, with a 24-byte nonce and a 32-byte tag, and every plaintext is padded to exactly `2,048 B`. The largest record holds an 8-byte header, a `1,568 B` `ML-KEM-1024` encapsulation key, two 32-byte fields (`pk_prf` and `owner_cap_commit`), two 8-byte counters (the lease era and a record sequence number), a flag, a length, the `81 B` of a Solana² ledger's addresses, and a `276 B` two-MAC reply envelope, `2,016 B` in total. A compile-time assertion keeps it below `2,048`. Since every record has the same length, a mirror cannot tell a record with a one-MAC envelope (`180 B`) from one with a two-MAC envelope.

Four namespaces share the directory, each with its own key derivation. A `GlobalHandle` uses the plain `name_key`. A `WebAttested` name is a domain (4 to 253 bytes, labels of 1 to 63 bytes) proved through a `pqtlsn` attestation, keyed under `"DRGNAME/WEB-ATTESTED-KEY/v1"`. A `ScopedPublic` name is keyed under the owner's root and sealed to a reader's `ML-KEM-1024` key. A `ScopedSecret` name mixes a non-zero 32-byte secret salt into its key. The difference matters for enumeration. A global key is a hash of the name alone, so anyone can hash a dictionary of likely names and test which keys exist. Only `ScopedSecret` keys resist that offline dictionary attack, and the non-enumerability theorem below is stated for that namespace only.

The `SortedGapTree` represents the directory as a sorted list of keys whose Merkle leaves are the gaps between consecutive keys. On registration the directory checks that the key lies between the endpoints of an existing gap, $"lo" < "name_key" < "hi"$, and splits it in two. A duplicate key has no gap to fall into (`zero_reveal_name_syntax_and_gap_uniqueness_sound`). Two registrations can both start from the same gap. Ordering determines which runs first. Once the first split is accepted, the other registration needs a fresh check. The Rust directory also has a *forced box* of at most `4,096` pending items. Anyone may enqueue a registration there. In the Lean model `finalizeEpoch` refuses to close an epoch once a queued item has waited `forceWindow` slots. A head item that can be applied can be drained by anyone. Rust also takes a rejected item off the queue.

On the user's device, `PetnameBook` maps human-chosen petnames to `(owner_root, name_key)` pairs. Before pinning a petname it computes a confusable skeleton. The normalization rejects control, bidirectional-override, and zero-width characters, folds fullwidth forms, Cyrillic and Greek lookalikes, and digit lookalikes (`0` to `o`, `1` and `l` to `i`, `5` to `s`), and collapses `rn` to `m` and `vv` to `w`. A new petname whose skeleton, owner, or key collides with an existing one is refused, so `paypa1` cannot sit next to `paypal` in Alice's contacts.

=== A scoped name is a principal

An Authmesh principal is the commitment of a verifying key (`PrincipalGenesis::of_key`): a 50-byte TurboSHAKE256 digest under `"bushel.id.principal.v1"` of the key's own digest under `"bushel.id.principal.key.v1"`. Its 64-bit `PrincipalId` is the first eight bytes. A `ScopedSecret` or `ScopedPublic` record stores the first 32 bytes of that commitment for an ML-DSA-44 key in the field the code calls `owner_cap_commit`. A reader who has resolved the name therefore knows the principal's id with no key at all, and when someone presents a key, `ResolvedNameRecord::enroll` admits it to an `Mldsa44Keyring` only if its commitment starts with all 256 pinned bits. From then on the name is an ordinary principal. Alice can write a grant whose holder is the principal `bob` resolves to and tag its delegation link, and a verifier with both resolved pins, the presented keys and the host's clock and discharge state can check Bob's tagged call with `Verifier::authorize`, the same function a Bushel host calls. The billing key of a named invoice and the endorsing key of a named solver are such principals.

The directory itself cannot open a scoped record, so each scoped entry also publishes a *controller*, $"TS256"("DRGNAME/CONTROLLER/v1" || "directory_scope" || "name_key" || "pin")_[0..32]$. Mixing in the name key keeps two names of one owner from publishing the same value. A resolver refuses an entry whose controller its record does not pin. A scoped record is replaced through `update_scoped`, which enrolls the presented keys, takes as owner the one whose pin matches the controller, and runs the Authmesh verifier on the update. The name is the object `(NAMING_BUSHEL, name_key)`, all 50 bytes of the key and the directory scope is the verifier's deployment, so a tag made for one directory is not a tag in another. Replacing the record needs operation `NAME_UPDATE` done for the controller. Changing the controller, which is how a key is rotated or a name handed over, needs `NAME_ROTATE`. The owner acting alone presents an empty chain. A delegate presents the owner's link, and also needs the name's opening secret to seal the new record. The record sequence must be the current one, so a presentation is good once. After a rotation, links from the old key no longer reach the name, and a grant issued to the old key is not the new principal's.

The other namespaces name no principal. A global handle's `owner_cap_commit` is the guardian policy root inside its `owner_root`, and its registration and every update are authorized by the zero-knowledge proof of the owner's spending secret against the pinned circuit. A web-attested domain needs its `pqtlsn` attestation. For a graduated gate the directory takes an escrow event its caller has already verified. No grant governs who may resolve a name: a reader with the label and salt can open a `ScopedSecret` record. What the mirror learns depends on the lookup. A graduated gate's record is readable by whoever knows the gate's condition: its directory key and record key come from the condition, not from the public `gate_id` that the seats sign. Scoped registration is first come. A valid initial record, a free key and a fresh fee nullifier suffice. What the reader still trusts is its own: the `DirectoryRoot` it resolves against, the era it passes as the clock for leases and grant expiry, and its `PetnameBook`, whose minimum sequence and epoch make it refuse a name resolved at a root older than one it has already seen.

#spec-card(
  "One-step zero-reveal ObliviousNaming",
  tag: "oblivious_name_v1.slbc · DRGNAME/*",
  purpose: [Check a canonical handle and authenticate its registration or update while keeping the padded name and spending secret private.],
  inputs: [The prover supplies a padded 64-byte name, its length, `sk_spend`, guardian root and fee nonce. The directory takes the proof, statement, expected sequence and sealed record (`2,048 B` ciphertext, 24-byte nonce and 32-byte tag).],
  outputs: [Public `name_key` (`50 B`), current and proposed owner roots, directory scope, fee nullifier, record digest, lease era, action kind and action digest. The directory verifies the action and updates its root.],
  law: [`swarByte_equiv_all256`, `obliviousNameCircuit_shape`, `zero_reveal_name_syntax_and_gap_uniqueness_sound` (given the directory invariant, duplicates fail, an overdue item blocks finalization and an applicable head drains), `addPetname_preserves_all_three_unique`.],
  refusals: [Character outside `[a-z0-9-]`, leading or trailing hyphen, $L < 3$ or $L > 63$, non-zero padding, duplicate key, replayed fee nullifier, registration into another owner's root, confusable petname.],
  proof: [Dreggference/ObliviousNaming.lean · oblivious-naming/src/lib.rs],
)

== Looking a name up without saying which

Compare three ways to fetch a record from a mirror. Asking for the key tells the mirror the key. Downloading the entire directory hides the query but costs bandwidth proportional to the directory. A single private-information-retrieval (PIR) query for the right bucket hides the key, but the client's *next* action can reveal the answer. A client that found a record goes on to fetch it, and a client that found nothing stops.

For an in-process lookup `EpochPirMirror` splits the 400-bit key space into $2^b$ prefix buckets and looks up in two phases. In phase 1 the client requests the bucket selected by the top $b$ bits of `name_key` through `EpochPIR`, checks the reply with a three-probe `BsgsSubringSketch` before decrypting it, and verifies the bucket's `SortedGapTree` opening against `DirectoryRoot`. The opening is either an inclusion proof (`lo = name_key`, at some `slot_idx`) or a non-existence proof (`lo < name_key < hi`). After either valid opening the client makes a second PIR query against the record table, using `slot_idx` on a hit, dummy slot `0` on a miss. Hit and miss have the same traffic. A bad first reply can stop this client early.

The Lean result `pir_lookup_gap_verifies_existence_and_nonexistence` assumes the directory invariant and a tree large enough to hold the gaps. A verified opening gives the right answer or exhibits a hash collision on the blocks in question. Authenticate the root separately. With a one-time pad for the query's mask, `one_time_pad_query_pRHL` uses a modular-shift bijection to equate the distributions seen by the mirror. The query that ships has RLWE samples for the pad, and its privacy rests on that they look uniform. The scoped-secret result `directory_zone_non_enumerable_pRHL` models a uniform salt and a one-time pad on the record. These theorems concern the model's observations. A browser that passes the name to a remote PIR client has already shown that client the name.

=== Names on a Solana² ledger

For every name, the Solana² ledger has one account from its genesis on. Its commitment is of the directory, the studio and the pinned circuits. The account is under a key that takes proofs alone. A registration or a change is a leg of the batch, and the proof of the batch checks a proof of the edit: the owner signed the record, the name was free or was the owner's, and the root after it is the root with this record put in. A batch that changes the directory ends in one more leg, which moves its slot. So Solana settles no batch whose directory is another, and the committee is not asked for its word on it. A wallet checks the account under a certified batch header and opens its commitment.

A sender can also put a registration through the vault's queue on Solana. The manifest goes first, then the parts it commits to. The batch that takes the last part runs the operation before its own requests, by the same proof, and publishes the outcome (`Book::ordered`). An incomplete upload can expire. Its time is counted in queue entries.

A record there can hold the account that the name pays, its address on Solana, and its shielded payment address under `/pay`. Whoever pays the name makes a private note to that address, and the payment is the payee's when its batch settles. The payee finds it among the notes that their wallet reads.

In the two-phase network reader the three-probe sketch is no help. Whoever compiled the tables knows it, and that is the mirror. `oblivious_naming::remote::Reader` therefore decrypts a reply as it comes and believes only the Merkle opening in it. A mirror that could see a reader fail would learn something of the reader's key, so the second query follows whatever came of the first, and a key that has met a bad reply is not used again. One thing remains. A mirror may give wrong rows for a few names only and watch who comes back, which tells it that the name was one of those. A reader who gets a bad row asks that mirror nothing more in private and takes the whole directory. The parameters are those of `Standard128`. A reader uploads an evaluation key of about `3.2 MB` and fetches the public masks. By default the node recommends taking the whole directory while its entries cost less than that estimated first lookup. The threshold can be configured. It depends on the directory's size, never on the name.

=== Following a name to a wallet

In the browser Lab at revision `9bcd1715a` the name and mode went to the daemon, which ran both client and mirror. That wallet's *Review and pin* checked a receiving descriptor against a local alias until lock or reload. A changed descriptor stopped a pinned send. Compare the owner fingerprint over an independent channel. #link(<ch-browser>)[Chapter 19] follows the wallet.

The naming library's `UnifiedAddressResolver` checks a verified hit against any existing pin before sealing a direct envelope. An eligible web domain can select a committee slot assigned to its DNS-origin gate after a verified gap. A timeout supplies no gap proof. Offline operation needs its own accumulator and delivery context.

For a known contact, use the stricter `named_recipient` path. Supply the exact petname, authenticated directory scope, discovery key ID, guardian root and trusted era. A missing entry, expired lease or unconfirmed owner change stops delivery. Store the updated `PetnameBook` privately after advancing the minimum sequence and epoch. Keep its latest digest and the delivery key pins independently. Restoring an old book together with its old digest loses the evidence of a newer binding.

== Calibrating post-quantum security

The workshop uses `lwe_estimator.rs` to estimate the cost of a particular lattice attack. It models the primal attack in the ADPS16 "core-SVP" style. An LWE instance is embedded into a lattice that contains an unusually short vector, the secret and error, and the attack succeeds once BKZ with block size $beta$ is strong enough to expose that vector. The cost of one call to a $beta$-dimensional SVP oracle is taken as $2^(0.265 beta)$ for a quantum adversary. A parameter set meets the `Standard128` tier if the smallest $beta$ at which the attack succeeds satisfies $0.265 beta >= 128$, that is $beta >= 484$. The `Everyday80` tier needs $beta >= 302$. Callers add margin, requiring $beta >= 490$ for `Standard128`. The estimator is calibrated against published sets. It places Kyber-512 at $beta$ between 395 and 415 (within `Everyday80`), and Kyber-768 between 620 and 680.

#counterexample-box(
  "A 61-bit modulus with dimension 560 and small noise",
  [The estimator's test suite includes a parameter set with dimension 560, the NTT-friendly prime $p_(61) = 2^(61) - 2^(54) + 1$, and secrets and errors drawn with $eta = 2$ (standard deviation about $sqrt(2)$). It looks generous—a 61-bit modulus—and it fails both tiers, with the attack succeeding at $beta < 30$. The reason is the ratio of modulus to noise. The primal attack wins when the hidden vector, of length about $sigma sqrt(d)$, is shorter than what BKZ-$beta$ finds in a lattice whose volume grows like $q^(m slash d)$. With $q approx 2^(61)$ and $sigma approx 1.4$, the hidden vector is extraordinarily short relative to that volume, and even a weak reduction exposes it. A large modulus calls for a large dimension. The `Standard128` profile of `SecGatedRelease` uses $k = 43$ columns of the 70-coefficient ring $"Ring"_(71)$, 3,010 dimensions, with $eta = 4$, and checks for at least $beta = 490$. Its profile comment quotes $beta = 500$, or $0.265 dot 500 = 132.5$ bits in this model.],
  src: "dsig-dark-coord/src/lwe_estimator.rs · dsig-dark-coord/src/sec_gated_release.rs",
)

Direct delivery uses `ML-KEM-1024`. The shared-matrix role scheme uses its components in a different construction. Gate slots use the two key sizes distinguished below. `SecGatedRelease` and the offline scheme run over $"Ring"_(71) = FF_(p_(61))[X] slash (Phi_(71)(X))$. Since $p_(61)$ has multiplicative order 70 modulo 71, the cyclotomic polynomial $Phi_(71)$ stays irreducible and the ring is the field $FF_(p_(61)^(70))$ (#link(<appC-cyclotomics>)[Appendix C.1]), a fact the Cuckoo construction below relies on.

== Four ways to deliver a secret

Choose the envelope separately from the namespace (@fig-authmesh-4regimes). A verified public key suffices for direct delivery. Several roles may need a copy. A sender with no recipient key may rely on a committee to release a secret under a condition. An offline sender can use an authenticated accumulator. The committee route adds two practical questions. Who generated the escrow secret, and who actually operates the seats?

#block(breakable: false, manual-table(
  (66pt, 104pt, 92pt, 74pt, 1fr),
  [*Regime*], [*Recipient*], [*Setup*], [*Size*], [*Mechanism*],
  [`DRGDISC2`], [Registered, sender online], [None beyond the directory], [`2,126 B` for one bucket], [`ML-KEM-1024` envelope with a 2-byte ephemeral discovery hint and a `512 B` padded body.],
  [`DRGRABE1`], [1 to 12 roles of one owner], [None, zero rounds], [`2,158` to `3,940 B` for one bucket], [One shared `ML-KEM-1024` matrix and `1,408 B` vector $U$, `162 B` per role, `32 B` key-committing SIV tag.],
  [Gate slot], [Unregistered handle, or a policy], [$(t, N)$ seats with committed keys], [`1,120 B` per seat plus framing and body], [`ML-KEM-768` key per seat and slot, secret-shared payload key, seeds released to the claimant's one-time keys.],
  [`DRGBLE1`], [Registered, sender air-gapped], [Transparent Cuckoo registry], [`96 B` anchor], [Depth-12 ternary 3-choice Cuckoo Module-BLE over $"Ring"_(71)$ with a ciphertext commitment.],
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
      *Gate slot*\
      #text(size: 7.1pt)[unregistered handle or policy\ $(t, N)$ sealed releases,\ one slot per gate]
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
      #text(size: 7.1pt)[PIR lookup, then\ `ML-KEM-1024` envelope,\ one bucket, 2,126 B]
    ],
    node((1.15, 2), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGRABE1`*\
      #text(size: 7.1pt)[1–12 roles, shared $U$,\ at most 3,940 B, 0 rounds]
    ],
    node((2.3, 2), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 130pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGBLE1`*\
      #text(size: 7.1pt)[air-gapped, no PIR\ ternary Cuckoo tree,\ 96 B anchor]
    ],
    edge((0, 1), (0, 2), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: left, label: text(size: 6.9pt, fill: rgb("#2f6b3c"))[after\ graduation]),
    edge((2, 1), (0, 2), "->", label-side: right, label-pos: 0.30, label: text(size: 6.8pt)[online]),
    edge((2, 1), (1.15, 2), "->", label-side: left, label-pos: 0.55, label: text(size: 6.8pt)[roles]),
    edge((2, 1), (2.3, 2), "->", label-side: right, label: text(size: 6.8pt)[air-gapped]),
  ),
  caption: [Choosing a key-distribution regime. At revision `9bcd1715a` the old daemon could register a gate on a successful sweep and use `DRGDISC2` for the next payment.],
) <fig-authmesh-4regimes>

=== Direct delivery with DRGDISC2

The simplest case is a registered recipient and an online sender. The sender resolves the recipient's `ML-KEM-1024` key with the two-phase lookup and seals the note into a `DRGDISC2` envelope (@fig-disc2). The body, including a two-byte inner length, is padded to a multiple of `512 B`, up to `4,096 B`. The first bucket covers a standard `151 B` note memo, a `247 B` PayWord memo, and `ShieldedCoReceipt` memos. Their lengths on the wire are identical.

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
  caption: [The `2,126 B` single-bucket `DRGDISC2` envelope (display widths not to scale). The 2-byte hint is recomputed per envelope from the recipient's directory identifier and the fresh KEM ciphertext.],
) <fig-disc2>

A recipient must find their envelopes among everyone's. Trial-decapsulating every envelope costs an `ML-KEM-1024` decapsulation each. A static recipient tag in the clear would make scanning cheap and also link every envelope to its recipient. The sender derives a fresh hint for each ciphertext using
$ "hint" = "TS256"("DRGPOOL5/DISCOVER-HINT/v2" || "dir_id" || "kem_ct")_[0..2]. $
The recipient recomputes the hint for each ciphertext. Two hints can coincide. The recipient decapsulates only envelopes whose hint matches, skipping an expected $1 - 2^(-16) approx 99.9985%$ of the rest under a uniform hint model. The hint is not free of leakage. An observer who already suspects a particular recipient and knows their public `dir_id` can test envelopes against that candidate, with false positives at the $2^(-16)$ rate. The code recommends decoy traffic when hiding *who might be a recipient* matters.

=== Several readers with DRGRABE1

An owner who controls several roles—a treasury, an auditor, and a signer, say, or several keys of one `PrefixRadixUmem` subtree—should not need separate envelopes per role. `DRGRABE1` encrypts to up to twelve role keys at once with no online round. All slots share one deterministic `ML-KEM-1024` matrix $A$ and one `1,408 B` ciphertext vector $U$. Each role adds only its `160 B` compressed value $v$ and a 2-byte hint. Together with a `44 B` fixed header and a 32-byte key-committing SIV tag (domain `"DRG/RABE/SIV/v1"`), the base is `1,484 B` and each slot adds `162 B`. With a `512 B` padded body, Lean gives exact wire sizes of `2,158`, `2,644`, `3,292`, and `3,940 B` for 1, 4, 8, and 12 roles (`rabe1_wire_bytes_exact_and_le_4096`). A thirteenth slot would exceed the `4,096 B` packet ceiling and is refused. The roles check the same SIV tag over the envelope. The design relies on key commitment for agreement on the plaintext.

=== Conditional release through a committee slot <sec-gate-slot>

A conventional identity-based scheme lets Alice encrypt to a string and trusts a master key generator to release the decryption key. A gate slot (`gate_slot.rs`, over `pqtr-sched`) needs no master key. For every epoch each of $N$ seats commits one `ML-KEM-768` key per slot under one root. A slot is assigned to one `GateCondition`, which can refer to a GitHub handle, a DNS origin, an email or an Authmesh policy, and every seat signs the assignment. Alice checks all $N$ assignments and key openings, then seals her payload so that any $t$ of the seats' slot seeds open it. For GitHub or DNS a seat checks the `pqtlsn` receipt against pinned seats and trust anchors, then checks the login or the published key root. For email it checks the pinned attestor's signature. For an Authmesh policy, each seat verifies a presented grant (#link(<sec-mesh-release>)[below]).

Four points shape the construction.

The first is that a slot serves one gate. A slot's seeds open every ciphertext sealed to that slot. If two gates shared one, whoever met either would read both. A seat therefore assigns a slot once and releases it only for that gate, and a sender requires every seat's assignment, not $t$ of them. The assignment has to exist before Alice seals, so she cannot address an arbitrary string with no prior step: that would need an identity-based scheme.

The second is a share thief. Releases travel through relays. If they travelled in the clear, any relay could combine them and take the payment. Each seat instead seals its release to a one-time `ML-KEM-1024` key that the claimant derived for that seat from their passkey and a fresh claim nonce using a per-seat 64-byte seed under `"DRG/WIBE/EPH/v1"`, committed together as `eph_root`. The receipt or the claimant's tag names `eph_root`.

The third is a lying seat. A release is checked against the seat's public commitment, so nothing is decoded from noise and a seat has no proof to give. When a signed release does not open or does not match, the claimant shows that seat's 64-byte KEM seed. Anyone can then open the seat's message and repeat the check (`judge_release`). An unsigned message convicts nobody. A seat that stays silent leaves no evidence.

The fourth is the difference from `SecGatedRelease`, which publishes one key per condition. That key opens every payload under the condition for everyone. It suits an announcement that becomes public when a theorem is proved or an epoch ends, and never a bearer secret such as an escrow opening.

As in any threshold escrow, $t$ colluding seats open what was sealed to them. A host can save assignments, answered claims and consumed discharges with `GateSeat::state_bytes` and must restore them on restart. The slot protocol as a whole has no Lean theorem here. The tests are `gate_slot::tests` and `mesh_release.rs`.

#figure(
  kind: image,
  supplement: [Figure],
  sequence-ladder(
    (
      ("Alice", "sender", rgb("#eef4fa")),
      ("Committee", "(2, 3) seats", rgb("#f6f2fa")),
      ("Bob", "new passkey", rgb("#f3f7ee")),
    ),
    (
      ("msg", 1, 0, "1. slot keys + assignments", "signed by all three seats"),
      ("msg", 0, 2, "2. sealed payload", "any two seats open it"),
      ("note", 2, "PRF -> keys, eph_root\nreceipt names eph_root"),
      ("msg", 2, 1, "3. claim", "receipt + eph_root"),
      ("msg", 1, 2, "4. two sealed releases", "each to its own one-time key"),
    ),
    col-spacing: 3.9,
    row-step: 0.92,
  ),
  caption: [A payment to a name that is not registered yet. Bob checks each release against the seat's commitment and opens the payload with two.],
) <fig-gate-slot-claim>

=== Reading an encrypted grant and exercising it <sec-mesh-release>

Suppose the payload is a grant to settle up to 500 units on tab `(71, 42)` through era 50. Alice wants an auditor to read it. She wants only the payee to settle. The SDK test `mesh_release.rs` seals the payer's instruction, a settle call for tick 350 without its authority or the caller's signature. The payee holds the payer's tagged delegation link separately: a `2,420 B` ML-DSA-44 tag beside the call would not fit the `4,096 B` envelope.

The auditor opens a `DRGRABE1` role slot. The payee obtains the fallback secret through seats 0 and 2 of a three-seat committee. Both recover exactly the same bytes. The role policy ID binds the root, canonical region, operation mask and expiry. The gate pins the commitment of the payer's ML-DSA-44 key, the host's deployment id, the tab as its scope, the settle operation and a last era. The payee claims with the payer's tagged link and tags a message that names the gate, the slot and the root of its one-time seat keys, so a claim made for one slot or one key root is not a claim for another. Each seat checks the claim with `Verifier::authorize` of `dregg-authmesh` at the seat's own era, decides it with `PolicyGate::admits`, and consumes the one-shot discharges the claim uses once per seat. These are the compiled decisions of `PanZk.Authmesh.Decision`.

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

This test uses ML-DSA-44 keys, a test floor and an explicit link. A gate must require at least one operation. With an empty mask the decision is independent of the root (`satisfiedBy_root_irrelevant`), so `GateCondition::validate` refuses it through the compiled `gateRequiresOps64`. At revision `9bcd1715a` the old daemon's `auth_grant_b64` test transported example bytes.

A claimant can also show no chain at all. In `a_folded_claim_releases_through_two_seats_without_showing_its_chain` the payer's root capability reaches the payee through an intermediate holder, and every grant is admitted to the capability registry on its grantor's signature. The payee sends a `CapPresentation` (`QCAPPRS1`) with one proof over the message the payee tags. Given a satisfying trace, `capFold_registry_sound` gives a registry path exception (`RegPathEscape`) or a chain. With the registry openings binding, the payer's root reaches a leaf the payee holds through registered, unrevoked, attenuating grants. Each seat checks the presentation with its own `ZkCapFoldAuthenticator`, which holds the payer's key at the index the key names, the payer's root capability and the registry root the seat currently accepts. The gate asks that authenticator which key stands at its root index (`CallAuthenticator::key_commit`), so the pin is the same as for a chain. The seats learn the payer, the payee and the leaf's budget, operations and expiry. The fixed-depth presentation omits the intermediate holder and the actual hop count.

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

Two seats release, a third request at seat 0 is a duplicate query, and the two shares open the payload. Because the folded grant carries no caveats, the folded path has no one-shot discharge to consume. #link(<ch-custody>)[Chapter 12] follows a host call made the same way. In every case the recipient can keep a copy after the owner rotates keys. A rotated key changes future delivery. The object decides which future actions are valid.

=== Offline senders with DRGBLE1

The last case is a registered recipient and an offline signer who cannot run PIR. Registration-based encryption (#link(<appC-rbe-ble>)[Appendix C.4]) fits. Users register ordinary Module-LWE public keys $"pk"_"id" = B s_"id" + e_"pk" mod p_(61)$ with a transparent curator, who folds them into an accumulator. Given the public parameters, the sender needs just the seed and root, `(crs_seed, root_y)`, and can encrypt to any registered identity.

At its maximum depth `DRGBLE1` organizes the registry as a depth-12 ternary tree ($3^(12) = 531 thin 441$ slots) filled by 3-choice Cuckoo hashing. Each identity has three candidate slots $h_0, h_1, h_2$. An insertion that finds all three full evicts an occupant to one of its other candidates, up to `512` kicks, and a failed insertion rolls back completely. The code comments suggest over 90% load. The test fills 215 of $3^5$ slots, about 88.5%. In a separate calculation for a full 256-bit address space, arity 3 minimizes the cost of a path at `486` column blocks, against `512` for a binary tree and `8,192` for a 256-ary Verkle-style tree (`ble_arity_cost_minimized_at_ternary`). Internal levels compress through an approximate gadget that drops 36 low bits, $G_"int" = 2^(36) I_kappa$, and every leaf binds both a 384-bit identity tag and the public key as in @fig-ble1-cuckoo-tree with
$ y_"leaf" = A_"tag" G_"tag"^(-1)("tag") + A_"pk" G_"leaf"^(-1)("pk") mod p_(61). $
Since the sender does not know which of the three candidate slots holds the recipient, it encrypts along all three paths.

Consider a second user, `carol`, at one of Bob's candidate slots. The leaf binds her identity as well as her key. With exact tag decomposition and distinct tags modulo $q$, `gadget_diff_nonzero_of_tag_ne` gives a non-zero coordinate of the difference *before* multiplication by $A_"tag"$. The roommate lemma `ble_leaf_corrupted_roommate_hop` uses a scalar prime modulus and bounds on the errors. Rust works in the field $FF_(p_(61)^(70))$ and sets the low bit of the first tag word to `1` so that no tag is zero. Its isolation test tries the other occupants' keys.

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
      Distinct tags give distinct\
      decomposition vectors.
    ], rgb("#fcf6f6"), rgb("#8a2424"))
    leaf(5.40, 10.40, [Slot $h_1$: Bob's key], [
      $y_"leaf" = A_"tag" G^(-1)("tag"_"bob")$\
      $+ A_"pk" G^(-1)("pk"_"bob")$\
      Bob decrypts this copy.
    ], rgb("#f3faf4"), rgb("#2f6b3c"))
    leaf(10.70, 15.70, [Slot $h_2$: other occupant], [
      Empty or unrelated slot\
      the sender encrypts on all 3 paths\
      and computes a 96 B anchor.
    ], rgb("#f5f8fc"), rgb("#1f4e78"))
    content((7.9, 0.25), text(size: 7.3pt, style: "italic", fill: luma(65))[
      3-choice Cuckoo, 512 kicks with rollback · ciphertext Merkle root · hiding path proofs
    ])
  }),
  caption: [`DRGBLE1` depth-12 ternary 3-choice Cuckoo tree. The sender encrypts along all three of Bob's candidate paths. The leaf binds the occupant's tag even where two people's candidate paths coincide.],
) <fig-ble1-cuckoo-tree>

The Lean bound `cuckoo_ble_ind_cpa_security_bound` takes $3 L + 5$ games per challenge message. It assumes the bounds for $3 L$ internal hops, one public-key hop and three leaf hops, and zero distinguishing advantage between the terminal games. It adds the bounds for both messages. `ble_level_hop_reduces_to_mlwe_and_smudge` treats one internal hop under commitment, gadget and error hypotheses. `ble_internal_telescoping_sum` is the algebra of decryption along a valid path. For depths 6, 8, 10 and 12, `shipped_ring71_cuckoo_ble_noise_lt_p61_div_32` checks that three times the model's noise bound at `16384` is below $p_(61) slash 32 - 1$.

An air-gapped ciphertext along three depth-12 paths is large. `DaIntermediatedBleEscrow::prove` returns the ciphertext, a `96 B` `OnChainBleAnchor` and a receipt. The anchor pairs a 48-byte note-key commitment with a 48-byte Merkle root of the ciphertext chunks. The receipt has one hiding `Phi71LnpLiteZk` proof per path, tying all three encryptions to the committed key. Posting the anchor and making the ciphertext available are left to the caller. The verifier needs the ciphertext itself.

#spec-card(
  "Committee slots and air-gapped Module-BLE (DRGBLE1)",
  tag: "gate slot / DRGBLE1 · 96 B anchor",
  purpose: [Encrypt to unregistered handles, policies, or registered users reached by an air-gapped sender, under a threshold or accumulator policy.],
  inputs: [A slot takes a gate condition, every seat's assignment and key opening, and a claimant receipt with `eph_root`. The escrow prover takes the public context, directory root, recipient identity, note key, blinding and encryption seed.],
  outputs: [A slot yields sealed releases and the payload. `DRGBLE1` yields a three-path ciphertext with `96 B` anchor.],
  law: [`cuckoo_ble_ind_cpa_security_bound`, `ble_arity_cost_minimized_at_ternary`.],
  refusals: [Slot assigned to another gate, release that misses its commitment (convicted via the one-time seed), graduation to a different owner or replay of its nullifier, exhaustion of 512 Cuckoo kicks (no change), mismatched ciphertext root.],
  proof: [Dsig/Crypto/{SecGatedRelease,CuckooModuleBleRbe}.lean · dsig-dark-coord/src/{gate_slot,sec_gated_release,cuckoo_module_ble}.rs · oblivious-naming/src/attested.rs],
)
