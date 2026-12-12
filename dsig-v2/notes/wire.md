# The wire format for proofs that are verified inside proofs

2026-12-12, lane `lane-wire`. A design with its measurements, for one switch of the binary proof
system's wire format. Code at `1f60faf5`. No protocol code, Lean statement or shipped constant was
changed: the measurements were taken on a copy of that commit on hbox with
`dsig-v2/notes/wire/apply_patch.py` applied (an event log of the transcript and of the Merkle
openings; operation counts are deterministic, no timing was taken).

Tags: **[M]** measured (machine and command in section 8), **[C]** counted from code or computed
from a measured trace by `wire/wire_count.py`, **[E]** estimated (the assumption is stated).

The decisions this note works under are ember's (2026-12-12) and are not reopened here: a leaner
transcript switched once; a Merkle-opening format for recursion in the same switch; 48-byte Merkle
digests; no out-of-domain sample; a program bound by a digest of its description.

## 0. The design, and the three counts

**The format in ten lines.**

1. The transcript is a duplex over `Keccak-p[1600, 12]` at capacity 512, in 64-bit words: a call
   xors at most 16 message words into state words `0..k`, the pad byte into word `k` and `0x80`
   into the top byte of word 16, permutes, and exposes the 17 rate words. Every call is one
   TurboSHAKE256 block, so every challenge block is `TurboSHAKE256(M, 0x30)` of a byte string
   `M` that encodes all earlier calls.
2. No labels and no lengths. What comes next, and how long it is, is a function of what was
   absorbed before; the header fixes the rest: a format word, the application's context, the
   opening's descriptor, the layout, then the program digest (6 words), the public values and the
   commitment root (6 words).
3. Units: a `GF(2^64)` element is one word, a `GF(2^320)` element five, a digest six, a count one.
4. A prover message is absorbed once, where it is sent. What the verifier computes (a claim's
   point from challenges, a shape from the layout) is not absorbed. The claim batch absorbs its
   claims' values, not their points; an opening inside a proof does not bind the root, the
   parameters and the claim a second time.
5. A challenge is 5 drawn words (one for `GF(2^64)`); a draw after an absorb costs the call that
   closes the block, and 17 words come out of each call.
6. Grinding: the nonce is one absorbed word; the first drawn word is the grinding word, the query
   indices are the low bits of the words after it.
7. A Merkle node is one call-shaped block: left child in words `0..6`, right in `6..12`, the node
   byte in word 12. Digests are 48 bytes, six words.
8. One commitment, two encodings of its opening, named in the descriptor. Ordinary proofs keep
   the merged opening (sorted, deduplicated queries, shared siblings). Recursion-bound proofs use
   canopy paths: per sampled query, with no sorting and no deduplication, its fibers and a path
   up to depth `c = ceil(log2 queries)`; the `2^c` nodes at that depth are sent once per tree and
   hashed to the root.
9. Proof bytes are words: `u64` counts, no optional trailer. A recursion-bound proof has one
   length per plan row.
10. The accounting changes in one constant (digest bits 400 to 384); no row moves.

**Before and after** (Keccak-p[1600,12] permutations of the transparent verifier; before [M],
after [C] from the same event traces):

| | `tree 13` (2^27 bits) | `merkle 4096` (2^26, 2^25 committed) | `vp_c22`'s proof (2^28) |
|---|---|---|---|
| whole verifier, today | 5,477 | 6,027 | 50,079 |
| transcript, today | 1,373 | 3,737 | 26,332 |
| transcript, after | 629 | 1,746 | 20,454; 5,495 once the statement is a digest [E] |
| per sum-check round (turns of at most 20 words: 246 / 801 / 2,461 of them) | 3.17 to 1.09 | 3.11 to 1.04 | 3.11 to 1.04 |
| per claim of the batch (13 / 19 / 120 claims) | 9.1 to 0.31 | 8.7 to 0.31 | 9.2 to 0.31 |
| per Merkle node | 1 to 1 (100 bytes at offsets 0 and 50, to twelve words) | same | same |
| per query, merged opening (leaves and nodes) | 34.7 to 34.7 | 25.4 to 25.4 | 38.1 to 38.1 |
| per query, canopy paths (recursion-bound) | 37.3 | 26.9 | 40.3 |
| per query, independent full paths | 55.0 | 38.0 | 58.0 |
| whole verifier, after, merged | 4,733 | 4,036 | 44,201; 29,242 with the statement a digest [E] |

The last line keeps every permutation that is not the transcript's or the opening's as it is
(44, 32 and 19,326: digests of descriptions computed outside the transcript, lane-structure's
subject). For `vp_c22` what this format removes is the transcript's rounds and re-binding
(26,332 to 20,454); the other 15k of that line is the 1.9 MB statement, which becomes a digest in
lane-structure's change, not in this one.

**The 384-bit accounting** [M, exact arithmetic of `accounting.rs`]: all 104 transparent rows
meet their targets with 384-bit digests and stay tight (one query fewer misses); the tightest is
the `2^26` classical row at 128.032750 bits, the same to six decimals as at 400. The 123
`Standard128` ZK-BaseFold rows and ZK-Ligero's count (307) are unchanged. No row misses.

## 0a. Decisions (ember, 2026-12-12)

Taken on this note, and binding on whoever makes the switch:

* **The core is approved**: the word duplex of section 2 and the two encodings of the Merkle
  opening of section 3 (merged for ordinary proofs, canopy paths for proofs a program verifies).
* **48-byte digests for the binary proof system only**, as section 4.1 scopes them. Application
  digests (`Digest50`) and the prime-field systems stay at 50 bytes "to avoid the churn right
  now": moving them is a separate migration, not decided and not part of this switch.
* **Both modes on the coset** (section 5): the offset domain is the one domain, for transparent
  and hiding proofs.
* **Sheetpan is re-laid in the switch** (section 6, row 12), not left red and not retired. It
  keeps both node shapes: 48 bytes for the opening it verifies, 50 for its nullifier tree and key.
* No out-of-domain sample (`explore-pcs.md` section 11), as before.

Chosen by the coordinator, open to ember: 16 data words a block (2.1); the claim batch absorbs
its claims' values (2.3); the shipped plan rows are carried unchanged unless the 48-byte run of
section 4.4 shows the rule would choose differently, in which case the rows that differ come back
to her. The duplex's pad byte is `0x30` (`DOMAIN_DUPLEX`); `0x2F` is `DOMAIN_SEM_BOOK`.

## 1. What today's format costs

`dsig_field::Transcript` (`crates/dsig-field/src/transcript.rs`) absorbs every message as
`len(label) | label | len(data) | data` into a byte sponge and draws a challenge by padding and
permuting a copy of the sponge, then absorbing `"squeeze"` and the 136 output bytes back. Traced
on three real verifications (section 8):

* **A round is 3.1 to 3.2 permutations** [M]. A round message of 3 field elements is 120 bytes
  of data and 40 bytes of label and lengths: more than one block. The draw is 1 permutation on
  the copy and 143 bytes absorbed back: 2 or 3 in all. Of 2,730 turns (absorbs up to a draw, then
  the draws) in `vp_c22`'s proof, 2,461 absorb at most 20 words: 7,658 permutations.
* **Data is not at word offsets.** Labels have odd lengths, so every message starts at a
  different residue mod 8, and a 50-byte digest ends on one. The in-circuit transcript lane is
  911 words a permutation for that reason (`structure.md` 1.4) and the verifier program reads its
  proof at "byte offsets and the residues mod 8 those offsets take" (`SemVmQueryPhase.lean`).
* **Messages are bound twice.** The claim batch absorbs every claim's point and value
  (`claim_batch.rs` `bind_claims`): 1,120 bytes a claim at `2^27`, 9.1 permutations a claim, 1,102
  permutations for `vp_c22`'s 120 claims [M]. The points are the challenges of the checks that
  produced the claims and the values were absorbed when they were sent. The opening then binds
  the parameters, the root, the claim count, the point and the value again
  (`pcs.rs` `bind_pcs_statement`), all of which the slab bound (`dsig-spine/pcs-params`,
  `dsig-spine/root`) or the batch produced.
* **The statement is the program.** `vp_c22` absorbs 1,914,844 bytes of statement: 14,109
  permutations, and 19,326 more outside the transcript hash descriptions again [M]. That is
  decision 5 and lane-structure's change; this note only says where the digest goes (2.3).
* **The opening's Merkle part is two thirds of an ordinary proof's verifier and is already
  minimal in permutations**: `tree 13` is 1,164 leaf and 2,896 node permutations of 5,477 [M].
  A leaf is hashed as words at the full rate already (`hash_field_leaf`). The format's subject
  there is the join, not the count (section 3).

| part of `vp_c22`'s verifier | turns | of them at most 20 words | today | after |
|---|---|---|---|---|
| bind (context, layout, parameters, statement, root) | 1 | 0 | 14,109 | 14,985; 26 with a digest [E] |
| entry | 23 | 23 | 86 | 30 |
| regions | 275 | 274 | 878 | 293 |
| field rows | 294 | 293 | 1,727 | 957 |
| arena link | 597 | 396 | 2,137 | 1,049 |
| exec and wide exec links | 599 | 568 | 2,355 | 1,022 |
| adjacent link | 409 | 395 | 1,517 | 691 |
| permutations in place | 468 | 453 | 1,882 | 968 |
| wiring, and the batch's binding of 120 claims | 12 | 11 | 1,135 | 49 |
| claim batch rounds, the opening's lanes | 29 | 28 | 115 | 49 |
| opening (rounds, roots, final polynomial, grinding, queries) | 23 | 20 | 391 | 361 |
| **transcript** | 2,730 | 2,461 | **26,332** | **20,454; 5,495** |

[M for "today": the byte framing replayed on the trace, which reproduces the measured count
between events up to the other hashing done there; C for "after".] A turn is attributed to the
part in which it starts, so a part's first absorbs count for the part before it. What stays above
one permutation a turn after the switch is messages longer than 16 words: the final polynomial
(5,135 words, 321 permutations at `2^28`), the permutations' values (2,630 words twice), 168 turns
of 35 words, and one absorb of 65,448 bytes by a pointer link followed by 288 challenges drawn
at once (596 permutations). The last is a description of ports, not a prover message; it belongs
under the program digest.

## 2. The transcript

### 2.1 The duplex

State `S`: 25 words, zero at the start. Constants: `RATE = 17` words, `BLOCK = 16` data words,
pad byte `D = 0x30` (`keccak::DOMAIN_DUPLEX`; `0x2F` went to `DOMAIN_SEM_BOOK`; the byte-framed
transcript keeps `0x1C` for the systems that stay on it).

    call(sigma), sigma a list of k <= 16 words:
        S[i] ^= sigma[i] for i < k;  S[k] ^= D;  S[16] ^= 0x80 << 56
        S = Keccak-p[1600, 12](S)
        output S[0..17]

The transcript holds `S`, a mode, the pending words (at most 16) and a read position:

    absorb(w):  if squeezing: mode = absorbing, pending = [] (unread output is dropped)
                if |pending| = 16: call(pending), pending = []
                pending.push(w)
    draw():     if absorbing: Z = call(pending), pending = [], mode = squeezing, pos = 0
                else if pos = 17: Z = call([]), pos = 0
                return Z[pos++]

A turn of `W >= 1` absorbed words and `D >= 1` drawn words costs `ceil(W / 16) + ceil(D / 17) - 1`
permutations. A round message of up to 3 field elements with its challenge is one.

**Each call is a TurboSHAKE256 block** [C from the sponge's definition]. The block `call(sigma)`
permutes is `bytes(sigma) | D | 0.. | 0x80`, which is how TurboSHAKE256 pads a last block of
`8k <= 128` bytes with domain byte `D`, and a full 136-byte block absorbed by TurboSHAKE256 is
xored in and permuted the same way. So with `B_j` the padded block of call `j`, the output of
call `i` is the first 136 bytes of `TurboSHAKE256(B_0 | ... | B_(i-1) | bytes(sigma_i), 0x30)`.
This is the duplex construction of Bertoni, Daemen, Peeters and Van Assche ("Duplexing the
sponge", 2011) with TurboSHAKE's padding; its implementation can be tested against
`keccak::turboshake256` and its Lean model stated with `Dsig.Emit.TurboShake.turboShake256List`.

Why 16 data words and not 17: with one word of every block left to the padding, the block
sequence determines every call's words without knowing the protocol (the pad byte is the last
non-zero byte before byte 135, and `D != 0`). Using the 17th word for data would make where a
turn ends depend on the schedule as well. It would save 1 permutation in 17 on long absorbs
only (the final polynomial: 321 against 303 at `2^28`); rounds do not change.

### 2.2 Units

Everything absorbed is a list of words: a `GF(2^64)` element one word; a `GF(2^320)` element its
five limbs, `c0` first (`BinExt::to_bytes` read as words); a digest six words (48 bytes,
little-endian); a count, an index or a parameter one word. Byte strings occur only in the header
(the application's context, an external proof-of-work header): one word holding the byte length,
then the bytes padded with zeros to whole words.

In the traces the only absorbs that are not whole words today are in the header (the context,
the layout's 479 to 2,626 bytes, the descriptor's 14-byte tag, the statement) and three one-off
parameters of the Keccak coprocessors (2, 3 and 17 or 26 bytes) [M].

### 2.3 What is absorbed, in order

A slab proof (every `sem_vm` proof, and whatever else proves on `SlabProver`):

1. the format word (`"dsig/w1\0"` as a little-endian word);
2. the context byte string (what `BinTranscript::new(protocol)` takes today);
3. the opening's descriptor as words: a version word in place of `dsig-binpcs/v3`, then
   `bit_vars, log_inv_rate, queries, target tag, pow_bits, final_vars`, the opening encoding
   (0 merged, 1 canopy paths), the domain offset (section 5; one word, 0 for today's subspace),
   the number of stages and the folds (`fold` is `folds[0]` and is dropped);
4. the layout, as words (segment count, then per segment its fields);
5. **the program digest**, six words;
6. the public values of the statement that are not the program (entry arguments, outcome,
   settled root and the like), their count fixed by the program;
7. **the commitment root**, six words.

Items 1 to 4 are fixed for a verifier of one shape, so an in-circuit verifier starts from the
state after their whole blocks (a constant it holds; the leftover words are constants of the
next row). The program digest comes after them because a recursive verifier takes it as an
input: at the fixed point it is the verifier's own digest, which no program can hold as a
constant. The root is last because it is the prover's first message.

The digest's width is lane-structure's choice; its working tree binds the book by 32 bytes
(`sem_vm.rs`, uncommitted), and the verifier program's `stmtDigest` is 32 bytes too. By the
accounting's own collision term, `4 t^2 / 2^D` at `t = 2^64`, a 256-bit digest is `2^-126`,
above the `2^-128` the targets are held to; 384 bits give `2^-254`. I would make both 48 bytes
(six words, the same node shape); the header takes either.

Every coprocessor then runs
in the order the program and the layout fix, absorbing its messages as words; nothing separates
two coprocessors but that order. An inner root is absorbed when it is sent, between the stages
of the opening, as today.

A bare opening (the direct users of `pcs::open` and `pcs::verify`: Keccak GKR, Twist, the BitZ
bridge, tests): items 1 to 3, the claim count, each claim's point and value (they are the
statement here), the root; then the opening's messages.

The hiding prototype's word-weight term (lane-hiding-opening: a sparse weight with `GF(2^320)`
coefficients on committed words, added to the opening's sum-check) has its place beside the
claims: after the point claims, a count of weight terms, then per term its word index (one word)
and coefficient (five words), then the term's value. In a bare opening that is statement and is
absorbed there; inside a proof the same rule as for claims applies: the value where it is sent,
the indices and coefficients only if the prover chooses them.

**Claims.** A claim `(z, v)` produced inside a proof by a coprocessor enters the transcript where
`v` is sent. `z` is computed by the verifier from challenges and the layout and is not absorbed.
**A claim that enters from outside** (the slab's `push_claims`, and the lattice wrappers'
`push_claims` that feed the same batch) has a point the prover chose: its count, point and value
are absorbed where it enters, before anything is drawn after it, whether it is batched or is the
opening's one claim. (Corrected 2026-12-12 after the outside review,
`docs/review/2026-12-12-astra/report-t1a-transcript.md` finding 1: as first written this
paragraph dropped every point, and an external point would then have reached the opening bound
by nothing.) The claim
batch absorbs the claim count and the values (5 words a claim) before drawing its batching
challenge, and not the points: the values are then bound whether or not each coprocessor
absorbed what it sent, which this note did not audit coprocessor by coprocessor (section 7). The
opening that follows receives the batch's one claim and absorbs neither it nor the root nor the
parameters; a type the slab's binding returns and the opening takes (the root and descriptor it
absorbed) would keep a caller from skipping the binding by mistake.

**The opening's own messages** (unchanged in content): per claim the 64 lane values (320 words);
draw `eta, alpha`; per fold round `c0, c2, e0, e1` (20 words: two calls) and draw `alpha, beta`
(10 words of one call); an inner root after each stage but the last (6 words, in the next
round's turn); the final polynomial with the first tail round's message; per tail round `c0, c2`
and draw `r`.

### 2.4 Challenges, grinding, queries

A `GF(2^320)` challenge is five drawn words, `c0` first; a `GF(2^64)` challenge one; every bit
string is a field element, so there is no rejection. Grinding: absorb the nonce (one word), draw
one word, require its low `pow_bits` bits zero; a trial is one permutation, as today
(`find_pow_nonce` keeps its shape: the pending block with the nonce in its last word). The query
indices are the low `d0 - f0` bits of the next `queries` drawn words: 16 from the grinding call,
17 from each call after it (117 queries: 7 permutations, 14 today [M]). An external
proof-of-work header is absorbed as a byte string in place of the nonce. The hiding openings
grind differently today (draw a four-word seed, search off the transcript, absorb the nonce:
`zk_basefold.rs:2600`, `zk_ligero.rs:656`); that shape carries over as it is, one draw and one
absorbed word.

**Who else speaks on this transcript** [C, `wire/helper-speakers.md`]. The round helpers of
`dsig-field/src/sumcheck.rs` (`prover_round`, `verifier_round`, `verify_rounds`,
`transcript_channel`) are one definition used by the prime-field systems and, through
`BinTranscript::inner_mut`, by about 40 call sites of the binary system; `find_pow_nonce` has
the label-and-length header built in. And protocols over `Fp` or a lattice ring run on a binary
proof's transcript: `dsig-slab/src/piop.rs` (`dsig_piop::prove_deferring`, `Ext5` absorbs), the
ring-switch seam (`dsig-ring-switch/src/seam.rs`), `dsig-agg/src/symphony_tick.rs`, the lattice
wrap (`dsig-compress`: `wrap.rs`, `bridge.rs`, `labinius71.rs`). So the helpers and those
protocols must be written against what both transcripts offer (absorb words, draw a word): an
`Fp` element is one word, an `Ext5` five, a rejection-sampled challenge draws words until one is
in range. They then speak the duplex inside a binary proof and the byte-framed transcript on
their own.

### 2.5 The property

*Distinct message sequences never collide; every challenge depends on everything before it.*

Call a protocol's **schedule** the function that, from the transcript's history (the words
absorbed and drawn so far, so the read position too: a rejection-sampled challenge draws as many
words as it needs, the same on both sides), gives the next operation (absorb `n` words of a given
kind, or draw `n` words). The rule of the format is that this function exists: every count is
fixed by the header or is absorbed as a word before the data it governs (the claim count before
the values; nothing else in the traced proofs varies). The argument below shows that two
different *message* sequences give different challenges. It says nothing about a value the
prover chooses that is not a message: such a value (a claim point from outside, a weight, an
index, a shape) is bound only if it is absorbed or is a function of what was. So the rule has a
second half: **every prover-chosen value is absorbed before the next challenge**, not only every
prover message; a value may be left out only where the verifier computes it from the history.

* Two message sequences that follow one schedule and differ, differ in a word: take the first
  message where they differ; the words before it are equal, so the schedule gives both the same
  kind and length there, and equal-length messages that differ, differ in a word. Draws happen
  at the same places in both for the same reason. So they give different sequences of calls.
* Different sequences of calls give different sponge inputs `M` (2.1: the blocks determine the
  calls), and a challenge is `TurboSHAKE256(M, 0x30)` on the whole sequence up to it. Under the
  assumption the accounting already makes of the transcript's hash (a random function of its
  input; capacity 512 is unchanged), challenges after different histories are independent, and a
  challenge depends on every word absorbed before it.
* Two different protocols, programs or shapes have different headers, so their sequences differ
  in the first blocks. That is the role labels had across protocols; inside one protocol the
  schedule does what labels and lengths did.

What is given up: a label made two code paths that absorb the same bytes in different roles
disagree even when the schedule argument fails, that is when an implementation absorbs something
whose length the prover controls without its count. That is now a property to keep by review
and by a test (a count of absorbed words per coprocessor against a declared schedule, the same
ledger `explore-pcs.md` section 11 wants for round degrees).

On the security statement: the envelopes of `accounting.rs` model the transcript as a random
oracle queried `t = 2^64` times, with today's TurboSHAKE256 and with this one. The sponge is
indifferentiable from a random oracle classically (Bertoni et al., 2008) and against quantum
adversaries (Alagic, Carolan, Majenz, Tokat, arXiv 2504.16887, whose bound is loose:
`O(poly(q) 2^(-min(r,c)/4))`). Neither is charged in the accounting today, and this format does
not change what would be charged.

### 2.6 Counts

Section 0's table. By kind of turn at `vp_c22` [C]: 1,957 turns absorb 10 words, 425 absorb 15,
42 absorb 5, 10 absorb 14, 25 absorb 20: 2,434 turns at one permutation and 25 at two; 2,671 of
2,730 turns draw exactly one challenge. Round messages that do not fit one block, read from the code [C, the helper's table]: the
opening's fold rounds (4 elements), `dsig-slab/src/circuit.rs` and sheetpan's FFT layer
(4), the last round of the masked Keccak and BitZ GKRs (5), Shout's products (`d + 1`), Twist's
cycle rounds (`d + 2`, `d + 3`), the pointer link's row rounds (`max(widths + 2, 3)`), and the
hiding openings' one draw of 320 challenges (95 permutations). Everything else sends 2 or 3
elements a round. In-circuit, a transcript row is the permutation's 50 port
words, at most 16 message words at fixed state positions and the record: under 100 words against
911 [E, not built; it assumes the message words reach the row as today's ports do].

## 3. The Merkle opening

### 3.1 Node and leaf

`hash_node(l, r) = TurboSHAKE256(l | r, 0x1B, 48)`: 96 bytes, the node byte at byte 96 (word 12),
one permutation, parent in the first six words of the output. `hash_leaf` is
`TurboSHAKE256(words, 0x1A, 48)` and is word-aligned today. A 48-byte leaf digest is the first 48
bytes of today's 50-byte one; node digests differ from the first level up.

### 3.2 The options, counted

On the openings of the three traced proofs [C from the sampled indices in the traces; node and
leaf counts of "merged" are M]:

| opening | encoding | leaf perm. | node perm. | digests sent | digest bytes at 48 |
|---|---|---|---|---|---|
| `2^27`, `[6,3,3]`, 117 queries, heights 18/15/12 | merged (today) | 1,164 | 2,896 | 2,550 | 122,400 (127,500 at 50) |
| | canopy paths, `c = 7` | 1,170 | 3,189 | 3,192 | 153,216 |
| | independent full paths | 1,170 | 5,265 | 5,265 | 252,720 |
| `2^25`, `[6,3]`, 89 queries, heights 17/14 | merged | 620 | 1,638 | 1,463 | 70,224 |
| | canopy paths, `c = 7` | 623 | 1,767 | 1,769 | 84,912 |
| | full paths | 623 | 2,759 | 2,759 | 132,432 |
| `2^28`, `[6,3,3]`, 116 queries, heights 19/16/13 | merged | 1,160 | 3,261 | 2,916 | 139,968 |
| | canopy paths, `c = 7` | 1,160 | 3,513 | 3,516 | 168,768 |
| | full paths | 1,160 | 5,568 | 5,568 | 267,264 |

**Merged** is the fewest permutations and bytes, and it is the verifier's one data-dependent
join: which nodes are shared depends on the sampled indices, and so do the number of distinct
fibers per stage and the length of the proof. In the verifier program that is the queue
(`qrun_iff_rootFromOpening`), a climb lane of 218 words a node (14 kbit [M, `structure.md` 1.4];
how much of the 218 is the queue and how much the 50-byte packing I did not separate), and
activation counts that change with the queries (`sem_vm_query_tests.rs` asserts them from the
queue's length): the program's own layout, table and schedule are then not constants of the
plan row.

**Full paths** remove the join at 1.7 to 1.8 times the node permutations and twice the digest
bytes.

**Canopy paths.** Send the `2^c` nodes at depth `c` of each tree once; each query's path stops
there. A tree of height `h` with `t` queries costs `t (h - c) + 2^c - 1` nodes, least at
`c = ceil(log2 t)` (one more level saves `t - 2^c` nodes while `2^c < t`). Each query is then
straight-line: leaf hash, `h - c` nodes whose sides are bits of its index, and an equality with
canopy node `index >> (h - c)`, which is a read of a 128-row table at an address the query fixes;
the canopy's `2^c - 1` nodes are a fixed tree. No sorting, no deduplication, no queue. Against
merged: 8 to 10% more node permutations (7 to 8% of the opening's Merkle permutations), 21 to 25%
more digest bytes (9 to 11% of an opening's bytes). Against full paths: 37 to 39% fewer nodes.
In committed bits at `structure.md`'s estimate of 5.5 kbit a straight-line node [E]: 17.5M at
`2^27` plus 351 table reads (about 0.2M [E]), against 29.0M for full paths and 40.5M for today's
merged climb at 14 kbit [M].

Canopy paths for every proof would cost small tables dearly: the `2^13` row draws 463 queries
into 128 fibers and opens 125 of them once each today (`recursion.md` 1.2).

Not built around Vector Commit-and-Reduce (2026/2790): `structure.md` section 6; its gain at our
rate needs a second oracle and an out-of-domain sample.

### 3.3 Decision: one commitment, two encodings

The commitment is the root of the same binary tree in both. The descriptor names the encoding,
so the header binds it, and a verifier of one refuses the other.

* **Merged** (encoding 0), for proofs that are read by a native verifier: today's opening with
  48-byte digests. `MerkleTree::open`, `root_from_opening` and the Lean `rootFromOpening` keep
  their logic.
* **Canopy paths** (encoding 1), for proofs that a program will verify. Per stage `s` (height
  `h_s`, `c_s = min(h_s, ceil(log2 queries))`): the `2^(c_s)` canopy digests left to right; then
  for each sampled index in the order drawn, repeats included: the fiber (stage 0: `2^(f_0)`
  words; later stages: the `2^(f_s) - 1` symbols other than the one the verifier folds from the
  stage before) and `h_s - c_s` siblings from the leaf up. The verifier folds and checks each
  query alone, hashes each canopy to its root once, and compares the last folds with the final
  codeword as today. The set of opened positions is the merged opening's; a position sampled
  twice is checked twice. `open_with_canopy` (`pcs.rs:1775`) already returns the canopy nodes.

Both draw the same indices from the transcript and accept the same commitments, so the
accounting does not see the encoding (`theta^t` counts samples with repeats already). The Lean
model gains `rootFromPaths` beside `rootFromOpening`, with the statement that both accept
exactly the leaf sets consistent with the root; the verifier program drops its queue for
encoding 1 and keeps `qrun_iff_rootFromOpening` only if it must also verify merged openings,
which I would not ask of it.

### 3.4 Proof bytes

`BinPcsProof::to_bytes` becomes a list of words: `u64` counts in place of `u32`, 48-byte digests,
the nonce always present (no `BPOW` trailer). Every field is then at a word offset, which is
what removes the verifier program's byte-offset reads. In encoding 1 every count is a function of
the row, so the proof of a row has one length. An ordinary `2^27` opening: 280,434 B today [M],
about 275.4 KB merged at 48 bytes, about 306.7 KB as canopy paths [C].

## 4. 48-byte digests

### 4.1 Scope: one Rust type serves three purposes today

`dsig_field::keccak::Digest = [u8; DIGEST_BYTES]` (50) and the functions on it are used by
[C, a helper's grep over `dsig-v2/crates`, `panzk/crates`, `hfhss`, `dreggference`, `onion`; I
checked five of its findings by reading]:

* **B, the binary proof system's Merkle trees**: 21 files, 219 use sites. This is what changes.
* **F, other proof systems**: 25 files, 251 sites. `dsig-whir` re-exports `DIGEST_BYTES`,
  `Digest`, `MerkleTree` and `root_from_opening` (`dsig-whir/src/merkle.rs:8-9`) and its
  accounting is fixed at 400 bits (`schedule.rs:55`, `:79`); `dsig-piop`, `dsig-vulkan` (the GPU
  twin of the tree), `dsig-dark-coord`'s proofs. `dsig-circle-p256` and `panzk-voleith` have
  their own trees.
* **A, application digests**: 74 files, 1,627 sites. `Digest50` in `dsig-sheetpan` is an alias
  of `Digest` (`sorted_gap_nft.rs:53`); in `panzk-zkvm`, `panzk-zktls` and `dreggference-wire` it
  is a literal `[u8; 50]` that meets functions returning `Digest`.

So changing `DIGEST_BYTES` itself would move F and A with it (and `digest50_to_words` reads bytes
48 and 49). **The binary system gets its own width, the constant stays 50.** What has to be
split, all in `dsig-field`: `Digest`/`DIGEST_BYTES`; `hash_node`, `squeeze_digest` and the SIMD
`hash_nodes_batch`, `load_node_state`, `store_digest`, `hash_nodes_x8_avx512`
(`keccak/simd.rs:170-227`, `:662`); `hash_field_leaf`, `hash_leaves`, `MerkleTree`,
`root_from_opening` (`merkle.rs`, with literal `[0u8; 50]` at three places);
`Transcript::absorb_digest`. The tree and its opening are the same code at 32, 48 and 50 bytes:
one `MerkleTree<const N: usize>` with `hash_node::<N>` would serve F and A at 50 and the binary
system at 48, and replace `dsig-binfield`'s second copy for 32 bytes (`MerkleTree32`,
`root_from_opening32`, `hash_node32`), rather than add a third.

What changes width in class B (file:line in `wire/helper-inventory.md`):

* `dsig-binfield`: `BinCommitment.root`, `TreeOpening.siblings`, `BinPcsProof.inner_roots`, the
  decoder's literal `50`s and the size constant in `pcs.rs`; the leaf and tree functions of
  `merkle.rs`; `pcs_plan.rs:94`; `zk_pcs.rs` and `zk_bitpcs.rs` (400-bit only); `zk_ligero.rs`
  (`LigeroRoot::D50`, `LigeroMerkle::M50`, `hash_leaf_gf64_50`, the `digest_bytes` byte of the
  proof) and `zk_basefold.rs` (`ZkDigest::D50`, `ZkMerkleTree::M50`, `store_state_d50`), whose
  `Standard128` profile is the 400-bit setting; the constant assertion that ties
  `STANDARD128.digest_bits` to `8 * DIGEST_BYTES` (`zk_ligero.rs:104`); `accounting.rs`
  (`STANDARD128.digest_bits`, `classical_envelope`, `qrom_envelope`,
  `unique_decoding_qrom_queries`). The `Everyday80` halves (`D32`, `M32`) do not change.
* On top: `dsig-slab` (`SlabOpening`, the `SPO2` wire, `zk.rs`), `dsig-keccak-gkr`
  (`prover.rs:33-57` with literals 50, 54, 58; `zk.rs`), `dsig-twist` (`UmemRoot::D50`,
  `UmemBoundary`), `dsig-ring-switch` (`bitz_bridge.rs`, `bitz_bridge/zk.rs`), `dsig-sheetpan`'s
  recursive verifier (`pack_hash_node_input`, the Merkle node rule, `circuit_layout.rs:964-985`,
  `step.rs:45`).
* Lean: `BinPcsVerify.lean:196, :206, :427-429`; `SemVmTranscript.lean`, `SemVmQueryPhase.lean`
  (`:100`, `:179-249`, the queue's seven-word items), `SemVmRegionsEmit.lean:3346-3423`;
  the envelopes in `Dsig/Spine/Batch.lean:1921` and `Dsig/ConcreteSecurity/BinZkPlan.lean:68`.

Not touched: the on-chain crates (`dsig-solana-wire`, `dsig-solana-sbf` have their own 32-byte
digest and tree and use `dsig_field` for `XofRng` only), `hfhss` (32-byte), the hash-based
signatures in `dsig-agg` (their own `Digest = [u8; N]`), `dsig-compress` (lattice roots).

### 4.2 Where a proof-system root is stored outside a proof

Verdicts: **changes** (a class-B digest whose width changes), **holds a copy** (an application
value of 50 bytes that contains or hashes a class-B root: its content changes, its own width
need not), **stays**.

| item | where | what it is | verdict |
|---|---|---|---|
| Twist memory roots | `dsig-twist/src/params.rs:213-218, :255-258` (`UmemRoot::D50`, `UmemBoundary`; wire tag byte `50`) | the hiding commitment's root of a memory snapshot | changes: `D48`, tag `48` |
| roots a turn chain carries | `dsig-slab/src/twist.rs:391, :404, :527, :537` | `UmemRoot` between proofs | changes |
| vat memory leaf | `panzk-zkvm/src/prefix_umem.rs:287-291` (`RwTwistPage.twist_root`), `:648` (`active_twist_boundary`) | the root kept verbatim | changes |
| page commitment of a Twist page | `prefix_umem.rs:278-280` (`digest50_of_umem_root`: `digest50("bushel.umem.twist_root.v1", tag, root)`), used at `:306, :588, :757` | an application `Digest50` of the tag and the root | holds a copy: stays 50 bytes, its value changes with every page |
| what sits above it | `prefix_umem.rs:317, :406`; `agent_continuation.rs:187-219`; `bushel_host/agent.rs:32-34, :61` | prefix-tree nodes and agent state over page commitments | holds a copy |
| other page commitments | `catena_umem.rs:160-162, :757`; Lean `PrefixUmem.pageCommit` (abstract, `:267`) | application digests; the umem branch hash is its own function, not `hash_node` | stays |
| zkML oracle | `zkml_oracle.rs:138, :242` (`UmemBoundary` in a caveat and a receipt), `:313-318` (absorbed) | Twist roots | changes; `:131, :356, :382` hold a WHIR root (class F): stays |
| batch boundary root | `dsig-agg/src/envelope.rs:18, :129, :166` (`SphincsBatch.boundary_root = pcs::commit(..).root`); statement and binding digests `:35-63, :111-120` | a `BinPcs` root in an envelope | changes; the digests over it hold a copy |
| sheetpan step | `step.rs:45`, `circuit_layout.rs:202` (canopies kept for the next step); `block.rs:150-233` (`step_proof_digest` over proof bytes, folded into the header's binding) | class-B digests; an application digest of proof bytes | changes; holds a copy |
| verifier program's statement | `SemVmQueryPhase.lean:1179-1187`, `sem_vm_query_tests.rs:322-333` (`stmtDigest`: 32 bytes over `pre`, the root's 50 bytes and six zeros, the claims) | `settled_root` of a query-phase run | holds a copy: the root becomes six words and the six zero bytes go |
| onion stamps | `onion/crates/dregg-onion/src/stamps.rs:498-548` (`BlindStamp.zk_proof: SlabCircuitProof`, `Standard128`, coset BaseFold); `DIGEST50_BYTES = DIGEST_BYTES` at `:75` | a stored, transmitted artifact that contains a hiding slab proof; its root and nullifier are application digests | the digests stay; **a stamp issued before the switch no longer verifies** |
| cap-fold | `qsag/crates/qsag-cred/src/cap_fold.rs` (presentations proved by `dsig_slab::slab_circuit`; public root digest and 7-word registry root) | a proof in a presentation; application digests | the digests stay; presentations are re-proved |
| known answers | `Dsig/Spine/BinPcsVerifyKatData.lean:9-61` (53 roots and proofs), written by `pcs_verify_kat.rs` | pinned bytes | regenerated |
| books | `panzk-zkvm/artifacts/sem_vm/`: `vp_*.sembook` (22), `vp_*.qpplan` (11), `tx_*.txplan` (11), `tx_*.sembook` (7), `digest50_climb.sembook`; its SHA-256 pinned at `sem_vm.rs:265-266` | programs written against the 50-byte node and the byte-framed transcript | re-emitted |

Three things an unsplit change would have broken, and which stay because the split leaves them on
the 50-byte functions: **the sorted-gap nullifier tree is built with `hash_leaf` and `hash_node`**
(`dsig-sheetpan/src/sorted_gap_nft.rs:142, :149`), with Lean circuits and pinned `SLBC`s on the
13-word node (`SortedGapNftSlabEmit.lean:59, :771, :952`); **sheetpan's step key is a
`hash_node`** (`step_vk_digest = hash_node(spec_digest, prog_digest)`, `circuit.rs:529`, checked
in-circuit by the Merkle node rule and 50 of the 130 statement bytes); `dsig-zkstripe`'s receipt
tree and `dsig-agg`'s key digests use `MerkleTree` and `hash_leaf`. Sheetpan's circuit therefore
needs both node shapes (48 for the opening it verifies, 50 for the nullifier tree and its key)
or its key and nullifier tree move too; that is a decision about an application tree and I do
not propose it. Every other `Digest50` (vat pages, receipts, spine tips, nullifiers, zkTLS
provenance: about 1,600 sites) is computed by `digest50_framed` or a sponge over application
data and is untouched.

Not checked by the helper or by me: the contents of binary artifacts (`*.slbc`, `SHA256SUMS`,
`tests/kat/*.txt`), `panzk/lean/PanZk/Bushel` beyond `PrefixUmem.lean`, the Lean under `hfhss`,
`dreggference`, `qsag`, and whether any state on disk or on a chain already holds such values.
Three items it could not classify: `dsig-twist/src/tests.rs:415-425` (a pinned FNV of proof
bytes), `Dsig/ConcreteSecurity/SecurityTier.lean:63-65`, `dsig-hypergraph/src/kernel_receipt.rs:366-382`.

### 4.3 The accounting at 384 bits

The digest width enters the accounting in the envelopes' Merkle terms only: classical
`4 t^2 / 2^D` and QROM `(1016071/10^6) 6380 t^3 / 2^D` at `t = 2^64`. At `D = 400` they are
`2^-270` and `2^-195.34`; at `D = 384`, `2^-254` and `2^-179.34` [M]. The round-by-round levels
(`2^-192`, `2^-264`) do not involve `D`.

Run with the crate's own `Rat` arithmetic on every shipped row
(`wire/wire_accounting.rs`, output `wire/accounting.txt`) [M]:

| rows | at 400 | at 384 |
|---|---|---|
| transparent plan rows meeting `rbr` level and envelope | 104 of 104 | 104 of 104 |
| of them, one query fewer misses | 104 | 104 |
| tightest envelope | 128.032750 bits (`2^26`, classical) | 128.032750 bits |
| largest change of any row's envelope, in bits | | below `f64` resolution |
| ZK-BaseFold rows (`Standard128`: 123 of 273) meeting and tight | 123 | 123 |
| ZK-Ligero `Standard128` query count | 307 | 307 |
| `zk_pcs` rule (`unique_decoding_qrom_queries`, `f64`), 624 shapes | | no count changes |

`Everyday80` keeps its 256-bit digests (`Digest32`) and is not touched. The targets, query
counts and grinding settings are the shipped ones; nothing was adjusted. `Standard128`'s
classical target is `2^-200`: its Merkle term `2^-254` stays under it.

Whether the plan table's rule would pick other shapes at 48 bytes (it minimizes expected proof
bytes, and the size formula has `50.0` in `bytes_with` and `shortest_folds`) is a separate
question from whether the shipped rows hold: section 4.4.

### 4.4 The plan table's rule, and the Lean pins

The rule that chose the 104 shapes minimizes expected proof bytes, and its size formula prices
a digest at `50.0` (`pcs.rs` `bytes_with`, `pcs_plan.rs` `shortest_folds`). At 48 bytes it may
prefer other folds for some rows. That is a question of proof size, not of soundness: the
shipped rows hold at 384 bits as they are (4.3), and the switch should carry them unchanged
unless ember wants the table regenerated. The check (the generator's `write` on the copy, at 50
bytes as a control and then at 48) was started on hbox and had not finished when this note was
committed: the box was saturated by another project. Its result is the file
`/home/hbox/lanes/dww-lane-wire/out/rows_diff.txt` (the rows that differ), with `run2.log`
beside it.

What the Lean pins become:

* `Dsig/Spine/Batch.lean:1919-1931`: `classicalRomEnvelope` and `qromEnvelope` take `2^384` in
  place of `2^400` (better: a digest-bits argument, as `accounting.rs` already has
  `classical_envelope_at` and `qrom_envelope_at`). `shippedRows_meet` and `shippedRows_tight`
  (`BinPcsShipped.lean`, kernel `decide`) are then re-checked by the build on the same rows; by
  4.3 they hold. `Row.OpeningSound` and its `2^-184` / `2^-256` do not mention the digest.
* `Dsig/ConcreteSecurity/BinZkPlan.lean:68` (the `Standard128` target's digest bits) and the
  generated `BinZkShipped.lean`: 400 to 384, rows unchanged.
* `Dsig/Spine/SheetpanIvcBridge.lean:157-171` states its union bound with `4 Q^2 / 2^400`; it
  follows the opening it verifies.
* The systems that stay at 400 bits keep their statements: `Crypto/JointP256Opening.lean`,
  `Crypto/CircleP256.lean` (`digestBits := 400`), `ConcreteSecurity/Whir*.lean`.
* `Dsig/Digest50.lean` (`BitVec 400`) is the application digest and does not change.

## 5. One evaluation domain for both modes (an option, costed)

The hiding opening being prototyped (`hiding.md` 5.1, 5.2; `pcs_fiber_pads.rs`) is the
transparent opening with its code evaluated on the coset `X^(d0) + U`, `U = span(1, .., X^(d0-1))`,
so that no opened position lies in the message subspace. As planned there, transparent proofs
keep offset zero and the descriptor gains one integer (2.3 has the word). Since every
transparent commitment changes in this switch anyway, both modes could use the coset: one code,
one encoder table, the same commitment in both modes.

What it takes [C from `pcs.rs` and `BinPcsVerify.lean`, read whole]:

* **Rust.** `Subspaces` gains one constant per step, `o_s`: `o_0` is the offset in step 0's
  normalized coordinate and `o_(s+1)` its image under the step's map (one `GF(2^64)` squaring
  and product per step, at setup). `twiddle(step, j)` and `point(step, idx)` add `o_step`.
  `byte_luts` puts it into one of its four tables, which `additive_fft_luts` already allows
  ("any domain whose layers' twiddles are affine in the index", as `CosetDomain::byte_luts`), so
  the encoder, `fold_code` and the commit do the same work. `final_codeword` and
  `OpenedFibers::rebuild` reach the domain only through `twiddle` and `point`. The
  coefficient side (`times_y`, `fold_at`, the high coefficient, the sum-check messages) is about
  polynomials, not points, and does not change.
* **Verifier cost.** The same products: `fold_pair` takes `x` and `y` as `GF(2^64)` values that
  are sums of public constants selected by index bits, with one more constant; the final
  codeword's transform multiplies by different public constants, as many. In-circuit the extra
  constant joins a linear form: no rows.
* **Lean.** `twBases` gains the offsets, `twiddle` and `point` add them, `finalCodeword` follows
  through `twiddle` (`BinPcsVerify.lean:365-405`), and the lemmas about them in
  `BinPcsVerifyEval.lean` are restated. The known-answer cases regenerate in this switch anyway.
* **The accounting does not see the domain** [C]: `accounting.rs` takes the shape's lengths and
  degrees (`level_bound(n, d, a, m, D)`, `johnson_list(n, agree, inter)`) and no points, so there
  is nothing to re-run and no row moves. What the analysis needs of a domain holds for the coset:
  its points are distinct; each fold step maps it two-to-one onto the next level's coset; it lies
  in `GF(2^64)`, which needs `d0 + 1 <= 64` (the largest shipped `d0` is 60, at `2^64` bits);
  and shifting `Y` by a constant `c` in the combiner `A + (alpha + beta Y) B` replaces `alpha`
  by `alpha + beta c`, a bijection of the coins. The kernel-checked statements it would rest on
  are for any injective domain (`proximity-lean.md` lines 35 to 105). The hypothesis
  `CWYZ26_AffineBaseFoldSound` is stated over the shape; the code-specific lemmas
  lane-proximity-lean is proving should take the domain as a parameter before more of them exist.
* **What is lost.** On the subspace the code is systematic in the table; the transparent
  verifier never uses that (it reads fibers only through folds) and `commit` computes every
  symbol by the transform [C], so I found nothing that depends on it. One descriptor word less
  if the offset is not a parameter.

So the option costs four Lean definitions with their lemmas and a constant per step in Rust,
no proof bytes, no verifier work and no accounting change. It is ember's to choose.

## 6. What breaks, in the order of the switch

One change, made bottom up; each step names what checks it. "Pinned" things are regenerated only
after the step's round trips and refusals pass at the new format (the rule of the tree), and the
baseline to record first is the present verdicts: the 51 known-answer cases of
`Dsig.Spine.BinPcsVerifyKat`, the six tampered proofs per shape of `sem_vm_query_tests.rs`, and
the refusal tests of each slab coprocessor.

| # | file or artifact | what changes | regenerated or re-proved by | checked by |
|---|---|---|---|---|
| 1 | `dsig-field/src/keccak.rs`, `keccak/simd.rs`, `merkle.rs`, `transcript.rs` | the duplex (2.1) beside the byte-framed `Transcript` (which the prime-field systems keep); the tree and node hash generic in the digest width, 48 for the binary system; pad byte `0x30` in `DOMAINS` | hand | new tests: every call against `turboshake256`; `hash_node::<48>` against `turboshake256(l \| r, 0x1B, 48)`; the batch hashers against the scalar ones; `find_pow_nonce` against the naive search. Gate: `compile, all targets`, `thread pool` |
| 2 | `dsig-binfield/src/transcript.rs`, `pcs.rs`, `merkle.rs` | `BinTranscript` on the duplex; the descriptor as words with the encoding and the offset; binding split into bare and inside-a-proof; `to_bytes` in words; canopy paths; 48-byte roots, siblings, inner roots | hand | `pcs::` and `pcs_plan::` tests (round trip, size formula equal to the wire, refusal of a false claim, of the other target's row, of the other encoding); gate line `opening, plan table, verifier cases` |
| 3 | `accounting.rs`, `pcs_plan.rs`, `pcs_plan_rows.rs`, `examples/binpcs_plan_table.rs` | digest bits 384 for the binary rows; the size formula at 48 bytes and per encoding; rows unchanged unless ember asks for the rule to be re-run | `binpcs_plan_table -- write` (writes the rows and `BinPcsShipped.lean` together) | `every_row_is_the_accountings_least_query_count`; `tests/lean_binpcs_plan.rs` (gate line `plan table against Lean`) |
| 4 | `zk_pcs.rs`, `zk_bitpcs.rs`, `zk_ligero.rs`, `zk_basefold.rs`, `zk_wire.rs`, `zk_basefold_plan_rows.rs` | the hiding openings speak the duplex; `Standard128` digests 48 bytes (`D50`, `M50`, the proof's `digest_bytes`, the `ZKBF` wire version); `Everyday80` unchanged in width. Lane-hiding-design and lane-hiding-opening are in these files now: this step is theirs to schedule | `zk_basefold_plan_table -- write` (rows and `BinZkShipped.lean`) | `plan_table_is_the_calculators`, `hiding_counts_at_rate_one_eighth`, `tests/lean_binzk_plan.rs`, `tests/zk_bitpcs.rs`, `zk_ligero_salt_tests.rs` |
| 5 | Lean opening model: `Dsig/Spine/BinPcsVerify.lean` (`Transcript`, `bindStatement`, `coins`, `descriptor`, `decodeProof`, `hashNode`, `hashLeaf*`, `rootFromOpening`, new `rootFromPaths`), `BinPcsVerifyEval.lean`, `BinPcsVerifySound.lean`, `Batch.lean:1919-1931`, `BinPcsPlan.lean`, `BinZkPlan.lean:68`, generated `BinPcsShipped.lean`, `BinZkShipped.lean` | the model computes on the new bytes; envelopes at 384; `verify_accept_binPcsVerifyAt` and `verify_opening_sound` re-proved (their statements do not mention bytes) | hand, in the same piece of work as steps 2 to 4; `python3 scripts/check_lean_spec_lock.py --lock <path>` for each locked spec that changed | `lake build` on bb2's shared tree; `shippedRows_meet`, `shippedRows_tight` by kernel reduction; `#assert_std_axioms`; gate line `lean spec lock` |
| 6 | **pinned**: `Dsig/Spine/BinPcsVerifyKatData.lean` (2.8 MB, 53 roots and proofs; also read by `sem_vm_transcript_tests.rs:10` and `sem_vm_query_tests.rs:15`) | new bytes | `DSIG_WRITE_BINPCS_KAT=1` on the test `pcs::verify_kat::binpcs_verify_kat_file_is_current` (`pcs_verify_kat.rs:275-287`), after step 2's round trips and refusals pass | `fast_gate.sh:46` catches a stale file; the Lean verdicts (`BinPcsVerifyKat.lean`) run only under `lake exe dsig-kats` (about 6 minutes), not in a plain build |
| 6a | **pinned**: Twist's known answers, pasted by hand with no generator: `Dsig/Piop/TwistEndToEndChar2.lean:180-301` (`katU`, round messages, `#guard` at `:336-337`), `dsig-twist/src/tests.rs:443-461`, and `PINNED_PROOF_DIGEST` (`tests.rs:415-425`) | new challenges and digest | by hand from the Rust test's output; the failing test prints the new digest. A generator should be written before the switch | a Lean build re-checks the `#guard`s; not in the fast gate |
| 7 | `dsig-slab/src/slab.rs` (`bind`, `SlabOpening`, the `SPO2` wire), `claim_batch.rs` (`bind_claims`: count and values only), every coprocessor's prover and verifier, `zk.rs`, `twist.rs` | labels dropped, messages as words, the header of 2.3; nothing else in a coprocessor's protocol | hand (mechanical: one signature change per absorb) | each coprocessor's round trip and refusals; gate lines `slab: field rows, links, in-place Keccak, hidden values`, `slab: word rows`, `slab end to end`; a new count of absorbed words per coprocessor against its declared schedule |
| 8 | `dsig-keccak-gkr` (`prover.rs:33-57`, `verifier.rs`, `zk.rs`), `dsig-twist` (`params.rs`: `UmemRoot::D48`, tag byte), `dsig-ring-switch` (`bitz_bridge.rs`, `bitz_bridge/zk.rs`, `seam.rs`), `dsig-agg/src/batch.rs` and `envelope.rs`, `dsig-compress` tests | bare openings bind by the header; 48-byte roots | hand | their own named tests; gate lines `lattice wrap`, `compile, all targets` |
| 9 | `panzk-zkvm/src/sem_vm.rs` (statement binding with the program digest: lane-structure's change lands first or with this; `binpcs_opening_input` hands over 25 state words, the pending words and the mode in place of a byte position), `prefix_umem.rs`, `zkml_oracle.rs`, `bushel_host/agent*.rs` | the roots they hold (4.2); page commitments take new values | hand | gate lines `sem_vm scenarios`, `sem_vm field rows`, `sem_vm ports`, `sem_vm library, layerless spine, grant merge` |
| 10 | the verifier program: `panzk/lean/PanZk/Zkvm/SemVmTranscript.lean`, `SemVmQueryPhase.lean` (the stream at word offsets, canopy paths in place of the queue, `stmtDigest` over six root words), `SemVmRegionsEmit.lean:3346-3423` | rewritten against the model of step 5; `qrun_iff_rootFromOpening` is replaced by the statement for paths | hand; the Lean for it is the larger part of this switch (the helper estimates 410 of `SemVmTranscript.lean`'s 732 lines and 110 lines of `SemVmQueryPhase.lean` exist for byte framing). `sem_vm_transcript_tests.rs:50-191` re-implements the byte duplex natively and goes with it | `verifier_program_gives_every_case_the_models_verdict`, `verifier_program_at_the_2_27_row`, `verifier_program_on_the_opening_of_a_sem_vm_proof` (each tampered proof refused by `pcs::verify` and trapped) |
| 11 | **pinned**: `panzk-zkvm/artifacts/sem_vm/` `vp_*.sembook` (22), `vp_*.qpplan` (11), `tx_*.txplan` (11), `tx_*.sembook` (7), `digest50_climb.sembook` and its SHA-256 at `sem_vm.rs:265-266` | re-emitted | `emitQpArtifacts` (`SemVmQueryPhase.lean:1835`) and `emitTxArtifacts` (`SemVmTranscript.lean:519`), which no command calls: they are run by hand with `lake env lean --run` (`ports.md:630`; `panzk-zkvm-emit sem-vm-artifacts` writes only the climb book). After step 10's tests pass on freshly emitted books | the tests of step 10 read them with `include_bytes!` |
| 12 | `dsig-sheetpan`: `transcript_tape.rs`, `circuit_layout.rs` (the recorder and the `binpcs/*` replay), `circuit.rs` (`pack_hash_node_input`, the node rule, the witness), `gadgets.rs`, `keccak_gkr.rs`, `step.rs`; `Dsig/Spine/SheetpanIvcBridge.lean` | its in-circuit verifier is laid out by hand for today's bytes and has no Lean model of the layout. It needs both node shapes afterwards (4.2) | re-laid by hand, or retired: `recursion.md` already recommends not building on it. Ember's call | gate line `sheetpan: VK build, gadgets, Keccak layers`; its end-to-end tests are heavy (about 37 GB, hbox or bb2) |
| 13 | applications that hold a copy (4.2): `digest50_of_umem_root` values, `dsig-agg` statement digests, sheetpan's `step_proof_digest` and header binding | values change; no width changes | by running | their own tests; any stored state holding old values is invalid, which the decision accepted |
| 14 | notes and maps: `docs/map/MAP.md`, `recursion.md` 1.2, `structure.md` section 2's counts, `explore-pcs.md` section 9's size formula | the counts and the formula | hand | reading |

Spec-locked and changed (each needs `check_lean_spec_lock.py --lock`): `BinPcsVerify.lean`,
`BinPcsVerifyEval.lean`, `BinPcsVerifySound.lean`, `BinPcsPlan.lean`, `BinPcsShipped.lean`,
`BinZkPlan.lean`, `BinZkShipped.lean`, `BinPcsAffine.lean`. Not locked: the known-answer files,
`TurboShake.lean`, `SheetpanIvcBridge.lean`, `TwistEndToEndChar2.lean`, `SemVmTranscript.lean`,
`SemVmQueryPhase.lean`. The fast gate runs `lean_binpcs_plan` but not `lean_binzk_plan`. Proof
sizes move (48-byte digests, word counts): `panzk-passkey/tests/proof_budget.rs:14` holds a
ceiling of 338,000 bytes and is in the gate.

Not broken: `dsig-vulkan`'s node shader (class F, stays at 50 bytes); the on-chain crates; the prime-field systems and their 400-bit accounting; every
application `Digest50` that does not hold a root; the plan rows' integers; the statements of
`Row.OpeningSound`, `binPcs_opening_sound` and `claim_batch_sound`.

The per-file list of who speaks the transcript, with labels, call counts and what each pins, is
in `wire/helper-speakers.md` [C, a helper's reading; section 7 says what I checked of it].

## 7. What the format leaves open, and what I did not verify

**Open, for ember or the lane that builds it.**

1. The prime-field systems (`dsig-whir`, `dsig-piop`, the circle and P-256 openings) share
   `dsig_field::Transcript` and the 50-byte tree. This design leaves them where they are; the
   byte-framed transcript then stays in `dsig-field` for them.
2. 16 or 17 data words a block (2.1): 16 keeps the block sequence self-describing, 17 saves 6% on
   long absorbs.
3. The claim batch absorbs its claims' values (38 permutations at 120 claims) as a net under the
   coprocessors; with an audit that every value is absorbed where it is sent, it could absorb
   nothing.
4. No word separates two coprocessors. One domain word per coprocessor instance would cost a
   permutation only when a block is exactly full; I left it out because the header and the
   schedule already separate them.
5. The canopy depth is a rule (`ceil(log2 queries)`), not a descriptor field. The hiding
   openings have no canopy encoding; recursion over hiding proofs would need one.
6. The plan row for recursion-bound proofs: a final polynomial of `2^9` or `2^10` coefficients
   is 161 or 321 transcript permutations and the codeword transform's constant products. That is
   the plan table's objective (`recursion.md` section 7, lane O), not the format.
7. Sheetpan: re-lay its in-circuit verifier or retire it (step 12).
8. Whether the plan table's rule is re-run at 48 bytes (4.4).
9. The other proof parts' bytes: each coprocessor proof's `to_bytes` should be words for the same
   reason as 3.4; I did not inventory their encodings.
10. The offset domain (section 5).
11. A pointer link absorbs a 65,448-byte description of its ports and then draws 288 challenges at
    once (596 permutations after the switch at `vp_c22`). Both belong to lane-structure's work
    (the description under the program digest; powers of one challenge), not to the format.

**Not verified.**

* Nothing was built. Every "after" count is the cost rule of 2.1 applied to a measured trace of
  today's messages; no implementation of the duplex, of the canopy encoding or of a word-aligned
  transcript row exists. The in-circuit word and bit figures are estimates from `structure.md`'s
  unit costs.
* The premise of 2.5 (every count is fixed by the header or absorbed before its data) I checked
  on the label lists of three traced proofs, not by reading every coprocessor. That every claim's
  point is computed by the verifier and every claim's value is absorbed where it is sent I did
  not audit.
* The hiding openings were not traced, and I did not read `zk_ligero.rs` and `zk_basefold.rs`
  whole (their profiles, digest types and accounting calls only), nor whether a simulator there
  depends on the transcript's layout. I did not read whole: the slab's coprocessors, sheetpan,
  `SemVmTranscript.lean`, `SemVmQueryPhase.lean`, `Batch.lean`, `BinPcsAffine.lean`, the tests at
  the end of `pcs.rs`.
* `zk_pcs`'s query rule was checked on a grid of 624 shapes around its own, not at its exact list.
* The `vp_c22` figure with the statement as a digest assumes the statement becomes 12 words.
* The two helpers' tables (4.1, 4.2, `wire/helper-speakers.md`) are greps with file:line; I read
  five of the inventory's findings myself and they held. The second helper's call-site counts are
  a script's, and it read sheetpan's files by outline only. Outside the four directories they
  searched I grepped `qsag`, `onion`, `identity`, `keygate`, `aikwua` and `dragons-breath` for
  uses of the binary system: only `qsag-cred/src/cap_fold.rs` and `dregg-onion/src/stamps.rs`
  have any.
* Whether the security statement for Fiat-Shamir over a duplex needs more than today's (2.5): the
  accounting charges neither.
* No timing was taken; hbox was loaded (1-minute load 21 to over 200) and only deterministic
  counts were read.

## 8. Files and commands

`dsig-v2/notes/wire/`: `apply_patch.py` (the event log, applied to a copy), `sem_vm_wire_trace.rs`
(an example for `panzk-zkvm`), `wire_accounting.rs` (an example for `dsig-binfield`),
`wire_count.py` (the counts of this note from a trace), the traces `tree_13.trace.txt`,
`merkle_4096.trace.txt`, `vp_c22.trace.txt`, the outputs `accounting.txt`, `sem.txt`, `vp.txt`, and the
helpers' tables `helper-inventory.md`, `helper-speakers.md`.

hbox (i9-12900), a copy of `1f60faf5` made with `git archive`, in `/home/hbox/lanes/dww-lane-wire`
through `swarm-build`; release profile, default flags, `DSIG_THREADS=8`, one run each:

    python3 apply_patch.py src
    cargo run --release -p dsig-binfield --features opcount --example wire_accounting
    WIRE_OUT=out cargo run --release -p panzk-zkvm --features dsig-field/opcount \
        --example sem_vm_wire_trace -- tree 13 merkle 4096
    WIRE_OUT=out VP_SHAPES=c22 SEMVM_VERIFY_TRACE=1 cargo test --release -p panzk-zkvm \
        --features dsig-field/opcount --lib query_phase_measure -- --ignored --nocapture
    python3 wire_count.py vp_c22.trace.txt \
        --skip dsig-slab/claim-batch/point,binpcs/params,binpcs/root0,binpcs/num_claims,binpcs/point,binpcs/value \
        [--replace dsig-spine/statement=12]

Controls: each trace's permutations sum to the run's `Permutation12` (5,477; 6,027; for
`vp_c22` 44,856 between the first and the last traced event, of 50,079); today's byte framing
replayed on the trace gives the transcript's share (1,373 of 1,417; 3,737 of 3,769; 26,332 of
40,435 measured between transcript events, the rest being other hashing done there); each
stage's leaf permutations equal its distinct fibers times the leaf's blocks, and the traced leaf
indices are the sampled ones sorted and deduplicated (asserted in `wire_count.py`); the 400-bit
recomputation agrees with `accounting::meets` on every row (asserted in `wire_accounting.rs`).

## 9. The switch: plan and log

Lane `lane-switch`, from 2026-12-12. This section is the plan and the running log of the switch
designed above. It is written so that an agent who has not read the conversation that made it can
continue: read sections 0a, 2, 3.3, 4.1 and 6 above, then this section top to bottom; the log at
the end says what is done and what is next.

### 9.1 The rule that shapes the work

`origin/main` passes the fast gate (`scripts/hbox_gate.sh lane-switch <paths>`) after every
commit. So the format changes once (F) but the work is staged:

* **E, expansion**: every proof byte unchanged; the code is put in the shape in which F is a
  change of a few definitions.
* **F, the flip**: one commit; the bytes change everywhere at once, the Lean model with them.
* **S2**: the verifier program (`sem_vm`) rewritten against the new model (rows 10, 11).
* **S3**: sheetpan's in-circuit verifier re-laid (row 12).
* **S4, contract**: what E left only for the old framing goes (labels at call sites, the binary
  system's use of the byte-framed transcript), rows 13 and 14, the notes' counts.

**Control in E** (every commit): the ten digests below identical, from the same `hbox` build
recipe; `pcs::verify_kat::binpcs_verify_kat_file_is_current` passing without rewriting its file;
the gate. For a crate whose proofs none of the ten digests reach (Keccak GKR, Twist, the ring
switch, the lattice wrap, sheetpan, `dsig-agg`), its commit also shows a proof digest from one of
its own deterministic provers, before and after, printed by an example kept out of the tree
(`PINNED_PROOF_DIGEST` serves for Twist). Round trips alone do not show bytes unchanged: a change
made on both sides keeps them green.

**Baseline** (origin/main `e53f56d1`, whose code is `3362fd1a`; hbox i9-12900, `--release`,
`RUSTFLAGS=-C target-cpu=native`, `DSIG_THREADS=8`, deterministic, one run; script
`/home/hbox/lanes/dww-lane-switch/digests.sh <srcdir> <tag>`, which builds
`panzk-zkvm --example sem_vm_bus_profile` and runs it; the hiding pair is the `zk` argument,
`Everyday80`, a digest of the proof's `Debug` rendering, checked deterministic by two runs):

| run | digest (Keccak-256 of the proof) |
|---|---|
| merkle 512, `Classical128` | `fdd883f8aef3d61273d1e9a074963c10956e120445c7ea6e4370618704770e8c` |
| merkle 4096, `Classical128` | `b6b789c9f63331fa587ee999bae9ab7d0bc29325e084c8d80bc399cd28b6917c` |
| merkle 512, `Qrom128` | `e6448c931d7cb43f8da68f46e994c67d5f52bf0d643cb0468cd4c31d2849da68` |
| merkle 4096, `Qrom128` | `bb91a886b3d34d0deb764801fd44222c5790ea03183649adebd23803e7aeafe1` |
| tree 10, `Classical128` | `e5dd14da29a4f1976fbfd62b1729c41d2e4dcdee9fa3e50b0501a81136b7641b` |
| tree 13, `Classical128` | `64800a9191cc55a39e92d9a488441bdb8f06e5cf2fca793a6ecad30a4e134e1c` |
| tree 10, `Qrom128` | `2e371634f4e8dca034150a0fec2b3cab3c15f0ee57aa3750a34a3bb352364e5b` |
| tree 13, `Qrom128` | `43c351b988be440eaee66969c808c5108e7ac20bcf1bcf327b4ba82a3c194b03` |
| tree 10, hiding | `7276c2009514c7dfc686acce2999ba7defeb6596de05bd0abe95c3c23ad100b9` |
| merkle 512, hiding | `b69c754622dd3b8f9a4a0262516e85ebb50f699e3ed1d626457219a0cc43ef54` |

The verdict baseline for F (section 6's first paragraph) is taken before F, not now: the 51
known-answer verdicts, the six tampered proofs per shape of `sem_vm_query_tests.rs`, and each
coprocessor's refusal tests, by name and count.

### 9.2 E, the expansion, in commit order

**E1. One transcript interface, typed and word-level.** The design (decided here; a successor
may change names, not the shape):

* `dsig-field` gains a trait both transcripts implement, `WordChannel`: `absorb_words(label,
  &[u64])` and `draw_word() -> u64`. On `dsig_field::Transcript` they are `absorb(label, le
  bytes)` and `next_u64()`, so the bytes are today's: every field element of the tree is already
  whole little-endian words (`GF(2^64)` 8 bytes, `GF(2^320)` 40, `Fp` 8, `Ext5` 40). `FromXof`
  is restated over the trait (`from_channel`; its impls only call `next_u64`). The sum-check
  helpers (`prover_round`, `verifier_round`, `verify_rounds`, `transcript_channel`,
  `prove_multivariate`, `prove_product`, `libra`) become generic over it. Prime-field callers
  that pass `&mut Transcript` compile unchanged.
* `BinTranscript` implements `WordChannel` and gets typed methods, each a label and a typed
  value: `absorb_gf64`, `absorb_ext` (exist), `absorb_words` (counts, indices, parameters: the
  call sites that absorb `x.to_le_bytes()` today), `absorb_count`, `absorb_digest(&BinDigest)`,
  `absorb_app_digest(&Digest50)` (an application digest absorbed on a binary transcript, e.g.
  `dsig-agg`'s envelope binding: 7 words zero-padded after F), `absorb_small(&[u8])` (parameters
  that are one byte each today: tag bytes, `[tier as u8]`; one word each after F),
  `absorb_header(&[u8])` (a byte string of the header, wire.md 2.2: the context, a layout or
  descriptor until it is words, an external proof-of-work header), and the draws
  `challenge_gf64`, `challenge_ext(s)`, `challenge_index`, `draw_word`. `find_pow_nonce` moves
  onto `BinTranscript` (it is `inner().find_pow_nonce` today). A prime-field or lattice protocol
  on a binary proof's transcript (wire.md 2.4: `dsig-slab/src/piop.rs`, the ring-switch seam,
  `symphony_tick.rs`, the lattice wrap) is written against `WordChannel` and is handed the
  `BinTranscript` itself, not `inner_mut()`.
* What each method absorbs in E is exactly today's `absorb(label, bytes)` of the value, so a
  rewrite of a call site from `t.absorb(L, &n.to_le_bytes())` to `t.absorb_count(L, n)` is
  byte-identical by definition; the risk is only a call site whose bytes are not what the method
  produces, which the digests catch where they reach.
* Done when `BinTranscript` has no `absorb(&[u8])`, no `inner()`, no `inner_mut()`, and no call
  site outside `dsig-binfield/src/transcript.rs` builds the bytes a transcript absorbs. Open,
  decided at the crate: the lattice wrap's bit-packed `GF(2^162)` slices (`labinius71.rs`
  `pack_gf162_slice`) are not whole words; they pass as `absorb_header`-shaped byte strings
  (length word, then bytes) unless reading the wrap shows a word encoding as cheap.

Commits, bottom up, each compiling the whole tree:

| # | crates | owner |
|---|---|---|
| E1a | `dsig-field`: `WordChannel`, `FromXof` over it, the sum-check helpers generic | lane-switch |
| E1b | `dsig-binfield`: the typed `BinTranscript`; `pcs.rs`, `pcs_fiber_pads.rs`, `zk_*.rs`, examples, tests (`pcs_uniform.rs` and `pcs_fiber_pads.rs` are lane-hiding-opening's: lock per edit) | lane-switch |
| E1c | `dsig-slab` (33 files: every coprocessor, `slab.rs`, `claim_batch.rs`, `piop.rs`, `zk.rs`, `twist.rs`) | helper A |
| E1d | `dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch` | helper B |
| E1e | `dsig-agg`, `dsig-compress` | helper B |
| E1f | `dsig-sheetpan`, `panzk-zkvm`, `panzk-xorand`, `panzk-passkey`, `panzk-zktls`, `panzk-voleith`, `dsig-vulkan`, `hfhss/spikes/fhe_native`, `onion`, `qsag` users | helper C |
| E1g | remove `BinTranscript::{absorb, inner, inner_mut}` | lane-switch |

**E2. One digest alias.** In `dsig-binfield`: `pub const BIN_DIGEST_BYTES: usize =
DIGEST_BYTES` (50), `pub type BinDigest = [u8; BIN_DIGEST_BYTES]`, `BinMerkleTree =
MerkleTreeN<BIN_DIGEST_BYTES>`, and the leaf, node, batch and opening functions at that width
(`hash_field_leaf_n`, `hash_node_n`, `hash_nodes_batch_n`, `root_from_opening_n`, all in
`dsig-field` since `617ea996`). Every class-B site of wire.md 4.1 (file and line in
`wire/helper-inventory.md`) names the alias; no literal `50`, `54`, `58` stays in class-B code
(Keccak GKR's `prover.rs:33-57`, the decoders in `pcs.rs`, `zk_ligero.rs`' `digest_bytes` byte,
sheetpan's `circuit_layout.rs:964-985`, `step.rs:45`, Twist's tag byte `50`). Application
digests (`Digest50`, sheetpan's nullifier tree and step key) are not touched. Byte-identical
because `MerkleTree` is already `MerkleTreeN<50>`. Per crate, one commit each, the same owners
as E1 (it touches the same files).

**E3. One place each for the serializers and the opening's statement binding.**
`BinPcsProof::{to_bytes, from_bytes}` already are; the slab's opening wire (`SPO2`,
`SlabOpening`) and each class-B proof's `to_bytes` get one writer and one reader built on shared
word and digest primitives, so that F changes the primitives. `pcs.rs` `bind_pcs_statement`
splits into the two kinds F distinguishes: a bare opening binds its statement; an opening inside
a proof takes a value the slab's binding returns (`BoundStatement`: the root and descriptor it
absorbed), which in E still absorbs today's bytes and in F absorbs nothing. Owner: lane-switch.

**E4. The canopy-path encoding, not the default.** `BinPcsParams` gains the encoding (merged
0, canopy 1); the descriptor writes `/canopy` only for encoding 1, so default bytes do not move
(as `/coset` does). The proof's tree openings carry, per stage, the canopy digests left to right
and per sampled query, in drawn order with repeats, its fiber and `h_s - c_s` siblings
(wire.md 3.3); `open` and `verify` branch on the encoding; `to_bytes`/`from_bytes` encode it.
Tests: the round trip at a plan shape; refusals (a changed canopy digest, a changed sibling, a
changed fiber, a proof of one encoding verified under the other, a truncated path), each shown
to pass with its check switched off. Lean: `rootFromPaths` beside `rootFromOpening` in a new
unlocked file (`Dsig/Spine/BinPcsPaths.lean`), with the statement that both accept exactly the
leaf sets consistent with the root (an instance, and a tooth: a path with one sibling changed is
refused), so E does not re-lock `BinPcsVerify.lean`. Owner: lane-switch.

**Before F**, also: a generator for Twist's hand-pasted known answers (row 6a:
`TwistEndToEndChar2.lean:180-301`, `dsig-twist/src/tests.rs:443-461`), written and shown to
reproduce today's file byte for byte; the verdict baseline of 9.1.

### 9.3 F, the flip, in one commit

File by file (rows of section 6; each item changes a definition E isolated):

* `dsig-binfield/src/transcript.rs`: `BinTranscript` holds a `dsig_field::Duplex`; labels are
  ignored; `absorb_words` / `absorb_gf64` / `absorb_ext` / `absorb_count` absorb words,
  `absorb_digest` six words, `absorb_app_digest` seven, `absorb_small` one word a byte,
  `absorb_header` a byte string; `new(context)` absorbs the format word `"dsig/w1\0"` and the
  context; draws are `Duplex::draw`; `find_pow_nonce` is `Duplex`'s; `align()` flushes the
  pending block (the coordinator's rule: **an opening inside a proof starts on a block
  boundary**, at most one permutation a proof, so a program verifying it resumes from 25 state
  words with nothing pending; recorded in 2.3 when built). `WordChannel` on the duplex.
* `BIN_DIGEST_BYTES = DIGEST48_BYTES`.
* `pcs.rs`: the descriptor as words (2.3 item 3, with the encoding and the domain offset);
  `Subspaces::on_coset` the one domain (`BinPcsParams` default offset the coset's,
  wire.md 5); the binding rules of 2.3 (bare: items 1 to 3, the claim count, points and values,
  the root; inside a proof: nothing); grinding and query indices as 2.4 (the first drawn word is
  the grinding word, the indices the low bits of the words after it); `to_bytes` in words
  (`u64` counts, nonce always present, no `BPOW` trailer).
* `accounting.rs`: digest bits 384 for the binary rows (`STANDARD128.digest_bits`, the
  envelopes); `pcs.rs` `bytes_with` and `pcs_plan.rs` `shortest_folds` at 48 bytes and per
  encoding; rows carried unchanged (if `/home/hbox/lanes/dww-lane-wire/out/rows_diff.txt` exists
  and is non-empty, it is reported, not acted on).
* The hiding openings (`zk_basefold.rs`, `zk_ligero.rs`, `zk_pcs.rs`, `zk_bitpcs.rs`,
  `zk_wire.rs`): on the duplex; `Standard128` digests 48 bytes (`D50`/`M50` to `D48`/`M48`, the
  proof's `digest_bytes`, the `ZKBF` wire version); `Everyday80` keeps 32.
* `dsig-slab`: `push_claims` (and the lattice wrappers') take the transcript and absorb the
  count, points and values of what enters (9.5, the transcript review's finding 1), with the
  regression `external_claim_points_are_bound_before_an_inside_opening`;
  `slab.rs` `bind` writes the header of 2.3 (format word, context, descriptor
  words, layout words, program digest, public values, root); `claim_batch.rs` `bind_claims`
  absorbs the count and the values, not the points; the opening inside the proof aligns and
  binds nothing.
* Row 8, the bare openings: Keccak GKR, Twist (`UmemRoot::D48`, tag byte 48), the BitZ bridge,
  `dsig-agg` `batch.rs`/`envelope.rs`, `dsig-compress` tests.
* `panzk-zkvm` `sem_vm.rs`: the statement after the header (program digest six words);
  `binpcs_opening_input` hands over 25 state words (no pending words, by the alignment) in place
  of a byte position.
* Lean: `Dsig/Spine/BinPcsVerify.lean` computes on the new bytes (`Transcript` as the duplex of
  `Dsig/Emit/Duplex.lean`, `bindStatement`, `coins`, `descriptor`, `decodeProof`, `hashNode`,
  `hashLeaf*` at 48, `twBases` with the offset), `BinPcsVerifyEval.lean`,
  `BinPcsVerifySound.lean` (`verify_accept_binPcsVerifyAt`, `verify_opening_sound` re-proved),
  `Batch.lean` envelopes at 384, `BinPcsPlan.lean`, `BinZkPlan.lean:68`, the generated
  `BinPcsShipped.lean`, `BinZkShipped.lean`; `SheetpanIvcBridge.lean`'s union bound follows the
  opening; re-lock each changed locked spec. Built whole on bb2's shared tree.
* Gate: the lines for the verifier program (`sem_vm::query_tests`, `sem_vm::transcript_tests`
  inside "sem_vm library, ...") and for sheetpan are skipped, each with a comment naming this
  lane, the date and what restores it (S2, S3). Nothing else is skipped or ignored.

Order inside the commit's preparation: the Rust and Lean changes; round trips and refusals at the
new format pass; only then the pinned artifacts below are regenerated.

### 9.4 Pinned artifacts and what regenerates them

| artifact | when | command |
|---|---|---|
| `dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean` (53 roots and proofs) | F | `DSIG_WRITE_BINPCS_KAT=1 cargo test -p dsig-binfield --lib -- pcs::verify_kat::binpcs_verify_kat_file_is_current`; the Lean verdicts by `lake exe dsig-kats` on bb2 |
| `pcs_plan_rows.rs` and `Dsig/Spine/BinPcsShipped.lean` (rows unchanged, envelopes at 384) | F | `cargo run -p dsig-binfield --example binpcs_plan_table -- write` |
| `zk_basefold_plan_rows.rs` and `Dsig/ConcreteSecurity/BinZkShipped.lean` | F | `cargo run -p dsig-binfield --example zk_basefold_plan_table -- write` |
| Twist: the `BEGIN/END generated by kat.rs` regions of `Dsig/Piop/TwistEndToEndChar2.lean` and `dsig-twist/src/tests.rs` (`katU` .. `katLaneEvals`, `val_eval`, `inc_eval2`, `PINNED_PROOF_DIGEST`) | F | `DSIG_WRITE_TWIST_KAT=1 cargo test -p dsig-twist --lib -- kat::twist_kat_regions_are_current` (`c6bde8f1`), then the Lean file on bb2 |
| `panzk-zkvm/artifacts/sem_vm/book_digests.txt` (book digest at the commitment's width) | F | `SemVmBookDigest.emitBookDigests` (`sem-vm-artifacts` of `ZkvmEmit`) |
| `vp_*.sembook` (22), `vp_*.qpplan` (11), `tx_*.txplan` (11), `tx_*.sembook` (7) | S2 | `emitQpArtifacts` (`SemVmQueryPhase.lean`), `emitTxArtifacts` (`SemVmTranscript.lean`) by `lake env lean --run` on bb2 (structure.md section 9 has the recipe) |
| `digest50_climb.sembook` and its SHA-256 in `sem_vm.rs` | S2 | `panzk-zkvm-emit sem-vm-artifacts` |
| spec-lock hashes of `BinPcsVerify.lean`, `BinPcsVerifyEval.lean`, `BinPcsVerifySound.lean`, `BinPcsPlan.lean`, `BinPcsShipped.lean`, `BinZkPlan.lean`, `BinZkShipped.lean`, `BinPcsAffine.lean` | F | `python3 scripts/check_lean_spec_lock.py --lock <path>`, then `--check` |
| `panzk-passkey/tests/proof_budget.rs:14` (ceiling 338,000 B) | F | not regenerated: checked against the new size |
| sheetpan's recursive-verifier layout and any pinned `SLBC` of it (the nullifier tree's stay) | S3 | by hand, then its light tests; heavy end to end once on hbox or bb2 |

Not pinned here and unchanged: `DuplexKatData.lean`, the prime-field known answers
(`PiopKatData.lean`, `PiopZkKatData.lean`), the books of programs (`*_SEMBOOK_SHA256`: they hold
no digest of the binary system).

### 9.5 Log

* 2026-12-12: plan written (this section); baseline digests recorded (9.1). Next: E1a.
* E1a landed (`ebb70c9c`): `WordChannel`, `FromXof::from_channel`, the sum-check helpers
  generic. E1b0 (`6e84300b`): the typed `BinTranscript` and `BinDigest` / `BinMerkleTree` /
  `bin_hash_node` / `bin_root_from_opening` / `BIN_DIGEST_BYTES`; `WordChannel` gained
  `absorb_bytes`, `challenge_bytes32` and (for `dsig-whir` under the ring switch, asked by
  switch-b) `find_pow_nonce`. E1b (`20219638`): `dsig-binfield`'s call sites typed. Each with
  the ten digests identical and the gate green.
* Helpers running (briefs in the lane's scratch directory, `brief-helper.md`,
  `brief-lean-paths.md`): switch-a E1/E2 in `dsig-piop` (the deferring PIOP generic) and
  `dsig-slab`; switch-b in `dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch` (and `dsig-whir`
  generic), `dsig-agg`, `dsig-compress`; switch-c in `dsig-sheetpan`, `panzk-*`, `dsig-vulkan`,
  the onion and cap-fold users; switch-lean the Lean half of E4 (`Dsig/Spine/BinPcsPaths.lean`:
  `rootFromPaths`, `Consistent`, soundness and completeness of both encodings, the paths up to
  a `hashNode` collision).
* The control script is `/private/tmp/claude-501/s/490505705692/scratchpad/lane-switch/control.sh
  <name> [--as f p] paths` (origin/main plus paths, built and run on hbox under a lock, compared
  with 9.1); `digests.sh` on hbox in `/home/hbox/lanes/dww-lane-switch`.
* `f7bf3049`: `WordChannel::find_pow_nonce`. `8447b1ad`: E2 of `dsig-binfield` (every class-B
  digest, tree, opening check and width in the crate by the alias; `squeeze_bin_digest` the one
  squeeze; `STANDARD128.digest_bits` tied to `BIN_DIGEST_BYTES`). Both with the ten digests
  identical and the gate green.
* E4 in Rust is in `dc0b956d`, a commit named "checkpoint" made outside the lanes at 16:36
  that swept the whole working tree (it also carried in-flight helper edits in `dsig-agg`,
  `dsig-ring-switch`, `dsig-whir`, `dsig-slab`, `dsig-twist`, two scaffolding tests
  `tests/zz_switch_b_digest.rs`, and `dreggference-node/tests/total_system.rs`, which is no
  lane's). The E4 files there are byte-identical to the ones lane-switch gated: control (ten
  digests identical) on origin/main `22e9ccf8`-era plus them, and `scripts/hbox_gate.sh` on
  `22e9ccf8` plus them, 17 of 17. What E4 is: `OpeningEncoding::{Merged, CanopyPaths}`,
  `BinPcsParams::{with_encoding, canopy_depth}`, descriptor suffix `/canopy`,
  `BinPcsProof::canopies`, the `BCAN` trailer, `canopy_path_openings`, `verify_canopy_paths`,
  `OpenedFibers::rebuild_openings`, `MerkleTreeN::path`, `bin_climb_path`, a test-only
  `check_on` switch, and the test `pcs::tests::canopy_paths_round_trip_and_each_refusal_is_its_check`.
  The Lean half landed in `68db5d39` (switch-lean): `Dsig/Spine/BinPcsPaths.lean` with
  `rootFromPaths`, `Consistent` (a pruned tree), `rootFromOpening_sound`,
  `rootFromOpening_complete`, `rootFromPaths_sound`, `rootFromPaths_complete`,
  `opening_iff_paths`, instances and teeth, whole default target built on bb2 (937 jobs),
  spec-locked. Two departures, both forced: a collision is `CollisionAmong S` over a finite list
  of node pairs computed from the inputs (an unrestricted "or there is a collision" is always
  true), and canopy completeness needs no hidden subtree above depth `c` (`FullTo c`), so the
  equivalence is stated against the committed full tree. Not proved: that `pathsPairs` is the
  list of `hashNode` calls the Rust verifier makes.
* switch-a done: `fdbacd16` (`dsig-piop`'s deferring PIOP generic over `WordChannel`; its two
  known-answer tests pass unrewritten); `dsig-slab`'s E1/E2 is in `dc0b956d`, byte-identical to
  what switch-a gated (control ten of ten, gate 17 of 17 on `ba2fdd63` plus its 21 files). Its
  `absorb_header` sites: `slab.rs` `bind` (layout descriptor, pcs-params descriptor, statement),
  `zk.rs` `bind_statement`, `piop.rs` (map descriptor), `twist.rs:158, :333, :460` (coprocessor
  descriptors; `:460` carries `final_root`'s tag and bytes inside a header string until F),
  `wiring.rs:1426, :1501` (constraint lists with one-byte fields). **Open, decide before E1g**:
  `dsig-slab/src/twist.rs:573` `boundary_opening_transcript` still calls `t.absorb(b"root",
  &root.to_bytes())` (a tag byte and the digest in one message); switch-b's `UmemRoot::absorb`
  splits tag and digest into two messages, so using it there moves bytes. Proposed: a typed
  `UmemRoot` absorb that keeps one message in E and becomes the tag word plus the digest words at
  F. The control's shared hbox target once linked a stale `dsig-piop` build after a source sync
  (mtimes); touching the sources fixed it.
* switch-b done except `dsig-compress`: `bb081613` (`dsig-keccak-gkr`); `dsig-twist`,
  `dsig-ring-switch` with `dsig-whir` (generic over `WordChannel`), `dsig-agg` are in
  `dc0b956d`, each shown byte-identical (ten digests, and each crate's own proofs before and
  after: Keccak GKR three proofs, `PINNED_PROOF_DIGEST` and five Twist proofs, five ring-switch
  and WHIR proofs, four `dsig-agg` proofs) and gated; `2f180480` removed its two scaffolding
  tests. Twist's root tag is `UmemRoot::TAG_D50 = BIN_DIGEST_BYTES`. Open from switch-b: Keccak
  GKR's boundary statement is a header byte string; in the committed path it is a class-B root
  and should be `absorb_digest` at F, which needs `prove`/`verify` to take a typed statement
  (signatures in `dsig-slab`, `dsig-sheetpan`, `dsig-vulkan`). **`dsig-compress` is not started**
  (`labinius71.rs` about 152 sites, clone-per-nonce written back through `inner_mut`; `wrap.rs`,
  `bridge.rs`, `slab_circuit_slbz.rs`, tests, examples): a fresh helper with `brief-helper.md`.
* switch-c done: `885f6399` (`dsig-sheetpan`); `panzk-xorand`, `panzk-passkey`,
  `sem_vm_query_tests.rs` in `dc0b956d`, each shown byte-identical by their own proofs and the
  ten digests; control and gate on `68db5d39` cover the tip. No call sites needed in
  `sem_vm.rs`, the Twist-root holders, `panzk-zktls`, `panzk-voleith`, `dsig-vulkan`,
  `hfhss/spikes/fhe_native`, the onion stamps, cap-fold. Its `absorb_header` sites:
  sheetpan's tests (a boundary statement, the 130-byte statement), `panzk-xorand` `simd.rs`
  assertion forms (bytes and 32-bit fields), and `absorb_header(b"moved", &[])` in
  `tree_opening_moved` (an empty header item still moves the opening's start after F).
* Gate tooling: `scripts/hbox_gate.sh` exited silently with an empty log when the `hbox-gate`
  lock was contended (`head -1` cut the lock's output under `pipefail`); fixed upstream in
  `42ee9947`. Before that fix, a run whose log is empty did not run: lane-switch reran those.
* Remaining for E, in order: helpers' crates to land (switch-a `dsig-slab`, after `fdbacd16`
  for `dsig-piop`; switch-b `dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch` with
  `dsig-whir`, `dsig-agg`, `dsig-compress`; switch-c the rest after `885f6399` for sheetpan);
  E1g (remove `BinTranscript::{absorb, inner, inner_mut, next_u64}` and the 50-byte re-exports
  `MerkleTree`, `hash_leaves`, `root_from_opening` of `dsig-binfield/src/merkle.rs`, once no
  caller is left: `grep -rn` across `dsig-v2/crates panzk/crates onion qsag hfhss`); E3 (one
  word/digest writer and reader for `BinPcsProof`, `SPO2`/`SlabOpening` and the other class-B
  `to_bytes`; `bind_pcs_statement` split into bare and inside-a-proof with a `BoundStatement`
  the slab's `bind` returns); the Twist known-answer generator (row 6a); the verdict baseline;
  then F.
* (Superseded next-steps note, kept for the design of E4 it records:) E2 of `dsig-binfield` (in the gate); then E4 in Rust: `BinPcsParams`
  gains the encoding (descriptor `/canopy` only for encoding 1); per drawn query and stage, its
  fiber (later stages without the one symbol folded from the stage before) and `h_s - c_s`
  siblings, `c_s = min(h_s, ceil(log2 queries))`; per stage the `2^c_s` canopy digests
  (`MerkleTreeN::level`); the verifier runs `OpenedFibers::rebuild` on one query at a time
  (refactored to take the openings, not the proof), checks each path against its canopy node,
  hashes each canopy to its root once; on the wire under today's format the canopies go in a
  trailer after the proof-of-work trailer (F puts a canopy count in every tree opening). After
  the helpers: E1g (remove `BinTranscript::{absorb, inner, inner_mut, next_u64}` and the
  50-byte re-exports in `dsig-binfield/src/merkle.rs`), E3.
* 2026-12-12, lane-switch (distilled continuation, the coordinator's decisions):
  * The rule for E: it moves no byte, so whatever would split or reorder a message waits for F.
    So `dsig-slab/src/twist.rs:573` (`boundary_opening_transcript`: a tag byte and the root in one
    raw message) stays a header string until F, like `twist.rs:460` (`final_root`'s tag and bytes
    inside a header string). **F changes both**: the root is absorbed as six words where it is
    sent, the tag as one word.
  * Keccak GKR's boundary statement stays a byte string (`absorb_header`) in E and is not made a
    typed root: it is a root only in `dsig-compress`'s wrap (`wrap.rs:386`, the lattice
    commitment's `to_wire_bytes`); in `dsig-slab` it is a constant (`b"dsig-spine/keccak"`,
    `b"dsig-spine/keccak-in-place"`), in `symphony_tick.rs` a statement, in tests a literal. **At
    F** it is a header item where it is a constant or statement, and where it is a root that the
    proof already absorbs where it is sent, the statement does not absorb it again.
  * `dsig-compress`: helper `switch-d`, briefed with `brief-helper.md` (running).
  * E3a (lane-switch): `dsig-binfield/src/wire.rs`, the one `Writer`/`Reader` of the binary
    system's proof bytes (`COUNT_BYTES` = 4; F: 8), `BinPcsProof::{to_bytes, from_bytes}` on it;
    `pcs::BoundStatement` (made by the slab's `bind`, which returns it) and the bound entry
    points `open_bound`, `open_bound_with_canopy`, `open_bound_with_external_pow`,
    `verify_bound`, `verify_bound_with_external_pow`, which the slab now uses for every opening
    inside a proof. In E they absorb the bare opening's bytes and check that the bound root and
    parameters are the opening's; **at F** `bind_statement` under `Binding::InProof` absorbs
    nothing and calls `align()`, so the alignment the outside review asks for (after
    `consolidate`/`consolidated`, before both the internal and the external proof-of-work route,
    prover and verifier) is one place, not a convention at five call sites. Not yet routed:
    `SlabVerifier::opening_claims`, which leaves the transcript where the bare `pcs::verify`
    starts for the `sem_vm` program (S2 changes both together).
  * E3b: a helper moves `dsig_slab::wiring::codec` and the other class-B serializers onto
    `wire.rs` (brief `brief-e3.md`).
  * The outside review (`docs/review/2026-12-12-astra/report-t1b-header-canopy-accounting.md`,
    read at `117398aa`, before E4 landed): no finding; its conditions on F are taken as F's (the
    two hash-kind words stay among the program-fixed header words; the program digest is six
    words, not the seven of `absorb_app_digest`; encoding and offset are descriptor words; the
    descriptor-uniqueness check over the shipped rows redone for the word descriptor; the
    alignment in every inside-a-proof route). Its five pre-flip tests are planned for F; which
    are adopted and how each can fail is recorded when F is prepared. F is not pushed until the
    coordinator says the transcript review (`report-t1a-transcript.md`) is in.
  * E3a landed `ef190c20`. The canopy encoding's deterministic test the review asked for landed
    `147a50b2` (`pcs::tests::canopy_paths_match_merged_on_repeats_collapses_and_full_canopy`:
    a repeat, a collapse after a fold, `c = h`, each refused at its path when one copy differs;
    the merged encoding accepts the same honest openings at the same indices; a `cfg(test)` hook
    in `draw_queries` replaces the drawn indices, the transcript still draws them).
  * `dsig-compress` done by switch-d: `5220df07` (`dsig-lattice-pcs`'s openings generic over
    `WordChannel`, the wrap, the bridge, `slab_circuit_slbz.rs`, tests, examples, and one
    `LinearForm` impl in `dsig-piop`), `a89ad3da` (`labinius71.rs`); control ten of ten, gate,
    and 17 of the crate's own proofs identical (`switch-d/own-before.txt`, `own-after2.txt`).
    **Changes at F** from it: the 61-bit-packed ring71 roots and commitments, the 162-bit
    `GF(2^162)` slices, the signed parities and the bridge's 34-bit counts are header byte
    strings now (a word encoding would move bytes); `outer_lab.rs:913` (a `u32` round and a `u8`
    nonce in one record), `labinius71.rs:1871` (the row index as 4 bytes), the ring71 samplers'
    `(domain, label)` absorbs (`ring71.rs:882, 953, 1019, 1027`); six empty separators in
    `labinius71.rs` are `absorb_words(label, &[])`, which absorb nothing after F (decide at F
    whether a zero word is wanted there; nothing follows from them today but the label).
  * The Twist generator, switch-f, `c6bde8f1`: `dsig-twist/src/kat.rs`; reproduces both files
    byte for byte; the honest replay is tied to the verifier (equal next draw, claim points are
    segments of `katU`, the mutated proof refused with `MainSumcheck`); teeth shown. switch-f
    noted `check_lean_spec_lock.py --check` failing on `BinPcsVerify.lean`,
    `BinPcsVerifySound.lean` and `SemVmRefine.lean` at the time (other lanes' changes; the gate's
    spec-lock line passed on its overlays).
  * E1g landed `05045a4f`: `BinTranscript` has no `absorb`, `inner`, `inner_mut`, `next_u64`; the
    50-byte re-exports of `dsig-binfield/src/merkle.rs` are gone (`bin_hash_leaves` for
    `zk_pcs.rs`); `twist.rs:573` an `absorb_header` with today's bytes; the whole workspace
    checks on hbox.
  * Not changed in E, nothing to do at F: `dsig-binfield/src/zk_wire.rs` (the hiding proofs'
    codec) already writes 8-byte counts and its digests through the alias.
* 2026-12-12, the outside review of the transcript (`docs/review/2026-12-12-astra/report-t1a-transcript.md`,
  read at `117398aa`). **Finding 1 reproduced by reading** the code at `05045a4f`:
  `SlabProver::push_claims` / `SlabVerifier::push_claims` (`dsig-slab/src/slab.rs`) take any
  `(z, v)` of the right length and absorb nothing; `dsig-slab/tests/slab.rs`
  (`the_opening_batches_its_claims_and_rejects_what_does_not_hold`) pushes points drawn from an
  RNG; today they are bound only by `claim_batch::bind_claims` (points and values, two claims or
  more, or a tiled layout) and, for one claim on a plain layout, by `bind_pcs_statement`. F as
  planned removed both, so it must not ship as planned. wire.md 2.3 and 2.5 are corrected above.
  **Decision (lane-switch): a claim from outside is bound where it enters.** At F,
  `push_claims` takes the transcript and absorbs the count, each point and each value before
  returning (the slab's two, and the lattice wrappers' four: `dsig-compress/src/wrap.rs`
  `push_claims` of the prover and the verifier, `labinius71.rs` at the two pairs); coprocessor
  claims (`run`) keep the values-only rule of the claim batch. It holds by construction: the
  only way a claim reaches the slab other than `run` is `push_claims`, and it cannot be called
  without the transcript. (The other choice, a claim type only transcript code can make, would
  need every external caller to change what it computes; the external claims are legitimately
  external: an anchor, a batch reduction's output, a test's points.) Not in E: the absorb moves
  bytes. With F: the review's regression `external_claim_points_are_bound_before_an_inside_opening`
  in `dsig-slab/tests/slab.rs`, shown to fail with the absorb removed.
  **Audit: every other entry by which a claim, a weight, an index or a shape reaches the batch or
  an opening without a coprocessor's transcript**, with what binds it after F:
  * `take_claims` then `push_claims` (a caller's own batch reduction): the reduced claims are
    absorbed again on entry. Sound, a few words dearer.
  * The word claim (`WordClaim`, indices and coefficients): reaches only the bare entry points
    (`open_with_words`, `open_with_coins`, `verify_with_words`; callers `pcs_uniform.rs`,
    `pcs_fiber_pads.rs` tests, `examples/zk_opening_profile.rs`); the bound entry points of E3a
    take no word claim. Bare binding absorbs the term count, each index and coefficient, the
    value (2.3). Unchanged at F; if the uniform plan moves inside a proof (hiding.md 8 item 5)
    it gets a bound variant only with its terms absorbed or verifier-derived.
  * The hiding mode's linear queries (`zk_ligero.rs` `bind_trace_statement`, `zk_basefold.rs`
    analogue): the slab's queries are reconstructed by the verifier (`hidden.rs` `Recorder`),
    the public trace openings bind parameters, root, point, value and every query's term count,
    slot, coefficient and value. **F keeps that binding** (it changes the hiding openings' digests
    and wire version only), so no pre-bound hiding entry point is introduced and nothing becomes
    unbound; dropping the rebinding later needs the bare/pre-bound split first.
  * Twist's boundary openings (`dsig-twist/src/umem.rs` through `pcs` and `zk_bitpcs`; the
    slab's `boundary_opening_transcript`, a fresh transcript): bare, full binding kept.
  * The BitZ bridge and the ring-switch seam (`bitz_bridge.rs` mask and data openings,
    `seam.rs`): bare `pcs::open`/`verify`, full binding kept; the bridge absorbs its external
    prime claim before its messages.
  * Keccak GKR's boundary statement: a header item at F (above).
  * The `sem_vm` verifier program's opening (`SlabVerifier::opening_claims`, then the bare
    `pcs::verify` the program models): bare until S2; S2 must route it like the slab's.
  * Coprocessor claims (`run`): points derived from challenges and the layout (the review
    followed every slab coprocessor and found none taking a point from the proof).
  The hold on F is lifted with this in it (coordinator).
* 2026-12-12, E3b by switch-e: `a39014d9` (`dsig_slab::wiring::codec` deleted; every slab
  coprocessor, sheetpan's six proof modules and `panzk-xorand` on `dsig_binfield::wire`),
  `2296368d` (`SPO2`, `ClaimBatchProof`, `SLP1`/`SLB1`), `a2d981c9` (Keccak GKR's three proofs;
  the variant tag and the one-byte `log_instances` are `flag`s: accepted), `15069a1a` (Twist's
  three proofs), `d1932dc4` (sheetpan's `SSP1`, `SSA1`); each with the control ten of ten, the
  crate's own proof digests identical before and after, the gate. Left hand-written, edited
  directly at F: `dsig-slab/src/zk.rs` (`ZKO2`, `ZKB1`: an `Everyday80` root of 32 bytes beside
  the hiding tail's own encoder) and `dsig-twist/src/params.rs` `UmemRoot`/`UmemBoundary` (a tag
  byte and a 32- or 50-byte root; F makes them `D48`, tag 48). `dsig-ring-switch` has no proof
  serializer; `dsig-agg`'s encoders write statement and hint bytes, not proof bytes.
* **The verdict baseline** (9.1), origin/main `a3b8d65d` (E complete but E3b's last commit),
  hbox, release: `/private/tmp/claude-501/s/490505705692/scratchpad/lane-switch/verdicts.sh`, 280
  named tests (`verdicts/base-names.txt` beside it; the log `verdicts/base-a3b8d65d.log`): 273
  ok, 6 ignored by their own attributes (measurements), 1 failing:
  `dsig-slab` `word_ops::tests::lean_wprg_word_and_mul_codec_roundtrip_and_negative_checks`
  (its `bad_id_arg` case), which fails the same at `5220df07`, before E3b: not this lane's, not
  in the gate. After F the same script must give the same names with the same verdicts, with
  the known answers regenerated; the 51 known-answer verdicts are inside
  `pcs::verify_kat::binpcs_verify_kat_file_is_current` (counted in the data file's verdicts).
* **The expansion is complete** with this: E1 (a-g), E2, E3 (a, b; two serializers left for F
  above), E4 (Rust, Lean, the canopy test on chosen queries), the Twist generator, the verdict
  baseline. Next: F, as 9.3 says, with the transcript review's fix (push_claims binds what
  enters) and the header review's conditions in it.
