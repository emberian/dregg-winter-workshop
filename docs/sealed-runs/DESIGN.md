# Sealed agent runs: one proof for a tree of notarized requests

2026-12-12. Tree state `3efe45e2`; pqtlsn read at `16cd32e` (read only). Tags: **[M]** measured by
this note (machine, threads, runs stated), **[M-o]** measured by another note of this repository
(named), **[C]** counted from code or from a published parameter, **[E]** estimated (the
assumption is stated), **[R]** read in a paper or document.

What this note is: a verdict on zkAgent, a definition of a sealed run with the layer that supplies
each property, what one proof over a tree of exchanges needs with and without recursion, what it
costs in today's machine, and what to ask of the notary. Nothing here is built except the
measurement of section 5.

## 0. Verdict on zkAgent (ePrint 2026/199), on its own terms

**What was read.** `~/paperbin/zkagent-2026-199.pdf` (28 pages, made 2026-05-01), whole. ePrint
lists a later revision, the last of three, dated 2026-09-13 ("Major revision. ACM CCS 2026"); its
PDF answers a plain fetch and a live crawl with 403. The search service's cached text of that URL
(`~/paperbin/zkagent-2026-199-later-revision-1047x-exa-cached-2026-12-12.txt`) is another
revision: same sections, appendices and citations, other numbers, and its abstract is the one the
ePrint page showed today beside the 2026-09-13 date. I take it for the current one and compared
it with the May PDF on every passage this verdict rests on (threat model, tool binding, the
soundness statement, implementation, results); I did not read it whole. Numbers below are the May
PDF's, with the later text's in brackets where they differ.

**What is proved.** Given a commitment `c_W` to model weights and a commitment `c_τ` to a token
transcript, four things (Appendix G, "End-to-end soundness statement"): every model-generated
position is the decoding of the committed model's logits on the prefix before it; every tool-call
span parses uniquely under a public grammar (Coral, ePrint 2025/1420); every tool-observation span
is the output of the claimed tool, by a zkTLS proof (Garble-then-Prove, USENIX Security 2024) for a
network tool or an SP1 proof for a sandbox tool; and the subproofs speak about the same committed
transcript (subset-evaluation claims on its multilinear extension). The model is the *quantized
integer circuit* at `Q = 20` bits, not the floating-point model.

**Who proves.** The model provider. The threat model (section 2.6) has one adversary, the provider
that hosts the model and the server-side tools; the client is the verifier, runs the agent loop
and is trusted, as are its local tools ("inherently trusted and excluded from the proof"). That is
the opposite party from ours: we have the agent's operator prove to a third party what a
provider's unmodified API said.

**The "one-shot transcript proof".** One causally masked forward pass over the whole transcript
proves every next-token step at once, instead of one forward-pass proof per generated token; a
generation mask derived from the transcript's grammar exempts injected (user, tool) tokens. It
needs per-layer quantization scales that do not depend on the input, which the paper gets from a
worst-case bound over the committed weights (section 4.1). It is a statement about the model's
forward pass. It has nothing to do with batching notarized exchanges.

**What is measured, and on what.** GPT-2 only (124M parameters, `d = 768`, vocabulary 50,257), at
most 512 tokens, C++ on a 32-core Xeon 6982P-C with 512 GB, 32 threads, BN254 with univariate KZG
and multilinear KZH [R section 5.1, the same in both]. A 512-token transcript: 194.40 s, a 96 MiB
proof, 0.42 s to verify (Shout); or 1,077.30 s, 3.1 MiB, 38 ms (LogUp) [R Table 5] [later text:
142.45 s, 82.6 MiB, 2.63 s; or 200.63 s, 3.9 MiB, 1.50 s]. End to end, a 154-token "weather agent"
100.53 s and a 146-token "coding assistant" 99.74 s, of which the zkTLS tool is 3.75 s and the
zkVM tool 3.00 s [R Table 6] [later: 152 tokens, 95.23 s, verified in 1.45 s; the zkTLS tool
5.32 s]. One-time preprocessing of the embedding table 759.91 s [later 942.43 s] and 4.52 GB.

**Do the claims hold against the paper's own details?**

- *The 767x [later 1,047x].* The baseline (zkGPT run once per token) re-proves the whole prefix
  at every step: `sum_{t=30}^{511} t = 130,381` token positions against 512, a factor of 255 [C].
  Per token position zkAgent is 3.0x faster than zkGPT (0.38 s against 1.14 s) [later 4.1x,
  0.28 s] [C from Table 5]. So the headline is 255 from not re-proving the prefix and 3 to 4 from
  the backend. The first factor is real and is the paper's contribution; it is a comparison with
  a quadratic baseline. The verifier's speedup went from 10,384x to 1,657x between the two texts.
- *"First to formally establish prefix equivalence"* (Theorem E.2; Theorem 1 in the later text). This is teacher forcing: every
  decoder-only transformer is trained with one causally masked pass over the sequence. The proof
  is a short induction over layers. The work is in the quantization that makes the batched and
  stepwise integer traces equal, not in the theorem.
- *Soundness.* No theorem for the composed system. Appendix G lists the four properties; the proved
  statements are prefix equivalence over exact arithmetic and the zero-check of Appendix C.4. No
  concrete security level is stated anywhere.
- *Zero knowledge.* "We present our construction without the zero-knowledge property; however,
  this property can be added with only minor overhead" (section 2.3 of the May PDF). The later
  text drops the sentence and says nothing in its place. In neither is what was measured stated
  to be zero knowledge. The transcript is public in the main construction; hidden reasoning spans
  get a commitment.
- *The zkTLS tool.* Treated as a `(Prove, Verify)` black box bound by plaintext equality. The
  paper gives no response size, no cipher suite, and does not say who plays Garble-then-Prove's
  verifier, which takes part in the TLS session (that protocol as I know it; I did not re-read
  it). With the provider as prover, either the client is online inside every tool call's
  handshake, or a notary signs: the paper's "single end-to-end proof" for network tools rests on
  a party it does not name.
- *The sandbox tool.* Python is transpiled to Rust by Depyler and the Rust is proved; the
  transpiler's semantic preservation is assumed ("directly proving the transpilation process is
  prohibitive"), for an annotated subset of Python and deterministic code (the later text says
  so: "the deterministic Python subset supported by Depyler").
- *Sampling.* The coin is `H(prefix) mod Θ`, so generation is a deterministic function of the
  prefix. That is a new sampling rule a provider would have to adopt, not a proof of the one in use.
- *Scale.* [E] At the paper's own rate, a model with 1,000 times GPT-2's parameters over a
  100,000-token transcript is `2 x 10^5` times the linear-layer work: 330 to 450 days on their
  machine (the two texts' rates), before attention's quadratic term (38,000 times more softmax lookups per head).
  Proving a frontier model's agent run is not near.

**Is it post-quantum?** No. KZG and KZH commitments over BN254 (pairings, a structured reference
string), cq lookups by pairing checks; SP1's STARK and the hash-based parts aside, every binding
step falls to a quantum adversary. Their accounting next to ours: theirs is unstated (a 254-bit
field for the sum-checks, BN254 for binding, about 100 bits classically by the usual estimates and
none against a quantum adversary); ours is `Classical128` / `Qrom128` of
`dsig-binfield/src/accounting.rs` (a `2^64` query budget, `GF(2^320)` challenges, hash-based
commitments, no setup).

**Prior art it repeats.** zkGPT and zkLLM for the transformer blocks, cq for the lookup, Virgo++ for
subset claims, Coral, Garble-then-Prove and SP1 as black boxes. zkPyTorch had the single-circuit
batching without the mask or the quantization argument (their own section 6).

**What it does that we do not.** It proves the inference itself against committed weights; we take
the provider's TLS endpoint as the truth of "the model said this". It proves that a tool request
is the unique parse of the model's output. It proves sandbox computation.

**What we do that it does not.** We need nothing of the provider: the notary already runs against
`api.anthropic.com`, `api.openai.com` and `generativelanguage.googleapis.com` [R pqtlsn README].
Our adversary is the agent's operator, which zkAgent trusts. Post-quantum key exchange and
proofs, no setup. Receipts a third party checks. Megabytes of real responses instead of 154
tokens. Privacy of the transcript from the verifier. A chain.

**What to take.**

1. *One commitment to the run, every subproof a claim on a span of it.* Their composition point is
   the transcript commitment; ours is the run's arena (section 3).
2. *The causal link checked as plaintext equality.* Their binding of an observation span to a tool
   subproof is our check that the body of request `k + 1` carries response `k` and each tool
   result verbatim (section 2, item 7). This is what turns a list of exchanges into a run.
3. *Structure decided by a public grammar, never by the prover.* Their generation mask; for us the
   roles of the messages array of a request, and which spans are model output and which injected.
4. *A terminator against truncation.* Their end-of-turn token; for us the stream's `close_notify`,
   one whole HTTP message, and the API's own end event.
5. Their observation-injection attack (Appendix G) is the reason item 2 has to be a parse, not a
   substring search.

It is similar to our aim in what it wants (one proof for an agent's whole run, tool calls bound
in) and in that composition. It is not similar in who proves, what is trusted, or the mechanism,
and a provider-side inference proof composes with a notarized run without either changing: theirs
says the committed model produced the tokens, ours says the server delivered them to this request
in this order.

## 1. What a sealed run is

**Parties.** A *sandbox* in which an agent runs. A *gate*, the sandbox's only way out, which makes
every outbound HTTPS exchange a pqtlsn session with one or more *seats*. A *verifier*, who holds
the seats' key digests and a run's identifier, and nothing else.

**An exchange** is what a pqtlsn receipt attests [R README, "What a receipt says"]: a server
holding the certified key for a name completed this handshake; the request records are the only
ones under the client key; the response ciphertext was fixed before anyone on the prover's side
could hold the server's key; the released secret opens `sats_commit`. Its signed bytes are the
355-byte statement (`pqtlsn_wire::statement`): `sid`, `context`, `time_unix`, group, suite,
`server_id`, `template`, `req_commit`, `sats_commit`, `seat_keys`, `share_root`, engine, binding,
split, seats, threshold, `transcript_id`, and for a relayed release `resp_commit`.

**The claim.** For seat keys `K`, a run identifier `g` and a predicate `φ`:

> There are exchanges `e_0 .. e_{n-1}`, each with a statement signed under `K`, such that
> (order) `e_i.context = Ctx(g, pos_i, D(e_{parent(i)}), D(e_{prev(i)}))`, where `D` is the
> Keccak-256 of the statement and of its response commitment;
> (closure) the seat signed that run `g` ended with `n` exchanges at head `D(e_{n-1})`;
> (content) `φ` holds of the plaintexts the released secrets open, and the public outputs are
> `out`.

**Which layer supplies which property.**

| property | supplied by | not supplied by |
|---|---|---|
| authentic: this server sent this response to this request | the seats' signature on the statement; the seat's own check of the certificate chain; the engine (authenticated: nobody reads the response before it is fixed) | any proof: a proof only repeats the seat's word |
| ordered: `e_i` after `e_{i-1}` | the context field, fixed before key generation and signed, carrying the digest of the exchange before | |
| unforked: one successor per exchange | a party that refuses a second session on the same predecessor: the seat, if it keeps the run's head (proposal P1), or a ledger on which the context is registered first | the hash chain alone: a prover can grow two branches from one prefix and show one |
| complete: nothing left the sandbox outside the run | the sandbox boundary: the seat holding every connection as the only route out, or an attested gate | any proof and any signature over exchanges that did happen |
| private and small | proofs: a hiding proof of `φ` over the opened plaintexts, constant in what the verifier reads | the receipts themselves, which are megabytes and open only by disclosing the secret |

Two consequences of how the notary works today:

- **A chain is sequential.** The context is fixed in the hello, before key generation
  (`pqtlsn_mpc::session::Config::context`), so an exchange whose context names its predecessor's
  statement cannot start until that statement exists. Parallel tool calls and sub-agents need a
  context that names a parent and a position among siblings, not "the one before": a tree, with
  order only along each path.
- **Leaves cannot be chain-ordered.** Under deferred release (statement kind 2) a seat releases
  only after it reads the commitment at finalized, within a commit window of 291 to 1,587 slots
  [R pqtlsn `docs/DESIGN.md` section 3]. An agent needs each response before it can make its next
  request, so a run of several hundred exchanges would spend a transaction and most of a minute on
  each. Leaves of a run therefore use the relayed release (kind 1): the seat signs `resp_commit`,
  the ciphertext it saw before it released, and the seat is the witness of the order. A chain
  enters only at the end, for the root (section 4). This does not weaken the trust statement: in
  both orders a forged answer needs the prover and the seat together.

**Trust, per configuration.**

| configuration | a false claim needs | what the verifier gets |
|---|---|---|
| A. one seat, prover holds the connection, context chained by the prover | the prover and the seat together, or a WebPKI key for the name | authentic exchanges in an order; forks and omissions possible |
| B. A, and the seat keeps the run's head and signs its closure (P1) | as A | A, and no fork that this seat signed, and a count the seat vouches for of the sessions *it* served |
| C. B, and the seat holds every connection and is the sandbox's only route out | as A for content; for completeness also whoever built the boundary | a complete run, on the word of the seat and of whoever asserts the boundary |
| D. C with the gate or seat in attested hardware (pqtlsn's TDX seat) | the vendor, the image, a physical attack | C without trusting the operator |
| E. a quorum of seats | `t` seats and the prover for the response; one seat for a request sealed after a key update [R `keyupdate.rs`] | more seats to corrupt for the response only |

**What no proof can supply.** That nothing left the sandbox unnotarized. That the seat and the
prover are different interests. That the provider ran the model it names (only the provider can
prove that, as zkAgent would). That the agent's work *inside* the sandbox (file operations, shell
commands, local tools) happened as a transcript says: a sealed run notarizes the boundary, not
the interior. That an allowed request carried no hidden message. And today, what a request body
said (below).

**The request body is the weak half.** An agent re-sends its context on every model call, so
request bodies are most of a run's bytes (hundreds of kilobytes a call). Encrypting a request
inside the computation costs megabytes of traffic per kilobyte [R README], so large requests run
the prover-held tail: the seats attest the head exactly "and of the body only its length", and
"the records after the `KeyUpdate` are the prover's report" [R `keyupdate.rs`]. A statement about
what the agent *asked* then rests on the prover. A proof can close this only if the statement
binds the key the body was sealed under and a seat saw the sealed bytes go up (P6).

## 2. The per-exchange check

The relation a leaf proves. Public: the seat key digests, the run position, the leaf's output.
Witness: the statement, the signature, the records, the released secret, the plaintext.

1. The statement is well formed (tag, version, kind 1, engine, split, quorum bytes as
   `Statement::from_bytes` accepts) and its signature verifies (ML-DSA-87 under the context
   `pqtlsn/statement/v1`, or a hash-based key, section 5.4; or none per leaf, P1).
2. `sats_commit = Keccak-256("pqtlsn/sats" ‖ SATS_0)`: one permutation.
3. The record key and IV from `SATS_0`: two HKDF-Expand-Label calls, four SHA-256 compressions;
   again per followed server `KeyUpdate`.
4. Per record `i`: the nonce is the IV xor `i`; ChaCha20 block 0 gives the Poly1305 key; the tag
   over the header, the ciphertext and the lengths equals the record's tag; the plaintext is the
   ciphertext xor blocks 1 onward; the inner content type and padding are read off the end.
5. `resp_commit = Keccak-256("pqtlsn/resp/v1" ‖ sid ‖ n ‖ root)` over the records' trees
   (`pqtlsn_wire::records`: a header-and-tag leaf and one leaf per 64-byte chunk per record,
   `pqtlsn/node` inner nodes, RFC 6962 shape).
6. The plaintext stream is whole HTTP messages; the extractor reads the values `φ` needs.
7. The request: `template = Keccak-256("pqtlsn/request-template" ‖ encoding)` for the public part;
   for a body, the request records open under a committed client key (P6); the body's messages
   array carries the earlier responses of the run verbatim.
8. `context = Ctx(g, pos, D(parent), D(prev))`.

Item 4's tag check is what binds the committed ciphertext to the server: ChaCha20 is a stream
cipher, so a prover that relays a ciphertext with bits flipped flips the same plaintext bits, and
only the tag refuses it. Unless the seat already checked it: under pqtlsn's response check the
prover and the seat verify every record's tag inside the computation before the seat signs
[R `docs/DESIGN.md` section 5]. A statement that says so lets the proof skip the tags (P3), which
section 5 shows is most of the cost.

## 3. One proof for a tree of requests

**The shapes.** A chain is one agent's run. A tree is a run with sub-agents and parallel tool
calls: each node's context names its parent and its place. A wide batch is many exchanges with no
order among them (the same question to many servers, many users' sessions): a tree of depth one.

**One prover, no recursion.** If one prover served every leaf it holds every witness, and one
proof runs the check of section 2 over all of them: an entry that walks the leaves, a region per
kind of work (statement and signature, key schedule, record blocks, tree nodes, parser), and an
accumulator over the leaf outputs whose final value is the proof's statement:
`(K, g, n, root of the leaf digests, out)`. The tree is data: the proof checks item 8 at every
node. Nothing new is needed of the proof system except size: a megabyte of checked records is
`2^31` committed bits in the one mode measured (section 5).

**Segments, still no recursion.** Past one table, cut the walk into segments. Each segment proof
exports its boundary: the run, the index it starts and ends at, the head digest, the accumulator,
the predicate's running state. The verifier checks `k` proofs and that each boundary meets the
next. Verification and proof bytes are linear in `k`. This is the path that exists with today's
machine, and it is enough whenever the verifier can afford `k` proofs.

**Many provers.** A sub-agent on another machine holds its own plaintexts and should not hand them
to its parent. It proves its subtree and gives its parent the proof and the boundary. If the final
verifier accepts a list of proofs, that is again enough. Recursion is needed in exactly two
cases: the verifier's budget does not grow with the number of provers or segments (a chain), or
the aggregate must hide how many there were. Then a parent verifies its children's proofs inside
its own. What that needs:

- the verifier as a program (in progress here: the `BinPcs` verifier program, `ports.md` sections
  12 to 16; one step is projected at 3.2 to 4.0 s for a `2^28`-bit child [M-o `recursion.md`
  section 1.5, an estimate from measured unit costs]);
- a statement format that is the boundary above, the same at every level;
- the child's *program* in the statement: a parent must know the child ran the leaf check or the
  aggregation step and nothing else, so a proof's statement names the book it is a proof of;
- hiding leaves under a parent: the hiding mode today refuses the machine's newer features
  [M-o `ports.md` section 6], and a hiding proof costs more to verify in a circuit (172k field
  products and 14.6k to 18.9k permutations on the BaseFold backend, against 40k and 8.3k
  transparent [M-o `recursion.md` section 1.8]).

**What "settle" means on a chain, at three grades.**

1. *Anchor a root.* One transaction posts `(g, n, root, head)`. Nothing is verified. It fixes a
   time and makes a second root for the same run visible to anyone: a public form of "unforked".
   Whoever cares checks leaves off the chain, from receipts or from proofs.
2. *An optimistic claim with a bond, challenged per leaf.* The claimant posts the root, the claimed
   output and a bond. A challenger names a leaf; the claimant opens it on the chain: the Merkle
   path, the statement, the seat's signature, the records, the secret against `sats_commit`, the
   tags, the parse. sol-pqtlsn's program already does the last four for one response (93 CU a
   byte and 8.2k a record [R its section 10]). Each leaf is checkable alone, so there is no
   bisection; the link between neighbours is one more check. What it needs: a signature the chain
   can verify (the hash-based key, about 60k CU; there is no ML-DSA precompile), leaves small
   enough to open (the program's buffer is 66,580 bytes), and a challenger who holds the data. The
   last is the limit: a private run can be challenged only by someone given the plaintexts.
3. *A proof verified on the chain.* The aggregate's verifier is 5.5k to 9.4k permutations and 29k
   to 275k field products [M-o `recursion.md` section 0] and its proofs are hundreds of kilobytes,
   against 4,096-byte transactions. This grade needs a last wrap sized for the chain. Not counted
   here.

Leaves never wait for a root: they are released under the relayed order as they happen, and the
chain sees one transaction at the end, or one every so many exchanges if the run should be
anchored as it goes.

## 4. The run's context, concretely

```
Ctx(g, pos, P, S) = Keccak-256("sealed-run/context/v1" ‖ g (32) ‖ depth (1) ‖ index (4, LE)
                               ‖ P (32) ‖ S (32))
D(e)              = Keccak-256("sealed-run/exchange/v1" ‖ Keccak-256(statement) ‖ resp_commit)
```

`g` is the run's identifier, chosen before the first exchange (a hash of the sandbox's
measurement, the seat keys and a nonce the verifier may supply). `P` is the digest of the parent
exchange (zero at the root), `S` of the previous sibling (zero for the first). A chain is the case
where every node is the only child of the one before. Both digests are of exchanges that are
complete, so a session starts only after its parent and its previous sibling have their
statements; siblings of different parents run in parallel. `resp_commit` is in `D` because under
kind 1 it is already in the statement and under a deferred kind it is not.

The notary signs the context without reading it. With P1 the seat also holds, per run, the set of
digests that may still be named as a parent or a previous sibling, and refuses a hello that names
anything else.

## 5. What it costs

### 5.1 Counted from the gadgets that exist

The Lean-emitted word circuits of the older zkTLS crate (`PanZk.ZkTls.ChaChaPolyEmit`, artifacts
in `panzk/crates/panzk-zktls/artifacts`), each with its soundness theorem:

| gadget | AND rows | words | per |
|---|---:|---:|---|
| `chacha20_enc_block` | 168 | 182 | 64 bytes |
| `chacha20_otk` (the Poly1305 key block) | 164 | 170 | record |
| `poly1305_step` | 25 | 29 | 16 bytes, and one 130-bit product |
| `poly1305_finalize` | 10 | 13 | record |

Per mebibyte of response in 64 records of 16 KiB [C]:

| piece | count | committed bits |
|---|---:|---:|
| ChaCha20 | 16,384 blocks, 2.75M AND rows | 190.8M (words x 64) |
| Poly1305, word rows | 65,664 steps | 121.9M |
| Poly1305, the 130-bit products | 65,664 | 538M used, at 8,192 bits each in the hiding spine's fixed-base segment (inferred from the table sizes of section 5.2 at three lengths) |
| the notary's record commitment (`resp_commit`) | 32,896 Keccak-f[1600]: 16,384 chunk leaves, 64 header leaves, 16,384 inner nodes within records, 63 across them, 1 for the commitment | 0.30G to 0.59G at 9.1k to 18.1k bits a permutation |
| the same records hashed flat (sol-pqtlsn's `R`) | 7,720 Keccak-f | 70M to 139M |

The permutation's bits are twice the 12-round figures of `ports.md` section 10 (4,545 bits in a
chain, 9,029 in a Merkle-node row [M-o]), since Keccak-256 is 24 rounds [E].

Three things follow.

- **The tag costs more than the decryption.** Poly1305 is 78% of the used bits (10,048 bits per 16
  bytes against ChaCha20's 2,912). Arithmetic modulo `2^130 - 5` is foreign to a binary-field
  machine; ChaCha20 is additions and rotations.
- **The notary's commitment layout costs 4.3 times the flat hash.** A 64-byte chunk is a leaf and
  an inner node: two permutations per 64 bytes, 32 bytes a permutation, against the sponge's 136.
  The 64-byte leaf exists so one ChaCha20 block opens alone on a chain; a proof opens whole records.
- **In `sem_vm` a lane is padded to a power of two of words** [M-o `ports.md` section 10: 1,024 to
  512 words halves the table]. A ChaCha20 block of 182 words and its record fit a 256-word lane:
  `2^14` bits a block, `2^28` bits a mebibyte for decryption alone [C]. Poly1305 steps as 64-word
  lanes are another `2^28` plus their products. The machine has integer product rows
  (`IntMul64Row`) and 64-bit additions, but no packed 32-bit addition: `SOp.add` is 64-bit and
  the word compiler's `ShiftOp` lacks the lane rotation the gadget uses. ChaCha20 as a region
  needs one of: an `add32` operation on two packed lanes, or a way for a region to embed an
  emitted word circuit as the Keccak sponge is embedded. Without it, one 32-bit value per word
  costs about 640 words a block, four times the table.

### 5.2 Measured: record decryption and tag check on the hiding word spine

What ran: `prove_tls_record_word_spine` of `panzk-zktls`, the hiding slab with the gadgets above
(`WordAndZkCo`, `IntMulZkCo`, `WiringZk`), profile `Standard128`. It is not a `sem_vm` program and
it has no Keccak commitment and no signature in it: the ciphertext is a public input, which is
why its verifier is linear. Harness `docs/sealed-runs/measure/sealed_record_bench.rs`, raw output
`docs/sealed-runs/measure/time-{A,B}.txt`. hbox (i9-12900), `DSIG_THREADS=8`, release,
`-C target-cpu=native`, tree `3efe45e2`, through `swarm-build` under the `hbox-bench` lock,
1-minute load 0.60 to 0.85 at the start of each size, min of 3 runs (spread under 4%) [M]:

| plaintext | words | AND rows | 130-bit products | table | prove | verify | proof | peak RSS |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 KiB | 4,587 | 4,501 | 66 | `2^21` | 0.226 s | 0.030 s | 308 KB | 92 MB |
| 4 KiB | 17,691 | 17,365 | 258 | `2^23` | 0.482 s | 0.100 s | 486 KB | 263 MB |
| 16 KiB (one full record) | 70,107 | 68,821 | 1,026 | `2^25` | 2.012 s | 0.398 s | 827 KB | 692 MB |
| 64 KiB (one stream, synthetic) | 279,771 | 274,645 | 4,098 | `2^27` | 7.436 s | 1.755 s | 1.49 MB | 2.36 GB |
| 256 KiB (one stream, synthetic) | 1,118,427 | 1,097,941 | 16,386 | `2^29` | 29.21 s | 9.90 s | 2.79 MB | 9.19 GB |
| 1 MiB (one stream, synthetic, one run) | 4,473,051 | 4,391,125 | 65,538 | `2^31` | 124.3 s | 50.4 s | 5.38 MB | 35.5 GB |

Every run also refuses the same receipt against a ciphertext with one bit flipped.

**A mebibyte of record decryption and tag checking: 124 s, `2^31` committed bits, a 5.4 MB proof and 35.5 GB of memory as one table (hbox, 8 threads, one run, load 0.64).** As 64 separate 16 KiB
records it is 64 x 2.01 s = 129 s of 8-thread proving and 53 MB of proofs [C from M]. The cost is
linear: 111 to 123 µs a byte from 16 KiB up. The table is 2,048 bits per plaintext byte, of which
about 270 are words; the rest is the product segment and padding to powers of two.

### 5.3 The record commitment and the rest [E]

From `ports.md` section 10 (bb2, 8 threads): 42 µs a 12-round permutation at the margin, 64 µs on
average at 8,192; a Merkle-node row 160 µs at the margin. Doubling for 24 rounds: the flat hash of
a mebibyte is 0.65 to 1.0 s and the notary's tree 2.8 to 10.5 s (at the chain's rate and at the
Merkle-node row's). Neither was run for this note: the
machine has the one-block 64-byte sponge and the bare permutation, and the notary's leaves are 36,
84 and 75 bytes, so the absorb is a region to write (section 6).

Per exchange, apart from records: 3 permutations for the statement's digest, 1 for `sats_commit`,
4 SHA-256 compressions for the keys, and the signature.

### 5.4 Which signature is affordable inside a proof

| signature | what its verification is | in the machine |
|---|---|---|
| ML-DSA-87 (today's receipts) | about 315 Keccak-f (280 to expand the 8 x 7 matrix, 20 for the key's hash, the rest for the message, the challenge and the ball) and about 41,000 multiplications modulo `q = 8380417` (16 forward and 8 inverse transforms, 64 pointwise products of polynomials), with the hint and norm checks [C from FIPS 204's algorithms as I recall them; not re-read] | [E] about 82,000 integer product rows; if a 64-bit product row costs 2k to 4k committed bits, `2^27` to `2^28` bits: a quarter of a mebibyte of checked records per signature |
| Jorts Everyday80 (sol-pqtlsn's endorsements) | 32 chains whose digits sum to 640 of 992, so 352 or 640 chain hashes (I did not check which end the verifier walks from), 16 tree levels, a few more; each one Keccak-256 [C from `sol/wire/src/jorts.rs`] | 0.4k to 0.7k permutations: `2^22` to `2^23.5` bits |
| a hash-based key at 128 bits (256-bit hashes, 64 chains of 16, a tree of height 16) | about 480 chain hashes and 16 levels [C from the parameters; not a vetted set] | about 0.5k permutations |
| SLH-DSA-SHAKE-128s (stateless) | about 2,100 hash calls (14 FORS trees of height 12, 7 layers of 35 chains and a height-9 tree) [C from the parameter set as I recall it] | 2k to 4k permutations, a 7,856-byte signature, no state |

A hash-based signature is 20 to 60 times cheaper in the proof than ML-DSA-87 [E], because its
whole verification is the one operation this machine has a coprocessor for.

**What it costs the notary to offer it.** It already signs with a hash-based key: the
endorsement of sol-pqtlsn names the statement's digest and the records. For plain receipts: a
second, stateful key beside the ML-DSA-87 one; one leaf a session (65,535 a key at height 16,
then a rotation); the leaf journal synced before the signature leaves, as the seat does now; 988
bytes a receipt at Everyday80, about 2.6 KB at 128 bits. Everyday80 is rated 80 bits against a
quantum adversary with 160-bit hashes, below this repository's `Qrom128`, so an aggregate at 128
bits needs the larger set. The cheaper answer is P1: one signature for the run.

## 6. The per-exchange check as a `sem_vm` program: what the machine allows today

In order of what can be written now:

1. **The statement and the commitments** (items 1 without the signature, 2, 5 and 8 of section 2):
   words, 64-bit rows and the 24-round permutation port, with the sponge's padding checked by the
   region. The record tree is an adjacent chain of leaf rows and node rows, the frontier carried.
   Nothing new is needed of the machine. Its refusals: a statement byte, a chunk, a node, the
   count, the context.
2. **The hash-based signature**: chains of permutations, the same shape as the existing `Digest50`
   climb.
3. **Poly1305**: the machine's integer product rows; a step is three or four 64-bit products and
   the reduction, as the gadget does it with its 130-bit product.
4. **ChaCha20 and SHA-256**: need the packed 32-bit addition (section 5.1), a change to the region
   compiler and its proofs, which `lane-structure` is working in now.
5. **The parser**: `printable_word` and `json_string_word` exist as word circuits of the
   older crate, eight bytes to a word; pqtlsn's own extractor (`pqtlsn-sol-extract`) is the one to match.

## 7. Proposals for the pqtlsn session

Each with what it buys in the proof. None is needed for the notary to stay what it is.

- **P1. The seat keeps a run.** A hello names a run; the seat holds the run's count and the digests
  that may be named next, refuses a context that names anything else, and at the end signs one
  closing statement: the run, the count, the head. *Buys:* "unforked" without a ledger; a count of
  the sessions that seat served; and one signature for a whole run in the proof, since every
  statement is reached from the head by hashes. Even ML-DSA-87 is then affordable: once.
- **P2. A context convention** for runs (section 4), documented beside sol-pqtlsn's, so two
  implementations agree on the bytes. *Buys:* nothing in cost; without it every prover's chain is
  its own format.
- **P3. The statement says whether the response check ran.** `Binding` already carries
  `response_check`, and the session id hashes the configuration, but a verifier of the 355 signed
  bytes cannot read it. One byte in the statement, or the session id's preimage in the receipt.
  *Buys:* the proof skips Poly1305 for sessions whose seat checked the tags in the computation:
  78% of the committed bits of section 5.1. The tag is then on the seat's word, which every
  claim already rests on.
- **P4. A hash-based signature on receipts meant for aggregation**, at 256-bit hashes. *Buys:* 20
  to 60 times less proving per signature than ML-DSA-87 [E]. Unneeded per exchange if P1 lands.
- **P5. A commitment layout for aggregation**: the response's records under one sponge, or under
  leaves of a few kilobytes, in place of 64-byte chunks; and 12-round TurboSHAKE where no chain
  has to recompute it. *Buys:* 4.3 times fewer permutations for the layout and 2 times for the
  rounds [C].
- **P6. Bind the request body.** Commit the client application secret, and under a prover-held
  tail the secret after the `KeyUpdate`, as `sats_commit` binds the server's (the key-update split
  already has `client_update_commitment`); and when a seat holds the connection, have
  `req_commit` cover the tail as that seat forwarded it. I could not tell from the documents
  whether either is already so under `ProverTail`; this is a question as much as a proposal.
  *Buys:* a proof can open a request body and check that it carries the earlier responses. Without
  it a sealed run proves what was answered and not what was asked.
- **P7. Prefer `TLS_CHACHA20_POLY1305_SHA256` for sessions meant for aggregation.** The gadgets
  that exist are ChaCha20 and Poly1305; AES-GCM in this machine is not counted.
- **P8. The end of the response in the signed bytes**: whether the stream ended in `close_notify`
  and how many whole HTTP messages it held are reported by the verifier today, not signed.
  *Buys:* the terminator of section 0 without parsing to the end inside the proof.

## 8. Not settled

- The cost of an integer product row and of an AND row in transparent `sem_vm`; section 5.1's
  `sem_vm` figures are counts of bits, not times.
- Whether one table of `2^31` bits is the right unit against 64 tables of `2^25`: the measured
  proof sizes favour one table, the memory favours many.
- AES-GCM, which api servers may choose.
- The on-chain wrap of grade 3.
- Streaming responses arrive as many small records: the per-record overhead (the key block, the
  finalize step, a header leaf) is counted above but not measured at small sizes.
