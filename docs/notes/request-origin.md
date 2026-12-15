# Binding private request bytes to a certified turn

[request-origin.rs](request-origin.rs) checks the additional constraints for
the [Messages fixture](../../panzk/crates/panzk-zktls/src/pqtlsn_bridge.rs)
in [Stapled API](stapled-api.md). The producer must already certify that
the authorized transition for the current turn selected these exact bytes.
The consumer can check its opening inside the existing request proof.

Use the word port [`drglink_bus_commit48`](../../dsig-v2/crates/dsig-field/src/drglink.rs)
with an application-specific schema. Here the proposed schema is the LE
word `MSG4+8v1`. Its four payload words are the four game ID bytes with
four zero bytes appended, eight user text bytes, the public instance ID
and the public turn number, all little-endian. This example assumes one
request per turn in a pinned deployment. The schema fixes the slot
roles, lengths and encoding. In a real run use a fresh secret 32-byte
salt for each export. The TLS prover needs the two strings and that salt.
The verifier needs only the 48-byte export and the expected public context.
The common export links the two receipts publicly.

The binding argument is conditional on proof soundness and commitment
binding. Two accepted openings with different strings would give two
distinct preimages of the same commitment, since the encoding is injective.
A host-supplied digest next to a proof cannot replace a certified export.
The [CommonsMind](../../panzk/crates/panzk-zkvm/src/commons_mind.rs)
`canonical_prompt_digest` identifies the state, inbox and episode.
The [private frame](../../panzk/crates/panzk-zkvm/src/prefix_umem_circuit.rs)
binds a region transition. Neither computes this port from a certified
rendering. A producer circuit must impose that relation. Also distinguish
the 256-bit port lifted to 48 bytes and the byte-stream bus envelope.
Their preimages differ from this word port.

## Cost inside the client record

The experiment uses the same `WordSystemComposer` and `Wiring` as
[the record proof](../../panzk/crates/panzk-zktls/src/lib.rs).
It embeds the [SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs)
64-byte TurboSHAKE12 program three times and the TLS XOR3 program
four times. Six internal digest words can reuse trace positions.

| Increment | Count |
|---|---:|
| Trace words | 3 × 325 − 6 = 969 |
| Word rows | 3 × 317 + 4 = 955 |
| Fixed domain, width and schema bits | 384 |
| Fixed public instance, turn and zero extension bits | 160 |
| Equalities to first-occurrence plaintext bits | 96 |
| Fixed output bits | 384 |

The last four rows total 1,024 bit checks in addition to the 32 existing
copy checks. These are raw counts before power-of-two padding. They
do not predict serialized proof growth. If both computations are already
in one trace and the prior output is represented as bytes, the 96
equalities alone suffice for this link.

## Local check

With matching existing debug rlibs, from the workshop root in zsh, run

```sh
deps=target/debug/deps
out=$(mktemp -d)
rustc --edition 2024 -L dependency="$deps" \
  --extern dsig_slab=$(ls -t "$deps"/libdsig_slab-*.rlib | head -1) \
  --extern dsig_field=$(ls -t "$deps"/libdsig_field-*.rlib | head -1) \
  docs/notes/request-origin.rs -o "$out/request-origin"
"$out/request-origin"
```

One match and eight rejections. Text begins at synthetic record byte 189,
so the 64-byte block boundary falls inside the private text. Repeating
a different ID consistently fails, including with a regenerated hash trace.
The test checks the actual emitted rows and wiring against a synthetic
producer output and plaintext words. It does not run TLS or generate
a proof.

## Integration boundary

* Retain the first-occurrence ranges by slot ID from `request_checks`.
  Feed the exact plaintext word positions into the added wiring in both
  prover and verifier. Preserve the JSON class and repeated-slot checks.
  Use the same pinned hash artifact in both crates without making TLS
  depend on the zkVM.
* Bind the schema, slot mapping, expected export, instance, turn and
  versioned request role into the record statement and authenticated
  pending form. Resolve them from the verified producer and current
  application state. Keep the salt out of the form and evidence.
* If freshness concerns the **exchange**, include a unique turn challenge
  in authenticated request bytes. The commitment alone allows proving an
  old record again when the text repeats. Check delivery separately and
  consume the current authorization once.
