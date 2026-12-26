# What the bytes of a proof are, format by format

A proof of each kind that a wallet, a node or Solana is sent, made and checked once and taken apart by the fields its writer writes. Measured on
2026-12-26 with `panzk/crates/panzk-zkvm/examples/proof_size_accounting.rs`:

```text
cargo run -p panzk-zkvm --example proof_size_accounting [spend] [flow] [vc] [passkey] [zolean] [l1]
```

The example counts each part from the proof's fields (so many values of so many bytes), its framing from the writer's counts and tags, and stops
when the parts of a table are not as long as the proof's own bytes together. The spends, the order, the ticket, the presentations and the batch are
the same bytes in every run. The passkey's and the certificate's provers mix in the machine's own entropy, so another run draws other queries, which
share more or fewer nodes: two runs were 0.1 to 0.5% apart. The figures for batches in larger rooms, and for the last proof, are in
[`proof-size.md`](proof-size.md).

## In short

* **No format sends a path twice.** Every tree's queries are opened together, and a node above two of them is sent once. Counts, tags and padding
  are at most 0.4% of a proof, and public inputs that the verifier has anyway at most 0.5% (3.4% of the batch's, the header, most of which the payer
  does not write). There is nothing left to pack there.
* **Three kinds of symbol were sent that the verifier computes.** They are gone ([below](#what-is-no-longer-sent)): 2.6 to 5.0% of a P-256 proof,
  6.0 to 8.2% of a proof of many signatures, 3.3% of an `SVP3` presentation. A check accepts what it accepted before.
* **The largest single item is a choice of parameters.** 413,636 of the 866,578 bytes of an `SVP3` presentation open the bank of masks of its Keccak
  check, at 128 bits and under the unique-decoding bound, in a presentation that is at `Everyday80` otherwise.
* **The largest waste is outside the proofs.** The node's messages are JSON with every proof in hex, which is two bytes for one.

## By kind

| Proof | Bytes | Rounds | Values | Opened symbols | Paths | Hiding | Other |
|---|---|---|---|---|---|---|---|
| DRGPOOL5 spend, Everyday80, for a receiver | 106,456 | 8.4% | 21.9% | 53.9% | 15.2% | 0.1% | 0.4% |
| DRGPOOL5 spend, Everyday80, for Solana | 173,872 | 2.2% | 1.1% | 96.2% |  | 0.1% | 0.5% |
| DRGPOOL5 spend, Standard128, for a receiver | 179,376 | 5.1% | 13.0% | 36.7% | 44.8% | 0.1% | 0.3% |
| DRGPOOL5 spend, Standard128, for Solana | 452,488 | 1.4% | 0.7% | 97.7% |  | 0.1% | 0.2% |
| FlowCurve order, its ciphertext | 88,200 |  |  |  |  |  | 100.0% |
| FlowCurve order: ciphertext, Everyday80 spend, keeper's capability | 194,098 | 4.6% | 12.0% | 29.3% | 8.2% | 0.1% | 45.8% |
| Sealed ticket, 27 seats | 2,284 |  |  |  |  |  | 100.0% |
| SVP1 presentation, Everyday80 | 337,429 | 26.8% | 18.7% | 31.7% | 21.2% | 1.3% | 0.4% |
| SVP1 presentation, Standard128 | 596,199 | 24.0% | 20.2% | 26.6% | 28.0% | 1.0% | 0.2% |
| SVP2 presentation, Everyday80 | 387,058 | 37.5% | 14.2% | 22.7% | 13.6% | 0.8% | 11.1% |
| SVP3 presentation, Everyday80 | 866,578 | 19.3% | 5.5% | 10.1% | 6.4% | 48.1% | 10.7% |
| DRGDEL02 passkey delegation in a pool, everyday-80 | 156,905 | 21.7% | 26.7% | 29.9% | 20.4% | 0.8% | 0.5% |
| DRGDEL02 passkey delegation in a pool, standard-128 | 292,917 | 20.6% | 27.6% | 26.2% | 24.5% | 0.7% | 0.3% |
| A .zolean certificate of three shards, Standard128 | 1,523,232 | 7.7% | 15.9% | 33.2% | 32.0% | 10.7% | 0.5% |
| SolanaSquared batch for L1, room `small` | 117,688 | 50.3% |  | 19.1% | 27.2% |  | 3.4% |

*Rounds* are sum-check messages. *Values* are what the prover states between them, among them the coefficients an opening ends with. *Opened
symbols* are of codewords, *paths* the digests beside them. *Hiding* is what is there only so that nothing is shown: the product checks of a hiding
run, salts, and the bank of masks. *Other* is commitments, public inputs, ciphertexts, lattice openings and framing. A proof for Solana does not say
which of its queries met, so its symbols and paths are one figure; of the batch, all that the transcript absorbs is under rounds.

## A spend of a shielded note

**DRGPOOL5 spend, Everyday80, for a receiver: 106,456 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| Root, two nullifiers, three commitments |  |  |  |  |  | 192 | 192 | 0.2% |
| Rows A & B = C | 4,000 | 160 |  |  | 120 | 40 | 4,320 | 4.1% |
| Wiring | 1,600 | 80 |  |  |  | 32 | 1,712 | 1.6% |
| Table: claim batch | 1,680 | 40 |  |  |  |  | 1,720 | 1.6% |
| Table: opening | 1,680 | 23,080 |  |  |  | 144 | 24,904 | 23.4% |
| Table: tree 0 |  |  | 57,344 | 16,224 |  |  | 73,568 | 69.1% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |

**DRGPOOL5 spend, Standard128, for a receiver: 179,376 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| Root, two nullifiers, three commitments |  |  |  |  |  | 192 | 192 | 0.1% |
| Rows A & B = C | 4,000 | 160 |  |  | 120 | 40 | 4,320 | 2.4% |
| Wiring | 1,600 | 80 |  |  |  | 32 | 1,712 | 1.0% |
| Table: claim batch | 1,760 | 40 |  |  |  |  | 1,800 | 1.0% |
| Table: opening | 1,840 | 23,080 |  |  |  | 232 | 25,152 | 14.0% |
| Table: tree 0 |  |  | 45,056 | 48,480 |  |  | 93,536 | 52.1% |
| Table: tree 1 |  |  | 20,800 | 31,824 |  |  | 52,624 | 29.3% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |

A fifth of the first is the 513 coefficients the opening ends with, 20,520 bytes; the statement's own check is 6 KB.

**DRGPOOL5 spend, Everyday80, for Solana: 173,872 bytes**

| Part | Rounds | Values | Opened symbols | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|
| Root, two nullifiers, three commitments |  |  |  |  | 192 | 192 | 0.1% |
| Proof |  |  |  |  | 12 | 12 | 0.0% |
| Statement again |  |  |  |  | 372 | 372 | 0.2% |
| Rows A & B = C | 2,520 | 96 |  | 96 |  | 2,712 | 1.6% |
| Table: opening | 1,248 | 1,752 |  | 48 | 232 | 3,280 | 1.9% |
| Table: 98 queries in 7 trees, symbols and paths |  |  | 167,304 |  |  | 167,304 | 96.2% |

**DRGPOOL5 spend, Standard128, for Solana: 452,488 bytes**

| Part | Rounds | Values | Opened symbols | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|
| Root, two nullifiers, three commitments |  |  |  |  | 192 | 192 | 0.0% |
| Proof |  |  |  |  | 12 | 12 | 0.0% |
| Statement again |  |  |  |  | 372 | 372 | 0.1% |
| Rows A & B = C | 4,200 | 160 |  | 160 |  | 4,520 | 1.0% |
| Table: opening | 2,080 | 2,920 |  | 80 | 344 | 5,424 | 1.2% |
| Table: 223 queries in 7 trees, symbols and paths |  |  | 441,968 |  |  | 441,968 | 97.7% |

The same statement for the program on Solana is 1.6 and 2.5 times as long. That proof commits seven trees where the other has one or two, so each
query opens seven leaves and climbs seven trees. It is the shape that program checks in small steps, and nothing about it is sent twice.

## An order on a flow curve

**FlowCurve order: ciphertext, Everyday80 spend, keeper's capability: 194,098 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| Tag of the ciphertext |  |  |  |  |  | 8 | 8 | 0.0% |
| Escrow commitment and venue, as the spend and the order have them |  |  |  |  |  | 64 | 64 | 0.0% |
| u: 25 x 256 coefficients of 106 bits |  |  |  |  |  | 84,800 | 84,800 | 43.7% |
| w: 256 coefficients of 104 bits |  |  |  |  |  | 3,328 | 3,328 | 1.7% |
| Spend: root, two nullifiers, three commitments |  |  |  |  |  | 192 | 192 | 0.1% |
| Rows A & B = C | 4,000 | 160 |  |  | 120 | 40 | 4,320 | 2.2% |
| Wiring | 1,600 | 80 |  |  |  | 32 | 1,712 | 0.9% |
| Table: claim batch | 1,680 | 40 |  |  |  |  | 1,720 | 0.9% |
| Table: opening | 1,680 | 23,080 |  |  |  | 144 | 24,904 | 12.8% |
| Table: tree 0 |  |  | 56,832 | 15,968 |  |  | 72,800 | 37.5% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |
| The keeper's capability |  |  |  |  |  | 210 | 210 | 0.1% |

The ciphertext is 45% of an order. Its coefficients are packed to the bit. The 64 bytes of the escrow's commitment and the venue are in the order
twice. A node's message has the three parts in hex, 388,196 characters.

**Sealed ticket, 27 seats: 2,284 bytes**

| Part | Other | Bytes | Share |
|---|---|---|---|
| Tag, whether there is a token, the length | 13 | 13 | 0.6% |
| Epoch, slab and ticket | 16 | 16 | 0.7% |
| c1: 4 x 256 coefficients of 14 bits | 1,792 | 1,792 | 78.5% |
| A wrapped share for each of 27 seats | 270 | 270 | 11.8% |
| The entry, sealed | 177 | 177 | 7.7% |
| The seal's tag | 16 | 16 | 0.7% |

A cell on Solana takes 2,496 bytes. That leaves 389 for an entry at 27 seats and 19 at 64; a token takes 84 more.

## Presentations of a credential

**SVP1 presentation, Everyday80: 337,429 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| What the holder signed |  |  |  |  |  | 34 | 34 | 0.0% |
| Rows A & B = C | 4,400 | 160 |  |  | 120 | 40 | 4,720 | 1.4% |
| Table lookups | 13,080 | 1,600 |  |  | 1,560 | 408 | 16,648 | 4.9% |
| SHA-256 rounds | 7,880 | 400 |  |  | 240 | 72 | 8,592 | 2.5% |
| Wiring | 7,680 | 480 |  |  |  | 72 | 8,232 | 2.4% |
| Table: claim batch | 1,840 | 40 |  |  |  |  | 1,880 | 0.6% |
| Table: opening | 2,000 | 23,080 |  |  |  | 200 | 25,280 | 7.5% |
| Table: tree 0 |  |  | 56,320 | 22,880 |  |  | 79,200 | 23.5% |
| Table: tree 1 |  |  | 13,200 | 15,840 |  |  | 29,040 | 8.6% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |
| Link to the signatures | 1,840 | 40 |  |  |  | 24 | 1,904 | 0.6% |
| MACs of the signatures' inputs |  | 96 |  |  |  |  | 96 | 0.0% |
| Presentation |  |  |  |  |  | 21 | 21 | 0.0% |
| Issuer's ES256: circuit | 13,952 | 1,152 |  |  |  | 47 | 15,151 | 4.5% |
| Issuer's ES256: link to the table | 11,776 | 992 |  |  |  | 100 | 12,868 | 3.8% |
| Issuer's ES256: opening | 192 | 16,416 | 18,688 | 16,416 | 1,168 | 52 | 52,932 | 15.7% |
| Holder's ES256: circuit | 13,952 | 1,152 |  |  |  | 47 | 15,151 | 4.5% |
| Holder's ES256: link to the table | 11,776 | 992 |  |  |  | 100 | 12,868 | 3.8% |
| Holder's ES256: opening | 192 | 16,416 | 18,688 | 16,256 | 1,168 | 52 | 52,772 | 15.6% |

**SVP1 presentation, Standard128: 596,199 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| What the holder signed |  |  |  |  |  | 34 | 34 | 0.0% |
| Rows A & B = C | 4,400 | 160 |  |  | 120 | 40 | 4,720 | 0.8% |
| Table lookups | 13,080 | 1,600 |  |  | 1,560 | 408 | 16,648 | 2.8% |
| SHA-256 rounds | 7,880 | 400 |  |  | 240 | 72 | 8,592 | 1.4% |
| Wiring | 7,680 | 480 |  |  |  | 72 | 8,232 | 1.4% |
| Table: claim batch | 1,920 | 40 |  |  |  |  | 1,960 | 0.3% |
| Table: opening | 2,080 | 43,560 |  |  |  | 232 | 45,872 | 7.7% |
| Table: tree 0 |  |  | 44,544 | 63,552 |  |  | 108,096 | 18.1% |
| Table: tree 1 |  |  | 48,400 | 38,592 |  |  | 86,992 | 14.6% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |
| Link to the signatures | 1,840 | 40 |  |  |  | 24 | 1,904 | 0.3% |
| MACs of the signatures' inputs |  | 96 |  |  |  |  | 96 | 0.0% |
| Presentation |  |  |  |  |  | 21 | 21 | 0.0% |
| Issuer's ES256: circuit | 27,904 | 2,304 |  |  |  | 47 | 30,255 | 5.1% |
| Issuer's ES256: link to the table | 23,552 | 1,984 |  |  |  | 100 | 25,636 | 4.3% |
| Issuer's ES256: opening | 512 | 32,832 | 32,768 | 33,050 | 2,048 | 70 | 101,280 | 17.0% |
| Holder's ES256: circuit | 27,904 | 2,304 |  |  |  | 47 | 30,255 | 5.1% |
| Holder's ES256: link to the table | 23,552 | 1,984 |  |  |  | 100 | 25,636 | 4.3% |
| Holder's ES256: opening | 512 | 32,832 | 32,768 | 31,700 | 2,048 | 70 | 99,930 | 16.8% |

**SVP2 presentation, Everyday80: 387,058 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| What the holder signed |  |  |  |  |  | 34 | 34 | 0.0% |
| Rows A & B = C | 4,400 | 160 |  |  | 120 | 40 | 4,720 | 1.2% |
| Table lookups | 13,080 | 1,600 |  |  | 1,560 | 408 | 16,648 | 4.3% |
| SHA-256 rounds | 7,880 | 400 |  |  | 240 | 72 | 8,592 | 2.2% |
| Wiring | 7,680 | 480 |  |  |  | 72 | 8,232 | 2.1% |
| Table: claim batch | 1,840 | 40 |  |  |  |  | 1,880 | 0.5% |
| Table: opening | 2,000 | 23,080 |  |  |  | 200 | 25,280 | 6.5% |
| Table: tree 0 |  |  | 56,320 | 21,728 |  |  | 78,048 | 20.2% |
| Table: tree 1 |  |  | 12,880 | 14,880 |  |  | 27,760 | 7.2% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |
| Link to the signatures | 1,840 | 40 |  |  |  | 24 | 1,904 | 0.5% |
| MACs of the signatures' inputs |  | 96 |  |  |  |  | 96 | 0.0% |
| Presentation |  |  |  |  |  | 21 | 21 | 0.0% |
| Issuer's ML-DSA-65 |  |  |  |  |  | 1,664 | 1,664 | 0.4% |
| Issuer's ML-DSA-65: Keccak | 79,280 | 3,120 |  |  |  | 16 | 82,416 | 21.3% |
| Issuer's ML-DSA-65: lift |  | 7,335 |  |  |  |  | 7,335 | 1.9% |
| Issuer's ML-DSA-65: opening | 1,360 | 200 |  |  |  | 1,606 | 3,166 | 0.8% |
| Issuer's ML-DSA-65: opening: is it bits |  |  |  |  |  | 657 | 657 | 0.2% |
| Issuer's ML-DSA-65: opening: projections |  |  |  |  |  | 4,230 | 4,230 | 1.1% |
| Issuer's ML-DSA-65: opening: last witness |  |  |  |  |  | 16,680 | 16,680 | 4.3% |
| Issuer's ML-DSA-65: opening: commitments and cross terms of 2 rounds |  |  |  |  |  | 17,088 | 17,088 | 4.4% |
| Holder's ES256: circuit | 13,952 | 1,152 |  |  |  | 47 | 15,151 | 3.9% |
| Holder's ES256: link to the table | 11,776 | 992 |  |  |  | 100 | 12,868 | 3.3% |
| Holder's ES256: opening | 192 | 16,416 | 18,688 | 16,032 | 1,168 | 52 | 52,548 | 13.6% |

**SVP3 presentation, Everyday80: 866,578 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| What the holder signed |  |  |  |  |  | 34 | 34 | 0.0% |
| Rows A & B = C | 4,400 | 160 |  |  | 120 | 40 | 4,720 | 0.5% |
| Table lookups | 13,080 | 1,600 |  |  | 1,560 | 408 | 16,648 | 1.9% |
| SHA-256 rounds | 7,880 | 400 |  |  | 240 | 72 | 8,592 | 1.0% |
| Wiring | 7,680 | 480 |  |  |  | 72 | 8,232 | 0.9% |
| Table: claim batch | 1,840 | 40 |  |  |  |  | 1,880 | 0.2% |
| Table: opening | 2,000 | 23,080 |  |  |  | 200 | 25,280 | 2.9% |
| Table: tree 0 |  |  | 55,808 | 22,656 |  |  | 78,464 | 9.1% |
| Table: tree 1 |  |  | 12,920 | 15,776 |  |  | 28,696 | 3.3% |
| Proof |  |  |  |  |  | 40 | 40 | 0.0% |
| Link to the signatures | 1,840 | 40 |  |  |  | 24 | 1,904 | 0.2% |
| MACs of the signatures' inputs |  | 96 |  |  |  |  | 96 | 0.0% |
| Presentation |  |  |  |  |  | 21 | 21 | 0.0% |
| Issuer's ML-DSA-65 |  |  |  |  |  | 18 | 18 | 0.0% |
| Issuer's ML-DSA-65: masked Keccak | 97,976 |  |  |  |  |  | 97,976 | 11.3% |
| Issuer's ML-DSA-65: Keccak's mask bank |  |  |  |  | 413,636 | 48 | 413,684 | 47.7% |
| Issuer's ML-DSA-65: lift |  | 2,560 |  |  |  |  | 2,560 | 0.3% |
| Issuer's ML-DSA-65: module equations |  | 288 |  |  |  |  | 288 | 0.0% |
| Issuer's ML-DSA-65: hidden products | 2,400 | 160 |  |  |  |  | 2,560 | 0.3% |
| Issuer's ML-DSA-65: bit test | 2,280 | 40 |  |  |  |  | 2,320 | 0.3% |
| Issuer's ML-DSA-65: hidden tape |  |  |  |  |  | 91,358 | 91,358 | 10.5% |
| Holder's ES256: circuit | 13,952 | 1,152 |  |  |  | 47 | 15,151 | 1.7% |
| Holder's ES256: link to the table | 11,776 | 992 |  |  |  | 100 | 12,868 | 1.5% |
| Holder's ES256: opening | 192 | 16,416 | 18,688 | 16,672 | 1,168 | 52 | 53,188 | 6.1% |

`SVP1` has two P-256 proofs, which are half of it. `SVP2` and `SVP3` have one, and in the other's place a proof of an ML-DSA-65 signature: 133,236
bytes where a part of the signature is shown and 610,764 where none is.

## A passkey

**DRGDEL02 passkey delegation in a pool, everyday-80: 156,905 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| Statement |  |  |  |  |  | 358 | 358 | 0.2% |
| Bundle |  |  |  |  |  | 23 | 23 | 0.0% |
| Rows a & b = c | 3,600 | 160 |  |  | 120 | 24 | 3,904 | 2.5% |
| Link to the signature | 1,440 | 40 |  |  |  | 24 | 1,504 | 1.0% |
| Table: claim batch | 1,600 | 40 |  |  |  |  | 1,640 | 1.0% |
| Table: opening | 1,520 | 23,080 |  |  |  | 144 | 24,744 | 15.8% |
| Table: tree 0 |  |  | 28,160 | 15,744 |  |  | 43,904 | 28.0% |
| MACs of the signature's inputs |  | 48 |  |  |  |  | 48 | 0.0% |
| ES256: circuit | 13,952 | 1,152 |  |  |  | 47 | 15,151 | 9.7% |
| ES256: link to the table | 11,776 | 992 |  |  |  | 100 | 12,868 | 8.2% |
| ES256: opening | 192 | 16,416 | 18,688 | 16,224 | 1,168 | 52 | 52,740 | 33.6% |
| Proof |  |  |  |  |  | 21 | 21 | 0.0% |

**DRGDEL02 passkey delegation in a pool, standard-128: 292,917 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| Statement |  |  |  |  |  | 358 | 358 | 0.1% |
| Bundle |  |  |  |  |  | 23 | 23 | 0.0% |
| Rows a & b = c | 3,600 | 160 |  |  | 120 | 24 | 3,904 | 1.3% |
| Link to the signature | 1,440 | 40 |  |  |  | 24 | 1,504 | 0.5% |
| Table: claim batch | 1,680 | 40 |  |  |  |  | 1,720 | 0.6% |
| Table: opening | 1,600 | 43,560 |  |  |  | 160 | 45,320 | 15.5% |
| Table: tree 0 |  |  | 44,032 | 39,216 |  |  | 83,248 | 28.4% |
| MACs of the signature's inputs |  | 48 |  |  |  |  | 48 | 0.0% |
| ES256: circuit | 27,904 | 2,304 |  |  |  | 47 | 30,255 | 10.3% |
| ES256: link to the table | 23,552 | 1,984 |  |  |  | 100 | 25,636 | 8.8% |
| ES256: opening | 512 | 32,832 | 32,768 | 32,650 | 2,048 | 70 | 100,880 | 34.4% |
| Proof |  |  |  |  |  | 21 | 21 | 0.0% |

## A certificate in three shards

**A .zolean certificate of three shards, Standard128: 1,523,232 bytes**

| Part | Rounds | Values | Opened symbols | Paths | Hiding | Other | Bytes | Share |
|---|---|---|---|---|---|---|---|---|
| Certificate |  |  |  |  |  | 208 | 208 | 0.0% |
| Book, environment and goal |  |  |  |  |  | 432 | 432 | 0.0% |
| Ports |  |  |  |  |  | 256 | 256 | 0.0% |
| Entry, fuel and what came back |  |  |  |  |  | 96 | 96 | 0.0% |
| Padded sizes |  |  |  |  |  | 696 | 696 | 0.0% |
| Shape of the trace |  |  |  |  |  | 192 | 192 | 0.0% |
| Rows A & B = C of every region | 12,960 | 12,960 |  |  | 9,720 | 144 | 35,784 | 2.3% |
| Multiplications | 32,880 | 13,080 |  |  | 7,200 | 912 | 54,072 | 3.5% |
| Lookups in the arena | 16,520 | 35,840 |  |  | 69,000 | 1,512 | 122,872 | 8.1% |
| Lookups of hashes | 11,320 | 11,920 |  |  | 18,840 | 792 | 42,872 | 2.8% |
| Lookups of calls | 15,200 | 36,960 |  |  | 57,960 | 1,416 | 111,536 | 7.3% |
| Wiring | 13,680 | 960 |  |  |  | 168 | 14,808 | 1.0% |
| Table: claim batch | 6,480 | 120 |  |  |  |  | 6,600 | 0.4% |
| Table: opening | 7,680 | 130,680 |  |  |  | 840 | 139,200 | 9.1% |
| Table: tree 0 |  |  | 265,728 | 241,584 |  |  | 507,312 | 33.3% |
| Table: tree 1 |  |  | 144,680 | 167,088 |  |  | 311,768 | 20.5% |
| Table: tree 2 |  |  | 95,640 | 78,672 |  |  | 174,312 | 11.4% |
| Proof |  |  |  |  |  | 216 | 216 | 0.0% |

Three proofs, one after another, each with its own table: 65% is the trees, and each shard pays for all of its own. The book's digest and the
environment's root are in every shard, 96 bytes a shard.

## A batch for Solana

**SolanaSquared batch for L1, room `small`: 117,688 bytes**

| Part | Rounds | Opened symbols | Paths | Other | Bytes | Share |
|---|---|---|---|---|---|---|
| Transcript: header |  |  |  | 3,952 | 3,952 | 3.4% |
| Transcript: regions | 3,304 |  |  |  | 3,304 | 2.8% |
| Transcript: arena_link | 5,320 |  |  |  | 5,320 | 4.5% |
| Transcript: keccak | 29,872 |  |  |  | 29,872 | 25.4% |
| Transcript: hash_link | 4,840 |  |  |  | 4,840 | 4.1% |
| Transcript: exec_link | 4,736 |  |  |  | 4,736 | 4.0% |
| Transcript: adjacent_link | 3,296 |  |  |  | 3,296 | 2.8% |
| Transcript: wiring | 2,168 |  |  |  | 2,168 | 1.8% |
| Transcript: claim_batch | 1,128 |  |  |  | 1,128 | 1.0% |
| Transcript: opening | 4,512 |  |  |  | 4,512 | 3.8% |
| Table: tree 0 |  | 9,728 | 14,336 |  | 24,064 | 20.4% |
| Table: tree 1 |  | 6,384 | 10,688 |  | 17,072 | 14.5% |
| Table: tree 2 |  | 6,384 | 7,040 |  | 13,424 | 11.4% |

## What the sizes are made of

`E` is 40 bytes, a value of `GF(2^320)`. A digest is `d` bytes: 32 at `Everyday80`, 48 at `Standard128`, and 50 in the P-256 half. A tree of `2^h`
leaves opened at `q` places sends about `q (h - log2 q)` digests, so a path costs the levels at which the queries have parted, and not `h`.

**The binary table** (`ZkUniformOpening`), of `2^n` bits in `2^w` words, `w = n - 6`, folded by `k_0, k_1, ...` down to `2^f` coefficients, with
`Q_0` distinct queries at the first tree and `Q_i` at tree `i`:

```text
claim batch    E (2 n + 1)
opening        E (64 + 2 w + 2 (w - f) + 2^f + 1) + d (trees)
tree 0         8 * 2^k_0 * Q_0             + d * (digests beside its paths)
tree i         E (2^k_i * Q_i - Q_(i-1))   + d * (digests beside its paths)
```

The spend at `Everyday80` is `n = 21`, `f = 9`, one tree of 64-word leaves and 112 queries; at `Standard128`, `n = 22`, leaves of 32 words at 176
queries, then a tree of four-symbol leaves at 174. For a level of `λ` bits the queries are `λ` over the bits a query is worth at the code's rate,
and a digest is `O(λ)` too: the paths grow as `λ² (log N - log λ)` and the opened symbols as `λ` for each tree. The sum-checks grow as `log N`, and
the `2^f` coefficients are the schedule's choice.

**A hiding coprocessor** adds `3 E` for each product of two hidden values. Rows `A & B = C` over `2^r` rows and `2^w` words are `E (3 (r + 6) + 2 (w
+ 6) + 4)`.

**The P-256 half** (`P256LinkedProof`), with a scalar of `S` bytes (32 or 64), `2^m` coefficients, leaves of `2^k` and `q` queries with a salt of
`s` bytes:

```text
opening        S (2 k + 1 + 2^(m - k)) + q (32 * 2^k + s) + d (1 + digests beside the paths)
```

Linked to a table, `Everyday80` is `m = 12`, `k = 3`, `q = 73`, `s = 16`, and `Standard128` is `m = 13`, `k = 4`, `q = 64`, `s = 32`. The 512
coefficients in the clear are a fifth of the proof at either level. The circuit's check and the link are the same count of scalars at both, so they
double with the scalar.

**A mask bank** (`ZkPcsProof`) of `2^l` values commits the masked table and its mask together, and opens at each query `2 * 2^k_0` values of `E` and
a salt of `E`, then folds as the table does.

## What is no longer sent

A verifier that checks `x = y`, where it computes `y` and is sent `x`, can compute `x` and check what else depends on it. Here that is a Merkle
leaf. The transcript never absorbed any of these symbols, so the challenges, the queries and every other byte of a proof are as they were.
`Dsig.Sidecar.DerivedSymbols` states it: some symbols pass the equations and the paths exactly when the derived ones pass the paths (`masks_iff`,
`fibers_iff`).

1. **The mask at a query of the P-256 opening.** The codeword that is opened is `Fold(fiber) + β R`, and the clear coefficients say what it is at
   each query. `R` at that place follows, for `β` not zero, and it is in the leaf with the fiber. One scalar a query.
2. **The fold at a query, in the later rounds of a batch's opening.** Each later tree was opened with whole leaves, among whose symbols are the
   folds of the round before. The binary table's opening already left these out.
3. **The same in a mask bank's opening** (`ZkInnerOpening`).

| Proof | Before | After | Saved |
|---|---|---|---|
| P-256 signature, `Everyday80` | 70,890 | 68,554 | 2,336 (3.3%) |
| P-256 signature, `Standard128` | 133,390 | 126,734 | 6,656 (5.0%) |
| P-256 linked to a table, `Everyday80` | 83,319 | 80,983 | 2,336 (2.8%) |
| P-256 linked to a table, `Standard128` | 160,217 | 156,121 | 4,096 (2.6%) |
| 16 secp256k1 signatures, `Everyday80` | 282,564 | 265,508 | 17,056 (6.0%) |
| 16, `Standard128` | 538,954 | 494,730 | 44,224 (8.2%) |
| 256, `Everyday80` | 395,308 | 371,564 | 23,744 (6.0%) |
| 256, `Standard128` | 790,382 | 729,518 | 60,864 (7.7%) |
| `SVP3`, its mask bank | 440,876 | 413,636 | 27,240 (6.2%) |

Each pair is of one seed, before and after, by `measure_circle_p256` and `measure_secp256k1_batch` (`dsig-v2/crates/dsig-sidecar/tests/measure.rs`)
and, for the last row, by the example. The times of proving and checking did not move by more than runs differ. So an `SVP1` presentation is 4,672
bytes shorter at `Everyday80` and 8,192 at `Standard128`, an `SVP2` 2,336, an `SVP3` 29,576, and a passkey 2,336 and 4,096. Nothing changed for a
spend, a flow order, a ticket, a certificate or a batch.

The formats are `CBF2`, `ZKP2` and `ZKB2` for `CBF1`, `ZKP1` and `ZKB1`. A proof in an old form is refused.

## What is left, and what it would take

None of these is a packing. The first is engineering outside the proofs; the others change parameters or a protocol, and need their accounting done
again.

* **Hex.** A proof in the node's messages is two characters a byte. Bytes in the body, or a part beside the JSON, would halve what a wallet uploads
  and what nodes send each other: 194,098 bytes for the order above in place of 388,196.
* **The mask bank of `SVP3`.** `ZkPcsParams::qrom_128` is the only set it has. It is at rate 1/4 under the unique-decoding bound, because it folds
  with one scalar; the table's opening went past that bound with the affine fold. A set for `Everyday80`, or that fold, would take fewer queries;
  how many has not been worked out.
* **Coefficients in the clear.** 20,520 bytes of a spend and 16,384 of a P-256 proof at `Everyday80`. The schedules stop folding early because it is
  the prover's cheapest place to stop. Another round or two sends fewer coefficients and opens another tree.
* **Shards one by one.** One table for all three would have one set of trees. Two thirds of a certificate are its trees.
* **One symbol more at the last tree** of each opening follows from the clear coefficients in the same way. It is one value a leaf where the last
  tree is of values of `E`: 174 leaves, 6,960 bytes, of a spend at `Standard128` (*estimate*). The binary table's verifier is also emitted from
  Lean, so the change begins there.
