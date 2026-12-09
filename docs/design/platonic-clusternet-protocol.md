# Platonic clusternet protocol: a transport that can go on the record

Status: design note, 2026-12-08. Nothing here is built. Written down so it can be picked up later; it came
out of the pqtlsn work (`~/dev/pqtlsn`), where nearly all of the cost is spent undoing one property of
TLS 1.3.

## Why TLS 1.3 is the wrong shape for us

TLS 1.3 is a good protocol for two parties who trust each other and nobody else: forward secret, deniable,
committing to nothing. That is the right default against someone seizing a transcript. It is the wrong
substrate when the endpoints do not trust each other and third parties must rely on what was said (an agent
that holds property, a worker paid per token, a court that slashes on evidence).

| Property of TLS 1.3 | What it costs us |
|---|---|
| Only the handshake is signed; application data is symmetric AEAD | The client can forge any response. Proving "the server said this" needs MPC-TLS, a relaying notary, or a TEE. |
| Both directions derive from one master secret | The client necessarily holds the server's write key. There is no send-only or read-only access. |
| Key schedule is a chain of HMAC-SHA256 | About 90% of the gates in pqtlsn's handshake are key derivation. |
| AES-GCM and ChaCha20-Poly1305 are not key-committing | A ciphertext does not fix its key; proofs have to derive the key inside the proof. |
| Records are bytes | Claims are about byte offsets in an HTTP stream, with parsing rules added afterwards. |
| A response is bound to its request only by stream position | "This answer was to that question" is not a cryptographic fact. |
| Identity is a DNS name under WebPKI (mostly P-256) | Nothing ties the peer to code, model, or state. |
| No witness role, no time, no accountable randomness | A sampling server can be re-asked until it says what is wanted. |

## What the protocol does

Repudiation stays the default. Commitment is something a party opts into, per stream, per field, for a
named verifier.

1. **Receipt mode.** Each side keeps a running hash chain over the conversation. On request it signs the
   chain head. A signed head is transferable evidence and needs no MPC. Per-message authentication uses
   hash-based one-time signatures (WOTS under a Merkle root) with the root signed once by the long-term
   key (Ed448 + ML-DSA), so the per-message cost is a few hashes. Deniable mode uses KEM-based
   authentication and signs nothing.
2. **Typed messages with Merkle roots.** A message is a canonical structure whose fields are salted
   leaves; the chain commits to the root. Disclosing a field is a Merkle path. Selective disclosure needs
   no zero-knowledge proof, and a proof about a hidden field has a small, typed statement.
3. **One permutation.** Key derivation, authenticated encryption and the transcript hash all come from one
   Keccak-family duplex (the tree already uses TurboSHAKE). One primitive to specify and prove in Lean; one
   cheap XOR-AND circuit when a proof or an MPC is needed. The AEAD is key-committing by construction.
4. **Directional keys.** Send and receive keys are independent contributions, so a party can hand out
   read access to one direction without the ability to write in either.
5. **Request and response are bound.** A response commits to the hash of the request it answers and to the
   chain head it was produced at. An exchange receipt is one object.
6. **Capabilities, not bearer secrets.** Authorization is an attenuable grant bound to the channel (the
   `Owner says[lo..hi @ era]` shape from the BushelCore surface syntax), proven by possession. A published
   transcript leaks nothing reusable, so there is no "hide the API key" problem.
7. **Identity is a key plus attested state.** The handshake binds the endpoint's post-quantum keys to a
   state root and a code or model digest, optionally with a TEE quote or a proof: "vat X at root R running
   model M" is part of the session.
8. **Witnesses are a role.** A party on the path co-signs the ciphertext chain without holding keys,
   singly or as a `(t, n)` threshold. This is the relaying notary of `panzk-zktls::threshold_notary`,
   made part of the protocol with its single-exchange and release rules.
9. **Sealed replies.** A reply can be sent encrypted, then acknowledged or paid for, and only then opened
   (key release after commitment). This gives fair exchange for inference and anti-reroll in one
   primitive, and it meters against PqTab and PayChannel ticks.
10. **Accountable sampling.** Where a server samples, the seed is a function of the transcript, a beacon
    and the server's key, so the output is a function of the conversation and can be checked.
11. **Time.** A chain head can be anchored to the spine or a beacon; a receipt carries the inclusion.

Key exchange is ML-KEM-1024 hybrid with X448, as `dark-3pc-core::net::tcp` now does. The protocol runs
over dregg-onion when metadata matters.

## Limits

- It helps only between parties that speak it. Outside services keep speaking TLS, so a TLS notary
  (`pqtlsn`) remains the adapter at the boundary. This protocol is for vat to vat, client to worker, keeper
  to committee.
- Non-repudiation cuts both ways: a signed transcript can be demanded under coercion. Receipt mode must be
  opt-in per stream, and designated-verifier or field-level disclosure should be the common case.
- Hash-based one-time signatures need state. A party that reuses a leaf loses unforgeability for that
  leaf; the chain position must be the leaf index.
- Sealed replies make the last message a liveness question. The rule for a sender that never opens has to
  be decided with the bond and court machinery, not left implicit.

## Where to start, when someone does

Much of this exists in the tree in pieces and has not been mapped: signed stream receipts in
`dreggference`, the `dregg-id` transport (DRGNET01), `dregg-onion` cells and SURBs, the threshold notary,
payment grants, the grant syntax. The first step is that map. The second is one Lean specification of the
session (chain, modes, witness and release rules) that the existing pieces are shown to refine, in the
style of `IdealVatWorld` and `RefinementContract`. New wire formats come after both.

Related findings from the pqtlsn prior-art sweep (`~/dev/pqtlsn-research/PRIOR_ART_2026-12-08.md`, Q6):
commit-then-release of a withheld key is the original 2014 TLSNotary flow; a bond in place of key
withholding makes the keeper a permanent last revealer and needs a bond covering the worst-case swing of
one step.
