# What can a verifier learn from a private API exchange?

15 December 2026. Consider the move in a game. An agent receives a private
instruction from the player. It asks a model to name a legal move. The model
replies with a proposal. The executor still decides whether that move is
legal and whether the player authorized it.

Six distinct claims matter to the next participant.

| Question | Evidence | What remains separate |
|---|---|---|
| Who can connect the caller to this service? | Per-hop transport and admission, independent operators, payment and return-path analysis | A provider can recognize the prompt itself. Timing, funding and reuse of identifiers still matter. |
| Did the submitted body have the agreed shape? | Exact literal spans and constraints on the other plaintext bytes, inside the proof of the request record | The source of the private words |
| Did those words come from the approved game state? | Equality to a value in the preceding certified transition, including its encoding | The preceding state must be authenticated independently |
| Did the service answer? | A bound response and a request delivery guarantee, with independent seat and certificate policy | The actual internal computation |
| Did a specific model perform the work? | A computation proof against the chosen model and exact execution semantics, or a separately trusted attestation | The safety or truth of its output |
| Can the caller act on it or the worker collect? | A scoped continuation, current authority and an exclusive consumption record | Receipt validity alone confers no authority |

## The part that can disappear

For a restricted renderer, the verifier already has an authenticated witness
to its output. Check membership in the renderer's image directly. For
example, suppose the template is `prefix ‖ x ‖ middle ‖ x ‖ suffix ‖ y`.
The public strings and widths fix all offsets. Read the first occurrences
of `x` and `y` as the existential inputs. Check the public bytes, the input
alphabets, and equality of the second occurrence of `x` to the first. Those
conditions suffice to reconstruct a rendering. No extra commitment to a
second copy of the prompt is needed.

The [request policy](../../panzk/crates/panzk-zktls/src/pqtlsn_bridge.rs)
uses one NUL per private byte and one slot ID per maximal NUL run. The
[parser](../../panzk/crates/panzk-zktls/src/json.rs) consumes the complete
template, disallowing holes in keys, punctuation and escapes, and rejects
duplicate keys. A private byte must be printable ASCII other than a quote
or backslash. The [record proof](../../panzk/crates/panzk-zktls/src/lib.rs)
uses the existing two byte checks on the first occurrence and eight bit
equalities per copied byte, even across ChaCha blocks. It binds the
equality pairs into the proof statement. This adds no third record proof.
It does add constraints. Slot lengths, locations, equality and literal
text are public. Use distinct IDs for independent values. This mode
requires a pinned POST target, excludes a separate public body interval,
and uses one application record in each direction.

The verifier chooses the template. The [Bushel caveat](../../panzk/crates/panzk-zkvm/src/zktls_oracle.rs)
and [suspended tool spec](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs)
commit to it before delivery. The [form codec](../../panzk/crates/panzk-zkvm/src/agent_continuation/codec.rs)
uses tool tag 5 for the template variant. The [evidence codec](../../panzk/crates/panzk-zkvm/src/agent_continuation/evidence.rs)
still carries the wire records and exchange proof. The verifier must
recover the expected form from its own authenticated state.

An independent slot permits *any* string of its class. Repeating a game
identifier inside one request proves consistency only within that request.
To prove the authorized player supplied it, also constrain the first
occurrence against the earlier transition. If one prover owns both traces,
compare the bytes inside that proof. If the earlier owner leaves, require
a binding to a salted commitment at that cut and retain just the permitted
opening. Bind a unique run or turn to the exchange when freshness matters.
Two forms that allow the same exchange can otherwise accept the same result.
Check a current grant and consume the economic effect once.

## What happened in the earlier systems

* In the sibling **breadstuffs** repository, `42cb30bab` introduced
  zkAnthropic and `28523fb8f` named the general work zkOracle.
  `zkoracle-prove/src/render.rs` checks a render attestation and supports
  replay with the inputs. `0c1736da2` records a live Bedrock exchange
  with a locally operated TLSNotary service, a Claude proposal of
  `press_on` and a TurnReceipt. The executor confined the possible moves.
  `zkoracle-live/src/tlsn_bedrock.rs` hid the body. That run does not
  certify that a private renderer supplied it.
* In **pqtlsn** at `4185093`, `crates/pqtlsn-mpc/src/receipt.rs` verifies
  the native v5 receipt. Independently pin seats, minimum threshold, context,
  host, time and trust roots. Require a bound response and check the
  request split and transport. A prover connection attests a prefix.
  Exact delivery needs the corresponding seat guarantee. A prover-only
  tail does not authenticate its hidden contents. WebPKI authentication
  still uses the certificate's signature scheme. The documented LLM probes
  with placeholders report authentication errors. The older hidden fact
  circuit in `9352f73` was removed in `716d15e`.
* PanZK's deferred bridge and native v5 have different witnesses. The
  bridge proves from a handshake secret. Native MPC keeps it shared.
  Do not export it. A production adapter should verify the native receipt,
  prove response openings against the endorsed application-secret commitment
  and record roots, and separately bind the client plaintext to committed
  request records under an appropriate split. [Sealed runs, P6](../sealed-runs/DESIGN.md)
  describes this missing protocol step. A local bridge test cannot establish it.

## Network and payment

[Lunarproxy](https://github.com/vbuterin/lunarproxy) separates network
anonymity, payment and local rewriting. The [zkAPI client](https://github.com/ethereum/zkapi/blob/main/zkapi-clientd/docs/PRIVACY.md)
gets short-lived provider access while keeping inference content out of
its wallet helper. The provider still reads the content. Keep this process
boundary even when someone requests evidence of the exchange.

The [three-hop loopback regression](../../dreggference/crates/dreggference-node/tests/onion_stream_infer.rs)
uses four circuits and a synthetic encrypted projection. With the relay
clocks advanced by the owner, the six application ticks carried approximately
355 KiB. The entry framing in both directions amounts to
`6 × 4 × ((12 + 46,680) + (8 + 46,920)) = 2,246,880` bytes before setup,
TCP and the other hops. A passing run tolerated two damaged shards per tick
in each direction. The [blind tunnel](../../onion/crates/dregg-onion/src/blind_stream.rs)
used by the packed GPU client terminates at the egress. That operator can
see application metadata even when activations are encrypted.
The [paid full-pass client](paid-inference-cli.md) is a third path with a
local worker that sees the prompt. Combining claims from all three would
overstate what one purchase provides.

The [relay stamp](../../onion/crates/dregg-onion/src/stamps.rs) buys admission.
Give clients the same frozen cohort root to avoid distinguishing them by
issuance order. The [HTTP passkey](../../panzk/crates/panzk-passkey/src/statement.rs)
and [funding note](../../dreggference/crates/dreggference-wire/src/pool_spend.rs)
use different nullifiers. Have the spending proof identify the funded
reservation. Authenticate permission to use that reservation separately.
A delivered [courier ticket](market-delivery.md) gives read access. The
funded terms must specify what evidence authorizes collection.
