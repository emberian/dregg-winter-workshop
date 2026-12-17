# What the Agave fill identifies

Run `uv run --no-project docs/notes/term-joins.py` at the workshop root.
The [control](term-joins.py) reads the [slot 5 policy](../../panzk/research/bank/fixtures/fill.policy.json)
and its compressed edge offline. It checks representation agreement. It
assumes the two files and the public test invoice inputs in
`consensus/src/bin/bank-capture.rs`. Bank authentication,
EVM execution and wallet approval remain separate obligations.

Changing packed byte 375 from `b3` to `b2` changes intent `12366494…`
to `5b5a1248…` and changes the outcome PDA. Both runs through the actual
[Origin.prepare](../../dreggference/scripts/reverse_origin.py) put the
same 48 bytes in the bus. The fixture's bus is
`Keccak256(program || genesis || target_scope) || invoice_pin[:16]`.
It identifies neither the order nor an invocation. The second order is
a local encoding control only. Deployment, entropy and time are stubbed.
The first order matches all 376 saved bytes. Its 197-byte record is
reassembled from the changed PDA, and its 169-byte invoice, 144-byte log
and entire 1,600-byte first-append pool including the frontier agree.

## Where to join an original request

Offsets are zero based, end exclusive. ABI starts after the selector.
The [SDK approval](../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
starts with `DRGPAY02` and embeds the entire packed order at `[8,384)`.

| Field | Packed | Static ABI | Approval | Vault escrow |
|---|---|---|---|---|
| Source amount | 128–144 | 144–160 | 136–152 | 80–96 |
| SOL amount | 176–192 | 208–224 | 184–200 | via fill key |
| Invoice pin | 192–224 | 224–256 | 200–232 | via fill key |
| Maker word | 224–256 | 256–288 | 232–264 | 192–224 |
| Note commitment | 256–288 | 288–320 | 264–296 | via fill key |
| Expiry | 288–296 | 344–352 | 296–304 | 120–128 |
| Request port | 296–344 | 352–400 | 304–352 | 224–272 |
| Nonce | 344–376 | 416–448 | 352–384 | via fill key |

The final 16 port bytes occupy the **left** half of an ABI word. The
other half is zero. The fill key commits the full intent and target
scope. The approval's adapter pin at `[448,480)` hashes the first 96
record bytes, including the PDA derived from the full intent. The route
also matches the complete terms. Feeding these derived fields back into
the original request would create a cycle.

The test payload uses a fixed domain, program, genesis, tier and
`terms[:296] || terms[344:]`. All 328 included single-byte changes
alter the request port. Each of the 48 bus changes leaves that projection
unchanged. All 376 changes alter the ABI and intent. The independent
TurboSHAKE implementation matches a frozen result from
[AsyncPowercallRequest::request_port_commit48](../../panzk/crates/panzk-zkvm/src/anchor_powercall.rs)
for test SoonId 7, zero local assets and local expiry era 15.
The test payload omits deployment and spending policy and uses public salt.
It cannot stand in for an original authorization. A real producer must
freeze those independent choices before allocation, retain the actual
handle and compare the full port before approving the derived order.

One further distinction matters when moving the Agave capture
into the wallet. Its three orders use the same note commitment. A single
PaymentBook reserves by that commitment, even across distinct intents.
Use independent invoices for three approvals in one book, or model the
three independent makers with separate books. A later lamport credit to
the first marker still describes the first order.
