# Private exchange with two Pool5 wallets

**Two independently proved transfers settled together in a local simulation of
the deployed Solana programs. Each transfer also worked on its own when its
writer authorized it.** A wallet using this construction must control its own
writer and restrict its final signature to the complete pair. The current
SPL swap cannot give the relay the same privacy.

The [unsigned capture](fi-private-exchange.json) uses two disposable instances of the
website wallet under Node. A paid 100 units of asset A from 125. B paid 250
units of asset B from 300. Each wallet reopened its incoming payment and
change after clearing and unlocking the vault. The experiment starts with two
synthetic note commitments. No account funded a deposit, signed a transaction
or paid fees. No proof went to a network service.

## Reproduce

Run from the workshop root with the web dependencies and single-thread
wallet WASM installed. The [driver](../../scripts/fi-private-exchange.py)
uses the same pinned public deployment as the [pool provisioner](../../scripts/fi-provision-pool.py).
The first command reads public program bytes, pool and key, checks rent,
then asks Devnet to simulate two fixed unsigned packets with missing stages.
The second runs fully offline with cached program images and warm dependencies.

```sh
uv run --script scripts/fi-private-exchange.py --devnet
uv run --offline --script scripts/fi-private-exchange.py --images "$images"
```

The image directory must contain the pinned `dreggference_program.so` and
`dsig_solana_sbf.so`. The driver checks both hashes. Runtime and proof
length vary with the machine and fresh randomness. The capture contains
public statements, proof hashes, commitment paths and measurements. Each
fresh run generates and verifies new proofs.

To replay a public browser fixture, add `--bundle FILE` to either command.
The [wallet harness](../../scripts/fi-private-exchange.mjs) can make one.

```sh
dir=$(mktemp -d)
node scripts/fi-private-exchange.mjs --export > "$dir/pair.json"
uv run --offline --script scripts/fi-private-exchange.py --images "$images" --bundle "$dir/pair.json"
```

The bundle has `format: "fi-private-exchange/v1"`, `leaves` (2–4096 ordered
32-byte hex commitments) and `legs` (two records). Each leg has a hex
`writer`, `joinsplit` from `spendProofToJson(proof, 12)`, a hex `memo_hash`
and two base64 `drgdisc3_memos`. Each wallet uses its own fresh writer for
both public account fields, the real pool scope for both scopes, Everyday80,
the direct SBF key, zero withdrawal and zero fee. The private payment is
output 0 and change is output 1. Both legs open the same root in this test.

Imported bundles are checked locally. Their report sets `fixture` and
`proveMs` to null. A bundle supplies only the public tree, proofs and sealed
frames. The driver cannot determine the agreed price, validate private
ownership, recover notes or establish live unspentness from it. Only use test
data. A released proof and its public fields may be linkable.

## Signed rollback and recovery in an isolated bank

The [signed capture](fi-private-exchange-signed.json) is an independent run.
It uses new proofs, commitments, blockhash and disposable signers. It requires
the cached public images and rejects both external bundles and network mode.

```sh
uv run --offline --script scripts/fi-private-exchange.py --images "$images" --signed-local
```

All stage packets and the final pair were signed and sent to the same
in-memory LiteSVM bank with signature checks enabled. Three fresh keys
belong to the two independent stage writers and the final fee payer. No
real wallet, RPC or broadcast is involved. The `authorization` records
contain the versioned message bytes and ordered public signatures. Verify
each Ed25519 signature against the exact bytes decoded from `messageHex`.

1. The payer signed each isolated transfer and attached that writer's
   signature from the pair. Both attempts failed signature verification.
   The bank charged no fee and changed no tracked account.
2. All three signers deliberately signed a pair with the first byte of the
   second payment commitment changed by one bit. The first instruction
   succeeded, the second failed with error 35. The driver compared complete
   bank accounts before and after `send_transaction`. The pool including
   its root, both stages and both writer accounts were unchanged. The
   four marker accounts remained absent. Only the fee payer lost 15,000
   lamports.
3. The original signed pair then succeeded using the same stages. The payer
   spent another 15,000 lamports. Execution used 362,838 CU in this run.
   Both stages closed, four markers held 2,884,000 lamports and each
   writer's balance reconciled against stage fees and permanent marker rent.
   The pool's SOL balance was unchanged. A public asset vault was absent
   before and after execution. No actual SPL backing was tested.

The wallet harness checks each real input's amount, mint and nullifier,
then verifies both recipients' note openings against the projected root.
The committed bank root matched that projection. A recovered 25 A and 250 B.
B recovered 100 A and 50 B. Totals remained 125 A and 300 B. Adding one
unit to an output failed during wallet witness construction. This is
a prover-side refusal. The test does not establish a general soundness
result for conservation. An unrelated wallet opened none of the four
frames. The process running this fixture created both wallets and knows
their synthetic terms. This test does not demonstrate isolation from a
host running both wallets, resistance to metadata inference, a real
wallet signing policy, or a permissionless timeout.

## What the installed programs accepted

The finalized read at slot 533619999 matched the [current pool](fi-operations.md)
and its frozen flat D12 JoinSplit key. The pinned core and verifier hashes
are in the capture. LiteSVM ran their exact bytes with signature verification
off. Each successful simulation supplied the writable accounts for the next
step. The local pool used the deployed header and a new tree. The verifier
used the pinned frozen key payload and verified every proof from upload to
receipt. The stage account contained the full proof before verification.
Opcode 29 shrank each verified stage to 168 bytes.

| Measured step | Packets | Wire bytes | CU | Modeled fees in lamports |
| --- | ---: | ---: | ---: | ---: |
| A, 261,866 proof bytes | 166 | 304,271 | 90,388,160 | 830,000 |
| B, 264,946 proof bytes | 167 | 307,572 | 90,440,574 | 835,000 |
| Paired execution | 1 | 1,328 | 352,339 | 15,000 |
| Total | 334 | 613,171 | 181,181,073 | 1,680,000 |

The writers temporarily supplied 2,460,963,550 and 2,468,894,550 lamports
in the model. Shrinking left 762,200 each until settlement. Four permanent
spent markers required another 2,884,000 in total. Timings cover local work,
excluding network delay. Proof generation took 1,281 and 1,161 ms. The
driver uses separate growth, write, freeze and shrink steps. It uses small
legacy crank packets with an explicit CU budget to match LiteSVM's handling
of compute limits. The largest packet was a 4,021-byte v1 write. Peak
consumption was 1,163,274 CU against a 1,400,000 limit.

The final v1 transaction has two instructions, 14 account addresses and
three signature slots. The locked solana-message 4.6.0 v1 limits are
64 instructions, 64 addresses, 12 signatures and 4,096 bytes. A legacy
1,232-byte packet cannot carry this transaction. At slot 533620001 both
the 1,328-byte pair and 4,021-byte write sizing controls reached the
deployed verifier. Each returned the expected `InvalidAccountData` for
the absent stage. These RPC calls establish packet admission only.

* The two transfers appended four outputs in payment, change, payment,
  change order. Their final root matched the wallet's independent tree.
  Both stages closed and all four nullifier markers were present.
* Changing one bit of the second payment commitment let the first
  instruction execute, then failed at index 1 with error 35. Substituting
  the fee payer for the second writer failed there with invalid account
  data. Neither simulation returned a successful post-state.
* A replay with the spent markers and both verified stages retained in
  a separate fork failed with error 30, nullifier already spent.
* Each leg alone succeeded with its own simulated authorization. Neither
  proof enforces a companion leg or expiry. A payer capable of signing
  both writers could execute them separately.

## Where the privacy comes from

The [flash route](../../dreggference/crates/dreggference-wire/src/coreceipt_flash.rs)
serializes the 280-byte terms in instruction 99. Both mints, amounts,
floor, timing, owner and receive roots are visible. The public AMM also
uses named vaults and amounts. Moving the fill proof and note encryption
to the wallet can keep openings off the relay. It cannot conceal this trade.

In the [JoinSplit](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs)
the public asset is zero when both public flows are zero. The private
recipient and change belong inside the commitments. The two parties
agree on terms and salted invoices privately. A separate sponsor sees the
linked proofs, writers, roots, nullifiers, commitments, delivery hashes
and timing. A counterparty sees the negotiated trade. A sponsor who
knows a wallet's directory ID can [test the 16-bit memo hints](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L283).
Faucet requests disclose descriptors. A tiny pool, public funding, exits
and network metadata also support inference.

## What a live implementation needs

1. Each wallet must check its expected payment commitment against the
   opposite leg and save its invoice and change independently of the peer.
   Check the target deployment and the actual verifier receipts. The
   [verifier](../../dsig-v2/crates/dsig-solana-sbf/src/program.rs) requires
   the stage writer to authorize creation, writes, freeze, shrink and
   close. Each writer needs funding and an independent abort path.
2. The existing opcode 103 option needs both wallet-controlled writers
   online for the final message. Reconstruct the entire v1 message from
   approved terms and stages before signing. Pin the fee payer, blockhash,
   programs, account roles, exact two instructions, zero public outflows
   and four outputs. Neither wallet should sign an isolated spend or give
   its writer key to the sponsor. A recent blockhash limits transaction
   lifetime by block height. It cannot enforce an agreed last slot. Check
   finalized markers and appends before retrying or refunding stage rent.
3. For a strict last slot and independent sponsorship, prefer the existing
   [paired RFQ design](solana-rfq.md). Its [consumer](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs#L1546)
   checks both legs, the deadline and a quote bound into both proofs.
   The installed core lacks that dispatch. Empty opcode 103 failed for
   missing accounts, while 115 matched unused opcode 255 at error 1 and
   60 CU. A full 619-byte instruction with ten accounts and deadline 1
   also returned error 1. Current source checks expiry before decoding
   either leg and would return 21. Key compatibility alone cannot enable
   115. The older banked [SDK rehearsal](solana-rfq.md) uses a different
   key from this flat pool.
4. A new guard program could instead derive a writer PDA from sponsor,
   deployment, deadline and both payment commitments and order nullifiers.
   It would need to restrict every writer invocation, including stage
   funding and refunds, and sign both transfer calls together only before
   expiry. This requires a deployment and separate CPI and rent tests.
   A guard instruction appended by a relay controlling ordinary writers
   can simply be omitted. Neither guard nor a core upgrade was deployed.
5. Both routes need independent liquidity, a private invoice channel,
   production wallet authorization tests, policy and unspent
   checks, and a durable relay journal for both stages, encrypted deliveries
   and four appends. Reconcile a missing reply against finalized state and
   prove each party can spend its proceeds on restart. Never silently
   forward a private quote to the public AMM.
