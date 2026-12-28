# HTTP and wire reference

What a node answers. A wallet asks a light client, which answers reads itself and passes on to the sequencer what changes the ledger.

* Most answers carry `ok` or `error`. A pending swap returns HTTP 202 with only `pending`. `/metrics` is text, and `/rpc` has its own shape.
* Bytes are lower-case hex without `0x`, except for tagged state evidence and the optional base64 availability sample below. 64-bit numbers are decimal strings in answers, and strings or integers in requests.
* On a public network put `/node` in front of each path: `https://<host>/node/state`. The column **Front** says what `solana-squared front` lets through.
* [A follower](following.md), which anybody runs, answers `/network`, `/manifest`, `/status`, `/ready`, `/health`, `/light/batch` and `/light/account` in the same way.
* A light client's answers come with their evidence. Check them against the committee's entry in `anchor`, as the wallet does.

## Read

### Light evidence on `GET /state`

`ok.light` describes the last certified batch. Always verify the complete package against the network anchor.
The wallet's `Node.state()` resolves the following forms to the original hex before handing them to the verifier.

* Below 1 MiB of evidence, the field is lower-case hex as before. An empty string means there is no package.
* From 1 MiB through 1,500 KiB, remove the `base64:` prefix and decode standard padded RFC 4648 base64.
* Above 1,500 KiB, `batch:<seq>:<sha256>` identifies the package. Require the decimal sequence to equal
  `batches - 1`. Ask the same gateway for `GET /light/batch/<seq>?package=1`. Decode `availability_base64`
  as standard padded RFC 4648 base64. An older gateway may return a full batch with `availability_hex`
  instead. Require exactly one of these samples. Reconstruct the package from the hand-offs, header,
  certificate and decoded sample as in `tape.lightPackage`. Check the returned sequence
  and the lower-case SHA-256 of the binary package against the reference. If the batch is unavailable or either
  check fails, reject this snapshot. The digest binds the two responses. The light verifier still checks the
  certificate and the sample.

The package request omits transactions, account views and exits. To check an individual transaction, fetch
the full batch without a query and verify its data too. A full reply from an older gateway can transfer more
in total than an inline snapshot. Other fields such as note history can grow independently.
For a complete snapshot with the package in hex in one request, use `GET /state?leaves=0&spent=0&records=0`.
All three-cursor requests retain the original encoding. Update hex-only clients or switch them to this request
before serving large snapshots. Older clients using plain `/state` cannot decode either tagged form.

### Read endpoints

| Request | Front | Answer |
|---|---|---|
| `GET /network` | yes | What a client pins: `name`, `rpc` (Solana's), `sequencer`, `bridge` (the vault program), `vault`, `chain`, `instance`, `solana`, `programs`, `anchor`, `oneTime`, `sealers`. Every network reports `settledBy` as `proof`, `l1Proved` as `true` and the proof room in `l1Proofs.room`. Check capabilities such as `names`, `studio`, `markets` and `layers` separately. Treat an absent capability as unavailable. In particular, the node omits `agents` and `contracts` when the proof room cannot cover their writes. Where Solana runs beside the network, as at the Playground, `rpc` is an address of the operator's machine: ask that Solana through `POST /solana` |
| `GET /manifest` | yes | The network's manifest: the vault, the committee with its registrations, the genesis ledger. Every command with `--manifest` or `--network` takes the front's address in place of a file, and `solana-squared manifest --manifest https://<host>/node --out network.toml` keeps a copy |
| `GET /networks` | the front itself, without `/node` | The networks of the site: `[{at, network}]`, where `network` is the answer of `GET /network` there |
| `GET /state` | yes | The last batch's light evidence, inline or by reference as described above. With a pool also the notes' account, the pool, the offers that wait (`window`: `{intent, until}`, and `shut` with the reason where no batch pays that offer any more) and the last clearing |
| `GET /status` | yes | How the node stands: [fields](#status). When the front configures `follower`, it adds `X-Solana2-Exit: 1` (exposed via `Access-Control-Expose-Headers`) |
| `GET /next` | yes | `{seq, slot}` of the batch that an action sent now goes into. An Ed25519 key or a program signs for that slot alone, so ask right before. A one-time key signs for the last slot that its signature is good in, some slots after this one ([`auth_hex`](#one-time-signatures)) For private swaps see [proposal coverage](#private-order-coverage). |
| `GET /health` | yes | The process runs |
| `GET /light/notes?leaves=<n>&spent=<n>&records=<n>` | yes | The public history of the account of private notes, without that much of each list: with it an owner takes a note out of [a frozen vault](monitoring.md#the-end-of-a-vault) |
| `GET /exit.ssq` | yes | The last settled ledger and private-note history as one binary file (`SSQEND01`, `application/octet-stream`, up to 32 MiB) from the configured follower; `503` while catching up or busy, `502` if unreachable, unexpected or too large, `404` when the front configures no `follower` |
| `GET /light/batch/<number>` | yes | One batch with all of its published data. With `?package=1`, only `seq`, `handoffs_hex`, `header_hex`, `cert_hex` and `availability_base64` |
| `GET /explore` | yes | The index of the [explorer](operating.md#an-explorer): the newest 50 batches, each with what it did and how it settled, and totals. 404 where nobody keeps one |
| `GET /explore/batches/<number>`, `/explore/batch/<number>` | yes | The 50 batches before that one; and one batch with every transaction on Solana that wrote, checked and settled its proof, the deposits it took in and the payouts of its withdrawals |
| `GET /explore/account/<64 hex>` | yes | The steps of batches that the account is in, the newest 100, and what the same address paid in or was paid on Solana |
| `GET /explore/moves`, `/explore/moves/<n>` | yes | Deposits and payouts, the newest first; and those before transaction `n` of the vault |
| `GET /explore/vault` | yes | The vault as Solana has it: what it holds, its queue with the slot by which each entry has to be taken in, lease and freeze, committee, stakers, hand-overs |
| `GET /explore/find/<text>` | yes | What a batch number, an address, a digest, or a signature on Solana is of, or `null` |
| `GET /light/account/<64 hex>` | yes | [An account with its proof](#an-account), or `null` when there is none, which nothing proves |
| `GET /light/certified/<number>/<64 hex>` | no | An account under the state that the stakers' statement of that number certified, in a network of many producers |
| `GET /state?leaves=<n>&spent=<n>&records=<n>` | yes | The same without so many of the first commitments, nullifiers and payments of the shielded account. The three lists only grow: a wallet that has read them asks for the rest |
| `GET /pool/buckets?from=<epoch>&to=<epoch>` | yes | The shielded account's nullifiers, a list for each of these epochs, with the account's proof and its notes' state. `to` past the account's epoch means up to it. The request is of two epochs and says nothing of the asker's notes ([privacy](privacy.md#nullifiers-that-a-light-wallet-can-keep-up-with)) |
| `GET /sync/root`, `/sync/tags/<number>`, `/sync/fmd/<n>/<number>`, `/sync/buckets/root`, `/sync/buckets/table/<number>` | yes | Split-key FMD archive root and committee certificate, compact FMD tag stream, per-mirror masked candidate bitset, and fixed-width nullifier-bucket table pin and snapshot ([private note sync](private-note-sync.md)) |
| `POST /sync/vpir/<number>`, `/sync/buckets/vpir/<number>` | yes | Active four-probe `StreamReinsPire` `vPIR` reads over certified payment records and fixed-width nullifier-bucket rows |
| `GET /v1/oblivious/l1-snapshot` | yes | The vault on Solana for a wallet that does not ask Solana itself, the same for everybody: `vault_hex`, `settled`, the `records` of what the batches from `from` on pay, and `light_hex`, the certified header of the last settled batch, by which the vault is [checked](privacy.md#solana-asked-by-the-node) |
| `GET /messages/<entry>` | yes | Whether an entry of the vault's queue is `waiting`, `in a batch` or `settled` ([Solana programs](solana-programs.md#run-programs-on-a-network-of-your-own)) |
| `GET /programs/<64 hex>` | yes | [Settled account](#registered-programs) at a 32-byte hex address. Add `?tx=<digest>` to check a call. |
| `GET /markets` | yes | The concentrated pool, the order books and the hall of baskets, with the certificates of its last batches. `null` without markets |
| `GET /claims` | yes | [Claim markets](markets.md) and portfolio covers by escrow address. `null` without markets |
| `GET /agents`, `/light/agent/<64 hex>`, `/agents/beacon/<number>` | yes | The agents without keys, one with the proof of its account, and the opened beacon secrets of a settled slot (`opening_hex`, `missing`; when one machine deals every seed at setup, e.g. in a demo, that operator knows every draw) |
| `GET /names` | yes | The directory of names: `v2` has its state and terms, `null` until the network's directory is set up; `boundFrame` opens the ledger's account that commits to them, which `account` shows under a certified header |
| `GET /names/v2/params`, `/names/v2/snapshot` | yes | The same with the committee's public parameters and its seats; and the tables' descriptor, which a private look-up is made with |
| `POST /names/v2/ticket`, `/names/v2/blind-eval`, `/names/v2/ask/<64 hex>` | yes | The three steps of a private look-up: a grant, a seat's evaluation of a blinded name, and one encrypted query |
| `POST /names/v2/submit` | yes | Register a name, change its record, or renew its lease |
| `GET /studio`, `/studio/whole` | yes | The studio's generative pieces: their commitment, with the account whose state has it; and all of them |
| `GET /studio/proof/<100 hex>` | yes | The mint of the piece with that process digest, with its proof, if it went through this node |
| `GET /ledger/<64 hex>`, `/ledger/<64 hex>/<64 hex>` | yes | A ledger inside this one that settles by its own proof, by the addresses of the accounts that lead to it, up to eight, with its whole state ([Ledgers inside ledgers](ledgers.md)) |
| `GET /child/<number>` | yes | A ledger that settles in this one, with its whole state |
| `GET /credentials`, `/credentials/tree` | yes | The [credentials](credentials.md) that the network's faucet and poll take: the doors' account, issuer, eras and offers; every leaf of the issuer's tree, from which a holder makes its own path |
| `GET /credentials/claim/<tag>` | no | Whom the faucet owes for a tag that claimed: `{window, to}` |
| `GET /layers`, `/layers/trips/<id>`, `/layers/swaps/<id>` | yes | What a network started with `--layers` shows between ledgers: its child ledger; and how far an account's trip or a swap in two ledgers has come |
| `GET /ready` | no | 200 or 503 with why |
| `GET /metrics` | no | Prometheus |
| `GET /fees/quote?bytes=320&trace_bits=1000001&sealed=true&tip=7` | yes | [Fee breakdown](#quoting-a-fee), inclusion rates and available pre-confirmation cover |
| `GET /slot-keys` | yes | Current global `pair`, `window`, seat columns with Merkle paths, `sealers`, prices and slot. Window zero uses the pinned digest. Later windows include `sealers.certificate` over the pinned digest, instance, epoch, window and new digest. An all-zero root means that seat has no column. Retry when a batch is pending or the new window is awaiting certification |
| `GET /forced-windows?window=<n>` | yes | What an entry of Solana's queue that is posted in window `n` (64 slots; the window of now without a number) is sealed to: `{epoch, slot, window, key, columns}`. `key` is the preimage of the hash that the vault holds for its epoch, and `columns` has the members' keys of that window that are here, each a `member`, a `key` and a `path` to that member's root. Every member answers, so whoever the sequencer refuses asks one of the `members` in `/network` |
| `GET /ggm/ticket?owner=<key>` | yes | A ticket that is given to nobody else and used once: `{slab, ticket, columns, lease}`. `owner` is an Ed25519 public key, 32 bytes in hex, that the sender makes for this ticket alone; without it the answer is an error. `lease` is the members' word that the ticket is that key's: `owner`, `handoffs` (the vault's entries from the first committee to the slab's), that committee's `members`, and `signatures`, each a `member` and its signature. A member signs for one key a ticket and for none whose keys it gave out, so with as many signatures as open an envelope no other key has the ticket (`slot_encrypt::ticket_lease`, `tickets::given`). The answer comes when that many have signed. `slab` says whom an envelope is sealed to. `/network` has the digest of the first slab as `tickets`, which is `null` on a network without them; a later slab comes with `by`, which shows whose it is: `first` (the slab of that digest), `handoffs` (the vault's entries from the first committee to the slab's), that committee's `members`, and each one's signature of its root (`tickets::told_slab`); `columns` has every member's key of the ticket with its path to that member's root in the slab. A ticket is good in the epoch of its slab, and an envelope that comes later is refused. The members register the next slab before one is used up or its epoch ends, and `/status` has where that stands as `ticket_slabs`. When few tickets are left and no slab follows yet, an error says to ask again. Of many producers each gives tickets of its own part of a slab |
| `GET /ticket-keys?seq=&round=&ticket=` | no | The members' keys of one ticket |
| `GET /ws` | yes | A WebSocket of [events](#events) |
| `POST /quote` | yes | `{sell, amount}` to `{pays, lots, tick, indicative, fee, feePerLot}` for a whole-lot [Flow order](trading.md#a-private-order). The buy budget includes the fee. The batch sets the final tick and fill |

### Quoting a fee

Ask the producer for `GET /fees/quote`. With no query parameters it returns the schedule and market for the current batch. Supply `bytes`, `trace_bits` and an optional `tip` in lamports for a particular request. Read `data`, `proving`, `margin`, `tip`, `fee`, `void_reserve` and `max_fee` as decimal strings.

* `data` pays the byte price. `proving` rounds up the trace bits times the bit price divided by one million. The margin rounds up the sum of those two costs times the margin in basis points divided by 10,000. The tip comes last.
* For an open payment, sign the amount you offer. An inclusion list ranks it by that offer. A quote cannot increase it. The wallet binds a capped approval to the last valid slot as well as the amount.
* For a slot-encrypted order, set `sealed=true` and give the ciphertext length alone. The node adds 256 bytes for the fee envelope. The hall publishes `hall_bytes` and `hall_bits` in `/slot-keys` so a request reveals neither side nor basket size. Use `max_fee` as the budget including the reserve. A valid opening leaves the entire reserve in the account, even when the order does not fill. A void authorizes the larger debit. If several orders are void, their payers split one key publication in ticket order and receive the excess through the [operator's payment journal](provers.md#getting-paid).
* `focil` reports the 25th, 50th and 90th percentiles over distinct known actions in signed lists for this batch and the next. A rate is in millionths of a lamport per weighted byte. One million trace bits count as one extra byte. With no samples the percentiles are `null`.
* Give `risk` in lamports for the total value at risk, including fees. The desk uses at least `max_fee`. Its answer is `Promised` or `Sequenced` at the current bond and load. A quote reserves no capacity. Admission checks the action again and the producer's signed receipt records the actual promise.

### An account

`GET /light/account/<address>`:

| Field | |
|---|---|
| `key_hex`, `seq` | Its address, the batch this is after |
| `account_hex`, `opening_hex`, `package_hex` | The record, its path, and the header with certificate and sample |
| `lamports`, `nonce`, `commitment_hex` | Read out of the record |
| `owner_hex`, `data_hex`, `number` | Of a Solana account that came down |
| `escape.self`, `.signer`, `.one_time`, `.owner`, `.runs`, `.treasury` | What `ESCAPE` takes for it, by how its holder is known. `null` where that way is not open. Also the path for [`READ`](solana-programs.md#read-an-account) |

### Private order coverage

A producer can run out of the keys used to open private order batches while the rest of the network continues working. Read `flow.proofWindow` from `GET /network`. When `required` is true, new private orders need a proposal in the half-open interval from `first` through `endExclusive - 1`. The bounds and `GET /next` counters are decimal strings. Compare the proposal’s **seq** with the bounds. The order’s separate expiry, `until`, is a **slot**.

Ask `GET /next` before funding and again when the user approves. If supplied, `flow_window.next_seq` must equal `seq`, its `first` and `end_exclusive` must match the pinned interval, and `covered` must agree with that comparison. A producer’s `refused` message stops the order even inside the interval. Smaller equal-seat configurations can keep accepting orders after their share-proof interval when coverage is optional. A missing field on an older producer carries no new promise of availability. An explicit null gives no usable decision.

An already submitted order can still have an answer. Check its existing receipt before attempting any new spend. In particular, the end of coverage does not establish whether a prior order filled or expired.

### Status

| Field | |
|---|---|
| `role`, `peer`, `epoch` | Who answers |
| `profile`, `l1_proofs` | The security profile that the network was made with, and of the proofs that Solana checks the room, the target and the rate of the code (`log_inv_rate` 4 is a rate of 1/16) |
| `certified_seq` | The newest certified batch it has checked |
| `batches` | How many batches the state has that `/state` answers from, or `null` while there is none. Whoever waits for a batch asks here: `/state` has every note |
| `l1_seq`, `l1_slot` | The batch that Solana settles next, and the newest slot seen |
| `vault` | `seq`, `inbox`, `deposits_waiting`, `frozen`, `staked`, `bonded`, `convicted`, `wind_slots_left`, `queue_slots_left`, `force_slots_left`, `held_lamports`, `owed_lamports`, `solvent` |
| `shows_settled` | Whether it has the last settled state |
| `notes_whole` | Whether it has the notes of every batch up to its state. `recordsWhole` in `/state` says the same to a wallet |
| `chain`, `final_blocks` | With many producers: length, slot, epoch, density, tip, and how many blocks are final |
| `l1` | When Solana last answered, actions taken and refused, the last refusal, what it is doing |
| `next_seq`, `next_slot`, `waiting`, `unsettled` | The sequencer's queue |
| `flow_window` | The producer’s decision about opening private orders for `next_seq`. Also returned by `GET /next` through a light client when the producer reports it. |
| `proving` | The jobs that provers have in hand: `what` (`committee`, `alone`, `child`, `fold` or `root`), the batches `first` to `last`, the numbers of the `provers`, and `for_ms` |
| `together` | Batches that settle [many at once](provers.md#when-more-batches-come-than-solana-takes-one-by-one), or `null`: how many are `joined`, how many of those are `proved` and in how many `proofs`, the last `root` with its batches and whether it is `made`, and `takes_ms`: how long a `settlement`, a `fold` and a `root` take here |
| `slot_orders` | The current lane, previous root, global `pair`, `window` (pair divided by 256, rounded down), `roots` and `pairs` (exclusive end of the window), or `null` when unavailable |
| `purse` | Batches that it still gives, and when the next one is there |
| `promised_lamports`, `headroom_lamports`, `load_bps` | What its bond covers |

### Events

One JSON object a message, by its `event`:

| `event` | |
|---|---|
| `preconf_issued` | A receipt was given |
| `blind_batch_locked` | `seq`, `round`, `blind_root_hex`, `tickets` |
| `batch_certified` | `seq`, `post_state_hex`, `zoda_hex` |
| `batch_settled_on_l1` | `seq`, `l1_slot`, `units` |
| `watchtower_alert` | `kind`, `detail` |

## Act

### Following an encrypted order

Send the signed packet once. For both swap routes, HTTP 202 with
`{"pending":{"state":"received","receipt":"…"}}` means the producer queued
it locally. It promises no batch, admission, proof or payment. The same
response with state `unknown` means the order may have run. Losing the
response leaves the same uncertainty. Keep the exact packet and signing
history. Never sign again on the strength of a timeout or a missing order.

For a direct client, compute the receipt before sending. Concatenate ASCII
`SSQSWAP1`, the 32 bytes of the pinned vault address, ASCII `/swap` or
`/swap/keeper` without a front prefix, one zero byte and the original JSON
bytes. Encode the SHA-256 digest as 64 lower-case hex digits. To poll, send
only `{"receipt":"…"}` in the body of `POST /swap/status` to the same
endpoint through the same transport. Keep the digest out of URLs and logs.
This lookup links requests. Restricted wallets instead use the full public
state, account opening and independently read vault, without a selector.

HTTP 200 preserves the order result in `ok`. Alongside it are the matching
`receipt`, `state` of `included` and decimal batch number `seq`. A resting
order may have a later clearing answer. HTTP 400 with state `rejected`
and a matching receipt describes a local refusal. A late refusal cannot
rule out earlier delivery elsewhere. HTTP 429 from a busy front before
submission allows another attempt with the same bytes.

The receipt is a lookup hint. Anyone who knows the signed packet can
compute it. An index holds at most 2,048 recent answers for up to an hour
and can lose entries during a restart. Check the certified notes and
nullifiers and the L1 vault before counting payouts. A pending owner
collection, full refund and renewed unspent input are different outcomes.

An included result with `waits: false` and `met: false` can carry one of
two additional flags. With `rolledBack: true`, the sum opened and the
clearing rolled back. With `withdrawn: true`, a verified renewal took
the input before the order entered a sum. Neither flag establishes a
payout or tells you that the original input is still available. Check
the certified history and your replacement note before acting.

For `POST /renew`, a front that refuses admission before forwarding
can return HTTP 429 with exactly `error`, `renewal: "notForwarded"`
and `retryAfter` in seconds. Keep the original proof and output records.
Wait at least that long before sending the same bytes to the same
front. The native client accepts a delay of 1 to 3,600 seconds. It keeps
checking for the expected replacement in the meantime. If the response
is lost, forwarded, or lacks the marker, check the original renewal
against the wallet and ledger. Do not sign another spend on that basis.

| Request | Front | |
|---|---|---|
| `POST /focil` | no | Send a signed public action to a committee member. The response names its digest and the first batch and slot for which the member lists it. Where one sequencer makes the batches, a fresh proposal must execute a valid demand unless higher-ranked work excludes it. Where there are several producers, each takes into its next batch what it has heard of, and no vote hangs on it. |
| `POST /submit` | some kinds | Any [action](#actions). Answers with the operator's receipt at once |
| `POST /faucet` | yes | `{"address", "to"}`: test lamports for the account `address`, and for the Solana address `to`, both in hex. `{"address"}` alone, a payment address of private notes: notes of the network's own faucet. The faucet's process, where there is one, pays the first and has the node answer the second |
| `POST /faucet/stake` | yes | The least bond of the network's test token, for `{"to": <a Solana address in hex>}` that has a token account for it: once. None on a network of many producers, whose stakes vote |
| `GET`, `POST /pay/<account>/<lamports>` | yes | A transaction request of [Solana Pay](https://github.com/solana-foundation/pay/blob/main/typescript/packages/solana-pay/spec/SPEC.md): a wallet that scans `solana:https://<host>/node/pay/…` posts `{account}` and has the deposit to sign, in base 64. The faucet's process answers it, and `GET /faucet` says `pay` where it does |
| `POST /swap/status` | yes | Read the [order response](#following-an-encrypted-order) with the exact receipt. No spend or keeper opening is sent. |
| `POST /swap` | yes | An encrypted order for the shielded pool. The committee opens the sum of a batch's orders and never one of them, so an order waits until there is another: `{waits: true, until, met: false}`. When its batch clears the answer is `{pendingSelfSettle: true, escrowCm, clearing_tick, price, size, k_buy, k_sell}`: its owner settles it by `POST /flow-settle`, whenever it likes. `{waits: false, met: false}` reports no trade. See the rollback and withdrawal flags above. No note is in [two opened sums](consensus.md#what-a-sum-of-orders-tells), so an order of it is refused until `POST /renew` has made a new note of it: `again` says so, and `openedNotes` of `GET /state` has the nullifiers of all such notes. An error with `in a sum that was opened` says the same of an order whose sum was sealed and not opened in time, and the order that waited beside it has `shut` in the `window` of `/state`. With many producers, whoever takes the order passes it to all the others, for any of them may make the next batch. What opens it (`keeperCap`) is dropped first, except where Solana follows every leg of the private account and a keeper pays the orders |
| `POST /exit` | yes | A shielded exit to Solana |
| `POST /swap/keeper` | yes | Optional on a deferred network. The receiving node keeps the `keeperCap` opening, forwards the rest as `/swap` and submits the payout later. This discloses the terms. For owner collection send `/swap` without the opening. |
| `POST /flow-settle` | yes | Collect an escrow in `pendingFlowSettles` with `{escrowCm, moneyRecord, goodsRecord, proof}`. Answers `{money, goods}` when the batch is certified. |
| `POST /renew` | yes | Move a shielded note into a replacement for its owner and take back a pending offer. Send `spend`, the replacement record `kept`, and the zero-value record `rest`. All three are required. See the pre-admission refusal rule above. |
| `POST /consolidate` | yes | Refused where the vault checks proofs itself. Two to eight shielded notes of one key and one asset into one new note of their owner: `{consolidation, kept}`, where `kept` is the new note's record. |
| `POST /improve` | yes | Submit a contract improvement or an Agile verifier change with its certificates |
| `POST /praod/prepare` | yes | Prepare an unsigned proof of funding or release for an exact payment floor. Send `opening`, `address`, `owner`, `nonce`, `slot`, `principal`, `bounty`, `pay`, `first`. Use integer lamports and zero the unused amounts. Limit 8 KiB. Returns the salt, movement, new commitment, opening and program proof for the wallet to pair with its own one-time leg at `/improve`. |
| `POST /improve/check` | yes | What a contract would say to `{address, circuit, certificate}`, with nothing changed |
| `POST /verifier/check` | yes | What an identity would say to `{address, verifier, certificate}`, with nothing changed |
| `POST /v1/launchpad/create`, `session-open`, `trade`, `session-close`, `release`, `redeem` | yes | [Token launches](#token-launches) |
| `POST /v1/launchpad/prepare` | yes | What a launch would be after a trade, for the wallet that signs it. Moves nothing |
| `GET /solana/programs` | yes | [Deployed programs](solana-programs.md#deploy-a-program-on-the-ledger). `runs` reports program support, `calls` admits direct calls, and `queuedCalls` admits messages for deployed programs on a local proof network with an open vault. Treat an absent flag as false. Also returns `lifetime_hex`, `perByte`, `overhead`, `mostBytes`, `programs` |
| `GET /solana/programs/<64 hex>` | yes | One of them with its file, `elf_hex`. `null` where none is |
| `POST /solana/programs/check` | yes | `{ "elf_hex", "number", "at" }`: address, name, price and `lacks` of a file. It changes nothing |
| `POST /solana/programs/deploy` | yes | The action `deploy_program`, alone or after a change of key |
| `POST /messages/check` | yes | What a message for a Solana program of the ledger would do, before it is sent ([Solana programs](solana-programs.md#run-programs-on-a-network-of-your-own)) |
| `POST /programs/deploy`, `/programs/call` | yes | Signed [program registration and execution](#registered-programs) |
| `POST /evm/create`, `/evm/step` | yes | Signed [EVM circuit registration and execution](#evm-accounts) |
| `POST /custody/port`, `/custody/port/prove` | yes | A turn of [a wallet of three devices](#a-wallet-of-three-devices) with its proof, and the proof of a turn that the devices signed |
| `POST /market`, `/markets/quote` | yes | [An act on the markets](trading.md), and what an order would come to now |
| `POST /credentials/enroll` | yes | `{attrs, hold}`: the test issuer enrolls whoever asks. `hold` is a hash of the holder's blinding factor (`uniform_blind_vc::vc_hold`). Answers `{slot, era}` when the ledger has them |
| `POST /credentials/claim`, `/credentials/vote` | yes | A credential's presentation at the faucet, once a day each, and at the poll, once. Each is an action of the ledger, answered when its batch is certified. A claim whose payment failed is sent again for the same address |
| `POST /layers/trips`, `/layers/swaps` | yes | Begin one of what `/layers` shows. Answers with its `<id>` |
| `POST /layers/trips/<id>/<step>` | yes | `down`, `count`, `touch`, `vanish` or `home` |
| `POST /layers/swaps/<id>/next` | yes | The swap's next step |
| `POST /solana` | yes | A wallet's call of Solana's RPC, made by the operator: twelve methods, for when the public server refuses them. A light client answers it for requests that come [through relays](operating.md#hide-who-asks), which are never for the public server |
| `POST /watchtower/preconf` | no | At a watchtower: hand in a promise that you hold |

A receipt has `seq`, `promised`, `value_at_risk`, `desk_load_bps`, `preconf_digest_hex` and `operator_signature_hex`. With `promised` true the operator's bond stands behind the header it names. On a network that `bootstrap` made, that bond is of a test token whose whole supply the operator has, so losing it costs nothing. With `promised` false your action is in the batch and nothing stands behind that yet.

An error says that the action is in no batch, unless it begins with `it may have run`: on a network of many producers this one may have gone past a batch that has it, or passed it on. Look at the account's nonce before you sign another in its place. A front and a light client say the same of an action that a node had and did not answer.
An error that begins with `no node behind this one answers` says that nobody had it: send it again as it is.

**A retry keeps the nonce.** This is for whoever writes a client. A refusal is of the copy that you just sent: of one that you sent before and had no answer to it says nothing, and that one may be why this one is refused. When an answer is lost, first send the same bytes again: the ledger takes them once. If they have to be signed again, because their slot is over or an envelope
needs another ticket, sign at the nonce that the first signature was for, and keep the transaction's salt. Then at most one of the two runs. A client that reads the nonce anew just before it signs pays twice when the first payment runs in between, and there is time for
that: `GET /ggm/ticket` alone takes seconds. If the account's nonce has moved, sign nothing. Find out first whether your payment moved it, in the batches since (`GET /light/batch/<number>`), and tell the user which it was. An answer of
502, 503 or 504, one that broke off, and none at all are lost answers and not refusals.

A request may wait 300 seconds for its batch. If it runs out, the action can still happen: look at the account before you send again.

### Actions

The body of `/submit` is JSON with a `kind`. The type is `MempoolAction` in `panzk/crates/solana-squared-runtime/src/wire.rs`. A **root** is four 64-bit words, as an array of four numbers.

| `kind` | Front | Fields |
|---|---|---|
| `create_account` | yes | `vk`, `commitment` (roots), `number`, `signer_pubkey_hex` |
| `transfer_or_exit` | yes | `salt`, `from`, `from_new_commitment`, `to`, `to_new_commitment`, `to_new_vk`, `exit_recipient_hex`, `lamports`, `asset`, `token_amount`, `fee`, `auth_hex`, `signer_pubkey_hex` |
| `change_key` | if `then` is | `account`, `next` (roots), `auth_hex`: the account's next one-time key, which its present key signed for. `then` is another action, or null: both are in one batch or neither, and the account's part of it is signed by the next key |
| `message` | yes | `message_hex`, `signatures_hex`: a legacy Solana message made for this ledger |
| `fission_order` | yes | `owner_key`, `signer_pubkey_hex`, `sell`, `amount`, `least`, `fee`, `until`, `signature_hex`: an order to [the pool of one-time keys](trading.md#what-an-order-is). Leave `signer_pubkey_hex` empty: the account's one-time key signs |
| `shield` | yes | `from`, `from_new_commitment`, `notes`, `records`, `fee`, `auth_hex`, `signer_pubkey_hex`: from a public account into notes. The payment in is public |
| `bounty_fund` | yes | `address_hex`, `salt`, `principal`, `bounty`, `fee`, `from`, `from_new_commitment`, `auth_hex`, `signer_pubkey_hex` |
| `agent_create`, `agent_move` | yes | An [agent that nobody has the key of](#agents) |
| `bounty_improve` | at `/improve` | See [Paid improvement](replaceable-verifiers.md#paid-improvement) |
| `name` | yes | `tx_hex`: an operation of the directory, as `POST /names/v2/submit` makes of its JSON |
| `port_turn` | at `/custody/port` | `account`, `commitment`, `salt` (roots), `nonce`, `debit`, `fee`, `payee` (a root, or null), `proof_hex`: a turn of [a wallet of three devices](#a-wallet-of-three-devices) |
| `piece` | yes | `given_hex`: a generative piece minted, or handed on, with its proof (`collection::Given::to_bytes`) |
| `agile_create`, `agile_move` | at `/improve`; `agile_move` also here | See [Who may replace a verifier](replaceable-verifiers.md) |
| `kernel_bounty_create`, `kernel_bounty_fund`, `kernel_bounty_pay`, `kernel_bounty_refund`, `kernel_bounty_improve` | no | [Kernel bounties](#kernel-bounties) |
| `bounty_create`, `bounty_pay` | no | |
| `treasury_open` | yes | Open a [treasury](treasury.md) on a recursive proof network. Fund, pay and upgrade with `across_instances` and the contract proof. The two-leg contract and its signed payment also fit at `/improve` up to 16 MiB |
| `treasury_create`, `treasury_pay`, `treasury_upgrade` | no | Legacy committee actions. Proof networks refuse them |
| `submit_blind_order` | yes | `lane_hex`, `order_wire_hex`: a sealed order, made with what `/slot-keys` says. It holds a `transfer_or_exit`, or an order of the hall |
| `sealed_gg_envelope` | yes | `envelope_wire_hex`: something that nobody reads before more than two thirds of the committee, or of the stake where there are many producers, have signed the inputs of the batch it is in, sealed with a ticket from `/ggm/ticket`. The envelope ends with the ticket's lease and the signature of the lease's owner on the envelope; one without them is refused, and no member gives a key or a vote for a batch that has one. A public payer may offer an [opening fee](trading.md#an-order-under-a-ticket) with `payer_pubkey_hex`, `fee` and `fee_signature_hex` together. Certification returns `{opened, ticket_j}` or the reason the contents failed |
| `reserve_blind_ticket` | no | A ticket for an order that is sealed to one |
| `settle_child` | at `/improve` | `child`, `message_hex`, `signatures_hex`: a message of this ledger that sends accounts down or takes them up; `arrivals`, `calls`: the data of those that go down, and the child's own messages; `batch_hex`: the proof. Anybody may send it |
| `settle_below` | at `/improve` | A batch of a ledger inside this one: `account`, `number`, `entries`, `acts`, `with`, `at`, `fee`, `proof_hex`. `solana-squared ledger serve` makes it, and `solana-squared-runtime/src/below.rs` says what each is |
| `across_instances` | Mosaic or a contract with signed payments | A [public venue transaction](#public-venue-transactions), a [treasury move](treasury.md), or an exchange between ledgers at a direct node |
| `shielded_faucet`, `flow_curve_order`, `shielded_exit`, `shielded_renew`, `shielded_consolidate` | no | What `/faucet`, `/swap`, `/exit`, `/renew` and `/consolidate` make |
| `bridge_mint` | no | `mint_hex`, `decimals`: register a mint of Solana, so that its tokens stay with accounts here ([Tokens of Solana](operating.md#tokens-of-solana)) |
| `tokens_out` | yes | `mint_hex`, `decimals`, `amount`, `to_hex`: tokens of a registered mint leave an account for an address on Solana |
| `shielded_tokens_out` | no | The same out of a private note: `salt`, `spend_wire_hex`, `change`. A network with the custody vault refuses it ([why](operating.md#tokens-of-solana)) |
| `flow_self_settle` | yes | `escrow_cm_hex`, `money_record`, `goods_record`, `proof_hex`: the owner of a cleared flow-curve order takes its escrow out by itself, as the two notes it pays |
| `wallet_authority` | no | `turn_hex`: a turn of a wallet under guardians. This front does not pass it on |

An exit is a `transfer_or_exit` with `exit_recipient_hex` and no `to`. To pay an address that has no account yet, give `to_new_vk` and `to_new_commitment`, and the account is made first.

From a shell:

```sh
solana-squared submit --manifest network.toml --action action.json
```

### Public venue transactions

On a proof network check `GET /status` for `l1_proofs.room = "venues"`.
The `l1_proofs.venues` entries give the four program keys in hex. The room
and its verifier are chosen at network creation. An earlier vault with the
`open` key cannot accept this proof.

Use `step::closed::mosaic::Transition` in `panzk-zkvm` to prepare the order.
**The order inputs are public.** Both the batch and its recovery data contain
the witness. Choose one of the following relations.

| Constructor | What the account can do |
| --- | --- |
| `dealer` or `dealer_leg` | Trade the first inventory column of a three-outcome ScoringDealer with a fixed basis |
| `ladder` or `ladder_leg` | Sweep a committed DarkLadder of four unit lots with a fixed clamp |
| `margin` | Post PolytopeMargin for the first time against four committed bands |
| `bounty` | Pay for a preapproved KernelBounty improvement with a fixed transaction and a capped reward |

For a new account submit `create_account` with `vk = order.vk()` and
`commitment = order.before()`. To provision an existing address, use its
one-time key to set the commitment and fund its balances, then `change_key`
to the venue key. The bounty transaction names the existing address, so
use this route for a bounty and pay the finder on this ledger. Its nonce
must be the first of the new key generation. Check the replacement certificate
and finder with `Transition::bounty` before committing funds. The proof checks
the approved weights, transaction and payout. A margin posting needs a fresh
account at nonce zero.

Send `POST /submit` with `kind` set to `across_instances`, plus `salt`, `fee`
and an ordered array `legs`. For a venue leg give `account`, `commitment`
from `order.after()`, the signed fields `lamports`, `asset`, `amount` from
`order.moves()`, and `shown` set to `{"Mosaic":"<hex of order.node_bytes()>"}`.
Use `{"OneTime":"<hex of the signature>"}` or
`{"Signed":{"signer_pubkey_hex":"…","signature_hex":"…"}}` for each payment.
Sign the leg digest for this instance and the transaction's ordered accounts.
A one-time signature can include its last valid slot.

One batch takes one order per venue. It settles directly. A recursive pool
or child-ledger order goes in a separate batch. The four keys here are
distinct from the accounts that a committee checks on the general market path.

### One-time signatures

Where `signer_pubkey_hex` is null, `auth_hex` is the one-time signature of the account's key, or several with commas between them, one for each account that signs. Each is of one statement: the
transaction, the account, what moves, the account's nonce, and a slot.

* **The signature alone** (4,440 bytes) is of the slot that `/next` names, and of no other. A batch of another slot refuses it.
* **The signature and eight bytes after it**, a slot in little-endian, is of that slot: the last that it is good in. Every batch up to that slot takes it, so sign for some slots after the one that
  `/next` names (a batch is a slot; the node's own client signs for 64). Send the same action again as it is when the door was busy or the batch went without it: it needs no other one-time key.
  A batch of a later slot refuses it, and so does any batch once the account has gone on, by this action or by another that was signed for a later nonce.

### Testing the v2 directory and custody

**Use disposable keys on an isolated local network.** The experimental TOPRF rests on lattice estimates of its parameters: it has no reduction for one-more unpredictability. A seat proves its share with a Slab proof of one circuit (`toprf_share_v4.slbc`, 169,257 words): that it knows a key and a key error with coefficients in [-128, 127] under the verification key the committee published for it, and a noise within 2^30 a coefficient, for which the share is the request times that key plus that noise. `Dreggference.ToprfShare.toprfShare_opens_or_challenge_is_rare` says what a satisfied circuit holds: the share opens so, or the challenge is one of a fraction 2^-128 of its (2^128)^3328 values. The Slab proof system and the hash that draws the challenge are taken as given there. Keep the role token private. Each seat counts the tickets it has spent under a key and stops at 2^40.

`localnet up` and `keygen` deal the committee's shares to the first members (at most six, and as many as a setup of one transaction has room for) and set the directory up. A node is a seat where its `directory_dir`, or `names-v2/` under its WAL, has a share. It then has to serve a loopback address, with a role token and `outside = false`. The listener checks the committee and its private share at startup. Only the host can supply the scheduled release seat, through `spawn_daemon_with_release_seat`.

| File | Contents |
|---|---|
| `params.bin` | Public bytes from `ToprfPublicParams::to_bytes`, with threshold at least two |
| `committee.pin` | The 50 raw bytes of the expected committee commitment |
| `seat.bin` | This seat's `ToprfSeat::export_private` output |
| `rate.json` | An `issuer` array of 32 public pin bytes and a `quorum` array of allowed seat indices. Each grant selects a threshold subset including its recipient |
| `spent.bin` | An existing empty file for a fresh issuer. Preserve this locked journal across restarts. A signed request consumes its ticket before circuit verification |

The public front serves `GET /names/v2` and accepts signed records at `POST /names/v2/submit`. Use the node directly for the setup. The private snapshot, TOPRF, query and release routes still require the role bearer token.

For browser registration, give the node behind the front its own private `names-v2/` directory. Put the same `params.bin` and `committee.pin` there, plus the separate issuer seed in `rate.key` and a `seats.json` array of base URLs in seat order. Use HTTPS or loopback HTTP, with no trailing slash. Keep seat keys on the responders. The gateway forwards a numeric seat ID to the configured address only. A local two-hop onion gateway uses these same routes.

* `GET /names/v2/params` returns what `GET /names` does, with hex public parameters and numbered seat paths. The wallet checks the account under the pinned header, and `boundFrame` against the account: the directory's state, the committee, and the treasury, fee and term of a lease are all in what the account commits to. Those terms are part of the account's key and never change.
* `POST /names/v2/ticket` accepts the committee pin, little-endian u16 quorum mask and a fresh ML-DSA-44 public key. The reader keeps the corresponding seed and signs the request digest for each selected seat. The reply is the public RT03 grant. GGM envelope tickets are a separate protocol. Behind the public front, this route shares `What::Ticket` limits (by default 20 grants per 10 minutes per IP address — 2,880/day — and 60 per 10 minutes across the whole front — 8,640/day; a direct node enforces only the 4-request concurrency cap). Global-handle dictionary resistance is bounded by that grant budget, and three addresses can exhaust the shared 60/10m pool.
* `POST /names/v2/blind-eval` accepts the pin, one byte of seat ID, one hop byte (zero from the browser) and a binary v4 request or issuance proof. A seat answers a request with its share and the proof of it: 298,086 to 303,886 bytes in the shares measured and 402,094 at most, which is also the most a gateway passes on from a seat. The seat takes 1.0 to 1.7 seconds to make the proof and a reader 43 to 61 ms to check it. An issuance proof carries the quorum's shares with their proofs (962,206 bytes for two seats of three), and a body of up to 4,446,954 bytes is read. Every responding seat spends the grant durably. Each successful evaluation reserves one issuance check among the last 256 pending responses on that seat. A restart or an unavailable seat can require a fresh blind and grant.
* For public profile registration only, `profile-prover.url` on the gateway can name a separate HTTPS prover. It accepts a JSON POST with `origin`, `handle` and `challenge` and returns the raw ZTS1 or pqtlsn receipt selected by the setup. The gateway exposes this as `POST /names/v2/profile-proof` with a base64 result. Replay checks the transcript under the pinned profile policy. Do not supply private credentials or profile data.

Every change of the directory is a claim of its batch, and Solana's vault takes no batch whose proof does not show it: the directory's own program checks the owner's signature, the committee's receipt, the changes of the trees and the payment of the lease. A web origin's word, gifts, the studio's pieces and credentials at a door are not built yet. The node refuses them by name.

1. The manifest authority signs `Setup::message` and submits the JSON `Configure` operation to `POST /names/v2/submit`. The committee, its epoch and the lease have to be the ones that the manifest pins. `localnet up` does this.
2. Check the account of `GET /names` under a certified header, and open the directory against its commitment with `Pins::read`. The directory's state commitment covers the 397-byte preimage. Check `GET /names/v2/snapshot` against the record root and that state with `compact::read`.
3. POST the same blinded request to `/names/v2/toprf/<toprfKeyCommit>/<dirStateCommit>` on each seat in the grant. Use hex digests. Verify the distinct replies together and unblind locally. POST the reader's single three-table query to `/names/v2/ask/<snapshot>`. The verified reply includes the encrypted sidecar.
4. For a scoped registration, submit `Register` to `POST /names/v2/submit`. The `signature` field contains the ML-DSA-44 owner signature and the scope's own signature of the registration statement. Omit `attestation`. The current owner signs any replacement.
5. For a new global lease, the browser asks each seat to check a Slab proof of the canonical hidden GLOBAL input, blinded request, unblinding and rounding to the index tag. Each seat also checks the individual evaluation proofs. The Lean theorem for the original request circuit does not cover this added issuance circuit (its grammar, projection and rounding wiring are tested, not Lean-proved), and each seat's receipt rests on what this circuit accepts. Call `GlobalToken::accept_issuance` with the receipts in seat order and `authorize` on the sealed statement. Submit the operation with a `lease_payment`: a payer's one-time signature of the transaction that registers the name and pays the treasury. A name that somebody else has registers nothing and costs nothing. The payment counts on the payer's account, so the same operation sent twice runs once. The public certificate requires signatures from at least the threshold on one proof digest, index and authorization key. This requires an honest signer in every threshold. Members verify the certificate and the authorization signature. They do not repeat the off-chain Slab verification. The certificate covers derivation of the index only. A record owner can still encrypt unreadable data. A batch shows the index, owner pin, encrypted record, lease terms and the account that paid.
6. Any registration can go through Solana's inbox instead, in the entries that `forced::upload` makes of the encoded operation. It costs Solana's fees and refundable rent, and no lamport of a lease before the name is registered. The batch that takes the last part in runs it before any action of its own, and its data says what came of it.

A payment to a name is a private note. The record's `/pay` slot has the whole payment address, so the payer asks nobody for it. Spend notes with `POST /renew`: `kept` is the payee's record and `rest` the payer's change. Every renewal has both, so nobody sees which ones pay somebody. The payee finds the note as any other of theirs, and it is theirs when the batch settles.

`POST /custody` takes a wallet `Request`. A wallet authority action returns its certified result, including `state`, also when sent through `/submit` or `/rpc`. Apply the opening to the original wallet state and compare its commitment with the certified account before signing another turn. Anonymous opening sends the PQTR16 proof without guardian identities or nullifiers.

### A wallet of three devices

On a network whose vault checks proofs and takes program proofs (`programCalls` in `GET /network`), an account can be under the key of the wallet's
port, a program that is written and proved in Lean (`PanZk.Zkvm.WalletAuthorityBook`). The key is made of the wallet's terms, which never change: three
one-time keys, one for each device, one address on Solana that the wallet pays, and its caps. Each turn is shown by a proof of that program, which the
batch's proof takes in, so the vault pays the address only for a turn that the program took.

| Turn | Signed by | Bound |
|---|---|---|
| `hot` | one device | `per_tx` lamports at once, `hot` in the last `window` slots, `drawdown` ever |
| `standard` | two | `standard` in the last `window` slots, `drawdown` ever |
| `cold` | all three | none: it pays past every cap, also while the wallet is frozen |
| `freeze` | one | for `freeze_for` slots nobody pays by `hot` or `standard`, and nobody freezes again |
| `thaw` | all three | ends a freeze |

A slot here is the ledger's, one a batch: a window is a number of batches and no length of time, and so is a freeze. Four payments by one or two devices fit
a window, and a fifth waits. A device's key is one tree of 1,022 one-time keys, and the terms name it for good: a wallet takes 1,022 turns in all, each signed try
counted, also one that missed its slot. With one device lost the other two still pay by `hot` and `standard` up to what is left of `drawdown`, and what the wallet
holds beyond that stays there, since `cold` takes all three. A freeze and a thaw pay no fee. A wallet pays its one address and nobody else. It has no change of devices: whoever replaces a device opens another
wallet with the new key and has all three pay into the pinned address, which pays into the new wallet. When the vault is frozen all three devices can
still take all that is left to the pinned address, each with a key of its tree that no turn uses, if the vault's receipt program knows that withdrawal
([how](following.md#leave-with-a-wallet-of-three-devices)). The guardians and the recovery of
[the wallet authority](#testing-the-v2-directory-and-custody) are not this program's, and a network whose vault checks proofs does not take `/custody`.

1. Make the account with `create_account`: `vk` is the bound key of the terms under the port's descriptor, `commitment` that of the first state
   (`solana_squared_runtime::book::port::open`). Pay into its address from Solana or from another account.
2. Each device signs the turn's message with its one-time key of the account's count (`port::SignedTurn::message`): the terms, this ledger, the account, both states, the
   count, the slot of the batch that is to take it, the amount and the transaction. A turn is good in that one slot. One that missed it is signed again with the next
   count, which the account then goes on from.
3. `POST /custody/port/prove` with the `SignedTurn` answers `{"ok": Call}`, the `Call` to send: `{account_hex, commitment_hex, nonce, debit, fee, payee_hex, salt_hex, proof_hex}`. The node
   works on it for some seconds, and an address is let ask a few times in ten minutes. The proof is 3.8 MB (7.6 MB of the `Call`, in hex), whatever the turn. The proof has nothing in it that the devices did not sign, and anybody with the
   turn and its signatures makes the same with `port::SignedTurn::prove`. A turn that the program refuses has none, and the answer does not say which condition failed.
4. `POST /custody/port` with the `Call`. The node asks the proof whether it states this debit, fee, address, count and state for this account, and refuses anything else.
   `debit` is what leaves the account; the address gets `debit - fee`.

### Clearing venues

`GET /claims` and `GET /markets` return the same `claims` array. A non-null `baseObservation` identifies a read-only WETH/USDC feed. Its `baseBlock` is the observation height on Base, `pool` is the 20-byte contract address there, and `ethereumCheckpoint` is the 32-byte Ethereum block hash pinned at opening. The `of.opens` and `of.deadline` fields are Solana² slots.

While the feed is pending, `outcome` is null. A settled `outcome.number` uses six decimal places, so `"1540444315"` means 1,540.444315 USDC per WETH. A null number inside an outcome means the deadline passed without a settled price. The entries of `outcome.pays` are weights in leg order and sum to `of.q`. This account cannot pay a holder or receive an order.

On a network with markets, `GET /markets` reports aggregate DarkLadder bins and clears, scoring dealers under their claim markets, and polytope margin covers by escrow address. Use `POST /market` with `act` set to `dark_ladder_sweep` and a one-time signature. A positive sweep buys base lots and can cap its cost with `max_quote`. A negative sweep sells them and can require a minimum payout with `min_quote`. Both limits apply to the quoted lamports before the fee.

For a [funded RootBook batch](trading.md#the-acts), send `venue` set to `root_book_settle` to `POST /markets/quote`. Review the fills, slot and account changes. Every owner signs the same `message_hex` bytes. Submit the orders and signatures together to `POST /market` with `act` set to `root_book_settle`.

### Kernel bounties

A kernel contract in `GET /state` has a circuit (SLBC), execution order (SLRN), and reward per unit of weight saved. In the model a run of moves preserves the public statement and number of given words (`same_statement` in `panzk/lean/PanZk/ZkLean/SkewRatchetBounty.lean`). The owner controls principal and the sponsor may reclaim bounty beyond the remaining weight times the reward.

On a proof network the vault checks each move by a proof of its own program. `kernel_bounty_pay` and `kernel_bounty_refund` pay `lamports` to the Solana address `to_hex`. Their transaction has the salt `[nonce of the bounty account, 0, 0, 0]`, that exit, and two accounts in this order: the bounty account, and the account that `create_account` makes with the owner's (for a refund the sponsor's) Ed25519 key, commitment `[1, 0, 0, 0]` and number 0. If the second does not exist, the action makes it. `signature_hex` is that key's signature of the second account's leg, which moves nothing and keeps its commitment. The leg names the transaction, so it names the recipient and the amount.

Use a direct node for all five actions. The public front refuses them. A direct improvement discloses the certificate and finder to the node. For a sealed offer use `hunt-bounties`. A submission receipt names a batch. Check inclusion and settlement separately.

### Registered programs

Choose a network that reports `programCalls: true` in `GET /network`. Its vault checks recursive proofs. For a new network use the L1 proof execution mode with the venues room, root key and verifier tree. The direct step-ledger runner cannot take these proofs.

Build `panzk-verifier-emit` with Lake in `panzk/lean` and put it on your path or pass `--emitter`. Use a common stem for the bounded, call-free SLBC v1 or v2 circuit, SLRN run order and MOSVK registration. Each words file contains one valid invocation in whitespace-separated unsigned decimal words. A state-only program takes its arguments followed by the old and new states. Deployment uses the old state and records the verifier shape locally.

```sh
solana-squared program deploy --bundle ./switch --state-words 1 --words first.words \
  --network net/network.toml --key-file author.key --out deploy.json
solana-squared program call --bundle ./switch --state-words 1 --words first.words \
  --network net/network.toml --key-file author.key --account "$ADDRESS" --nonce 0 --out call.json
```

Submit the two signed files in order at Apps → Deploy or call a program. Wait for deployment before calling. Omit `--out` to submit from the CLI. A file signs the exact request string, vault and route with Ed25519. The program must enforce its own authorization rules. A proof is visible to the batch maker. Compare the address and verifier key with a local compilation before funding an account. The author chooses the descriptor. A MOSVK digest alone cannot tell you which program the verifier checks. To derive the verifier locally and compare its key with the settled account, run

```sh
solana-squared program verify --network net/network.toml --account "$ADDRESS" \
  --bundle ./switch --state-words 1 --words first.words
```

Use the same asset and EVM options as at deployment. Verification needs no signing key.

For value movement pass `--asset ID` on both commands. Use 0 for native payments. The circuit must constrain both signed gains and check who can receive a payment. Between arguments and the two states, the public words are the four-word transaction, nonce, slot, four-word account, four-word ledger instance, lamport gain and token gain. Encode negative gains in two’s complement. The token gain must be zero with asset 0.

For these calls pass `--program-key "$VK" --slot "$SLOT"` to fill the first 14 of those 16 words. Reserve their positions in the file. The proof applies only to the specified ledger slot. Use `--pay-from "$PAYER,$PAYER_NONCE,$PAYER_COMMITMENT"` to sign the opposite leg and fee with the key file, keeping the payer commitment unchanged, or `--payer signed-leg.json` for an independently signed second leg. A different slot or changed account needs a fresh call.

The CLI emits a payment book with `--mosaic-payment-leg`. Inside the proof it recomputes the salt from the program key, account, old and new states, nonce and both gains. It checks the transaction with no exits and the program first, alone or followed by the payer. A program in a child ledger can make the same proof with `Registration::payment_leg`. The generic `--mosaic-port-leg` emitter leaves transaction construction to the program author. The two descriptors have different account keys.

`GET /programs/<address>?tx=<tx_hex>` reports the latest settled snapshot, including the account key, commitment, nonce, balances and zero-based batch number. A null transaction means the node has no such transaction at that root. The node can read any verification-key account this way. Compare the key, nonce, transaction and commitment before treating a call as settled.

### EVM accounts

Use the same commands with `--evm-terms terms.bin --state-words 9 --asset ID`. The canonical terms must name a supported token law and pin the SLBC circuit digest. The state contains the four words of `vk_of(VkDesc::EvmAccount(terms))`, the sequence starting at zero, and the four little-endian words of the Ethereum trie root. A call preserves the terms and increments the sequence. The signed files go to `/evm/create` and `/evm/step`. Read the resulting program commitment through `/programs/<address>`.

The registered circuit defines the transitions the proof authorizes. Check that its rules establish the intended token execution, signer and credential conditions before funding it.

For an accepted WETH9 plan with a satisfying witness and matching starting state without empty accounts, the batch gives the final state root subject to the hash assumption (`batch_state` in `dreggference/lean/Dreggference/Evm/Weth9BlockCircuit.lean`). This statement covers the token transfers. It leaves transaction signatures and fees to the caller. `batch_state` in `dreggference/lean/Dreggference/Evm/TokenBlockSound.lean` says the same for the other two tokens. The node checks a proof against the circuit whose digest the terms pin. It does not check how that circuit was made, so whoever relies on an account compares the digest with what `emit-evm-token-batch` gives for the batch.

### Token launches

`GET /v1/launchpad/venues` lists the launches with their curve, reserves, pockets and, for the next one, a free number and address. A network has 64.

A launch is an account under the program `ssq_launchpad` (`SolanaSquaredLaunchpadLeg.lean`). It holds the reserves and up to 128 pockets, which are what traders have in it. `create` takes `symbol`, `supply`, `goal`, `grant` (at most a tenth, locked for 256 epochs under the signing account `creator`) `first`, the creator's first pocket (`public_key`, `salt`, `owner`, `exit_key`, `amount`), and `pays`, a spend of a shielded note for that and the fee in one transaction. The fee is in the list as `fee`: 0.001 SOL for each of the first eight launches of a network, and twice as much after every eighth, since a place is never free again. The curve follows from the supply and the goal: a third of the goal and a fifteenth of the supply are added to the real reserves, and the product of the two sides never falls. The trade that brings the reserve to the goal opens a pool with all of it, which buys back at one price and sells at one price.

* `session-open` pays a shielded note into a new pocket and names its signing account, which must exist. A pocket holds at least a 128th of the goal (`least`), so 128 pockets that nobody trades from have the money to finish the launch.
* `trade` takes `tokens` (negative to sell) and the signature of that account. It signs the launch's whole state after the trade and its slot, so it is good at one price and in one slot. A trade that is refused leaves the pocket as it was: nothing is reserved for an order. `prepare` answers what the wallet needs to compute that state (`slot`, `nonce`, `path`, `now`, `signerNonce`, `signerKey`, and the parts `state` and `tape` after it). It also has the state before (`before`, `old`, `was`, `tapeWas`, `saltWas`, `slotWas`): a wallet has to compute `before` from the pocket that its user saw, or a node could have another trade signed.
* `session-close` pays all the lamports of a pocket into two new shielded notes that its opening fixed. It is refused while the launch buys all the pocket's tokens back. Tokens that it has no SOL for stay in the launch under the same signing account, and `redeem` brings them into a pocket again.
* `release` gives the creator's pocket its locked tokens when their time has come.

Each launch account takes its actions in the order of its nonce. Two people who act in the same slot have one act done and the other refused; the page's wallet signs again for the next slot, within what was approved.

### Agents

Check `GET /network` for `agents` before sending these commands. Without it the node refuses agent writes.

An agent is an account whose key is its terms. Nobody holds a secret of it (`SovereignAgent.keyless`). Its mind is a `Reflex`, a few rules that every receiver runs, or a `Mind.vk`, the key of a brain whose answers have to be proved.

**Try a split in the browser.** Under Apps, choose **Create an app account**, then **Create an agent**. Choose **Split payment** and enter two Solana² account addresses. Leave both payments at 0.001 SOL. Under **Try the rules**, put 0.001 SOL in **Treasury before**. Only the first payment fits. Move the second action up and watch which recipient gets paid. The preview runs locally.

**Review rules** shows the address, the payment order, the network and the exact creation request. **Create empty agent** sends that request. A node receipt means the request reached the node. Wait for the address and its proof policy to appear before opening it. Anyone can fund the treasury or trigger a letter rule. Nobody can edit these rules after creation or take the deposit back. Someone can use up a rule even when the treasury is empty.

**Adapt an existing agent.** Under **Active rules**, choose **Edit a copy of these rules**. The editor reconstructs the public rules and limits and checks that they encode to the same bytes the node shows for this agent. Check the recipients carefully. The new address starts empty with all rule uses available. The original keeps its funds, mail, timers and outstanding payments. This option appears only for programs the editor can reproduce exactly.

**Connect two agents.** To try a relay, have the split pay two fixed accounts. Create a second agent with **Relay**. Under **Use a tag from this network**, pick the split agent’s address and tag. This also fills in its minimum letter fee. Check the fee, amount, limits and address before creating or funding either agent. The receiving agent sees the relay as the sender. A grant back to that sender would require a key the relay does not have.

1. Send a letter with tag 1 to the relay. The letter fee pays the keeper. The relay pays for its outgoing letter from its own treasury.
2. Close the relay’s inbox and run its episode after the draw. Choose **Deliver letter** on the outgoing item while the receiving agent has room and the item is still valid.
3. Run the split agent’s episode. Each recipient collects their own payment within the collection window. Check both agents’ episode logs to see what went through. Anyone may also send a letter to the split agent directly.

**Try a timer.** In **Recurring payment**, one letter schedules the first wakeup. After each wakeup a keeper must run the episode. The preview follows up to twelve wakeups with one example draw and prompt collection, and resets spending at epoch boundaries. With no mail the keeper reward comes out first. The last scheduled wakeup can still cost a reward after the payment rule has used all its turns.

**Pay two people periodically.** Open the split agent and choose **Schedule letters to tag 1** under **Active rules**. A tag that could pay its sender has no scheduling link. For one certain rule with fixed recipients, the editor chooses up to ten remaining uses and sets both timers to allow for both agents’ spending caps. It shows the fees, planned payments, reserves and any shortfall in the receiving treasury. Changing an amount, delay or use count updates the estimate. Nothing is funded automatically.

For example, a split paying 0.001 SOL to each of two people can pay five times under a cap of 0.01 SOL per 1,000 slots. The initial and recurring timers start at 200 slots. For ten uses with no reserve, the split needs 0.02 SOL. At 0.000005 SOL per letter and per keeper reward, the relay needs 0.000105 SOL for ten letters and eleven wakeups without mail. The sender pays for the start letter separately.

These are estimates for prompt execution, delivery and collection. Delayed deliveries can land in the same epoch. Other letters can use up a budget or exhaust a rule. Check the episode logs on both agents before adding money.

**From a terminal**

```sh
solana-squared agent create  --network net/network.toml --reserve 1000000 --epoch-cap 500000
solana-squared agent mail    --network net/network.toml --agent <address> --key me.seed --lamports 5000 1 20000
solana-squared agent keep    --network net/network.toml --key keeper.seed
solana-squared agent collect --network net/network.toml --agent <address> --key me.seed
solana-squared agent show    --network net/network.toml
```

`mail` writes the words `1 20000` with a fee of 5,000 lamports. `keep` cuts off the letters that wait and has the episodes made, for their fees. The producer that takes the request runs the brain and proves its answer; `keep` proves nothing. Whoever runs it has no say in what the agent does: one cut has one outcome, whoever makes it and whenever (`episode_output_unique`). That is so for a mind with one answer to each prompt. A `Reflex` has one, and so has the network that ships, if the proof system is sound (`net_has_one_thought`). With `--brain-reward <lamports>` the agent pays for a lighter brain itself, that much for each unit of weight saved, out of what its reserve and its epoch's cap leave ([replaceable verifiers](replaceable-verifiers.md)). Of a brain that you bring with `agent create --brain`, no node checks it, and whoever proves an episode may then have a choice, within the reserve and the epoch's cap.

For a [Rust RV64 brain](bound-programs.md#run-a-rust-agent-brain), the keeper runs the ELF locally and submits a proved thought in `shown_hex`. The automatic `keep` command has no ELF to run.

A custom mind can offer money for a [witnessed service call](bound-programs.md#pay-for-a-witnessed-service-call). Create the call in Rust and save `Call::to_bytes()` as `call.bin`. The stock minds do not make offers. Find an open one with

```sh
solana-squared agent offers --network net/network.toml --agent <address> --key keeper.seed --call call.bin
```

Agree on the printed context with the service before it answers. The service signs the context and commitments to its own request and response. Save the bytes from `Call::prove` in `receipt.bin`. The CLI adds the offer number, keeper and call when submitting the proof.

```sh
solana-squared agent fulfil --network net/network.toml --agent <address> --key keeper.seed --call call.bin --receipt receipt.bin
```

The context binds one agent, one offer, the call and the keeper. A second receipt for the same offer cannot collect another payment (`origin_pays_once`).

In Lean (`PanZk.Zkvm.SovereignAgent`, `SovereignSpend`, `PanZk.Bushel.Soonvar`), agents additionally support transactional all-or-nothing multi-asset `DeltaVec` reserve floors and epoch caps (`AssetCap`, `epoch_vec_run`), and `SoonPortHeader` promises (`soonPortHeader_binding_or_collision`, unified with Rust `soonvar::SoonPortHeader::payload_words`) gated by `FutamuraWordMembrane` residual `SLBC` verifier keys (`admitted_soons_whitelisted`, `admits_soon_eq_gate`, `futamuraSoonGate_two_owners`).

## Provers and peers

`GET /v1/prover/lease` and `POST /v1/prover/submit` are in [Provers](provers.md#the-requests). The front passes these two, signed by the prover, where its configuration names the sequencer. `POST /peer` is between the nodes of a network, with the network's `auth_token`. `POST /rpc` takes the same requests as the paths above as one JSON object with a `method` (`RpcRequest`). The front passes neither of those two.

## Limits

| | |
|---|---|
| Body of a request to a node | 16 MiB |
| Body of a request through the front | 4 MiB by default, 8 MiB for a proof and at `/names/v2/ask`, `/improve/check` and `/verifier/check`, 16 MiB at `/improve` and the program and EVM submission routes |
| Through the front | [by address, with 429 and `Retry-After`](operating.md#face-strangers) |
| A look that many want at once | asked of the node once a second |
