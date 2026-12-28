# Solana² Cipherclerk

A wallet for Solana test networks and for SolanaSquared: Ed25519 and ML-DSA-65 keys, a light client, shielded-note addresses and
disclosures. It is a Wallet Standard provider, as a browser extension (Chrome, Firefox) and as `installEmbedded()` for our own pages.

It signs nothing it cannot read. `wallet-wasm/src/intent.rs` takes each request apart, makes the digest from the fields it shows, and
refuses a request with a field that would be signed and cannot be opened. The module's one signing call reads the request again and signs
only the digest the user was shown.

## A passkey in place of a seed

A wallet can be made of a passkey alone (`wallet-wasm/src/keys.rs` `derive_from_webauthn_prf`, `src/passkey.ts`). The browser asks the authenticator for WebAuthn's `prf`, which is
CTAP2's `hmac-secret`: 32 bytes that it makes of a secret it never shows and of a salt for this site. All keys are hashed from them, each under a name of its own. Those of shielded notes and an ML-KEM-1024 key
that others write to are the ones of `panzk_passkey::prf_custody`; the ledger's one-time keys, the ML-DSA-65 device and the Solana address are the wallet's.

* What is stored is which passkey to ask and the salt. No key is, sealed or not, and there is no recovery code. Whoever deletes the passkey, or loses the only device that has it, loses the wallet.
* The passkey's own key is on P-256 and signs nothing that a ledger sees. An account under one-time keys, notes and the ML-KEM key rest on hashes and lattices. The wallet's Solana address does not: it is an
  Ed25519 key, as Solana has them, and pays fees there.
* The one-time keys are of the vault as well. A passkey opens the same wallet where nobody has kept count of what was signed, and a new vault begins at the first key again.
* The salt is of the site's name, so a wallet that the extension made and one that a site made are two, also with one passkey manager.
* A passkey without PRF makes no keys. In a page the wallet offers to store a random seed in the browser instead, and asks that passkey to sign a fresh challenge before it opens it (`Gated` in `src/vault.ts`). The
  worker checks the signature, the site, the challenge and that the user was verified (`checkAssertion`). This is a check by software: the seed is encrypted under the browser's own key, so whoever controls the
  browser's profile, or runs scripts as the page, does without the passkey. The page says so before it stores anything, and shows the recovery code before the wallet is used. The extension takes a PRF only.
* An ES256 authenticator can separately enroll as a step-up or recovery authority through `Keeper.enrollAuthority()`. The returned commitment identifies the enrolled key. `approveTurn` accepts the commitment and a WalletAuthority turn digest. `delegate` accepts the commitment and public channel terms and returns a verified DRGDEL02 bundle.
* The embedded wallet accepts a standard credential trade through `Keeper.presentTrade(body, signHolder)`. The worker creates the holder challenge and returns admission bytes after verification. For zero scope the credential pseudonym stays in the witness. A policy that requires checking a list of revoked pseudonyms refuses these private presentations. Recipients of scoped Dovetail showings can recognize the same issuer signature across scopes.

* `Keeper.presentScoped` accepts credentials for a nonzero scope, including Dovetail ML-DSA-65. The current SVP2 wire contains part of the issuer signature that repeats when the same credential is shown. The anonymous trade API refuses that format.

A flow order requires a network with an explicitly configured public `flow_epoch_key_hex`. The wallet shows the funded lots, expiry, payout owner and settlement keeper before submission. Only that keeper receives the escrow opening. The batch carries the ciphertext, and the recipient opens the cleared amounts from its published payment records.

A shielded note is spent by a proof, and the wallet makes it on the device. The page shows it the whole shielded account; `spend.rs` finds
the wallet's notes, takes the least that is enough, and says what is given, the limit, who is paid and what comes back. When the user
approves, the custody worker proves the spend with the engine's prover (`panzk_zkvm::solana_squared::shielded_spend`) and checks it as a receiver does. The app can reuse that worker and its proving session until lock. The page gets the proof and the offer's terms. No key, salt or
amount of the spent note is in them; a site that the user lets see the wallet's notes sees which one becomes spent.

An account on a network whose proof checks signatures is under one-time keys. Those of any wallet are of the vault, and so are those that a payment link's seed opens: none signs in two networks. Each signs
one message, which names the last slot that it is good in: 64 after the next. So a payment that missed its batch is sent again as it is, and is signed with the next key only when that slot is over or the
account went on by something else. The ledger takes any key later than the last it saw. The wallet writes down which have signed before it gives a signature away
(`wallet.ts`). Where that list is missing, or the account went on by something that was signed on another device, the account changes its key with the next payment.

## A wallet of three devices

On a network whose vault checks the proofs of programs (`programCalls` in `GET /network`) the wallet is a device of an account that three devices hold together
(`wallet-wasm/src/port.rs`, `src/port.ts`; the program is Lean's `PanZk.Zkvm.WalletAuthorityBook`). Its account with one key stays as it is.

* The terms are the account's key, for good: the three devices' keys, one address on Solana that the wallet pays, and its caps. One device pays `perTx` at once and `hot` in a window, two pay
  `standard` in a window, and both no more than `drawdown` ever. All three pay anything, also while it is frozen. One device freezes it, and all three end that. A window and a freeze are counted
  in batches of the ledger, one slot a batch, not in time.
* There is no other turn. No device is changed and nobody recovers one: whoever replaces a device has all three pay everything to the address and opens another wallet. With one device lost, the
  other two pay what is left of `drawdown`, and what the wallet holds beyond that stays in it.
* A device's key is a tree of one-time keys that the wallet draws for that one wallet (`Wallet.portDevice`), and the account never has another: 1,022 signatures, one for each count that the
  device signs for. A turn is signed for one slot. One that missed its batch is signed again for the next count, with the next one-time key. The wallet keeps what each tree signed, as it does
  for its own account, and the module signs for a count only where the tree signed nothing else for it or after it. A tree whose list is gone signs nothing: a recovery code brings the tree
  back and not the list.
* The module makes the message from the fields that it shows, by the program's own rule for the state after the turn, so it signs no turn that the terms forbid. It makes the account's
  address from the terms and from the name of the program's verifier, which it pins (`port::SHAPE`): a node is not asked which program guards the account.
* A turn goes from device to device as text, about 6,000 characters a signature. The device whose signature completes it asks a node for the proof (`POST /custody/port/prove`) and hands
  the turn in (`POST /custody/port`). The proof has nothing in it that the devices did not sign, and the node that makes it reads the wallet's terms and its state.
* The account's state is not published, only its commitment. A device keeps the state and holds it against the commitment under the committee's last header before it signs. One that took no
  part in a turn has the state from one that did, in the wallet's text.

A name and a move of a studio's piece are proved the same way, by `names.wasm` and `art.wasm`. The page finds which pieces are the wallet's by asking it, and gets the key of a
picture and its traits; what moves a piece stays in the wallet.

## Credentials

An issuer says something of a person once, and the wallet keeps it (`wallet-wasm/src/credentials.rs`), sealed under a key of the seed. A venue asks
for some of it: that an attribute is a certain value, or that the first lies within bounds. Before anything is proved the wallet says of each attribute
whether the venue gets it, gets a bound of it, or gets nothing, and it refuses what the credential does not have. `prover.wasm` then makes
the engine's own proof (`panzk_zkvm::uniform_blind_vc`) on the device. What leaves is the proof, the attributes that were asked for, and a tag, which is the
same whenever this credential is used for the same thing (a faucet's day, a poll) and unrelated to its tag for any other.

The issuer's list and a venue's association sets come from the node whole, and the wallet and its prover make the paths themselves, so the node does not learn
which credential or which note is about to be used. A swap at a venue that gates its pool carries the credential's proof and one that the note is clean, neither of which
says which it is.

## With a node

The toolbar's page takes the URL of a node that serves wallets (`/network`, `/state`, `/swap`, …). It shows what it would pin before it pins it. Then
it works the network from its own windows: test SOL, shielded swaps (an offer that the price does not reach waits, and is taken back by `/renew`) and exits, an account in the open with deposits and
withdrawals, payment links, claims on Solana, and where an account that crosses is. Each of these is read and approved as a site's request is.

A node is not believed. The module checks the last header by the pinned committee and a sample of its data, opens accounts under that
header, and takes a batch's exits only under the header's root. The list of notes is the node's word: a note it makes up cannot be spent,
and one it keeps back is missing.

The wallet requests complete nullifier epochs for the pool. It retains certified closed buckets in IndexedDB, indexed by network anchor and pool account. After a worker restart it downloads from the last open epoch and checks the saved prefix and the new suffix together against the certified account before showing which notes have been spent.

The flow worker checks the order's five-NTT encryption relation locally. The Pool5Spend proof binds the funded escrow, venue, ciphertext and expiry. The keeper receives the settlement opening after wallet approval.

To hide from the node who asks, and from relays what is asked, run `solana-squared onion-gateway --route route.toml` and give the wallet the gateway's
address. The wallet's calls to Solana's RPC do not go that way.

## Direct Solana custody

Use `const vault = await ledger.custody()` with a pinned V3 program, vault and Solana RPC.
The client reads Solana accounts and checks their owners. The wallet derives the PDAs,
checks the proofs and shows the transaction before signing. Addresses here are 32 bytes
in lower-case hex, amounts and sequence numbers are bigint.

* `vault.head(seq)` returns the vault head and the inbox and outbox addresses at that sequence.
* `vault.deposit(recipient, amount, mint?, source?)` uses SOL by default. SPL deposits use
  the mint's decimals and token program. The source defaults to the payer's associated token account.
* `vault.claimExit({batch, index, recipient, amount, mint, siblings}, destination?)` takes eleven
  sibling hashes, leaf first. For native payouts `ledger.claim(id)` also builds this path from the
  published batch. Supply an initialized token account or use the recipient's existing associated account.
* `vault.closeConsumedInbox(seq)` returns rent. After the wind deadline or once frozen,
  `vault.reclaimUnconsumedInbox(seq, destination?)` refunds an unconsumed entry and
  `vault.escapeFrozen(receipt, destination?)` pays the item in an already verified decider receipt.
  Both operations freeze the vault if still live.

A message can go to the vault's inbox when the sequencer refuses it. It is sealed, so nobody reads it before its
place in the inbox is fixed. The wallet asks the members' nodes (`members` in the network, from `/network`) for
the keys of the vault's epoch and the members' columns of the window (`GET /forced-windows?window=N`), and checks
both against the hash that Solana has. It seals to a window of 64 slots that begins 86 to 138 slots ahead, asks for
the approval, and sends when the window begins. The transaction's blockhash is dead before the window is over. An
owner who takes longer is asked again for a later window.

A member's column counts when so many members show it that one of them is honest. The sequencer is not asked.

An entry holds 1,664 bytes with four members, and a one-time signature alone has 4,440. So a longer message goes in up to
eight entries of one window, and the ledger runs it when it has them all. The wallet's withdrawal takes four. Each needs
an approval for its rent, which comes back, and its fee. The address that pays on Solana is public.
`vault.force(message)` accepts a signed action (`inParts(json)` in the node's JSON format) or a
serialized `SealedPayload`. The V1 transaction needs a cluster that accepts large packets.
`ledger.withdraw(lamports, address, {})` signs a withdrawal and sends it this way.
Keep the returned `inboxSeq`, `inbox` and `signature` until the ledger processes the entry.
A confirmed enqueue alone says nothing about the action's execution.

Private `/swap` orders carry a FlowCurve ciphertext, spend proof and admission. The ledger
excludes these orders from forced L1 window tickets.

## Check a private swap after a pending or lost reply

HTTP 202 means the order is unconfirmed. An order can already have run when the
node loses its reply. The wallet keeps the original packet encrypted and checks
receipt metadata locally. It sends no order identifier to a status service.
Keep the original keeper and vault pinned. Do not sign again to find out what
happened.

Reopen the same wallet on the original site and vault. Keep the encrypted browser storage.
Under **Activity**, find the order and choose **Check settled notes**. The corresponding
call is `await ledger.checkOrder(entry.id)`. Neither action signs or submits an order.
A seed alone cannot recover the original approval, crowd choice and spend statement.

Use an independently chosen Solana RPC in the pinned network's `rpc` field. The wallet
asks it directly for the finalized vault, checks its owner, and verifies the node's signed
header and notes account against that vault. This requires trusting the RPC for finality
and the pinned committee anchor for signed headers. The reader refuses the front's own
origin and does not bypass a private transport. A lagging header or incomplete history
can prevent a fresh check. Try the read again when the node catches up.

* **Unspent** leaves acceptance unknown. A window listing is the keeper's report.
* **Waiting for collection** means the authenticated escrow specifies the payouts due.
* **Credited** means both matching payout commitments, including a zero amount, were in
  the settled notes alongside the expected change and both spend nullifiers. A later
  spend of your note does not identify a withdrawal.
* **Ambiguous** means the evidence does not establish the complete outcome. Do not
  place the order again to find out.

The count dates a vault observation. The next certified logical batch and consumed inbox
position can both differ from it. A matching root cannot identify the historical order
or prove the clearing price. The original step instance and market stay in the wallet.

For the loopback exercise, use the web build prerequisites below and point
`SOLANA_SQUARED_SBF_SO` and `DSIG_SOLANA_SBF_SO` at the emitted programs. From
`dreggference/web`, run `FLOW_RECEIPT_TEST=1 node --test scripts/check-build.mjs`.
This uses two synthetic wallets and the four-operator LiteSVM fixture. It drops a reply
after acceptance and restarts the producer with the bid still waiting. The second
wallet crosses it. After another producer restart the wallets verify both credits.
A final check follows the original receipt beyond the proof window and handover.

## Build and check

From `dreggference/web`, after `npm ci`. The module needs the Rust target `wasm32-unknown-unknown`, the Lean toolchain of
`dsig-v2/lean`, and Binaryen (`wasm-opt`, `wasm-metadce`). Nothing built is in Git.

The wallet builds the Rust standard library with immediate abort so a panic traps in WebAssembly.
Install the pinned toolchain once. Other modules use the repository toolchain.

    rustup toolchain install nightly-2026-09-17 --profile minimal --component rust-src
    node wallet-ext/build.mjs                                   # dist/chrome, dist/firefox, dist/{wallet,prover,names,art}.wasm
    (cd wallet-ext/wallet-wasm && cargo test --locked)           # the readings, the light client, notes, guardians, credentials and disclosures with their proofs; a device's turns
    (cd wallet-ext/prover-wasm && cargo test --locked)           # spends proved, and jobs that do not add up
    (cd wallet-ext/art-wasm && cargo test --locked)              # pieces drawn, minted, checked, shown and given on
    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/passkey-check.mjs   # wallets of passkeys, with a simulated authenticator; `--hardware` for one that can only sign
    node --test wallet-ext/tests/                                # who may answer a question, permissions, rates, the vault
    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/playwright-check.mjs
    cargo test -p panzk-zkvm --test solana_squared_wallet_ext    # the engine's code on what the wallet signed

`live-check.mjs` starts a network of processes with `solana-squared localnet` and works the wallet against it in Chromium, through two relays
when it is given `--relay`. Its head says what to build first.

    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/live-check.mjs --bin target/debug/solana-squared --relay target/debug/dreggference-node

The app beside it (`../README.md`) works the network by the same `src/ledger.ts`, through the wallet's Wallet Standard features, and has a live check of
its own (`../scripts/live-check.mjs`).

`WRITE_FIXTURES=1 cargo test` in `wallet-wasm` writes `fixtures/vectors.txt`, `fixtures/port.txt` and `fixtures/light.json` again. `fixtures/guardian.txt` is
from `pqtr-sched`.

## What is where

| File | What |
|---|---|
| `wallet-wasm/src/intent.rs`, `solana.rs` | Requests, what each does, and its digest |
| `wallet-wasm/src/engine.rs` | The files of `panzk-zkvm` the wallet includes: committees, the model gate, guarded accounts, a credential's hashes |
| `wallet-wasm/src/light.rs` | A batch header from the pinned committee, with a sample of its data |
| `wallet-wasm/src/node.rs` | Accounts and exits under a certified header, and the wallet's own L1 transactions |
| `wallet-wasm/src/guardian.rs`, `notes.rs`, `disclose.rs` | Recovery, payments to this wallet, what a reader is shown |
| `wallet-wasm/src/naming.rs`, `names-wasm` | Handles: taking one, looking one up without saying which, and the book of petnames |
| `wallet-wasm/src/pieces.rs`, `art-wasm` | The studio's pieces: which are the wallet's, and giving one on; drawing, minting and checking them, on the browser's GPU where there is one |
| `wallet-wasm/src/spend.rs`, `prover-wasm` | Swaps and exits of shielded notes: what is shown, and the proof |
| `wallet-wasm/src/outbound.rs` | An order for a payment on an EVM chain: its terms, with a refund note of this wallet |
| `wallet-wasm/src/port.rs`, `src/port.ts` | A wallet of three devices: a turn, its message, the account's key and address; and the turns' way round the devices and to a node |
| `wallet-wasm/src/credentials.rs`, `src/credentials.ts` | What a credential shows and what stays; the doors of a node where one acts once |
| `src/disclosure.ts` | A reader's check of a disclosure |
| `src/prover.ts` | Loads the prover, one instance a proof |
| `src/gate.ts` | Who may answer the wallet's questions, permissions, rates |
| `src/wallet.ts` | The wallet, in the extension and in a page |
| `src/ledger.ts`, `node.ts` | What the wallet does with the pinned network, and HTTP to the node and to Solana |
| `src/vault.ts` | The seed at rest: PBKDF2-SHA256 at 600,000 rounds, AES-256-GCM, and a passkey's PRF if asked for; in a page, a key of the browser's own, alone or behind a passkey that signs; for a wallet of a passkey, which one it is |
| `src/passkey.ts` | WebAuthn: whether a browser can, making a passkey, asking one for its secret or its signature, checking a signature |

## What it does not do

* The wallet knows no deployment until the user pins one. Until then it refuses bridge instructions and SolanaSquared requests.
* A Solana transaction with an instruction it does not read is refused, whatever the user would say. It reads the System program's
  transfer, the token programs' transfers, approvals and authorities, token account creation, memos, compute budgets, the pinned vault's
  deposit, claim and posted message, and accounts of the pinned programs that cross. As in `wallet-authority`, an allowance without a limit,
  an account named twice and a lookup table refuse the transaction. For arbitrary transactions it reads version 0 and legacy messages. Only the typed custody builder can sign a V1 enqueue.
* It signs no other instruction of a program, so an app's own calls on the ledger need another wallet. It does not land accounts
  that come home: `solana-squared claim` does, for anybody.
* A wallet of three devices has no change of a device, no guardians and no recovery, and pays one address. The extension's own page does not show one: the site's page does (You, Three devices).
* The address of the wallet has room for one account on the ledger: a public one, for orders, or a Solana account, for messages. Whoever is
  first makes the account at an address. The wallet pays nothing into one that is not under its key.
* In a page of ours the proof is made on the browser's cores, with a GPU for jobs on numbers that the proof's verifier has as well: a GPU's driver sees nothing of the note
  ([which](../webgpu-prover/README.md#what-the-gpu-sees)). The extension has one thread and no GPU.
* A Flow order spends up to two input notes. The receipt check never merges or spends notes.
* The ledger chooses the proof's parameters, and the approval names them.
* In the extension the prover holds the background's one thread until the proof is made, about a second, and the approval window stays in
  sight for it. Without a window in sight Chrome runs an extension at the system's lowest priority: on a busy machine a proof then took half
  a minute, and so did the first `verifyZodaLight`, which opens no window. In a page the prover has a worker.
* A disclosure of innocence says that the wallet holds a note of the clean set which is not in the bad set. It does not say whether the note has been
  spent since. A disclosure that opens a note whole is signed by the wallet's ML-DSA key, which is the same for every reader; one that does not has no key.
* The issuer knows every attribute it enrolled, and gets a hash of the blinding factor. Neither it nor a venue can tell which credential a tag is of.
* The wallet shows the newest credential it has of the issuer that a venue names. It does not choose between two.
* `verifyZodaLight` shows who signed a header, and that whoever made the batch had data under it. The places it looks at follow from the header, so it does not show that anybody else can get the data. That the batch was right is the committee's word.
* In the embedded wallet, a dedicated worker holds the open wallet. The page hosts the dialogs, asks the authenticator for assertions and can request an explicit backup. The browser encrypts a seed under a non-extractable IndexedDB key. The embedding origin controls both the UI and access to that keystore.
