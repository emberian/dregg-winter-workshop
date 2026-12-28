# A walk through the demo

Start a network on your machine, open its page, and do what a visitor does. The vault of this network takes a batch only with a proof that it checks.

Build the node and the two vault programs first, as [A local network](localnet.md) says, and the web app:

```sh
(cd dreggference/web && npm ci && npm run build:wasm && VITE_SOLANA2_NODE=node npm run build)
```

## Start it

Run these from the root of the repository, with `target/release` in your `PATH`. `DSIG_SOLANA_SBF_SO` has to name the verifier of private notes.

```sh
solana-squared localnet up --dir net --demo --slot-orders --slot-len 1 --provers 1 \
  --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
```

Two more processes serve the page and give each new account 0.02 SOL of this network. Keep each in a terminal of its own.

```sh
solana-squared faucet --network net/network.toml --key-file net/keys/credential-faucet.key \
  --ledger net/public-payments --bind-addr 127.0.0.1:18987 --here 20000000 --above 0 --daily 100
```

```sh
cat > net/front.toml <<'T'
bind_addr = "127.0.0.1:18988"
web_root = "dreggference/web/dist"
node = "http://127.0.0.1:18902"
faucet = "http://127.0.0.1:18987"
explorer = "http://127.0.0.1:18908"
[limits]
faucet = 100
actions = 500
looks = 3000
solana = 400
keys = 40
all_keys = 80
queries = 600
all_queries = 900
sockets = 60
T
solana-squared front --config net/front.toml
```

These limits are for loopback only. The profiles share one IP address, so the front needs room for several open pages and their private name lookups. The default faucet limit is three accounts per address per day.

Open `http://localhost:18988`. Use that name and not the number: a passkey belongs to a name.

Check what you are looking at before you believe the rest:

```sh
curl -s http://localhost:18988/node/network | python3 -c 'import json,sys; print(json.load(sys.stdin)["ok"]["settledBy"])'
```

It prints `proof`.

## Walk

| Do this | Where | You see |
|---|---|---|
| **Open an account here** | `#/you` | An address, and 0.02 SOL from the faucet |
| Enter 0.005 and press **Make the link**, then **Copy the link**. Open it in a private window and press **Take 0.005 SOL** | `#/you/pay` | The other browser has an account with 0.005 SOL |
| Press **Withdraw**, enter an amount and the address under **On Solana** | `#/you/pay` | Solana holds the amount, once the batch has settled |
| Press **Add SOL**, enter 0.015, then **Add to your private balance** | `#/you/notes` | A private note |
| **Trade with private notes**, enter 0.005 under **Give**, tick **Let a keeper collect for me** if the page has it, press **Swap**, read the review to its end and **Approve** | from `#/you/notes` | Test tokens in your private balance, no fewer than the minimum shown |

A private order is matched with other orders and not with a pool. This network starts with one resting order for yours to meet. An order that nobody meets waits, and you can take it back. For more trades run the [maker](operating.md#a-maker-for-private-orders). The keeper reads your order's terms, as the review says.

## Pay through a delegated name and check the old lookup

Use four separate browser profiles on this local network. Open a funded account in each. The organization, the team and Alice each need a record. The fourth wallet pays Alice. Let each registration and edit settle before starting the next one. The wallet can show a change while its proof is still being made.

1. On **Names** (`#/apps/names`), the team registers `team/hq` and Alice registers `me/alice`. Each copies the **whole** name shown under **Your name**, including the `@` and the 64 hexadecimal digits.
2. The organization leases an available handle such as `orgdemo`. If the lease still says unconfirmed after its batch, **Check registration** checks the original payment without signing again. Use your own handle in the steps below.
3. Under **Manage** for the handle, enter `team` in **Name below** and the team's full name in **Owner path**. Allow **Addresses on Solana and here** and **Names below**. Select **Add the name**. The second permission lets the team delegate another step.
4. The team reopens its own record under **Manage** and adds `alice` with Alice's full owner path. Allow **Addresses on Solana and here**. Wait for both edits to settle.
5. The payer selects **Withdraw** at `#/you/pay`, enters 0.01 SOL and `@orgdemo/team/alice`, and presses **Look it up**. Compare the address with Alice's **On Solana** address before withdrawing. This withdrawal is public.
6. At **Name receipts** (`#/network/receipts`), the payer checks the lookup and selects **Save file**. Press **Look up now** before removal to confirm that both answers still match. The file identifies the name and contains the blinding used for the lookup. Share it only with someone who should know both.
7. The organization reopens **Names** in its original profile and removes `team`. Reload the page if the wallet locked while the other profiles were working. After settlement, the payer looks up the same path again. It now stops at `team`. Alice still has her own record.
8. Open **Name receipts** in a fresh browser on the same network, without opening a wallet. Choose the downloaded `.receipt` under **Check a receipt**. Match the original batch, owner and Solana address. Expand **Checked delegations** and compare both owner paths. Press **Look up now**. The current answer shows where the path ends while the earlier answer still shows Alice.

The [lookup receipt](privacy.md#a-receipt-of-a-look-up) and a trusted header establish where the name led in that batch. The CLI checks the two files offline. Give it the header for the lookup batch, even if the withdrawal settled in a later batch. Check settlement separately in the explorer and the withdrawal against Alice's balance on the local Solana chain.

## What a page may refuse

`GET /state` lists the network's venues under `venueProofs`, with how each one's moves are checked. Only `l1_proof` means that the vault's proof covers them. On a network that settles by proof, the wallet refuses to send to a venue that says anything else, and pages for names, credentials and the studio can be read but offer no button until their proof is there.

```sh
curl -s http://localhost:18988/node/state | python3 -c 'import json,sys; [print(v["venue"], v["proofMode"]) for v in json.load(sys.stdin)["ok"]["venueProofs"]]'
```

## The same walk by a program

`dreggference/web/scripts/demo-journeys.test.mjs` presses these buttons in Chromium and compares what the page says with the node and with Solana. It needs Playwright; `PLAYWRIGHT` names its entry file where the web app has none installed.

```sh
cd dreggference/web
DEMO_SITE=http://localhost:18988 DEMO_ONLY=account,link,withdraw,private node --test scripts/demo-journeys.test.mjs
```

A skipped row was not tested. On 27 December 2026 these four passed on a network started by the commands above, from a build of the release candidate 22234feace.

To run just the delegated-name walk with the offline checker, start from the repository root. Use the same local network and leave the front and faucet running.

```sh
cargo build --locked -p oblivious-naming --bin check-name-receipt
export CHECK_NAME_RECEIPT="$PWD/target/debug/check-name-receipt"
cd dreggference/web
DEMO_SITE=http://localhost:18988 DEMO_ONLY=tree node --test --test-name-pattern='^tree:' scripts/demo-journeys.test.mjs
```

## Stop it

End the two processes with Ctrl-C, then:

```sh
solana-squared localnet down --dir net
```

## Check a public trade between two wallets

This separate walk starts and stops its own local network. One browser makes an offer, another fills part of it, and the maker collects the proceeds and the unsold tokens. The walk drops the reply to a paid name registration and reloads the wallet. It also withholds one withdrawal proof and damages another. Each recipient must get zero until a good proof arrives, then the exact amount.

Use the node, both programs and the web build from the same revision. Run from the repository root with Playwright and Chromium available as above. Choose an unused path for the report. A directory proof can take several minutes.

```sh
(
  set -e
  export SOURCE_COMMIT="$(git rev-parse HEAD)"
  export SOLANA_SQUARED_BIN="$PWD/target/release/solana-squared"
  export SOLANA_SQUARED_SBF_SO="$PWD/dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"
  export DSIG_SOLANA_SBF_SO="$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"
  unset WALK_SHOTS WALK_ALLOWS_UNPROVED
  export WALK_REPORT="$HOME/public-trade.json"
  test ! -e "$WALK_REPORT"
  cd dreggference/web
  DEMO_PATIENCE_MS=1800000 node ../../scripts/browser-network.mjs --markets --faulty-l1 \
    node scripts/stranger-proof-trade-walk.mjs
)
```

Look for `walk pass 6` in the terminal and `"checkedWallets": 2` in the JSON report. The file records the public addresses and handle used in the test. It leaves out the browser recording. Here is how to read it.

* `payments` gives the final header, both balances in lamports and the three personal book transaction IDs. The walk checks the price, fee, fill and collection against the signed requests and both account openings at that header. For the pool it checks the account movements. The pool tape alone cannot identify the exact signed minimum or deadline.
* `approvals` pairs the settlement instructions with their proof approvals and lists the header digests they cover. One approval can cover several batches. The walk checks these against the history in the finalized direct vault. The saved report summarizes checks performed while the network was running. Independent verification requires the original evidence.
* The name step in `walked` has `observed` times in seconds from the start of the walk. Compare `accepted`, `proof`, `treasury`, `reloaded`, `receipt` and `found` to separate node acceptance, proof visibility, payment, wallet recovery and lookup by a fresh browser.
