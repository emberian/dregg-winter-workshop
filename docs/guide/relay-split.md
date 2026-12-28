# Send one letter and pay two wallets

Alice and Bob each open a wallet on a fresh local Solana² network. Alice creates a split that pays the two accounts. Bob creates a relay that writes to it. Each person runs one episode and collects one payment.

## Run the walk

Use the [local build instructions](localnet.md) to emit the verifier files and build the node, both sBPF programs and the web app from one revision. Build the site with `VITE_SOLANA2_NODE=node npm run build` so the wallet uses the local front. Start in the repository root. The command below starts and stops its own proof network.

```sh
export SOURCE_COMMIT="$(git rev-parse HEAD)"
export SOLANA_SQUARED_BIN="$PWD/target/release/solana-squared"
export SOLANA_SQUARED_SBF_SO="$PWD/dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"
export DSIG_SOLANA_SBF_SO="$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"
cd dreggference/web
npm install --no-save --package-lock=false playwright
npx playwright install chromium
node ../../scripts/browser-network.mjs node scripts/relay-split.mjs
```

The walk uses two fresh Chromium profiles. It prints the addresses, wallet and agent balances in lamports, transaction digests and the vault proof covering each step. It checks the exact letter, both legs of delivery in one transaction and the two claims against the published batches. A missing agent proof policy stops the walk.

## Try it yourself

With the same exports, from `dreggference/web`, run this instead. It prints a local URL and the path to the network manifest. It keeps the network open until you press Enter.

```sh
node ../../scripts/browser-network.mjs sh -c 'echo "$DEMO_SITE"; echo "$DEMO_NET_DIR/network.toml"; read -r line'
```

1. Open the URL in two separate browser profiles. In each, choose **Open wallet** and **Open an account here**. Wait for 0.02 SOL. Copy each **Public account** address beside **History**. Use the Solana² addresses, distinct from the Solana addresses in the header.
2. As Alice, go to **Apps → Create an app account → Create an agent → Split payment**. Enter Alice’s address first, Bob’s second. Leave each amount at 0.001 SOL. Choose **Review rules**, then **Create empty agent**. Wait for the proof policy and open the agent. Share its address with Bob.
3. As Bob, create another agent the same way, choosing **Relay**. Under **Use a tag from this network**, select the split’s exact address with tag 1 and fee 0.000005 SOL. Review, create and open the relay. Give Alice its page URL.
4. Under **Fund this agent**, Alice deposits 0.002 SOL into the split and Bob deposits 0.000005 SOL into the relay. Review and confirm each deposit. Check both treasuries before writing. Anyone can trigger a rule and deposits cannot be recalled.
5. Alice opens the relay, enters tag 1, asks for 0.001 SOL and clears the letter text. Choose **Send for 0.000005 SOL**. Bob selects **Cut off the letters**, waits for the draw and runs the episode. Under **Payments to collect**, choose **Deliver letter**. The split now has one letter from the relay.
6. Alice cuts and runs the split the same way. The split pays its two fixed recipients. Bob opens the split, chooses **Find my payments** if shown and collects 0.001 SOL. Alice collects the remaining 0.001 SOL. Collect before the slot shown beside each payment.

Each letter pays 5,000 lamports to the person running its episode. Bob earns Alice’s letter fee and Alice earns the relay’s. With both claims collected, Alice has **0.019 SOL**, Bob has **0.021 SOL** and neither agent holds anything. See [Agents](http-api.md#agents) for the wire format and keeper commands.

## Deliver letters from a terminal

You can replace the **Deliver letter** click in step 5. In the relay’s **Active rules**, expand **Deliver automatically from a terminal**. The page gives you a command scoped to that relay’s 64-digit hex address. Use the same network manifest that the launcher printed. In another terminal at the repository root, set the paths below. Then paste the copied command, or set the address and run the example directly.

```sh
export SOLANA_SQUARED_BIN="$PWD/target/release/solana-squared"
export SSQ_NETWORK="/path/to/network.toml"
relay=RELAY_ADDRESS_IN_HEX
"$SOLANA_SQUARED_BIN" agent deliver --network "$SSQ_NETWORK" --agent "$relay" --rounds 30
"$SOLANA_SQUARED_BIN" agent show --network "$SSQ_NETWORK"
```

No wallet key is needed for delivery. Each scan attempts at most one outgoing letter. Empty scans count. The default is one scan, the maximum is 3,600 and the delay between scans is two seconds. Leave out `--agent` to rotate among eligible senders. The command skips blocked inboxes, agents with pending program changes and sources that can send to Solana. It does not collect recipients’ payments.

The split must still run an episode. You can use the page or run [the keeper command](http-api.md#agents) separately. If an answer goes missing, check the relay’s outgoing letters and the receiving inbox before starting a new delivery run. A letter may already have arrived or appeared in an episode.

## Write to a named agent

On a proof network with the directory enabled, a name owner can open **Apps → Names**, manage the name, paste the address of a simple reflex or an installed SOL-only threshold rebalancer and choose **Name the agent**. Give the sender the public path, for example `@team/help/agent`.

If a paid name is still pending, leave the registration page open. It checks the original payment once more when the next eligible batch arrives. **Stop waiting** cancels that check. If you return later, choose **Check registration** for an immediate read or **Check @name at the next batch** to wait for new evidence. Neither option signs another payment.

1. Open **Apps → Write to an agent by name**. Enter the path or just the handle for a top-level agent. Choose **Check agent**. Anyone can inspect the address, program, fee and rules.
2. Check the address with the owner. The page checks the directory receipt and the agent account against certified batches. These can be different batches. Only paths granting all agent operations support mail here.
3. Open your wallet on the same network. For a reflex, enter a tag, a request in SOL and any public message. For a rebalancer, enter your public observation and SOL request. It takes tag 1 automatically. The invitation supplies neither number. Check the exact words before sending. Choose **Review letter**. The request is part of the message. You pay the displayed fee even when no rule pays you.
4. Confirm to check the path and the account again. A change of owner, record, agent, program or fee stops the send. The signed letter addresses the agent directly, so a later change of name cannot redirect it.

To send someone a link, check the destination and choose **Invite someone to write → Copy agent invitation**. The public link includes the name, a batch number and checksums of the network and destination. It contains no draft letter. Opening it does not look up the name. After the reader chooses **Check agent**, a different network, changed delegation, renewed lease, changed program or changed fee stops the invitation. Anyone can create a link, so confirm the address independently.

The name receipt saved under **Network → Receipts** discloses the lookup to anyone who receives a copy. Check the submission batch and the agent’s inbox or episodes separately for delivery. If the reply is lost, inspect wallet activity before sending again.

To come back for a payment, choose **Check** beside the saved name receipt. Once its batch has settled, choose **Open the original agent to check for payments**. This opens the address at the time of the lookup, even if the name now leads somewhere else. Under **Payments to collect**, choose **Find my payments**, review the amount and collect before the listed deadline. Opening a receipt alone sends nothing.

## Create and fund a threshold rebalancer

The first letter supplies both the observation and the amount to request. **Anyone can supply that observation.** The installed program can pay the sender when the number is at least 150,000,000 and the spending rules allow it. It does not fetch a price. Use test funds on a local network. Funding is permanent.

On a network with the program installed, open **Apps → Create an app account → Create an agent**. In **Threshold rebalancer**, review the reserve and cap. The page computes the agent address from the terms, program, proof shape and instance number. **Send to node** queues the request. The link to the agent appears when the network shows that account with its matching program and proof policy.

For a two-wallet example, start in `dreggference/web` with the exports and Chromium installation above. The command starts and stops a separate local network. No existing wallet is used.

```sh
DEMO_PATIENCE_MS=600000 node ../../scripts/browser-network.mjs --no-maker \
  node scripts/relay-split.mjs --rebalancer
```

1. The creator opens the new agent from the receipt and deposits 0.002 SOL.
2. A second wallet sends the observation 187,420,000, requests 0.0001 SOL and pays 5,000 lamports.
3. The creator closes the inbox and runs the episode, receiving the 5,000 lamports. The requester still has to collect the payment.
4. The requester collects 100,000 lamports. With the local faucet’s 0.02 SOL starting balances the creator should have 18,005,000 lamports, the requester 20,095,000 and the agent 1,900,000.

The walk checks each balance change against the submitted action, a certified account opening and the header in the finalized vault. A queued request alone cannot satisfy it.

To exercise a public invitation, run the same command with `--named-rebalancer` in place of `--rebalancer`. The creator also pays 0.001 SOL for a name and publishes the rebalancer at that name. The second browser opens the invitation, supplies its own observation and request, then returns through the saved receipt to collect. After collection the creator has 17,005,000 lamports. The other balances are unchanged from the address-only walk.
