# A treasury under a permanent payment rule

Check `GET /network` for `settledBy: "proof"` and `provenTreasuries: true`. In Apps, choose **Create a treasury**. Supply the address of a Solana² account whose holder can sign payments. Review the cap, the owner and the price per row saved. Creation opens an empty treasury. Wait for settlement before paying into it.

The cap is **lamports per unit × units per row × initial rows**. Exact payments release that whole amount. For smaller payments choose the flexible rule with a single row. This is a cap per payment. The owner can make more than one payment.

## Fund an optimization bounty

Open **Optimization bounties** (`#/apps/optimize`) with a funded one-time account on a proof network. Choose the price in lamports, units per pass and two, four or eight passes. Enter the number of whole payments, a reward in lamports per saved row and the bounty in SOL.

For example, 150,001 lamports × 7 units × 4 passes releases 4,200,028 lamports per payment. Two payments require 8,400,056 lamports in principal. At 1,000 lamports per saved row, a reduction from 12 rows to 3 earns up to 9,000 lamports (0.000009 SOL). The finder receives the smaller of that reward and the pot. Only a successful improvement can draw from the pot. The owner can release principal only. Any unclaimed bounty stays locked permanently.

Choose **Deploy and fund**. The first transaction opens the immutable floor with zero balance. The page's wallet then signs the funding, for the total that the form shows. The press of the button is the consent, and a wallet in an extension asks once more. If you leave after opening, return to the empty account under **Payment floors** to finish funding. Check the current balance before retrying.

## Run an independent finder

Use your own existing Solana² one-time account. Keep its signing record beside the key file. With the same manifest and artifacts as the node, run

```sh
solana-squared-node praod-hunt --network net/network.toml \
  --artifacts panzk/crates/panzk-zkvm/artifacts --key finder.key
```

The packaged `solana-squared` accepts the same subcommand with `--artifacts .` from its directory. Use `--contract ADDRESS` to target a single floor. Add `--once` for one scan or `--least 5000` to skip prizes below 5,000 lamports. The finder scans `/state`, checks the pinned program and account, and submits one paid improvement at a time. A submission receipt identifies a batch to watch. It does not establish settlement.

The search covers only equal payments over 2, 4 or 8 passes. It finds nothing for any other circuit, and a floor with another rule waits for a finder with another program. It unrolls each pass into a separate quantity at a shared price, searches for a cheaper Word64 circuit, and checks that its witness order computes every word. A single factored product yields a candidate. The finder specializes the exported `fold_ratchets` proof to the actual amounts and circuits. Lane 18 checks this finder-named .zolean derivation over natural numbers in the contract program. Constraint cost, steps and private reads come from the two payment circuits.

Return to the floor to see the node’s report of the latest upgrade, including the BLAKE3 digest of the program proof bytes, the finder, the paid amount and the batch. The settlement indicator follows the vault’s sequence. **Release with active circuit** uses the lower-cost circuit. **Use the original circuit** keeps the original witness available to a returning owner. Both release to the owner’s Solana² account from the same principal and release count. No private state migration is needed.

## Try the bundled improvements

Use the same network manifest and verifier files as your node. The example assumes you have funded one-time wallets and their signing records. Set `OWNER` to the address of the wallet held by `owner.key`, in hex. The command prints the address to use for `TREASURY`. Wait for each move to appear in `GET /state` under `provenContracts` before sending the next one.

```sh
N="--network net/network.toml --artifacts panzk/crates/panzk-zkvm/artifacts"
solana-squared treasury create $N --owner "$OWNER" --reward 100
solana-squared treasury fund $N --treasury "$TREASURY" --key owner.key --principal 40000000 --bounty 900
solana-squared treasury upgrade $N --treasury "$TREASURY" --key finder.key
solana-squared treasury pay $N --treasury "$TREASURY" --key owner.key --lamports 20000000
solana-squared treasury upgrade $N --treasury "$TREASURY" --key finder.key
```

The original circuit pays 20 million lamports in four rows. Each row costs three constraint rows. The first improvement folds four rows into two and pays 600 lamports to the finder. The second folds two into one and pays 300. The treasury still has 20 million lamports of principal after the payment. The owner receives funds in their signing account and can withdraw from there.

* Anyone can fund either balance. An exact treasury takes whole payments. Every principal deposit must keep the sum of lamports already released and principal after the deposit below 2⁶². Payments move lamports from principal to the released count, so they never restore funding capacity.
* The bounty has a separate ceiling equal to the reward for every constraint row in force. Bounty funds can leave only as rewards. An improvement may never be found.
* The owner can add `--first` to construct a payment using the original circuit's witnesses. The new circuit accepts the same payments.
* To supply another improvement, give `--next` the hex of the replacement circuit and `--theorem` the name of the corresponding proof in `zklean_ratchet_proofs.export`. The kernel checks the named finder's derivation inside the contract proof.
* The proof names one slot. With eight threads on a server, funding or release of a four-pass floor took 1 to 10 seconds and the improvement 19 to 116 seconds, the longer times while the machine was full. The serialized contract legs were about 11.3 MB and 16.5 MB respectively, including the proof and opening. The wallet leg authorizes a 64-slot window. The program proof must match its exact batch slot. If a proof finishes late, the finder estimates the next target from elapsed slots, proves ahead and waits to submit. Check the nonce and receipt before retrying after a missed batch.
* A request and a batch each hold 16 MiB. A program proof may take 8,323,080 bytes, which is twice that in the request's hex, and the rest is for the opening and the other signature. The improvement of a four-pass floor took 8,254,458, in the smallest of the three ways a proof is written, and its request was 16,519,128 bytes of the 16,777,216. So it wants a batch nearly to itself. A batch without room refuses it, the floor stays as it was, and the finder has to prove again for a later slot. A proof over its limit is never sent. `praod-hunt` then says `program proof too large` and leaves that floor until somebody moves it. After any other failure of a floor it waits one minute, then two, up to 64, and tries the other floors first.
* The public front takes `treasury_open` at `/submit`. A signed contract transaction goes through `/improve` up to 16 MiB. It contains the opening, the program proof and the other account's one-time signature. No secret goes to the node.

## What the proof covers

The account address commits to the empty state and a bound key that names the first circuit, owner, reward, treasury number, proof shapes and kernel environment. Each move opens the current commitment. A payment evaluates the gates. A replacement must preserve the accepted updates, strictly decrease cost and use no more steps or reads. The bounty is separate from principal.

`PanZk.Zkvm.SolanaSquared.Treasury.treasury_moves` connects the emitted book to `VaultSafe`, `VaultLive` and the one-meter identity in `AgileVerifierVault`. Other identities, changes of private state layout and general SLBC replacements have different statements. This command does not accept them.

For an exact treasury starting empty, `treasury_principal_comes_out_bounded` gives a sequence of payments that exhausts principal after any history of funding, payments and upgrades. Each payment fits the ledger counters and signed debit, and the original circuit supplies computable 64-bit witnesses. The owner must still authorize the payments and obtain proofs and inclusion. The counter bound also holds for flexible rules.
