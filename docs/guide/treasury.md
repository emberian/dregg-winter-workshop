# A treasury under a permanent payment rule

Check `GET /network` for `settledBy: "proof"` and `provenTreasuries: true`. In Apps, choose **Create a treasury**. Supply the address of a Solana² account whose holder can sign payments. Review the cap, the owner and the price per row saved. Creation opens an empty treasury. Wait for settlement before paying into it.

The cap is **lamports per unit × units per row × initial rows**. Exact payments release that whole amount. For smaller payments choose the flexible rule with a single row. This is a cap per payment. The owner can make more than one payment.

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

* Anyone can fund either balance. Only whole payments can be recovered from an exact treasury. Bounty funds can leave only as rewards. An improvement may never be found.
* The owner can add `--first` to construct a payment using the original circuit's witnesses. The new circuit accepts the same payments.
* To supply another improvement, give `--next` the hex of the replacement circuit and `--theorem` the name of the corresponding proof in `zklean_ratchet_proofs.export`. The kernel checks the named finder's derivation inside the contract proof.
* The proof names one slot. Measured on an 8-core x86_64 host, a `fund` or `pay` proof takes ~3.6 seconds (`~151 KiB`) and a `.zolean` `upgrade` proof takes ~33 seconds (`~295 KiB`). On networks whose batches advance faster than the proving time, a move can miss its named slot while proving; check the account's nonce and receipt before retrying, or use a longer batch interval for upgrades.
* The public front takes `treasury_open` at `/submit`. A signed contract transaction goes through `/improve` up to 16 MiB. It contains the opening, the program proof and the other account's one-time signature. No secret goes to the node.

## What the proof covers

The account address commits to the empty state and a bound key that names the first circuit, owner, reward, treasury number, proof shapes and kernel environment. Each move opens the current commitment. A payment evaluates the gates. A replacement must preserve the accepted updates, strictly decrease cost and use no more steps or reads. The bounty is separate from principal.

`PanZk.Zkvm.SolanaSquared.Treasury.treasury_moves` connects the emitted book to `VaultSafe`, `VaultLive` and the one-meter identity in `AgileVerifierVault`. Other identities, changes of private state layout and general SLBC replacements have different statements. This command does not accept them.
