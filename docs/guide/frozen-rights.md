# Take a venue right out of a frozen proof vault

**Only for a vault beside a verifier** (`--vault custody`). No public network has one: [what leaves the others](architecture.md#what-you-keep-when-everybody-is-gone).

Use this for a registered `DRGRIGHT/v1` balance on a proof network whose
vault pins the version of `escape_item.so` with instruction 16. The vault
must be frozen or past its wind-out slot. The first successful escape after
the deadline freezes settlement permanently.

| What the right represents | Lamports payable at the frozen root |
|---|---|
| A sold cover | The amount posted, while the receipt is outstanding |
| A ladder bin | The sum of the sale prices of its sold lots |
| A venue cohort | Its share of native base lots, quote cash, dealer cash, fees and rewards, counting only components denominated in lamports |
| A dealer leg | Units times the market price of the leg divided by the value of a set, rounded down. The market can use ranges, tranches, a waterfall, escrow, a spline or knots. An unresolved market uses the failure payout. |

An issuer short of the amount needed for the book pays nobody. A zero
payout, unsold goods and non-native tokens have no payment this way.
Neither a one-time key nor a program key can sign for a public cell.

## What to keep

Keep the settled Step ledger and the venue's books at the same root.
For a dealer, keep the market key and its state too. The account root
alone cannot recover these data. For a private note, keep the pool history,
note and spending secret. A wallet can turn these into a binary file
for the payer. The payer never needs the spending secret.

In `panzk_zkvm::solana_squared::step`, construct the `OwingPort` from the
issuer's address, kind and holder's address. Use the matching `Valuation`
from `rights::frozen` and the frozen ledger. For a public holder, use all
units of the positive balance.

```rust
let exit = cell.frozen_exit(&ledger, units, valuation)?;
let bundle = exit.custody_bundle(None)?;
```

For a shielded holder the address is the pool. Use the units of one
unspent note. Choose the Solana recipient before proving. Use the vault
address and verifier tier from this network and fresh private prover
randomness for the 32-byte seed.

```rust
let exit = cell.frozen_exit(&ledger, note.note.amount, valuation)?;
let spend = exit.custody_note(&vault, &pool, &note, recipient, tier, seed)?;
let bundle = exit.custody_bundle(Some(&spend))?;
```

In both cases, write the resulting bytes to the file the payer will use.

```rust
std::fs::write("right.bin", bundle)?;
```

The command consumes a wallet export. It cannot reconstruct missing books or a missing note from an
address. The quote and openings disclose the right, units and payout.

## Send the claim

Use the network's TOML manifest. Give the two addresses in base58 or
as 32 bytes in hex. For a public cell use the account's Ed25519 key.
The payer can be a different Solana key. For a private note omit `--signer-key holder.key`
and use the pool for `HOLDER`.

```sh
solana-squared escape --manifest network.toml --payer-key payer.key \
  --address HOLDER --to RECIPIENT --right right.bin --signer-key holder.key
```

The client checks the quote against the vault's state and consumed
inbox, opens the issuer and debt, submits the price evidence and
opens the holder. Large openings use a temporary account. The program
accepts up to 10,048 bytes per buffered piece and each call must fit the
transaction compute budget. For a note it reads the unspent blocks and
checks the single-note proof under the vault's pinned verifier.

The public id names the full registered right and its owner. A note uses
its scoped nullifier. The program counts units against the holder and
issuer cells, and lamports against the issuer's account across all kinds.
If delivery stopped after a receipt was written, retry the same claim
with the same recipient. Reissuing the receipt leaves the counts alone.
The vault pays that id once.
