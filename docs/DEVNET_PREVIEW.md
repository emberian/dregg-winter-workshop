# Research preview

The verified integration target is a fresh local validator. Run `./scripts/localnet_validator_smoke.sh` to create a private ledger and test the real RPC, custody, receipt and settlement paths. [Local validator guide](VALIDATOR_SMOKE.md)

The separate bootstrap accepts localnet and devnet. A devnet deployment requires a funded authority, fresh program IDs and the matching payment and court binaries. Each custodian needs its own key, writable state directory and reachable private custody endpoint. The bootstrap runs the bundled 5120 × 128 PTQ1 submatrix with two signed-i40 input rows. Use `--prompt-file` to supply other complete rows. The owner writes the recovered values to the private work directory. Explicit eager mode runs the zero-escrow proof diagnostic with a text input.

The account migration and upgrade ordering are documented in the [contract integration guide](CONTRACTS_INTEGRATION_GUIDE.md).
