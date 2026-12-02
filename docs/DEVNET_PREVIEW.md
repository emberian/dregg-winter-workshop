# Research preview

The verified integration target is a fresh local validator. Run `./scripts/localnet_validator_smoke.sh` to create a private ledger and test the real RPC, custody, receipt and settlement paths. [Local validator guide](VALIDATOR_SMOKE.md)

The separate bootstrap accepts localnet and devnet. A devnet deployment requires a funded authority, fresh program IDs and the matching payment and court binaries. Each custodian needs its own key, writable state directory and reachable private custody endpoint. Provide prompts via `--prompt-file` or stdin. The public diagnostic worker processes a ciphertext commitment. Use the masked-matrix workflow for registered PTQ1 multiplication.

The new payment account layouts require a fresh deployment. Existing pre-hardening accounts need a separate migration before an in-place upgrade. [Protocol and account builders](CONTRACTS_INTEGRATION_GUIDE.md)
