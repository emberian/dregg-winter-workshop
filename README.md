# dreggference

**Permissionless, zero-operator on-chain confidential AI bulletin board, `$DREGG` (`XkeTX`) custodian bond vault, and stateful post-quantum vFHE (`Ring71 + OuterLab`) verification on Solana.**

- **Chain-agnostic core:** All heavy encrypted inference (`hfhss` / `llama-dark-pouw`) and proving (`dsig-v2` / `panzk`) stay pure, off-chain P2P cryptography.
- **Fast / Everyday Mode (`~$0.002`, 2 txs):** Encrypted prompt in → encrypted completion + `32 B` `Settled`/`MAC2` digest out → optimistic challenge window backed by time-locked Token-2022 `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) slashing.
- **Full Eager On-Chain PQ vFHE Mode (`~$0.02`):** Uploads a `< 64 KiB` `Ring71 + OuterLab` proof (`dsig-v2`) into a PDA buffer and steps the native Solana SBF/BPF verifier to `Verified` right on-chain—zero BN254, zero trusted setup, zero optimistic assumption.
- **Objective Slashing Court:** On-chain verification of `592 B` `ErasureReceipt` timeouts (`hfhss`) and `WinningTileProof` / `Settled` fraud disputes.

Licensed under either [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option.
