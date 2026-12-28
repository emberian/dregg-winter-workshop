# A batch settled by its last proof: cost, theorem, assumptions

One batch of a custody vault, settled on 27 December 2026 by a network of nine processes: a committee of four, a sequencer, a prover, a light client, a watchtower and the chain.

**The chain was LiteSVM 0.18.3 behind an RPC server, on one machine. It was not Devnet, and no public network has settled a batch this way.** LiteSVM runs the programs and counts their units. It has no validators, fee market or other traffic.

* **Settling took 2,464,505 compute units in 64 transactions**, and 320,000 lamports of fees. The two calls of the verifier and the settlement are 2,455,110 of those units.
* **The batch** had one deposit of 10,000,000 lamports, a payment of 4,000,000 between two accounts that both signed, and a withdrawal of 1,500,000, which was then claimed. Three of the four members of the committee approved it. The vault refused to pay the claim a second time.
* **What was arranged for the run.** The two accounts are under one-time keys and were in the genesis ledger, with nothing in them. This circuit has no room for creating an account or for a payment under an Ed25519 key.

## Every transaction

| # | What it does | Compute units | Bytes on the wire | Lamports to its payer |
|---:|---|---:|---:|---:|
| 1 | A deposit joins the vault's queue | 5,117 | 422 | -11,671,240 |
| 2 | The proof's account is made | 699 | 525 | -1,051,610,720 |
| 3 to 60 | The proof is written, 206,817 bytes in 58 pieces of up to 3,600 | 7,246 | 219,635 | -290,000 |
| 61 | First call of the verifier | 1,142,065 | 560 | -97,825,480 |
| 62 | Second call of the verifier, which writes the receipt | 1,309,089 | 276 | -5,000 |
| 63 | The proof's account is closed | 1,102 | 245 | 1,051,600,720 |
| 64 | **The vault settles the batch** | 3,956 | 345 | -2,402,760 |
| 65 | The receipt is closed | 348 | 245 | 97,815,480 |
| 66 | The exit is claimed | 4,202 | 823 | -5,000 |

Transactions 2 to 65 settle the batch and are paid by the prover. The first and the last are paid by whoever deposits and whoever claims. A positive number came back to the payer.

<details>
<summary>All 66 transactions, one by one</summary>

| # | What it does | Units | Bytes | Payer's lamports | Signature on that chain |
|---:|---|---:|---:|---:|---|
| 1 | A deposit joins the vault's queue | 5,117 | 422 | -11,671,240 | `32fFz6UvUbtJxF5dPXrnVLrTaVMBydYNYcA1dtz8SXJeXhy7Vpa1NeqtHudKeAw6iV86gGvu4ohKfyiJbNDTfqJT` |
| 2 | The proof's account is made | 699 | 525 | -1,051,610,720 | `61Hy9ayR3GuqMbALjpnmTihWHD42yWk1zDbBKUKMhnnKJ8WxoiLW9ZfDmMVzCeui9kZhbaNzqJNypoNtAGYMmWKW` |
| 3 | A piece of the proof is written | 125 | 3,821 | -5,000 | `jKcQnhQPNkPg6voZs6XQh8kHD5hbdcrY21K2dYkJJYJ32FhHfFmtnwYasH9AG2xhx3idk3gWf5CsEbdPgwydpuB` |
| 4 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5qzbXmJkeag8Q6Pb9txYTY3MK8tjP4pb57vJJN68vTFQc7eXbjKEgUCjcYNYwuRghbrWKtSjmyw2zJaCCreiniyP` |
| 5 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2o4GJ1x7cXfDiDQ46KH16RXgixgvdCi7qcFe2wkwrpdKTKcv9VxpP6jC4hP1FNcrR5W4wtHA7KrpwHR7rJ9ZcX86` |
| 6 | A piece of the proof is written | 125 | 3,821 | -5,000 | `59ERXdHoytU9u9rTFC1d7kbkZn2AURf9nmk5vLdKG4E4HGdkf1o4yLBe4NduCdKTcrris6ebwcid3YBNXhLyMUjv` |
| 7 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3ySKkUJV6j2pBK93mbuu4Ykjp3FprNXjB8sF975TzMPzmbb7kcj2kcF9PLjKeiiffAHMsnYpXT9u1CfS94KmUjU3` |
| 8 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4tejnvbDaHKLiDsWnPRRarV2nxM3Vdo9V1vn2vBuAAPcQunmGdj4HKvDfCtMEWGL3pcDdkCbgXSn5G5AQMKyR9qF` |
| 9 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4mTvBXYsrj3cgKpHCF8GwBdjzUeZPPDRLuXuAXCDhtx3G9w88QHt8pXhv4npPx1Zn6SZPCLNvHcPYDLm7bSnCbRj` |
| 10 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2e3GuZfVbCM2DKGdJk2NUU1gfSr97mi8NYb4uRSGBhSYWLbVf5VyocU4wwGybQjmJpRHVb1WTRMgU2X9Qbth5iAs` |
| 11 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5DshYaDYswzBUTkXS6M763S3JAVc82hRbxZtCVCrEyT8KKKfiEpkn2or3VSNxTbtMAUshBc38umai8t9fKvZXuG2` |
| 12 | A piece of the proof is written | 125 | 3,821 | -5,000 | `mbrU1cYL9H1MGU89kp6jvvy1P3uEDZmTLvJjt8pLTFTm8ZnBZETd8pmxcCaN24auyJESG18hoMk2uzbngt96VpJ` |
| 13 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5v3jVjLnAGgodM3TQXtfZP47pPNEC1DCoZU5b7rek6Lxc2BnBNMz9KcTfmmvQNMdg3QMqzTxxGqRbdsfb1NeSEbb` |
| 14 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2TQFngo1Qtg1VbhssVRsseXkUSTs7A5u5FtUHyCP565KL3KvWy3AruiF2HPbrWjdpPaCGiDVDh8F8RMoLCBNrD4x` |
| 15 | A piece of the proof is written | 125 | 3,821 | -5,000 | `33rFPN9bdL4Lh9GLqaz4rinHVXjHMYujTHEEscfPws48WtxqHrjBWHzhD4r19qk5zf7KifbumdJ7NcCj3WLQTsiF` |
| 16 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4yXZ9n9mE9jjFDUAQ3pZyTVmYPZ3vQvAUh2meULVNTVVN6K5aAscqfqK93fcNEVXctvDb2oeMGTqnV6ziAEGhP9C` |
| 17 | A piece of the proof is written | 125 | 3,821 | -5,000 | `29tKabvy2syMPbnVBvnL4hj2rxjJyqyG81shYBuNfizXLy4wvtTxaq6u25RDT9aY1SGiCS9XU5KGQeigUGt2s6V1` |
| 18 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4Tr6cdTVDRgvTnGNau8Acp591sW3JB8zeTpJQqFC5jXUq9V9R9kQjnbxRN98HchzchnNeDwkFr9DZbc4QgtpDfWn` |
| 19 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3UXnZCm2oVM2Pff6gZ2UTMZzAjWYQtffz1kPsssyLAmdUQw7xZZDjeu5vNGXmhqrTg46ELDcVbjfo11qK37AsH1d` |
| 20 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3tT52A2vQP3qCwRMTU9BAvnJ7BoZuLC1FofWGbknUePPyh7cJ95Zoc3jntLFDo3atPdpGg3rN9y6v6tWczEiraB3` |
| 21 | A piece of the proof is written | 125 | 3,821 | -5,000 | `44dutZrhWeEG8c2kCWc7EgjLbktoJr7XFqnH2PadDX6kcEMM8v6y4HnYMuGHiSzxkjMdmc6k6gwjb9E38kPtimKm` |
| 22 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4u9dAZuwmzZSoYDxXYr4XwYHppQrHyb2jKvSv5yfwJwzVkU4hQsUshDaYscWv6AqZWMzvSkxdysoEA5ZBCJTZmNT` |
| 23 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3PccdBvqRhpYdFz4RVeNBuC4UeVMSYUs7rrkFVJkXPQHm8B8bguNNapzNtycwEh4NwT5UwE83m7dqCCevok46NYu` |
| 24 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2hJw8AdCTyxyS5DA9a3GAzjiRLZrZrsdf6PFrumKsPD6oGZhhU4BvNY5eDBKAeanKEFwRijpZvRoPx6SDyUsh7E` |
| 25 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4QDQJj8JEmes5TWbBiYGpDAHkuM3NK413DNw7XgtW49CUoSvFfpbr5AyxSCb8otQ3osy2rAMDPTkFjRBqm3Xhrtu` |
| 26 | A piece of the proof is written | 125 | 3,821 | -5,000 | `VgLpxF3x4NdVW2pV119W6HrBLHxkoeUNdSvzrUX8FnG2hdGGnmHY5wjbajDVmd479kDD5GrLEHQmDPL45FaFzLw` |
| 27 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3pmSAyFhqEtwjWmL2DYVf2Mjxugtpg2W4cx1pzwGLzwckVCYDA2BWwXxYfi3wCzjV1sxWsr2c8CkjoCnUkzmArcm` |
| 28 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2azt7mqdBj5sffKzSxZTyED3QcknWXqWjHuCU4ErPqGeKMbNc6h6xvV4smFKJN5MXPotmrGiGd8F1r8y6roLMvfp` |
| 29 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2qQxkcG8Xp2kNGfqUJx5fj72iT1tpaN3Jx9kP3XUH8ebGshaLaM5YptmBSn7rGMrB2QsaLaMtHRSFxobDxam1jqa` |
| 30 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4EsrHgqeQFuPhZW1hwW2w7wZRZAU5DbZT53RR1kHLxoWTa4K9Uz87zfAVAjrCDYPwdyrbn7JVfP14pBX57jUETNd` |
| 31 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2vfeLrnKmdYtRsCmaLrV4ciSVLQob7LeU69GBaxLjxYPhjE39VN2TTSMAtvmUWi27JczQDQhowxwJaZJk2H5xiCq` |
| 32 | A piece of the proof is written | 125 | 3,821 | -5,000 | `56n2UuB5iqfrsGtqynj8hT9Wd9NQEkzRSCmo2b1JS6TANp6Y4uLXHXkJxcztpXCGhLZPJ226RwEjKjSNwzorBf5b` |
| 33 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5xGizZ6MXXUTvnFVFEDit1GnL1ebdtdFPH8GHKkYtwWzxfSynxxVV6WbF9ghLfU5WPWjVBUv4MsJ1qeqnXcA93qv` |
| 34 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2Ps146JcnjMrePL3ftF3wc4Hy9cWuWd8Nc4oSsv3Qjwzg1wPztYuPyeUszTdYj8geAB5q4fATGjPD61tPFFKJbYm` |
| 35 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2NW9Vrv3325fo18mv3D1DdoKuN2oJAJas5Bk4ybzLuzBZtGgMjU8kEZiv83sn8V5XWnmcpfSmh1yjowMVJQwEbhm` |
| 36 | A piece of the proof is written | 125 | 3,821 | -5,000 | `xRvn5EtkFpbHcHcptKJf92F7wzdSWBLt86a81646TPiyuWfNEgjkcSW5b9sUervbBxa69GJpDdY7X3BuMxNyM8k` |
| 37 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2LkyeQ1doACppbcTeNd2x36QTytfaeNBhfDHRazFXdCYVBwhzdsmm1EFwd7BRbj8LXZE1y17hgETKt1PA9KEQXov` |
| 38 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4TvBWtnfVvKvtugHnAPNNQSyjXwbpaHLw3zqYBC16mCbmk6Xgb6398mSGKVM5BuUHQfdrZSp9WEsU7ZSxmgtxsnd` |
| 39 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4aaX6KL3Wc5Ewcx4ChL7LidZMLnfzMNiRX25QGrSm2dCZyJM5vYMKGmXo5V3NJEDRvKDhiqpi3arpdRmFvQNFGbJ` |
| 40 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3hSexCVKEdYPo2L6NdpkAX88ehkezAPApsjdrW4YXnnJUY9rycJH7qiCgGHvQ4XrQgpNd3vuh9rvWwFHpzSM8eYF` |
| 41 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4ybXCxTh4upYNfGfSdqu8fB1JgkcVN9ZC5aJxgfAhmDMFz6MBp7VGCvuboJvU9f28oLur3sFq1YVm4GHHy49hzLQ` |
| 42 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5dV6jbs4f2C6owUbrWQzE4F9AAiPy6GVAtCdQL2jpQePyGHSxrNwE8YGGqLHzsPUvweNy5ohrkvNLTMhEEZvLJt9` |
| 43 | A piece of the proof is written | 125 | 3,821 | -5,000 | `dxrqAUmFWtnUAEKVivMBeBpK9sNe7d3imqWCUgZBMZAaPG42X51bTACxVYTi6FL9pn6vp8bo2cjZkmDq3AiRWM3` |
| 44 | A piece of the proof is written | 125 | 3,821 | -5,000 | `53Q1pCq7sF7kEF3Ran7KMXRrJ1ar6YAN7f2MWyydMmnWWuewECgsXzvoGZUZDEGt424UgTcq6eoAHSvyN7b7o63D` |
| 45 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5nVVghVDBTTD5N4SQBBtWGYeriUAmFD74JL84JLP3afXrSWfuEb822xLgisApMvpRBm16K3RiMNuFxTCFQNbKYys` |
| 46 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4VcTnBnnZfpbHnwxKQbmX65ug63Qc6MEwbUaHdfiSutzrZXQ317VnR2bfxY4dG5z9crDxyDjDhBG7LFgeuLcNv4D` |
| 47 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4MMyV18DTBuyPHjtmvqRgJUJrdhUACVcmKTydb14Knx8bT1NSo1kKnCBRk2KPxaXkvLbQvbT2syXSFm7P6AKrEaD` |
| 48 | A piece of the proof is written | 125 | 3,821 | -5,000 | `4P3Tmm977e2uudSeMVznRS4h32XKgFGcsxuoCLCpp9nSrWKW26KvX6aMne1MW5uhx1La491h2KocWCVTsz2uyTBy` |
| 49 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3XRqdUhxa1BpQ7ZedDPMeJ2oACs39qKTLgoyMmBvTVpSLpj3bC5esFkTB8ACiipLWgDGUFFujrAnrMsmc1tJ2Y1H` |
| 50 | A piece of the proof is written | 125 | 3,821 | -5,000 | `31hHfUr6HvtAPpM2kvxRzaRWvuUvgD4GFyFq8tHaVEEz2FcoS16spocYny3gsRJyg3HkFMF73MeVDWtmpPvZxNLE` |
| 51 | A piece of the proof is written | 125 | 3,821 | -5,000 | `C1UBkTNvTEVDHSBs7xjftnLn2mazc7XysUzQxJ6YceYfpPMdUMLdiKj7pqyNuiBgrghfZEsCEzqqhYhJWLPsHzE` |
| 52 | A piece of the proof is written | 125 | 3,821 | -5,000 | `53fpLniLk8KTQ3UMXUaL5Yo4zMtiudVVpXfjdxcjzBeHekSRo3QukjKQ8U6n4BERyvXVaVLP8r2bLTgzZx4yNNHE` |
| 53 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2ovX4so7zjX8qkRe7iUFPNXBbv5dLBwfUP5sCQPwkY7DDZuRPtB3iNRDQ2RXJNAChNLEPd6RiiQ2gtEPFwaAShHs` |
| 54 | A piece of the proof is written | 125 | 3,821 | -5,000 | `5wjJHaTzkEkwrw7mn1AbwMHuedUnmZtXMANWpAiBiTBYoGUS3E2sfNvbxbzBbRkdFBiRwRha4qdYFQaEDqd8jQB3` |
| 55 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3UQtdg7MEitpKWBFQSdmA9JiR53Pa9VzJTSbuTkE5XDcM2y7xpGtntxhjwLtrfgtrR78gjePGm4sXTzPm7yrP7Am` |
| 56 | A piece of the proof is written | 125 | 3,821 | -5,000 | `SBqUQ2N1Tn6qrikScsXqXYsUJd1PW9UZmcXaEULsAjxuYfa8kLvGocSzjRdxCkHtcqPh8hocX2a7LSaPcJhnzAJ` |
| 57 | A piece of the proof is written | 125 | 3,821 | -5,000 | `T4FQucRcWDqtTRAj2N3cyXrk7Kz96ue3awve4hy1cwZv8hauBFF6ysNFMYHoFXPHK7S96iLsY25bUiEmByQLKCY` |
| 58 | A piece of the proof is written | 125 | 3,821 | -5,000 | `2UtrLedCY9FrA3j9i6taEfwHtToBVt6QbonuGq8BgTfSr9DgPfRxYuYvm2dFsnueB4kTbQrpMx5V2h2gJye7QgNw` |
| 59 | A piece of the proof is written | 121 | 1,838 | -5,000 | `VG3rnMq4FYgJPr2etY3TB6ZmZ8wD9dz2bhRSw7MjvFa1NRoW1T5JuLL8Kk1XphkcFLGwb1Dwip2pTb8R5UuhtRA` |
| 60 | A piece of the proof is written | 125 | 3,821 | -5,000 | `3UMBVcmk1RJwFnGpkyoYovPmMnPeWSRxsfC1iHM1sHtfw53HuRf9gBP9VtJqaM2aAT7o4juGYfJJGY1NaA3fFdQw` |
| 61 | First call of the verifier | 1,142,065 | 560 | -97,825,480 | `uTPLHat3MJ3krdr6a6yGtPVfAcsCRvw8GhUGRp7ea7hx3VeHBZhSbEiTDsA3qNYg8mEBDiUb8PyBaQJxpEBDU2i` |
| 62 | Second call of the verifier, which writes the receipt | 1,309,089 | 276 | -5,000 | `2w4HebyMs4ofFvTsPR2egJzgrbFDNxM8xUwTqTzRKXgfneYEs2NngTvJDiDZh2nYjrv3wSYFhEVQrCS2sFMWf7R6` |
| 63 | The proof's account is closed | 1,102 | 245 | 1,051,600,720 | `3xLy8Yo8Cf2SxbYk7zNfa8P8ii7APNkboGWGsruo9AwsBr19FJQRrBy4uEfVwDehVqcaWTdER8iaEWVuGjaSAEjK` |
| 64 | The vault settles the batch | 3,956 | 345 | -2,402,760 | `2Pnw86u3rDJnSiwVRDrYW6dfek9QwobbcPgLh1LiAqMi5W9k26DUnmmeLdSHDgBzuxPidErr4DW9tUHTHbp8gPRR` |
| 65 | The receipt is closed | 348 | 245 | 97,815,480 | `41AZKzvT3C8V7otCZPjvfYwdDksDtD1Vyka4cKMetbLeix1jv5Kc92ajNUgHTkgLDwoSGCPKC4yWVGyTBbkjhq14` |
| 66 | The exit is claimed | 4,202 | 823 | -5,000 | `2th8P8rSBvZN7WAjVUJQP6XWv3EANwwAJWFKZm6Vd3gMHGARFnTMC7YodZCrgk2cDjnjBC82PBh1kgGWMBePHRd5` |

</details>

### Beside the vault that checks the proof itself

| Settling one batch | By the last proof, this run | On the public Devnet vault, 23 December 2026 |
|---|---:|---:|
| Compute units | 2,464,505 | 59.1 million |
| Transactions | 64 | 134 |
| Fees, in lamports | 320,000 | 691,600 |
| Chain | LiteSVM, one batch | Devnet, median of 158 batches |
| Vault | `vault_node.so`, written in Lean | `solana_squared_sbf.so`, written in Rust |

That is 24 times fewer units. The two batches are not the same one, and the two vaults do not offer the same: a custody vault has [public accounts without private notes](../guide/architecture.md#two-kinds-of-vault).

**Rent comes on top.** This chain asked 5,080 lamports for a byte. The prover put down 1,051,605,720 for the proof's account and 97,820,480 for the receipt, and had both back within the same settlement. 2,397,760 stayed in the batch's exit record. At the 2,575 lamports a byte that Devnet asked on 23 December the three would be 533,048,175, 49,584,200 and 1,215,400 (*estimate*).

**Making the proof took 61.5 seconds** on a shared machine of 48 cores, after 1.2 seconds for the batch's own proof. The receipt was closed 64 seconds after the committee had certified the batch.

### What ran

| | |
|---|---|
| Sources | `1d0465462`, with the changes that landed as `27e8f00b03` and `388312b59d` |
| `vault_node.so`, 56,432 bytes | SHA-256 `590081e84aca27c9bce5589190e778cd9aa76a69ef2b641f50e38ef28c3753c9` |
| `last_proof.so`, 320,880 bytes | SHA-256 `1b15ce2746879655a19bd4931b974d3e16da8648ad865f3b0b854cab826cd36e` |
| Circuit | `36fb7e3bebbfccc8cf62f3f0ab1d1534d65af7a390299854249edba97b892819`, 2¹⁸ rows |
| Custody book | `ce488fad51b0a95ebbb982dd57597da692c68ad462b12c8090c234f9cb0da429f681fb4f3c1dbda1bee5eecfbe636e2c` |
| Proof with its statement | 206,817 bytes |

The totals here were added up again from the chain's own `getTransaction` answers. In each transaction, what the accounts lost together is the fee.

The test that made the run is [`live_multiprocess_custody_batch_settles_with_last_proof`](../../panzk/crates/solana-squared-node/tests/custody_live_batch.rs) (`388312b59d`).

## What the theorem says

The vault is `vault_node.so` and the verifier is `last_proof.so`. Lean writes both. The theorem that covers the whole path is
[`settled_ledger_from_calls`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalRecordedLedger.lean).
Its plain-table specialization `settled_ledger_from_calls_of_extraction` keeps the same alternatives and the same post-cursor.
The theorem starts from the verifier's recorded calls and the vault's accepted `OP_SETTLE`. Under [the premises below](#what-it-still-assumes) it gives:

* **The proof is of this settlement.** The binary proof under the receipt is one that its verifier accepts. Its statement names the custody book, begins at entry 0 and ends in `Ok`. Its root before and root after are the vault's, before and after this transaction ([`SettledRun`](../../solana-lift/lean/SolanaLift/Whole/VaultReceipt.lean)).
* **The custody book ran.** A run of that book has exactly the 32 words of the receipt as its statement (`SettledBy`).
* **The ledger moved by its own rules.** A list of the kernel's actions leads from the ledger under the old root to one under the new root ([`SettledActions`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledLedger.lean)). For each asset, supply changes by what was deposited less what left. No transaction already done is done again. An account under a verification key changes only by its key, a consented upgrade or a deposit.
* **The exits are those of the actions**: their tree, their number and their lamport total are the ones in the receipt.
* **The queue moved exactly as far.** The vault's new cursor is the new ledger's inbox index.
* **The committee was checked by the proof.** If the receipt names a committee, the book checked its approval of these words (`CustodyEffects.approved`). If it names none, the batch replays the queue's deposits in order, or has at least 2⁶⁴ actions (`CustodyEffects.forced`). No premise says that a header was certified. Which published header the approved data digest belongs to is a separate question, and [open](settled-batch.md#what-the-custody-book-proves-about-the-queue).

About the vault alone, [`settle_once`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledBatch.lean) needs no proof system. In any history that satisfies `CleanAssumes`, an accepted settlement took a receipt whose verifier, circuit and vault hash to the vault's pin, replaced the receipt's old root by its new one, and moved the exits' lamports out of the reserve without paying any.

### Or one of these happened

The conclusion is a disjunction. The other cases are events in this very batch:

| Lean | The event | What bounds it |
|---|---|---|
| `collisionAt` | Two rows were authenticated at one place of an opening's tree | SHA-256. No probability is stated |
| `Check.Unlucky` | The last proof's coins fell in one of fifteen cases | Each is counted over drawn coins |
| `RecordedOpening.Hit` | A coin of the last proof's opening fell in a bad set | At most 2⁻¹²⁸ of the coins of each phase (`RecordedOpening.bounded`) |
| `Site.OpeningSmall`, `Site.BatchSmall` | The binary proof's coins let a false claim through | Counted over drawn coins, the opening at 2⁻¹²⁰ |
| `Broken` | Two blocks that the ledger hashed collide, or one hashes to zero | TurboSHAKE. No probability is stated |
| `PrefixConflict` | Another list of deposits has the same inbox chain | Keccak-256. No probability is stated |

The counts are over coins that are drawn. The programs read their coins off a hash, and no theorem on this path carries the counts over to that.

[`RomFiatShamir.HashChainProtocol.rom_fiat_shamir_sound`](../../solana-lift/lean/SolanaLift/LastProof/RomFiatShamir.lean) treats a claim fixed before the random function is drawn. In a chain with one 256-bit draw per phase, an adaptive prover making `q` calls reaches a bad coin on at most `(q + R) ε + (q + R)(q + R + 1)/2²⁵⁷` of the finite oracle tables. The domain covers the prover’s calls and all frames. Here `R` counts phases and `ε` bounds the share of bad digests in each phase. Counting the 40-bit limbs modulo `p` gives `2⁻¹²⁷` for the field phases. For a false fixed claim, `lastproof_whir_rom_bound` uses `ε = 2⁻¹²⁷` under the paper premise `DktLineMca` and the one-digest query assumption `DigestCoinOk`. The verifier makes several calls per query phase and reads the opening claim from the same hash.

[`ProgramRom.plans_grind_bound`](../../solana-lift/lean/SolanaLift/LastProof/ProgramRom.lean) lets the prover pick its input after querying the same oracle that the verifier uses. It bounds the fraction of finite oracle tables for which both `ok` and `facts` hold at the end of the value interpreter, there is no tree collision, and no close table satisfies the resulting claim. The bound uses only the first nonce. It is `q/2^grind + q(q + 1)/2^257`, with `q` the prover's budget plus the transcript calls through that nonce. The domain must cover those requests. The oracle has a default value outside it. This bound loses force once `q ≥ 2^grind`.

Each query phase makes `2 + ⌈t/8⌉` transcript calls. For independent answers and a bad set fixed in advance, [the query count](../../solana-lift/lean/SolanaLift/LastProof/QuerySampling.lean) gives a fraction at most `2⁻¹²⁸`. The adaptive argument still needs to establish when those answers are fresh and when the commitments determine the bad set. The stronger bound for the fixed claim above does not follow for the program.

## What it still assumes

[What Solana² assumes](what-solana-squared-assumes.md) explains the names in capitals. This table has the premises of this theorem, each under the name that it falls under. For the two table extractions the table also gives the sufficient conditions used by the plain specialization.

| Premise | It says | Name |
|---|---|---|
| `CleanAssumes.happened`, with `Ran.Fair` for each run | The transactions ran as `Svm` specifies: clock, rent, heap, account tables, return data | [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime) |
| `Ran.Fair.vas` | Accounts lie in one copied buffer. Solana lays them out apart today, and [`instructions_today_are_the_older_ones`](../../solana-lift/lean/SolanaLift/Layout/Transaction.lean) carries a run over under conditions of its own | [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime) |
| `Ran.Fair.signs` | Nobody signs for the address of a vault or a record | [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime) |
| `Ran.Fair.tokens`, `Ran.Fair.tokenSteady` | SPL Token and Token-2022 change no owner and no length, and answer the same call in the same way | [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime) |
| `Ran.Fair.file`, `CleanAssumes.emitted`, `CleanAssumes.program_` | The program's account holds the file that Lean writes | [`DEPLOYMENT`](what-solana-squared-assumes.md#deployment) |
| `CleanAssumes.instructions`, `Ran.Words.made` | Addresses derived by hashing do not collide | [`HASH-COLLISION`](what-solana-squared-assumes.md#hash-collision) |
| `RecordedOpening.runs`, `RecordedOpening.load` | The calls that left the receipt ran the emitted verifier, on the recorded input | [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime), [`DEPLOYMENT`](what-solana-squared-assumes.md#deployment) |
| `ReceiptAt` | The vault read the 448 bytes that the verifier wrote | [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime) |
| `RecordedOpening.sound`, by `OpeningRbr.DktLineMca` | [`OpeningRbr.multiPlan_openingSound_of_lineMca`](../../solana-lift/lean/SolanaLift/LastProof/OpeningRbr.lean) proves round-by-round soundness over the sextic extension for each `MultiPlan`. [`settled_ledger_from_calls_of_lineMca`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalLineMca.lean) uses that theorem. The remaining premise bounds the exceptional challenges on a line of interleaved Reed-Solomon words (ePrint 2026/2056, Theorem 5.12 and Corollary 7.7 (4.4 and 6.6 in the November 2 version)). Lean checks the integer thresholds and compares the exact count with the fold budget at every round of every listed plan (`plans_dkt_count_le`). The paper's looser closed form has degree `K - 1` in its denominator where the fold budget uses dimension `K`. | [`PROXIMITY-BOUNDS`](what-solana-squared-assumes.md#proximity-bounds) |
| `binding`, `cells` (fields of `MultiEvidence`) | The table that the opening is close to is the one the statement is about, and has the circuit's fixed cells. The plain specialization constructs these cells and uses `FirstWord.Near` for binding | [`PROOF-EXTRACTION`](what-solana-squared-assumes.md#proof-extraction) |
| `CustodyOpening.Site.ListEvidence`, or the premises of `CustodyOpening.Site.listEvidence_of_cover` | Each member must have honest sum-check data for this claim. [The custody row theorem](../../dsig-v2/lean-proximity/DsigProximityBridge.lean) proves the proximity clause for the canopy checker with no collision exception, given a consistent tower, nonzero scales, a fixed word and the fiber and member correspondence. The [first path](../../dsig-v2/lean/Dsig/Spine/BinPcsQueryRange.lean) checks each query index. It remains to relate every checked fiber to one adaptive tree per final-coefficient strategy on the verifier domain and supply at most 76 honest members covering the close polynomials' folds on each length-14 list of coin pairs | [`PROXIMITY-BOUNDS`](what-solana-squared-assumes.md#proximity-bounds), [`PROOF-EXTRACTION`](what-solana-squared-assumes.md#proof-extraction) |
| `CustodyExtraction.Reads`, or the premises of `CustodyExtraction.reads_of_runs` | Where a listed table's claims are true, it decodes to a trace that satisfies the custody book's gates, wiring, hashes and links. The plain specialization uses `Layout.valid` and `Layout.ProofExtraction` | [`PROOF-EXTRACTION`](what-solana-squared-assumes.md#proof-extraction) |
| The coins of both proofs | Challenges read off a hash are as good as drawn ones | [`FIAT-SHAMIR`](what-solana-squared-assumes.md#fiat-shamir) |

### How the plain specialization gets the two tables

**The last proof.** [`FirstWord.cells`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalRecordedLedger.lean) fills the ten fixed columns from `Cap.fixedEntry`. Let `N = 2^(p.n − 6)`, the dimension of a column. `FirstWord.Near` requires that at most `N` places in the first oracle disagree with the resulting codeword. For every supported multiproof plan, `Opening.Close` gives more than `2N` agreements with the oracle. At least `N` distinct evaluation points remain in common. `FirstWord.binding` recovers the coefficients there and then all the cells, including trailing zeros. The recorded calls alone give no distance bound.

**The binary proof.** [`CustodyExtraction.Plain.Layout.reads`](../../solana-lift/lean/SolanaLift/Whole/CustodyEvidence.lean) packs the tiled Boolean table and proves that the same bits answer the closing exports. It reads the entry and lane zero at their computed offsets. `Layout.valid` checks the geometry, wiring and public pins. The layout determines which clear programs to check. The ledger and the decoded traces share one set of compression queries.

The remaining `Layout.ProofExtraction` premise concerns every listed candidate matching those exports when the programs accept. Its multiplication and Keccak records must pass replay. For each wiring, AND-row and link program a strategy must accept on a fraction of challenge tapes greater than `Layout.bound / |bin192|`. The run bounds then give wiring, row satisfaction and links. Neither a single acceptance nor `ListEvidence` supplies that premise. Without extraction [`settled_ledger`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledLedger.lean) retains `Check.Groundless`, an accepted binary proof of no run.

The rest are facts about one batch, which whoever has its data can check: that the starting ledger is well formed and under the vault's old root (`Good`, `StateIn`, `RootIn`), that its queue has the deposits in the vault's records and those records are chained as the vault says (`Clean.Inbox.Chained`, `Clean.Inbox.BoundaryRecord`), that its book is configured as the vault was (`BookCfg`), and that the circuit is the custody room (`CustodyRoom`, `CustodyOpening.Installed`).

`Ran.Fair.careful`, `MultiExecution.known`, and `OracleView.View.agrees` are all proved theorems rather than assumed fields: [`Ran.Fair.careful`](../../solana-lift/lean/SolanaLift/Ran/History.lean) derives careful invocation from the course and `Ran.Fair.tokens`, [`MultiExecution.known`](../../solana-lift/lean/SolanaLift/Whole/MultiProof.lean) proves defined reads from the recorded calls, and [`RecordedWeightMain`](../../solana-lift/lean/SolanaLift/Whole/RecordedWeightMain.lean) proves that every emitted weight update matches the reference schedule (`Weight.weight_actual_eq_expected_listed`), eliminating `RecordedOpening.ArithmeticFault` (`RecordedOpening.no_arithmetic_fault`) and proving [`OracleView.View.agrees`](../../solana-lift/lean/SolanaLift/LastProof/OracleView.lean).

### Checked for this page

* **The theorems build on the programs that ran.** On 27 December 2026 Lean checked `settled_ledger_from_calls`, `settled_ledger`, `settled_batch` and `settle_once` on the sources that these programs were emitted from, with a repair of one proof that landed as `53ee1237eb`. `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for each, and nothing else.
* **The circuit is the custody room's.** The emitter refuses a circuit whose programs, header or public words are not those of `CustodyRoom`. What it leaves is whether the programs pin the book: all eight words of `custodyBookWords` are pinned in the recorded room, whose circuit is `36fb7e3bebbfccc8cf62f3f0ab1d1534d65af7a390299854249edba97b892819`. With one word of the book changed, the same test fails.
* **Still unchecked for this batch** are `binding`, `cells`, `ListEvidence` and `Reads`. The sufficient conditions `FirstWord.Near`, `Layout.valid` and `Layout.ProofExtraction` have not been verified on its data. Equivalence of LiteSVM and `Svm` also remains open.
