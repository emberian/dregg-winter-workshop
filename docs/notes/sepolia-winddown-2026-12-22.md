# The Ethereum Sepolia demo wound down, 2026-12-22

Nothing was left to withdraw. The payment vault and the inference escrow each held **0 wei**, at the
latest and at the finalized block, before anything else was touched. No shielded note in that vault has
value behind it, so the prover that could spend one (`dreggference-p3`) could be removed.

| Contract (chain 11155111) | Address | Balance |
|---|---|---:|
| Payment vault, profile `DWWP3S03` | `0x8461d91c0f17cfb7945646b4a911ad92f7bfef40` | 0 |
| Inference escrow | `0xddaae4ac5fc18a6710cd44b6b15d6eb23de051af` | 0 |
| S03 verifier router | `0xba7a2b51f7d4ab932fa1822690d0767524007d93` | — |
| Voucher kernel | `0x2ef0380d6d8610ba8dca1ce5b120559400999815` | — |

**The contracts are still on chain.** Do not send ETH to the vault: the prover for its key is gone from
this tree (last present at `818992368`), so a deposit could not be withdrawn without restoring it.

The inference worker's two leases were collected on 2026-12-16
(`0x3d5cda18334c1dd1f5df5d55dfe5a3aec9d308c831091b64f4171c661e48e383`,
`0x97d0767296134eb691f709cff38b72cb5e54224ba2a365e7d07ec3aa7598e139`). Its fee balance went back to the
wallet that had funded it:

| From | To | ETH | Transaction |
|---|---|---:|---|
| `0x45ea5c3f5c9962d4c6e7798bc7765e491d43e24e` | `0xCFfa81F7541bB9C92eeA5074bbb858bbC0fc5500` | 0.020096345147995340 | `0xff8d9ebea7dfd2ee9c2088eaf327ed4926eb3bb0002b82a4a2889fef7f052071` |

The owner's two test wallets were not otherwise touched. `fi-demo.dregg.pro` answers `410 Gone`. The
operator and model-status services behind it are stopped and disabled, and their keys are kept.

## Four older Devnet programs, closed

`2wdZX…`, `Dn9oF…`, `CRAoV…` and `9heTw…` were closed later the same day by their upgrade authority. 7.283778900 SOL went to the
treasury `B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY`; the transactions are in `devnet-reclaim-2026-12-22.md`.
