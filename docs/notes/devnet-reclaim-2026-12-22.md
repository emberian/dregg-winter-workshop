# The Pool5 Devnet deployment closed, 2026-12-22

Treasury `B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY`: 10.424729900 SOL before, **52.434770688
SOL** after, on Devnet (genesis `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`). The keys stay on hbox
in `/tank/dreggfi/devnet/keys` (0600).

| Closed | SOL | Transaction |
|---|---:|---|
| Spend key `CFE7…szEFT` | 6.696622 | `5fJXWSZzmAVpNj9h7WsLUk8bPzbtGEgWXV1pzQ4EsFjufqhZagvcxVHg8inK8hwRn12pYra79ET2jz2iwprpdB8S` |
| Fill key `HEKy…MtNNq` | 4.392347 | `3TyK3KNs8B9hJzDefoqgDAso7ZjA3TGXN8PCKPM5iVifKf6UX9VRmKksgprn35BiC7FwJEALkf5QFgLNvcKGRMmB` |
| PayWord key `2RZF…1AdE9` | 7.236461 | `3gX91WxmfEqpcv3t3EuH33GMwTMVDDSHmeJgA3SM1Z3DKoBxDKd9c5ZQjjc4ujnidAWeo7v9vUCaYrq3h8tq9LLs` |
| JoinSplit key `7apw…NXUj2` | 7.264580 | `2RNQeeaxGqP7qWqskE3444F2hTNoR8stjQoXSnh6LKY7pX1ZtjWHzoPoPVwdGdUYQUR5LVqgFnjWUGiBYmhg2L6a` |
| Fill key `8JSY…Hm47X` of the earlier verifier | 4.392347 | `3ymSCHhTxV28iSKgu49o7DrXnNsURMmr6feuQ5yrDdsgxoXV7287iPXwZeLigyvb9CUwZYsCcC2rdV6ZZi6zhkX2` |
| Swap pool liquidity, then the wSOL account `7ZHc…uDkA6` | 4.692333 | `44mPnGeedr7gy8EqGvotWsDtEXQzAKEcuozxgaL8zmSuPj7f6BuRRrAWDwVoodzhoRpknG7AxDnkCdkSAcTz1uar`, `5ZLvnTBNe4abSSzMKKihrub2HVhWd7oengsTnZg6rSNBwyiZH3guYroTn3mvATbTFMz4hgQp9KKRm3MmUK2AEaPj` |
| Four empty token accounts | 0.003018 | `5VhVj3gF4Gbpa4puC11Ea5SNyxM5m58RoVrgN7XEQgneGLBny7DtRub2T2meDEncohs5Lm7jPCFq4T1zXviyCLrr`, `5hqm9S9kTrBzdf3Q1iMn94KfACCNVthjoN1yJPhMu4YxumD5cAfPpv7rJ7ZL3a2sNo9GAVgBGbS9bk8BXUEhUhbT`, `4UaWzwx8vJ4Mst7gCT7K8V73j7KGd7jLLZuhEfcPm4j5HEGe55Dg9xUwFrkxi4KqNxiHQo9JWFqkJkB8cuXxAaB4`, `3Vy1LExN76Co6sTnGSZTJYXefbcdaveRbEG8RxrSr4FySgxgBBjykVzHHhPX3z3xzPykParR5YGRLLPKB5Kv5sHw` |
| A finalized spine tip's bond and rent | 0.101416 | `yWfCaR9XveAKvBBFR1qEKFhW4kjc8i25M17cCvk7DE1WbWWFcBP3CFRSNeiBRyt6tuGqwCC2Nzmp7JYxuqtYSzQ` |
| Core `4wrN…BRW4a`'s program data | 1.981898 | `ziURJ9iDAP31pijwL1VjpEgCn83r7jvJQAa767Uu44UkYQ9d5vNDLY9LPiohbhM3N2US9krFEAiETwYdUg2vbWt` |
| Verifier `BjY7…TZ1PS`'s program data | 5.246565 | `63nfSU3pqx1ZLiwmJRibUnJNUcqYpbbZ1io7LbjFgZ5MWwSLo5UsRPmESSJXR7vx9z59VPmd71K7psJf8JsQEr8K` |
| Lookup table `3cuC…xMyd` | 0.002534 | deactivated `zHocTaPxTTChrPKVEzTk2GCr7QwMAZ9tDkxVPXAqo6iP3nh3D8iwKCpt389RXb56MeTy4NrefqYbW3JZvVKjNRo`, closed `2F9PZUH4NAUGznKwCoLTneQ4Bp1dX1mgHZcHH2CwfBPn46z7FrwLW5xnwEkM4Np6u9K6FsZRyUdbpsZbJ4PzrSKu` |

The keys had to go before their verifier: a closed program can close nothing it owns.

Not returned:

* The owner's deployer key `4zrxtw5c…` still holds the earlier verifier `2wdZX…` (5.019 SOL) and court
  `CRAo…` (0.148). Nothing depends on either now:
  `solana -ud -k <deployer key> program close <ID> --bypass-warning`.
* 0.48 SOL is stranded for good in accounts of the closed core, which had no instruction to return it:
  0.17 of rent and unspent balance in 29 accounts, 0.31 of wSOL deposits in two pool vaults.
* Token accounts with test USDC and DREGG balances were left open (0.003 SOL of rent).
