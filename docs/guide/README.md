# Solana² documentation

Solana² is a validity rollup on Solana, built so that rollups can settle inside rollups. [Ledgers inside ledgers](ledgers.md) says how that works and how to run one. A vault program on Solana holds the funds and one state root. Batches of actions run off Solana, and the vault takes the state after a batch on a proof that it checks, or on the signatures of a quorum, as the vault was opened.

[Using Solana²](user-manual.md) is for whoever has money here or thinks about it. The other pages are for people who run a part of a network, write programs against one, or want to know what is proved. To use the public Devnet network you need a browser: [solsqrd.dregg.pro](https://solsqrd.dregg.pro/). The same text is in the web app at `#/docs`.

## Start here

| You want to | Read |
|---|---|
| Use it: hold SOL, trade, earn, and leave, with little or a lot | [Using Solana² (for traders, whales and participants)](user-manual.md) |
| Know what is proved and what you still trust | [Architecture and trust](architecture.md) |
| Know who sees what | [Privacy, path by path](privacy.md) |
| Run split-key note discovery | [Private note sync](private-note-sync.md) |
| Run a whole network on one machine, for an hour or to stay | [A local network](localnet.md) |
| Start a network with its page and do what a visitor does | [A walk through the demo](demo-walk.md) |
| Send a letter that pays two wallets | [A relay and a split](relay-split.md) |
| Try one over several machines, break it and take it away again | [A rehearsal over several machines](rehearsal.md) |
| Run one for other people | [A public network](operating.md) |
| Produce blocks or vote | [Producers and committee](consensus.md) |
| Prove batches | [Provers](provers.md) |
| Run a ledger of your own inside a network | [Ledgers inside ledgers](ledgers.md) |
| Keep a network's data yourself, and leave it without its operator | [Follow a network from outside](following.md) |
| Watch a network, and get it back after a fault | [Monitoring and recovery](monitoring.md) |
| Put it on several machines, so that any one can be lost with its disk | [A network on several machines](multi-host-ha.md) |
| Know what to do when something fails, step by step | [Operator's runbook](runbook.md) |
| Know which keys there are, where each belongs and how to move or lose one | [Keys](key-handling.md) |
| Change a binary, a committee, a circuit or a program | [Upgrades](upgrades.md) |
| Judge whether it is fit to hold value | [Mainnet evaluation](mainnet-evaluation.md) |
| Read or call Solana² from a Solana program | [Solana programs](solana-programs.md) |
| Sell ETH for SOL here without a bridge | [Orders from Ethereum](ethereum-orders.md) |
| Replace a verifier by a proof | [Replaceable verifiers](replaceable-verifiers.md) |
| Prove a private run of a Rust program | [Private RISC-V programs](private-programs.md) |
| Admit people by a credential | [Credentials](credentials.md) |
| Trade from a program | [Trade from a program](trading.md) |
| Hedge, lend or forecast with no liquidation and no oracle | [Markets of claims](markets.md) |
| Look up a request or an action | [HTTP and wire reference](http-api.md) |

## How to read a claim

Each page says which of these a statement is:

* **Proved** names a Lean theorem. It holds for every input that meets its premises, and says nothing of code that it is not about.
* **Tested** names a test or a run. It holds for what was run.
* **Runs on Devnet** means the public test network does it today.
* **Not built** means what it says.

The [protocol specification](../../panzk/docs/SOLANA_SQUARED.md) has the full table of theorems and the Rust that follows each. The [operator's record of the Devnet network](../notes/solana-squared-devnet.md) has its measurements. The [Manual](../manual/dregg-manual.pdf) explains the constructions.

Nobody outside has audited any of this. The Devnet network's SOL has no value.
