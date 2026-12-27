# A network on several machines

With all nodes on one machine, a machine that is lost with its disk can take the last second or two of batches with it, and then nobody gets their money out. On several machines, placed as below, any one of them can be lost for good and every batch that was certified can still be made again.

`scripts/stage-multi-host-devnet.sh` checks the placement, writes the units and sends them. Making the network, its programs and its vault is [the staging script's](operating.md), and the machines are yours to rent: nothing here makes or ends one.

## The rule

**No place has a third of the stake or more.** A place is whatever fails together: a machine, or all machines with one power supply, one disk array or one landlord.

* A batch is certified when members with more than two thirds of the stake have signed it. Without a place that has less than a third, the others are still more than two thirds, so batches go on.
* Each member writes [its rows of a batch](coded-escape.md#storage-and-retrieval) to its disk, and waits until the disk has them, before it signs. If the disk refuses, it does not sign. So of whoever signed any certified batch, members with more than a third of the stake are left, and their rows make the batch again.

With stakes of 30, 25, 20, 15 and 10 that takes four machines for the seats at the least. Three places can never do: one of them has a third.

A seat is a producer and the member of the same number. They belong on one machine: with the producer here and the member there, the loss of either costs the seat.

## What goes where

```toml
[[hosts]]
ssh_host = "ssq-a"                  # as ssh knows it
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"    # each node has a directory of its own in it
addr = "10.77.0.1"                  # where the other machines reach it, on a private network
operator = "us"                     # who has the machine
site = "home"                       # what is lost together; without it the machine is by itself
gpu = true
runs = ["seat-0", "prover-0"]
```

`runs` has `seat-<i>`, `prover-<i>`, `light-client`, `watchtower`, `relay-first` and `relay-second`. `public_addr` is where wallets reach a relay, if that is not `addr`. `scripts/stage-multi-host-devnet.sh example > hosts.toml` writes a complete six-machine example.

What is refused, all of it at once:

* a place with a third of the stake, or with all the provers;
* a node that no machine runs, or that two run. Two with one key contradict each other, and that costs the stake;
* relays that have one operator or one place, or that of the light client. Whoever has two of the three sees who asks what. If you have nobody else to run them, make the network with `--relays 0`: two relays of your own hide nothing;
* an address that the other machines cannot reach.

## Setting it up

```sh
M=scripts/stage-multi-host-devnet.sh
$M example > hosts.toml
$M --hosts hosts.toml check --bin /opt/solana-squared/bin/solana-squared
scripts/stage-helius-devnet.sh ... network                       # then program, and bootstrap; not `up`
$M --hosts hosts.toml --net-dir net-<rev> prepare --bin /opt/solana-squared/bin/solana-squared
$M --net-dir net-<rev> disks
$M --net-dir net-<rev> rollout                                   # says what it would do
$M --net-dir net-<rev> --execute-stage rollout
$M --net-dir net-<rev> status
$M --net-dir net-<rev> rows
```

* Join the machines by a private network first (WireGuard, say): the nodes send their common token as it is.
* Give the network at least two provers (`--provers 2` at `network`).
* If the machines are another system than yours, `--send` names the program for them.
* **`disks`** looks at what each node's directory is on. It refuses `tmpfs` and container layers, ZFS with `sync=disabled` and file systems without write barriers: there a signature is given for rows that a power cut takes back. It cannot see a disk or a hypervisor that lies about what it has written. Ask whoever sells it.
* **`rows`** asks each seat for its rows of the newest batch and counts the stake of those that have them. Run it after the rollout and after every change of a machine.
* The front, the faucet and the explorer are not placed by this. Run the front beside the light client, and name the producers under `others` in its file: it asks them while the light client is away.
* Watch from a machine that has no seat: `solana-squared watch`.

After the rollout delete the members' seeds from `net-<rev>/keys`, as `rollout.sh` says.

## When a machine is lost

`check` and `prepare` print this for your own machines. For the example:

| Lost | Stake left | What stops | What may not fail before it is back |
|---|---|---|---|
| `ssq-a`, seat 0 and a prover | 70% | nothing | any other seat's machine |
| `ssq-b`, seat 1 and the light client | 75% | the page | any other seat's machine |
| `ssq-c`, seat 2 and a prover | 80% | nothing | any other seat's machine |
| `ssq-d`, seats 3 and 4 and the watchtower | 75% | nobody watches for broken promises | any other seat's machine |
| a relay | 100% | hiding who asks | nothing |

1. **It comes back with its disk.** Start it. Its nodes read their logs and catch up.
2. **Its disk is gone.** Do not start its seats again, from a backup either. A member that comes back with its key and an old log, or none, can sign twice, and that costs the stake. The network goes on without them.
3. **Nobody can be added to the network**, so from now on it has no machine to spare: if another seat's machine fails, batches stop until it is back. If its disk is lost too, the last batches may be. So wind the network down, or start the next one, while the rest runs.
4. Provers, the light client, the watchtower and the relays may start anywhere: change `runs` in `hosts.toml`, `prepare`, and `rollout` with their names. All other nodes have to be told a light client's or watchtower's new address, so roll those out to every machine. A prover's key came from `net-<rev>/keys`. Keep that somewhere safe that is none of these machines.

**Two places lost at once** are more than this is for: the network stands still, and batches of the last moments may be gone where only the lost ones had signed enough of them. What Solana has settled stays settled.
