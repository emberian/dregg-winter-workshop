# Build it yourself, and compare

`scripts/clean-build.sh <commit> <empty directory>` needs Linux on x86-64 with a C compiler, Python 3.11, Git, rsync, curl and GNU coreutils and findutils. It makes an empty home directory and takes nothing else from the machine. It gets Rust, Lean and the SBF tools as [the guide](../guide/localnet.md#what-you-need) says, clones this repository from GitHub, builds the two Rust programs, emits every circuit and book that the node needs and `trampoline.so` (115 jobs), builds the node, and writes the SHA-256 of each file into `<directory>/out`. It ends with 1 if any step failed. The script is younger than the commit in [Scope](README.md): take it from the commit that this page is in, and give it the other.

| File in `out` | What it has |
|---|---|
| `sbf.sha256` | `solana_squared_sbf.so`, `dsig_solana_sbf.so` |
| `artifacts.sha256` | every emitted file, `trampoline.so` among them |
| `node.sha256` | `solana-squared`, the node and all commands |
| `steps.log`, `machine.txt` | what was done, when, on what |

## What came out, 27 December 2026

At the commit in Scope, on rented Debian 13 servers of one kind. The whole run took 2 hours 48 minutes on eight threads and 46 GB of disk.

| File | SHA-256 |
|---|---|
| `solana_squared_sbf.so` | `c9a6ab95ab7405f7f6211f15ab0eb59deb50b126f51503e57019575ea9bd6358` |
| `dsig_solana_sbf.so` | `53c8b46d30709a2fd94663b1be459131cee6f3371b4d840b9fa2e2280a957ede` |
| `trampoline.so` | `22b03e86808080e2068d9c053508e8a4efe71ca07aed4996c6c55bf6bced9601` |

* **The two Rust programs are the same bytes only when they are built by `scripts/build-programs.sh`.** Five builds by it were alike: two machines, two directories and homes on each, and once more from the whole of `clean-build.sh`. Built with `cargo build-sbf` where the checkout lies, one commit gave two programs in two directories, for Cargo hashes the absolute path of the libraries beside them. The script builds at `/mnt/repo`, whatever the directory. **A program from any other build can be compared with its source only by who knows the path that it was built at.** So a network has to say it: [the release `devnet-1`](#the-release-devnet-1) does here.
* **Emitted files**: of 1,240, 1,222 are the same bytes as in the build that networks are made from, 22 commits later and on another machine: `trampoline.so` and all seven of the room `venues` among them. The other 18 are of the closings, the root, a margin and a partition book, an export and `private_runtime.so`. We take the first ones for changes of those 22 commits and have not followed each. `private_runtime.so` is a Rust program built where the checkout lies; this network does not use it.
* **The node** was built once, so of its digest nothing is shown.

## The release devnet-1

Its bundle was built before `scripts/build-programs.sh`, with the checkout at `/w/dww` and `HOME=/root`, by Rust 1.99.1 and `cargo-build-sbf` 4.0.0 with platform tools 1.53. The commit is `dde947f87582d64dd56754d378d9e67a0047b755`, on the branch `release/devnet-1` of the public repository. A rebuild of it from GitHub gave these bytes. Two rebuilds of `53d7f4f185` on two other machines, which differs from it in the node alone, gave the same, and they are those of the bundle that was built from that commit:

| File | SHA-256 |
|---|---|
| `solana_squared_sbf.so` | `d595dfc6f2232f1672ecd754d025e6a5dced2a0ea13331a9dd1e271144f7e8bf` |
| `dsig_solana_sbf.so` | `2cc0460dd9b4fd0438f13fa969e28f936f013c90481de7e20be0a2bf65b49ced` |

```sh
# as root on Linux x86-64, with the tools above
git clone https://github.com/emberian/dregg-winter-workshop /w/dww && cd /w/dww
git checkout dde947f87582d64dd56754d378d9e67a0047b755
for c in solana-squared-sbf dsig-solana-sbf; do (cd dsig-v2/crates/$c && cargo build-sbf --arch v3 -- --locked); done
sha256sum dsig-v2/crates/{solana-squared-sbf,dsig-solana-sbf}/target/deploy/*.so
```

We have not tried it with another `HOME`. That these files are what is deployed is for step 1 below to show, once a network is up.

## A network against the source

1. **The programs.** `solana-squared vault --manifest network.toml` names each one and who may replace it. `solana program dump <address> file.so`, cut to the length of yours: the account has empty room behind the program. Compare the two Rust programs with `sbf.sha256`, and `trampoline.so` with its line in `artifacts.sha256`, of the commit that the network says it runs.
2. **The circuits.** The vault has the name of the keys that it settles by in `V_EXECUTION`: `K(SSQKEYS1, instance, keys)`. `solana-squared doctor --manifest network.toml` proves a small batch in your build's room, and compares the key of that proof with the manifest's, and the manifest's with the vault's `V_EXECUTION`. It takes the manifest from you: check that its vault is the one that you mean.
3. **The page.** Nothing here compares what a server sends with a build of the source, and we have not tried whether two builds of the page are the same bytes.

What this does not show: that the Lean sources say what they should, that the compilers are honest, or that the program stays: whoever holds its upgrade authority can put another there a minute later.
