# Build it yourself, and compare

`scripts/clean-build.sh <commit> <empty directory>` needs Linux on x86-64 with a C compiler, Python 3.11, Git, rsync, curl and GNU coreutils and findutils. It makes an empty home directory and takes nothing else from the machine. It gets Rust, Lean and the SBF tools as [the guide](../guide/localnet.md#what-you-need) says, clones this repository from GitHub, builds the two Rust programs, emits every circuit and book that the node needs and `trampoline.so` (115 jobs), builds the node, and writes the SHA-256 of each file into `<directory>/out`. It ends with 1 if any step failed. The script is younger than the commit in [Scope](README.md): take it from the commit that this page is in, and give it the other.

| File in `out` | What it has |
|---|---|
| `sbf.sha256` | `solana_squared_sbf.so`, `dsig_solana_sbf.so` |
| `artifacts.sha256` | every emitted file, `trampoline.so` among them |
| `node.sha256` | `solana-squared`, the node and all commands |
| `steps.log`, `machine.txt` | what was done, when, on what |

**Not shown yet: that two machines make the same bytes.** The first run on an empty home began on 27 December 2026 at 06:42 UTC on a rented Debian 13 server, at the commit in Scope. Its digests, and how they compare with those of the build that a network is made from, belong here.

## A network against the source

1. **The programs.** `solana-squared vault --manifest network.toml` names each one and who may replace it. `solana program dump <address> file.so`, cut to the length of yours: the account has empty room behind the program. Compare the two Rust programs with `sbf.sha256`, and `trampoline.so` with its line in `artifacts.sha256`, of the commit that the network says it runs.
2. **The circuits.** The vault has the name of the keys that it settles by in `V_EXECUTION`: `K(SSQKEYS1, instance, keys)`. `solana-squared doctor --manifest network.toml` proves a small batch in your build's room, and compares the key of that proof with the manifest's, and the manifest's with the vault's `V_EXECUTION`. It takes the manifest from you: check that its vault is the one that you mean.
3. **The page.** Nothing here compares what a server sends with a build of the source, and we have not tried whether two builds of the page are the same bytes.

What this does not show: that the Lean sources say what they should, that the compilers are honest, or that the program stays: whoever holds its upgrade authority can put another there a minute later.
