# Private RISC-V programs

Write a program in Rust, run it on private input, and prove what it wrote. A receiver learns the output and that this program made it, and nothing else about the input.

The programs are compiled to RV64IM, with compressed instructions if you like. `rvlift` lifts the machine code to a circuit in Lean, proved against a model of the instruction set that is tied to the official Sail specification.

For a branching guest with a public input prefix, an agent keeper or an account that joins two proofs, see [Bound programs and agent receipts](bound-programs.md).

## Write one

A guest is a `no_std` binary with one function. `rvlift/guests/src/bin/` has a dozen.

```rust
#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;

fn run() -> usize {
    let mut secret = [0u64; 4];
    if read(&mut secret) != 4 { return 1; }      // private input, in words
    let sum = secret.iter().fold(0u64, |a, w| a.wrapping_add(*w));
    write(&sum.to_le_bytes());                    // public output
    0                                             // the exit code: 0 or there is no proof
}
entry!(run);
```

| Call | `a7` | |
|---|---|---|
| `read` | 63 | Fill a buffer from the private input |
| `write` | 64 | Public output |
| `exit` | 93 | The return value of `run` |
| `marker` | 0x100 | Marks a region to measure |

**One path for every input.** The circuit is made for one path through the program. An input whose run branches another way is refused by `rv-wit`. There are two ways to choose by a secret:

* **Branch, and plan with `--forks`.** `rv-arx whole <ELF> plan --input sample.bin --forks 24` takes a forward branch whose two ways meet again within 24 steps with both of its arms, and selects registers and stores where they meet. One key then serves every input. It costs what the same choice by arithmetic costs, because the circuit computes both arms either way. `gen_art_ship.rs` is written so.
* **Choose by arithmetic**, as constant-time code does. `gen_art_bloom.rs` is an example with secret rules. The compiler may make a branch of such arithmetic. A mask that goes through `core::hint::black_box` stays one (`mask` in `rvlift/guests/src/art.rs`), and `rv-run` shows that all inputs take the same number of instructions.

An arm may compute, load what the plan can forward or knows, and store at addresses the plan knows. An arm with a division, a load or store at a secret address, a `write` or a call is not taken so: the branch stays on the sample's path, and `rv-arx` says which and why. Loops need a fixed length in any case.

## What you need

* Lean 4.37.1, by `elan`, for `rvlift/lean`.
* Rust 1.99.1, by `rustup` from `rust-toolchain.toml`.
* For the target `riscv64im-succinct-zkvm-elf`, the rustc 1.93.0 of [Succinct's fork](https://github.com/succinctlabs/rust/releases/tag/succinct-1.93.0-64bit). `scripts/riscv-rustc` downloads it the first time (390 MB), compares its hash, and prints where it is. Another version writes another ELF, and so another key: do not take the one that `sp1up` installs, which is the newest.

## Build and run it

```sh
cd rvlift/guests
RUSTC=$(../../scripts/riscv-rustc) cargo build --release \
  --target riscv64im-succinct-zkvm-elf --bins

cd ../lean
lake build rv-run rv-arx rv-recv rv-key rv-wit
.lake/build/bin/rv-run ../guests/target/riscv64im-succinct-zkvm-elf/release/<guest> input.bin
```

`rv-run` runs the machine of the specification and prints the ELF's hash, the count of instructions, how it stopped, and the output. For compressed instructions set `RUSTFLAGS="-C target-feature=+c"` and a target directory of its own.

## From program to proof

```sh
ELF=../guests/target/riscv64im-succinct-zkvm-elf/release/<guest>
B=.lake/build/bin

$B/rv-arx whole $ELF plan --input sample.bin     # once a program: the plan of the path
$B/rv-key $ELF plan key                          # once a program: the key
$B/rv-wit $ELF plan input.bin wit                # each input: the witness
```

| Step | Writes | Who keeps it |
|---|---|---|
| `rv-arx` | `plan.txt` and the lifted segments. The input only shows the path; no byte of it is written | the prover |
| `rv-key` | `guest.slcl`, the key, and `guest.slrn`, how the prover fills it | the receiver registers the digest of `guest.slcl` |
| `rv-wit` | `free.bin`, private, and `output.bin`, public | the prover |

`rv-recv <ELF> <plan> <out>` makes the expansion from the ELF and the plan alone. Use it to check a plan that somebody gave you.

Then prove, and check, with one small program:

```sh
cargo build --release -p dsig-slab --bin rv-proof
P=target/release/rv-proof                        # from the root of the repository

$P key   key/guest.slcl                          # the digest that a receiver registers
$P prove key wit --for "order 17"                # writes wit/guest.proof
$P check key/guest.slcl <digest> wit/output.bin wit/guest.proof --for "order 17"
```

The proof hides the input. `--for` says what it is for, and a proof made for one text is refused for another, so nobody can hand yours in twice. `--bits` is `standard128` unless you say `everyday80` or `common128`; both sides say the same. `check` ends with 0 only where the proof is good, and says whether the receivers that ran are the ones compiled from Lean.

A program of your own does the same with `dsig_slab::slab_circuit`: `LoadedSlabCircuit`, `prove_slab_circuit`, `verify_slab_circuit_compiled` (or `verify_slab_circuit`, whose receivers are written in Rust, tested equal, and take a third of the time). `dsig-v2/crates/dsig-slab/src/bin/rv-proof.rs` is all of it.

## What the receiver knows

It has the digest of the key, the output and the proof. It needs neither the ELF, the plan nor the input. `RvLift.Arx.registered_received` says what follows: on some private input the program halts with code 0 having written that output. `RvLift.Arx.hiding_received` is the same for a proof that hides, with the check of the hidden values spelled out: what it still assumes is what a proof that hides nothing assumes, that the operations written in Rust do what their clauses say, and that two of the verifier's random draws did not hit one of a few bad values.

It does not follow that the program is the one whose source you read. Build the guest yourself, derive the key, and compare digests. Or build only the ELF and check the key that somebody gives you, with its plan and `guest.cert`: `$B/rv-key check $ELF plan key` searches for nothing, and `verifyKeyCert_halts` says what a key that passes means. Nobody has made a proof of that check yet, so a receiver who does neither trusts whoever published the key's digest.

## A picture from a secret seed

`gen_art_show` draws 128 x 128 pixels from a secret seed and secret settings and writes the picture, 2,688 bytes: 32 colours, and one quarter of the picture as five planes of bits. The rest is that quarter mirrored. So the statement of a proof is the picture itself, with no hash in it: on some seed and settings this program halts having written exactly these pixels. The proof's only free words are the seed and the settings.

## An example that uses it

A collection of generative art whose process stays the artist's (`PanZk`'s ledger account `solana_squared::collection`):

* **Mint.** Three programs draw: `gen_art_agate` folds a smooth random landscape into contour lines, `gen_art_bloom` grows four cells by two rules, and `gen_art_weave` lets noise wind itself into spirals. Each takes a secret seed and two settings, a palette and a detail, and writes five digests: the picture, the process, the traits, the picture under a content key, and that key. Which program it was is public. The process's digest goes into a tree that takes a key once, so one seed with its settings is one piece of a program.
* **Move.** The sender proves knowledge of the current holder's spend key. The same proof shows that the new envelope encrypts the committed content key and traits for the recipient using ML-KEM-1024. Compare the public SHA3-256 digest with the digest of the address you gave the sender. Reusing an address makes those handovers linkable. The former holder can keep a copy of the content key.
* **Trait.** `gen_art_trait` shows that one trait is between two bounds, which may be equal, for whoever asked, and nothing else of the piece.
* At mint, open the first envelope and check its contents against the piece's record. The delivery proof applies to later handovers.

In the web app's *Studio*, the directory account commits to the collection state. The proof that settles on Solana checks the registered word circuit for each drawing or handover and the Studio transition. Anybody can also check a mint's proof on the piece's page.

To deploy your own collection, follow `creator_mint_closes` in `panzk/crates/panzk-ledger/src/solana_squared/step/closing/custom_collection.rs`. Use the Rust API to register one to 64 distinct RV64 drawings, deploy a bound program account and submit a proven public mint. Keep the public book and program registrations so other people can verify the account commitment. This API supports public mints only. The creator must establish which ELF each registered circuit implements.

The app proves a mint in the browser too. A run is 477,023 instructions for an Agate, 853,073 for a Bloom and 838,815 for a Weave, and a proof at 80 bits is 420 to 470 KB. On an M2 Max, busy with other work, one took 1.9 to 3.2 s in Chromium and WebKit, and 2.6 s in Firefox. The page says how long yours took.

The studio of a network has 512 places, for as long as the network lives, and a mint costs nothing.
