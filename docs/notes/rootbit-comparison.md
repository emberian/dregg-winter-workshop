# Rootbit 4.0 beside our Lean-emitted sBPF

Rootbit (`SrMessiSOL/rootbit`, `rootbit-tools`) compiles a small language to sBPF v3 and publishes a finance suite of 14 operations. This note says what
it can express, what its verifier establishes, and how it, Rust and `SolanaLift/Asm` compare on the same inputs. Measured on 2026-12-23 in LiteSVM 0.18.1,
the version its own harness pins. Units are of the whole instruction, entry checks included. All 23,730 cases gave the expected result with every program that was run on them.

## What it is

**The language** has fixed layouts of `u8`, `u64`, `u128` and `pubkey`, checked arithmetic, `if`, inline functions, and loops that are unrolled. Its compiler
refuses, in its own words:

| Wanted | Answer |
|---|---|
| A loop with a bound known at run time | `while`: `'=' is not in list`; `for i in 0..n`: `unexpected done` |
| More than 64 rounds, or elements | `loop count must be 1..64`, `array length must be 1..64` |
| A table in read-only data | `unsupported binary expression`; the ELF writer has one segment, of code |
| Shifts | `malformed expression` (division by a power of two does) |
| A 32-bit field, or bytes of any length | `expected field type u8, u64 or pubkey` |
| SHA-256, Keccak or BLAKE3 | `unknown function`; SHA-256 is used inside PDA derivation alone |
| A PDA with a number among its seeds | `PDA seed must be a string or pubkey` |
| Anything after a CPI | `invoke must be the final operation on a path` |
| Moving lamports by hand | `field assignment requires a writable, program-owned data field` |
| Accounts walked by index, or 33 of them | `array index out of bounds`, `at most 32 accounts` |

**`--finance40` compiles one program.** It is a chain of passes over the instructions of `finance.root`, several of them addressed by instruction number and
guarded by the SHA-256 of the ELF they expect. With one constant of that source changed it stops: `finance-opt requires the validated v3.6 finance layout`.
What it emits is good hand-scheduled sBPF. It says nothing of what the compiler does with another program.

## The finance suite

1,000 accepted inputs an operation, drawn as the project draws them, from a fresh seed; 1,722 boundary cases besides.

| Program | Mean units | Bytes |
|---|---|---|
| Rootbit `--finance40 claim40` | **106.75** (they publish 106.96) | **5,992** |
| Rootbit `--range-opt` | 139.78 | 8,392 |
| Rootbit, general compiler | 231.92 | 10,304 |
| Their Rust port, bare entry | 768.02 | 16,216 |
| Their Rust port, Pinocchio | 804.74 | 16,440 |

The Rust port widens every ratio to `u128` and divides with the compiler's generic routine. That accounts for much of the factor of seven.

Three of the operations in Lean, against the same three through each compiler, and against the 14-operation program:

| Units, mean | Lean | Rootbit, general | Rust | Rootbit `finance40` |
|---|---|---|---|---|
| Vesting | **48.34** | 69.99 | 97.91 | 50.69 |
| Vault coverage | 51 | 67 | 60 | **50** |
| Block admission | 52.40 | 71.85 | 63.56 | 52.40 |
| Bytes of the three | **1,056** | 1,224 | 1,984 | (5,992 for 14) |

The last column dispatches among 14 operations and Lean's among 3, so read it as a tie. The one unit on vault coverage is `mov r0, 1` at the entry: our
code has one exit, and Rootbit's has a second for refusals.

## Programs of ours

What Rootbit reaches of the last proof and the vault is arithmetic on a few words. The field of `SolanaLift/LastProof` is `F_p[X]/(X^6 - 31)`,
`p = 15 * 2^27 + 1`; the round over `2^61 - 1` is there for comparison.

| | Lean | Rust | Rootbit |
|---|---|---|---|
| Product in `F_p[X]/(X^6 - 31)`, inputs checked | **175**; 1,520 B | 238; 2,432 B | 327; 2,752 B |
| Sum-check round of degree 3 over `2^61 - 1`, by limbs | **106**; 976 B | 114; 1,488 B | 192; 1,840 B |
| The same with 128-bit words | | 248; 1,928 B | 2,720 (mean); 7,120 B |
| Vault's accounts: exit, deposit, taking in, giving back | **33**, 39, **39**, **44**; 688 B | 41, 44, 41, 46; 1,240 B | 40, **38**, 43, 47; 976 B |

Outside the program it is tuned for, Rootbit is dearer than plain Rust on field arithmetic. Its listing shows why: a bound is loaded again for each check, values
go through the stack, and an unsigned word is asked whether it is below zero.

It cannot express the rest: of the vault, the deposit's record (a PDA whose seeds have a number), hashing, the claims' paths, settlement and escapes; of the last
proof, the tree checks, the transcript and the loops over rows. Neither can it express products of `GF(2^192)` as we make them, from 401,376 bytes of tables.

## What is proved

| | About | Trusts |
|---|---|---|
| Rootbit `verify` | Contracts on the intermediate form, on accepting paths, at most 64 of them | Z3, the parser and lowering, its own model |
| Rootbit `verify --equivalence` | The linked instructions against that form, for a narrow class of programs | The same, and a well-formed entry without aliased records |
| Rootbit `translation40` | Of the 5,992-byte program: three operations by their paths and the split of fees; the arithmetic helpers by their hashes | The same, and its account of the helpers |
| Lean, the three kernels below | Every input: what is accepted, the words written, a bound on units, down to the bytes of the file as they are read back | Lean's kernel, trjitt's model of the machine, the layout of the input |
| `SolanaLift/Vault` | The deployed program does what its statements mean (`vault_accepted`, `vault_taken`) | The same, and a stated account of the runtime's functions |
| `SolanaLift/Asm/Tower` | The product in `GF(2^192)` | As the kernels |
| **`SolanaLift/LastProof`** | **Nothing yet of the program.** Its field routines, verifier and plans hold no theorem about the emitted code. What is proved is that a proof which passes the *stated* check is sound | |

Rootbit's checker is real: it proved two invariants of the vault's accounts and that the ELF agrees with its form. On the sum-check round it proved the output's bound, but
`--equivalence` was inconclusive there and on the field product. It does not model the loader, aliased accounts, error codes or re-entrancy, and its documents say so.

In Lean the three finance operations, the sum-check round and the vault's accounts have theorems for every input, from the standard axioms. The product in
`F_p[X]/(X^6 - 31)` was tested on 2,000 cases and is not proved. The proof of the accounts showed what taking a batch in relies on: nothing is given back before the vault is
frozen, or a batch could take in what went back.

## What was worth taking

* **Short constants.** Rootbit writes a constant of 32 bits as a `mov` of 8 bytes. Ours were `lddw`, 16 bytes, everywhere, and were loaded before every operation
  and comparison. `Vault/Stm.lean` now makes them immediates, with `Stm.does`, `accepted` and `taken` proved of the new code. The vault's program went from 371,936 to
  **325,864 bytes**, and 147 transactions of its tests from 3,216,085 to **3,163,080 units**, none dearer.
* **A shared exit for refusals.** Done in the kernels above: a check is one jump of 8 bytes. In the vault a refusal was an access where nothing is, and a
  refusal that ran 247 instructions was charged the transaction's whole limit, 200,000 units. It is a return now, with a number that says which check it was
  (`Stm.refusal`), and is charged for what ran.
* **A branch with two sides.** `Code` had `unless` and no `else`, so the vault's entry compares its opcode with every handler's in turn. `ite` was added for these kernels, with its
  case of `Exec.run`; it is a prototype and not in this tree.

Two things not to take. There is no magic-number division to find: on this machine a division is one unit, so Rootbit divides by constants with `/`, and so should we
(`chooseUdiv64Magic` is for trjitt's native back ends). And dropping entry checks that the runtime repeats would save units by changing what is checked.

Next in size, not done: 6,463 loads in the vault's program first make a constant address. A base register for the heap would save a unit and 16 bytes at each that is near it.
