# A one-note Pool5 exit in the Exit2 grid

16 December 2026 · local settlement experiment

**The ordinary ETH note fits.** Its real input needs 468 Keccak rounds.
A constrained zero-value second input adds 12 rounds when its commitment
can be recomputed publicly. All 480 rounds fit the same padded Boolean
dimensions used by [Exit2](p3-exit.md). This gives us a concrete circuit
to try before changing the note, passkey or tree.

The [executable differential](../../dreggference/scripts/pool5_exit_gap.py)
checks a synthetic full payout against the original gate plan and the
specialization. It generates and replays the smaller ordinary wiring
tape. **No new proof, vault acceptance or gas measurement** follows from
these tests. The second input below is a proposed canonical dummy. The
existing wallet need not generate that same dummy.

## What the two deployed experiments actually mean

| Rule | Ordinary S03 ETH | Isolated Exit2 |
|---|---|---|
| Scope | Keccak of DRGPOOL5/EVM/SCOPE/v1, big-endian chain ID, vault and pool ID | Keccak of EXIT/EVM, little-endian local chain ID and vault |
| Owner | TurboSHAKE256 of DRGOWN/v1, public-key digest and guardian policy root. The digest is TurboSHAKE256 of DRGPOOL5/PK/v1 and spend key | Keccak of EXIT/OWN and key |
| Standard note | DRGPN5K, asset, big-endian u128 amount, owner, zero application tag, 24-byte salt. Two Keccak rate blocks | EXIT/CMT, asset, little-endian u128 amount, owner, 32-byte salt. One block |
| Depth-16 quaternary parent | DRGQN5K followed by 128 ordered child bytes | Just the 128 ordered bytes |
| Real burn | TurboSHAKE256 of DRGNF5 followed by byte 1, spend key, commitment, zero-extended little-endian index and scope | Keccak of EXIT/NUL, scope, key, commitment and zero-extended little-endian index |
| Effects | Two distinct nonzero burns. Cash-out maps three canonical empty commitments to absent vault slots. Vault debits liability and pays the bound destination | One burn and a separate payout in a different vault |

See the [wire](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs),
[key derivation](../../dreggference/crates/dreggference-wire/src/pool5.rs),
[ordinary router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean),
[Exit2 circuit](../../dreggference/scripts/p3_exit.rs) and
[ExitVault](../../dreggference/lean/Dreggference/Evm/ExitVault.lean).
An isolated Exit2 proof cannot consume an ordinary S03 note. Matching the
tree arity and witness size alone changes none of those rules.

## Specialize the ordinary statement

Take one positive standard ETH note and withdraw its entire amount.
Continue deriving its owner with the private spending key and policy
root. Feed the payout directly into the note commitment. Use that
commitment in both the real nullifier and path. The path's two selection
masks per level also form the 32-bit leaf index. All three output
preimages are fixed to the canonical empty note. A receiver can check
the three public commitments using one native Keccak hash. The memo
hash must equal Keccak of empty bytes. No change, fee note or second
funded input is supported by this specialization.

For this experiment the second input has zero amount, index, key,
guardian policy and application tag. Its salt is the first 24 bytes
of the real nullifier. The dummy owner is thus a fixed 32-byte constant
and its commitment is computable from public data by the receiver.
The circuit still verifies the second TurboSHAKE nullifier from that
commitment, the zero key, index and pool scope. An actual receiver must
derive the commitment itself. Never accept a free commitment parameter
from the prover.

The dummy has no value and the ordinary relation skips membership for it.
A deterministic public dummy reveals the single-input shape. Its marker
is predictable once the real burn is visible, so there is **no liveness
claim** for this choice. Keep the regular private-dummy path available,
including the ability to regenerate a spend with a different dummy while
the funded input remains valid. Do not ship this profile without
evaluating contention, disclosure and release policy. Avoid overloading
the ordinary S03 verifier key with a different proof relation.

| Work | S03 general | Exit2 isolated | Candidate |
|---|---:|---:|---:|
| Full Keccak permutations in circuit | 42 | 19 | 18 |
| 12-round TurboSHAKE permutations | 6 | 0 | 4 |
| Rounds | 1,080 | 456 | 480 |
| Padded gate words | 65,536 | 16,384 | 16,384 |
| Witness bits with two XOR shares | 2²³ | 2²¹ | 2²¹ proposed |
| Ordinary wiring products | Separate S03 compiler | 562 | 718 |

The reduction is **600 rounds** from the general relation. Both smaller
layouts reserve 15,360 gate words for 480 transitions at stride 32.
The candidate occupies 12,753 witness words and leaves the Exit2 mask
range of 260 words at offset 15,872 untouched. Fitting these masks is
only an address check. It supplies no privacy guarantee or rank result.

## How the smaller verifier works

Keep the 16 path columns and group the two consecutive commitment
permutations in columns 0 and 1 of the adjacent four-column rectangle.
The other two columns each contain two consecutive 12-round calls.
The first half computes key and owner. The second computes the two
nullifiers. All four columns are active at every round.

Compared with [P3ExitRegular](../../dreggference/lean/Dreggference/Evm/P3ExitRegular.lean)
the small rectangle now uses a full two-bit column equality. Round 23
still goes to row 31. At round 11 redirect columns 2 and 3 to row 30
instead of row 12. For these columns replace the first twelve round
constants with the last twelve. The script checks the factored
same-state, successor and round-constant expressions against all
480 transitions at two seeded Poly192 points.

The 135-byte path preimage packs the seven-byte tag and first child
in one word. Constrain the tag, the final padding byte 0x81 and eight
zero capacity lanes. Recover each child word by shifting one input
lane right 56 and the next left 8, then XOR. Keep level temporaries
in two six-word gaps between Keccak states. Each level uses 26 of
32 ordinary slots. With 150 slots for the six other input states and
12 digest equalities the ordinary schedule occupies 674 slots.

The compiler combines the [Exit2 factorization](../../dreggference/scripts/p3_exit_ordinary.py)
with [S03 shifts](../../dreggference/scripts/row_word_opt.py). The best
of 30 tested split pairs by product count was 5 and 6. It emits 6,400
bytes, 1,589 instructions and 718 field products. The 26 public
projections are derived quantities, including shifted amount and scope
lanes and the recomputed dummy commitment. They are **not** a complete
statement. The tape replay matches the raw constant and variable
incidences at both sampled field points.

## Cost and next test

In the [ordinary four-wallet rehearsal](pool5-next.json), the third
recipient exited independently for 11,056,104 gas. The separate
[Exit2 difference-fold runs](p3-exit.json) cost 7,815,676 and
7,807,428. These leave just **184,324 to 192,572 gas** to reach 8M.
Even the smaller reference includes 1,025,445 gas for ordinary wiring.
The candidate adds 156 ordinary products, extra public projections,
another burn and different router effects. Sharing opening dimensions
cannot establish the final price. Measure the arithmetic and route
before promising 8M.

1. Reproduce this small relation in Rust and register a new profile.
   Bind the entire regular 352-byte statement including the destination
   in the transcript. The ordinary gate tape does not bind the destination
   by itself. Pin the new program, constants, ordering and both wiring maps.
2. Compile the regular correction and 26 projections through Lean EvmDsl.
   Check the sumchecks, the salted opening and disclosure controls.
   Preserve the existing full-payout translation, compact delivery,
   liability check, historical-root check and both live nullifier writes
   in the same ordinary vault. Use the same real burn for either route.
3. Fund one ordinary note, then submit both routes on separate snapshots.
   Each must credit the same destination, leave the same remaining
   liability and consume the same real nullifier. Verify single
   consumption in either order and cold history recovery. Count proof
   generation, retries, bytes, gas and recovery independently.

## Reproduce

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/pool5_exit_gap.py
```

Five synthetic traces cover positions zero, 17, the maximum index and
two patterns spanning all child positions. Values include one wei, a
value above 64 bits and the u128 maximum. Sibling data are synthetic.
They do not imply a funded vault or billions of inserted leaves.
Each trace passes the [original S03 plan](../../dreggference/scripts/p3_native_trace.py)
and the candidate. The projected compact event bytes agree. Each case
also checks changes to root, policy, salt, key, value, index, scope and
second burn. The experiment shares Keccak constants and witness helpers
between the two layouts. This is a differential test, not a formal
equivalence theorem.
