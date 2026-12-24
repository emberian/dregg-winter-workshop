# Dovetail openings on the EVM

`Dreggference.Evm.OuterLabDovetailVerifier` is the front of a Lean-authored verifier of
`dsig_lattice_pcs::dovetail_lift` proofs on the EVM transcript (`KeccakChannel`, FastBool cores
expanded with `KECCAK256`). It runs every check of the Rust verifier up to and including the
`OuterLab71` row-evaluation check. The `OuterLab71` tail is not in it: the row duals, `u_v`, the
row-fold challenges, the round-0 JL projection, the aggregated lane and the LaBRADOR rounds. So a
proof altered there is accepted: `dovetailFront(bytes)` measures a cost and verifies no opening.

Measured on Foundry (persvati, 2026-12-22) on the honest fixtures of `evm_dovetail_fixtures`
(`OuterLabDovetailEvmBench.test_dovetail_gas`). `exec` is the gas of the `CALL`. `calldata` is
16/4 per byte and `floor` is the EIP-7623 40/10. `total` is `21,000 + max(calldata + exec, floor)`.

| log N | tx data B | calldata | floor | exec (front) | total (front) | runtime B |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 40,996 | 632,608 | 1,581,520 | 12,593,370 | 13,246,978 | 22,208 |
| 18 | 51,908 | 808,220 | 2,020,550 | 14,485,959 | 15,315,179 | 22,449 |
| 20 | 62,500 | 978,100 | 2,445,250 | 18,299,720 | 19,298,820 | 22,687 |
| 22 | 72,804 | 1,144,284 | 2,860,710 | 24,743,933 | 25,909,217 | 22,925 |

Gas of each part (`test_stage_gas`):

| log N | lift + parity | channel, ξ powers, nibble tables | C'(ξ), header | FastBool absorbs, λ | sumcheck | `weight_at` | FastBool `eval_weight_at` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 200,804 | 221,260 | 115,587 | 351,927 | 122,525 | 841,070 | 10,719,021 |
| 22 | 200,804 | 221,260 | 115,614 | 352,133 | 165,963 | 1,930,602 | 21,638,315 |

The tail's work, as counted by the fixture example (`dovetail_tail_work.tsv`):

| log N | Ajtai/B/B_v ring terms | JL coefficients | JL entries (256 rows) |
|---:|---:|---:|---:|
| 16 | 3,196 | 40,040 | 10,250,240 |
| 18 | 8,261 | 114,030 | 29,191,680 |
| 20 | 17,757 | 252,840 | 64,727,040 |
| 22 | 32,618 | 437,080 | 111,892,480 |

FastBool's cores have 167,872 entries at log N 16 and 555,216 at log N 22. The round-0 JL matrix
the tail combines has 61 to 200 times as many. At the 4-row byte-table read the FastBool loop pays,
18 instructions per four entries, that is about 138M gas at log N 16 and 1.5G at log N 22, before
the ring-matrix terms. With the matrices precomputed as code, those terms cost at least 144
multiply-adds each: 9M gas at log N 16 and 94M at log N 22. On this design an EVM receipt of a
complete opening is one to two orders of magnitude above Plonky3's (8,478,304 ExitP and 11,104,117
S03, `dreggference/crates/dreggference-p3/osaka.json`) and above WHIR's openings (2,616,214 at
n16 and 4,047,723 at n20, `docs/notes/whir-terminal-price.md`). The LaBRADOR verifier is linear in
its round-0 witness, and the JL combine is the term that would have to leave the EVM.
