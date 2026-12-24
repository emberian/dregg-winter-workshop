# EVM regions past a `JUMPI`

A frame of an Ethereum contract is proved as a chain of template instances (`Seg.SegChain`). Until now a
template ended at every `JUMP`, `JUMPI` and `JUMPDEST`. A Solidity compiler puts a `JUMPI` on every checked
addition, bounds check and `require`, so the 1,642 code frames of mainnet block 26651203 were 91,105 instances,
and each cut publishes the words it hands on.

A template now covers a region (`Seg.Extent`, `Sym.Span` in
[SegFork.lean](../../dreggference/lean/Dreggference/Evm/SegFork.lean)). A region goes on

* through a `JUMPDEST` and through a jump whose target it knows: a call of an internal function and its return;
* past a guard, a `JUMPI` whose other side only reverts. It takes the good side, and the condition is a
  condition of the template's circuit (`Span.take`, `take_sound`);
* over a fork, a `JUMPI` whose two sides meet again within 32 instructions. Both arms are lifted from the state
  before the branch, and where they meet each stack word that differs is selected by the condition
  (`Span.fork`, `fork_sound`);
* through a function dispatcher, on the side the run takes: one template per entry point (`Limits.sides`).

It ends at a jump to a word it does not know, at any other `JUMPI`, or after 256 steps.

## What is proved

`fork_sound` is against `Jaune.Frame.run`: a tree that describes the run from where the arms meet, behind the
fork's tree, describes the run from the `JUMPI`, whichever way the condition goes. The arms differ in length;
`Cont` speaks of the run and not of its steps, so nothing had to be said about slack. Forks nest.

* **Gas.** The arms' difference is a charge by the condition (`Tree.growR` with no range). Two charges are one
  because a halt out of gas shows no gas (`charge_charge`).
* **Memory.** `MLOAD` and `MSTORE` may stand in an arm. The arms run over one memory, one after the other, each
  under a mask. A store of the arm not taken writes back what is there (`byte_put_same`), and its access
  extends memory by a range of length zero.
* **Guards inside an arm** ask nothing when the arm is not taken.
* **Guards are checked by the circuit.** `specOf` reads a condition `obs i = e` as a definition, which the
  receiver would have to check. A region writes such a guard the other way round, and `planTree` refuses a
  template with a definition (`segPlan_defs`).

`segKey_sound`, `segKey_inst`, `chain_cont`, `chain_run` and `segStmt_sound` hold for every extent, so the choice
of regions ([SegSuper.lean](../../dreggference/lean/Dreggference/Evm/SegSuper.lean)) is not trusted. A run that
reverts at an absorbed guard is proved against the region up to that `JUMPI`.

## What it is worth on block 26651203

`emit-evm-tx --segs consensus/ethcap/mainnet/26651203 all --out <dir>` replays the block with Jaune, cuts every
frame, solves every witness and checks every hand-off. The columns add one rule at a time (`--basic`;
`--arm 0 --sides none`; `--sides none`; the default; `--sides all`).

| | basic blocks | + guards | + forks | + dispatchers (default) | the run's side at every `JUMPI` |
|---|---:|---:|---:|---:|---:|
| instances | 91,105 | 35,268 | 31,223 | 18,693 | 12,390 |
| of them with a template | 87,447 | 31,620 | 27,576 | 15,435 | 9,200 |
| distinct templates | 27,832 | 11,308 | 9,457 | 6,932 | 4,513 |
| public words of the instances | 1,107,100 | 796,756 | 763,820 | 652,432 | 567,080 |
| AND rows of the instances | 2,912,783 | 2,789,283 | 2,866,264 | 2,955,115 | 2,962,118 |
| committed words of the instances | 3,375,728 | 3,055,178 | 3,124,578 | 3,155,663 | 3,116,976 |
| AND rows of the distinct templates | 1,019,221 | 1,195,467 | 1,252,288 | 1,292,549 | 1,536,748 |
| frames that chain, every witness valid (of 1,642) | 212 | 220 | 220 | 559 | 591 |

The first column is the new emitter's `--basic`. The emitter before it gave 87,403 instances of 27,812 templates with
1,099,356 public words, 2,857,640 AND rows and 3,311,703 words: it passed over a block whose words are too large to
read as trees (a 512-bit `mulDiv`), and each node is now read once. By the totals that is 44 instances more. 36 of
41 sampled transactions are line for line the same in the two; the other five were not looked at one by one.

`evm-census` cuts the runs before any template is made: 60,499 regions by literal jumps alone, 31,480 with guards,
27,452 with forks, 15,394 with dispatchers. The table has more because a region without a template, or with a large
one, is cut shorter.

In every column all instances with a template meet `KeyHyp`, and all their hand-offs and memory links hold. 13
witnesses (14 in the last column) fail, as 13 did before: `EXP` by a word, `BLOCKHASH` and `BLOBHASH` have no circuit.

The satisfied instances with a row or word to prove, as batch members (`evm_block_members`, one member per template),
at the 80-bit profile, one thread on one isolated Zen 5 core at 4 GHz:

| | basic blocks | + guards | + forks | + dispatchers (default) | every side |
|---|---:|---:|---:|---:|---:|
| members (batches) | 19,978 (5) | 9,906 (3) | 8,235 (3) | 5,742 (2) | 3,904 (1) |
| proof bytes | 92,201,112 | 56,218,376 | 46,671,608 | 37,585,624 | 30,039,776 |
| prove, s | 54.8, 55.3 | 32.3 | 23.9 | 23.9, 21.3 | 18.7 |
| verify, s | 16.8, 17.9 | 10.2 | 8.7 | 7.5, 6.8 | 5.5 |
| instructions of the whole test, 10^9 | 1,197.8 | 837.9 | 745.0 | 718.6 | 734.8 |

Two values are two runs. The whole test also loads the members, checks their witnesses and refuses a changed public
word per batch.

What the numbers say:

* The gain is in members and hand-offs, not in rows. The rows stay within 5% of the basic blocks': the same
  instructions run, and what the cuts no longer publish is about what the arms not taken cost.
* Guards are most of it. Forks save 11% of the instances guards leave, dispatchers 40% of the rest.
* The receiver derives a key for each distinct template, and their rows grow by 27% (`+ dispatchers`), because code
  that two regions reach is lifted in both. `--sides all` has the smallest proof of this block, and half again the
  basic blocks' template rows. It is not the default for that reason: its templates are one per way through the code.

## Where regions still end

By the default's counts: a jump to a word the region does not know, mostly the return of a function entered in an
earlier region (4,874); a block with no template (3,258); a shorter region because the whole has no template or
over 4,000 nodes (1,652); a `JUMPI` whose sides
do not meet within 32 instructions, or only past a `SLOAD`, a hash, a log, a call or a jump to a word (about 7,300).

The blocks with no template were there before (3,658 of 91,105) and are why most frames do not chain. A `RETURN` or
`REVERT` of a length that is not a literal lifts to `Tree.retR` or `Tree.revertR`, and `Tree.ends` has no ending for
either, so `Seg.planTree` gives no plan. How many of the 3,658 have that cause has not been counted.
