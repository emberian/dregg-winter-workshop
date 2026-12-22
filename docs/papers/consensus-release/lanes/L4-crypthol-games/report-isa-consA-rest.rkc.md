# consA-rest, part RKC: a validator's round is spent when it makes its layer (the code change of RK §4)

22 December 2026. Fork RKC of lane `consA-rest`. One Rust change in `pqtr` (`crates/pqtr-tske`), for the
rule of the lane brief: "proofs are about the code as built; if a statement cannot be proved for the code
as it is, say exactly what must change in the code and make the change (tests and mutations), rather than
weakening the statement."

## The answer first

| | |
|---|---|
| The change | **made**, in the working tree of `/Users/ember/dev/pqtr` (branch `dev`) |
| Committed | **no.** Uncommitted in the working tree (HEAD `f93d539` when I stopped). Lane `tske-finish` (successor of `tske-code`) commits it with its own work in one commit of eight files, after its mutation run (§6) |
| Tests (`tests_roundkey`) | before 16 passed, 2 ignored; after 18 passed, 2 ignored; 0 failed. `tests_bft`: 15 passed |
| Mutations | 11 entries run (4 new, 3 re-anchored, 4 standing), 11 killed, control run ok |
| The game | the code is now `spent = True` of `Round_Joint.thy` |
| Open | the commit (not mine to make); the conformance test `coupling_release`, compiled and not run (§4); a limit recorded by a test: the layer's collusion threshold is f (§4) |

## 1. The rule

Once a validator has made its layer for a round, its state holds nothing from which that layer's sealing
key can be computed. `RoundBook::layer` destroys, after it has made the layer:

- every pad the validator was granted for the round as dealer, every holder's and its own
  (`pads[holder][index]`);
- the round's stand-in seed (`RoundSeeds.spares[index]`), from which the pads of holders that granted
  nothing derive;
- its seed of the round (`RoundSeeds.seeds[index]`). The seed is in the layer, so this hides nothing; it
  is what makes the book refuse a second layer.

Each is zeroized where it lies. `erase_height` at the decision does the same for every round of the
height, so the rounds in which the validator sent no layer go then, as before.

## 2. The three questions

**1. Who calls `RoundBook::layer`, and does any caller need a round's layer twice?** No caller does.

- `Node::layer_for` (`bft.rs`) is the only caller in the crate outside the tests. It has one call site, in
  `Node::progress` at line 36 of the algorithm (lock and precommit), behind
  `self.polka_handled.insert(round)` and `self.step == Step::Prevote`; `polka_handled` is cleared only
  when the height changes. So a node asks once per (height, round), for the one block proposed in that
  round. The node has no retransmission. It keeps the vote it sent, with the layer, in `cur.votes`, and
  builds its certificate from there; anything that needed the layer again would read it from there.
- The tests' corrupt seats make layers from books they keep (two layers in one round are the double-vote
  evidence test). They use `RoundBook::layer_unspent`, which exists under `#[cfg(test)]` only.
- `crates/pqtr-conformance/tests/tm/mod.rs`, `Tm::check_layers`, called `layer` on a looted book for every
  vote it examined, to read the corrupt seat's seed. It now keeps the seed it read.

**The second call returns `None`**, not the first layer again. Reasons: nobody reads a cached layer (the
node already holds its vote); and a second call may come with another block or payload, which the book
must not seal: `pqtr_core::body::seal` uses a zero nonce and requires a fresh key for every seal. Until
this change `layer(&self, ..)` sealed again under the same key for whoever asked (the tests'
broken one-seed-per-height variant did exactly that in round 5). One layer per round is now a property of the book.

**2. Does anything else read the round's pads after the layer is made?** No. `RoundBook.pads` is read by
`layer` (now `RoundBook::make`), by the erasure, and by two `#[cfg(test)]` accessors. Opening never uses
them: `RoundKeys::open` computes pads from the seeds that layers released (`released_pad`) and passes them
to `open_with_pads`, whose only other callers are tests; `open_cert` in `Node::decide` goes through
`RoundKeys::open` with the public commitments. A dealer that opens other validators' layers uses the
holders' released seeds, as everyone does.

**3. The next round and other heights are untouched.** `spend` takes one index. Tested for every other
round of an epoch of two heights by three rounds (held pads equal before and after, and each still makes a
layer that its pads open).

## 3. The change

`crates/pqtr-tske/src/roundkey.rs`:

```rust
impl RoundSeeds { fn spend(&mut self, index: u32) }              // seed and stand-in seed of the round
impl RoundBook  { fn spend(&mut self, index: u32) }              // the pads of the round, then the seeds
impl RoundBook  { pub fn erase_height(&mut self, height: u64) }  // spend, for each round of the height
impl RoundBook  { pub fn layer(&mut self, bind: &Binding, payload: &[u8]) -> Option<Layer> }  // make, spend
impl RoundBook  { fn make(&self, index: u32, bind: &Binding, payload: &[u8]) -> Option<Layer> } // the old body
#[cfg(test)] impl RoundBook { pub(crate) fn layer_unspent(&self, bind: &Binding, payload: &[u8]) -> Option<Layer> }
```

- `RoundSeeds::erase_height` is removed. It was public and destroyed seeds without pads, which is the
  half erasure the predecessor found in `Node::decide`; its only caller was `RoundBook::erase_height`.
- API change for callers: `RoundBook::layer` takes `&mut self`.
- The predecessor's erasure finding (`Master::puncture_prefix` in `pqtr-sched`) applied here too:
  `RoundSeeds::erase_height` did `if let Some(mut s) = self.seeds[i].take() { s.zeroize() }`, which wipes
  the copy moved out and leaves the bytes in the vector. `spend` calls `zeroize` on the `Option` in the
  vector (zeroize 1.9.2 wipes the value, then the whole `Option`). The pads were already wiped in place.
  No test observes this (it would need `unsafe`, which the crate denies).

`crates/pqtr-tske/src/bft.rs`: `Node::layer_for(&mut self) -> Option<Layer>` takes the block from the
proposal of the current round instead of an argument (it could not borrow the block from `self` and take
`&mut self`); the call site is `let layer = self.layer_for();`.

`crates/pqtr-conformance/tests/tm/mod.rs`: `Tm::loot_seeds`, and `check_layers` as said above.

Not changed: `RoundBook::receive`. A grant that arrives after a round is spent is stored with a pad for
that round; the layer of that round used the stand-in pad for that holder, so the late pad is no share of
its key.

What a validator still holds between its vote and its decision is its own shares of the height's slots
(the payload). A corruption in that window gets the share directly; in the game that is the corrupted
seat's share, counted as exposed.

## 4. Tests

`cargo test --release -p pqtr-tske --lib -- tests_roundkey` through `pqtr-remote auto consA-rest` (home
server), on the working tree with the other lane's uncommitted edits in it.

| Run | Result |
|---|---|
| before my change, home server 06:21 | 16 passed, 0 failed, 2 ignored, 86 filtered out |
| after, home server 06:52, filters `tests_roundkey tests_bft` | 32 passed (17 + 15), 0 failed, 2 ignored, 71 filtered out |
| final tree (with the two later edits below), second server 07:24 | 18 passed, 0 failed, 2 ignored, 87 filtered out |

The predecessor's count was 14 passed; two tests of the other lane were added before I started. Two later
edits of mine, both in `tests_roundkey.rs`: the test of the next paragraph but one (07:04), and at 07:22 a
change of order in the erasure test (§5). `tests_bft` was not run again after them; they do not touch it.

The proof part's list, and where each item is:

| Asked | Test |
|---|---|
| a sent layer no longer opens from the dealer's own held pads, right after `layer()`, before `erase_height` | `seeds_are_erased_by_height_and_absent_outside_the_epoch`, `stand_in_pads_are_erased_with_the_layer_and_with_the_height` (renamed from `…_with_the_height`), and the new `a_validator_that_made_its_layer_no_longer_opens_it`: `TooFew { valid: 0, .. }` |
| a second `layer()` for the round | `None`, in all three; in the new test also for another block and payload |
| the next round's layer still opens from that round's pads | the new test (five other rounds); the erasure and stand-in tests for the other round of the height and for the next height |
| the round's stand-in seed is gone after `layer()` | the stand-in test: the state yields no stand-in pad for the round, and no stand-in seed still held reproduces it |
| the six-round test takes every honest node's state right after its precommit | `six_rounds` calls `Stage::own_layers_stay_closed` at the end of every round and in round 5 before the deciding precommits arrive (five precommits for u and four for w sent, nobody decided): every layer sent so far against everything the sender's state yields for its round, `TooFew { valid: 0, need: 5 }`, nine layers |

Tests of mine that changed for another reason: `seeds_of` no longer reads seeds from the books;
`measure_layer` and the other lane's `a_layers_wire_length_is_the_length_of_its_encoding` made two layers
of one round from one book and now use rounds 0 and 1.

**A limit, recorded as a test: `one_curious_seat_opens_a_losing_slot`** (new, passes). Asked of this part
by a message from the coordinating agent while the first run was queued; it documents a limit, not a rule,
and has no mutation. The six-round run at n = 7, f = 2. Seat 2 acts honestly throughout (the test checks
that it precommitted u once, in round 2, and that no release for the losing slot was sent), and the
adversary has what seat 2 held when the height began: its round seeds and its slot shares. In round 0
seats 1 and 3 precommitted u. Without seat 2: the seeds of round 0 are those of seats 1, 3 (in their
layers) and 4, 6 (corrupt), both layers give `TooFew { valid: 4, need: 5 }`, and the adversary's shares of
the slot are 2 of 5. With seat 2's seed of round 0 (checked against its commitment): both layers open,
each holds its sender's committed share (`verify_share`), and those two with the corrupt seats' two and
seat 2's own are five shares, from which the test **reconstructs the losing slot's key and decrypts a
ciphertext** (`interpolate`, `decrypt`), not only counts. So: the layer's collusion threshold is f; f
corrupt seats and one seat that leaks its seeds read a losing slot when f honest validators precommitted
the losing block in one round. Release after the decision does not have this limit. The harness expressed
all of it; nothing was weakened. (My first version did not compile: it moved a field out of `VoteShare`,
which implements `Drop`. `tske-finish` hit the error on its build at 07:13 and, with no answer from me in
15 minutes, changed that one token to `.share.clone()` under the lock; the test is otherwise as I wrote
it.)

**Conformance.** `cargo test --release -p pqtr-conformance --test coupling_release` compiled on the server
and its three tests failed there for a reason that is not the change: the runner is
`crates/pqtr-conformance/generated/runner`, a script that starts the Mac's Poly/ML on a saved state. I ran
no cargo on the Mac. The argument that `check_layers` computes the same seed sets as before: a looted book
lacks a seed of its height only for a round in which the node made a layer before it was corrupted, and
that layer is in the log (`Tm::act` logs every message a node sends), where `RoundKeys::seeds` finds the
seed. **Not run; someone with the runner should run it.**

## 5. Mutations

`crates/pqtr-tske/research/mutations.py`, selected with `making second erasing stand-in absent rides
'seeds of a decided'`, on a private copy of the tree on the home server in one `pqtr-remote` call (07:08 to
07:23): **11 of 11 killed, control run ok.**

| Entry | State | Killed by |
|---|---|---|
| making a layer leaves the round's pads | new | new test, erasure test, six rounds |
| making a layer leaves the round's stand-in seed | new | stand-in test |
| a second layer for a round is made again | new (the seed is kept, pads and stand-in seed wiped) | new test, erasure test |
| making a layer destroys nothing of the round | new (the code before this change) | new test, stand-in test, six rounds |
| erasing a height leaves the granted pads | new anchor | erasure test, six rounds (see below) |
| erasing a height leaves the stand-in seeds | new anchor | stand-in test |
| erasing a height leaves the seeds | new anchor | erasure test, six rounds |
| round seeds of a decided height are kept (`bft.rs`) | unchanged | six rounds |
| one stand-in seed for every round | unchanged | stand-in test |
| an absent holder's pad derives from the released seed | unchanged | false-or-missing-grant test |
| layer rides on the prevote of a fresh proposal as well (`bft.rs`) | another lane's entry; its replacement text now calls `self.layer_for()` | six rounds, random schedules with round keys |

- **The predecessor's seven are now six.** "granted pads of a decided height are kept by the node"
  replaced the node's `rb.erase_height` by `rb.seeds.erase_height`, the public half erasure that is
  removed; nothing in `bft.rs` can express it any more, and I deleted the entry. "erasing a height leaves
  the granted pads" plants the same omission inside `RoundBook::erase_height`. The other six are in the
  table, all killed.
- **One test was weaker than its mutation, found by the run.** "erasing a height leaves the granted pads"
  was first killed by the six-round test only (ran 2). The erasure test called `layer()` on the erased
  rounds before reading their pads, and `layer()` spends a round even when it returns `None`, so the test
  wiped what it was about to check. I moved the two `layer(..).is_none()` lines after the pad checks
  (07:22) and ran the entry again alone (second server, 07:27): killed by both tests, control run ok.
- "a second layer for a round is made again" shows what the seed's erasure is for: with the seed kept and
  the pads wiped, the second call seals under the key of the zeroed pads, which anyone computes.
- `scripts/mutation-sites.py crates/pqtr-tske/research/mutations.py`: 160 sites, 0 stale (3 were stale
  between my code edit and my list edit, as expected).
- The selection words of the predecessor (`granted erasing kept stand-in absent`) now also pick three
  entries of the other lane that contain "kept"; hence the other words.

## 6. The other lanes

- `tske-code` and `tske-audit` (the peers the brief named): I sent each the plan before editing (bus
  `#19098`, `#19099`, 06:25). Neither answered. `tske-code` had stopped at its budget at 06:00 (`#19063`).
- **`tske-finish`**, the successor of `tske-code`, holds the other uncommitted hunks in these files
  (`bft.rs`: `fn early` and `Node::on_release`; `roundkey.rs`: `Layer::wire_len` and comments;
  `tests_bft.rs`, `tests_audit.rs`; in `tests_roundkey.rs` `a_layers_wire_length_…` and parts of
  `measure_layer`; in `mutations.py` the multi-site entries, the debug option, died-on-signal, and its
  entries). It wrote at 06:39 (`#19125`): a commit by path of either of us carries the other's hunks, so
  it commits the files once, naming both changes and me as author of mine, when I say my hunks are at rest
  and green. I agreed (`#19134`) and sent READY with the counts at 07:30 (`#19209`). Its words at 07:22
  (`#19191`): the whole mutation list (157 entries, mine among them) runs on a copy of the tree, about
  1.5 h; "When the table is in I commit the six files plus crates/pqtr-conformance/tests/tm/mod.rs, naming
  your change as yours". I asked it to add `docs/reports/pqtr-roundkey.md` (it put two notes of its own
  into that file at 07:20, so that file's diff is no longer only mine) and to send the hash to
  `consA-rest-rkc` and `consA-rest-rk`.
- It also ran my tests on its own lane on the second server at about 07:20 (its words, `#19191`: 13 of 13,
  among them `one_curious_seat_opens_a_losing_slot`, `a_validator_that_made_its_layer_no_longer_opens_it`,
  the erasure, stand-in and three six-round tests). That was the tree before my 07:22 edit.
- `integrator2` to lane `consA-rest` (`#19100`): two of the three build slots of the home server were held
  by this lane (not by me); it asks that long mutation runs go outside a slot under `swarm-build`. My run
  was eleven entries, fifteen minutes, in a slot as the brief said.
- **My hunks, for whoever reads the commit.** `roundkey.rs`: `RoundSeeds::spend`, `RoundBook::spend`,
  `RoundBook::erase_height` (body), `RoundBook::layer`, `RoundBook::layer_unspent`, `RoundBook::make`, the
  removal of `RoundSeeds::erase_height`, the doc comments of `RoundSeeds` and `RoundBook`. `bft.rs`:
  `Node::layer_for` and its call site. `tests_roundkey.rs`: `Stage::precommit_sealing` (one line and its
  comment), `Stage::own_layers_stay_closed`, in `six_rounds` the `advance` closure and the block before
  the round-5 precommits of the corrupt seats, the own-layers block of
  `six_rounds_of_relocking_leave_the_losing_slot_sealed`, `one_curious_seat_opens_a_losing_slot`,
  `epoch_seeds`, `seeds_of`, `a_validator_that_made_its_layer_no_longer_opens_it`,
  `seeds_are_erased_by_height_and_absent_outside_the_epoch`,
  `stand_in_pads_are_erased_with_the_layer_and_with_the_height`, in `measure_layer` the two rounds, and
  the loop over (round, payload) in the other lane's wire-length test. `mutations.py`: the eight entries
  from "erasing a height leaves the granted pads" to "making a layer destroys nothing of the round"
  except "one stand-in seed for every round", the deleted entry, and `self.layer_for()` in one replacement
  text. `crates/pqtr-conformance/tests/tm/mod.rs`: `Tm::loot_seeds`, `check_layers`.
  `docs/reports/pqtr-roundkey.md`: §12.

## 7. What I stopped, and machines

I stopped no process. Four `pqtr-remote` jobs, one at a time: the baseline (home server, 06:21), the tests
after the change (home server, queued 19 minutes for a slot, ran 06:52), the mutation run (home server,
queued 11 minutes, 07:08 to 07:23), the final tests and one entry (second server, 07:24 to 07:31). No
cargo ran on the Mac.

Disk. The home server's root disk was at 95 to 96 % during my mutation run (21 GB free at 07:22;
`tske-finish` reported it falling by 20 GB in 70 minutes, `#19172`). My own writes there were a 28 MB copy
of the tree and a 64 MB target directory; I removed both (`pqtr-lanes/consA-rest-rkc-mutcopy`,
`pqtr-lanes/target-consA-rest-rkc-mut`), started nothing more on that box, and ran the last job on the
second server, where I removed the same two directories afterwards (28 MB, 64 MB). I deleted nothing else.
**ember should look at the home server's disk**; I did not look for the writer.

Scratch (edit specifications and the four logs):
`/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29d8e-efd5-7f40-acad-b2463a44ca85/scratchpad/rkc/`
(`base-run.log`, `mut1.log`, `run2.log`), and the log of the second job in
`/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29d48-7b1d-79f3-9263-ea1ba03295ff/scratchpad/rkc/run1.log`.

## 8. For the paper

Paper 1 (`papers/consensus-release/main.tex`, the layer section; the sentence near line 561 "At decision
a validator destroys its seeds of the height and the pads it was granted for the height's rounds"). It may
now say, once the commit exists:

> When a validator sends its layer of a round it destroys the pads it was granted for that round, which
> are the shares of its sealing key of the round, together with its stand-in seed and its seed of the
> round; at decision it destroys what is left of the height. It makes one layer per round. A validator
> corrupted after it voted therefore holds nothing from which the key of a layer it has sent can be
> computed: such a layer opens for the adversary under the condition that holds for everyone, 2f+1 seeds of
> its round. What the corrupted validator does hand over is its own share of the slot, which the statement
> counts as exposed, and its seeds of the rounds in which it has not yet voted. The harness performs the
> erasure in memory, inside the function that makes the layer; tests take every honest validator's state
> after each of its precommits and fail to open the layers it sent.

This is `spent = True` of `Round_Joint`, so RK's sentence "That reduction needs a validator to destroy its
pads of a round when it sends its layer of that round; the harness destroys them at decision" becomes "…;
the harness does so". Whether the one-layer step is proved is part RK2's to say; this part proves nothing.
Keep as limits: the erasure is of process memory only (no storage, no restart from a saved state), and no
test observes that the bytes are wiped where they lie. And, if the coordinator wants it in the text, the
limit the new test records: the layer tolerates f corrupt seats and no further seat that leaks its seeds;
with f honest precommits of a losing block in one round, one such seat's seed of that round is the
(2f+1)-th and the losing slot is read (`one_curious_seat_opens_a_losing_slot`; the lemma named to me is
`Round_Curious.one_curious_seat_reaches_the_threshold`, which I have not seen). Release after the decision
does not have that limit. The silent-release paper needs nothing from this part.
