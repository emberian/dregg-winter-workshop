# consA-sync, part RK: the round-key layer (gap 5)

22 December 2026. Fork RK of lane `consA-sync`. Isabelle2026; Rust on the bench host.

## The answer first

| Item | Side that changed | Status |
|---|---|---|
| The per-seat tags | proof | kept; in the model as a random oracle; `layer_secrecy` (machine-checked) |
| Random-oracle step for pads, tags and the sealing key | proof | in `layer_secrecy` (three oracles, one until-bad step) |
| Known set that grows after the layer is public | proof | in `layer_secrecy` (an opening oracle; `run_shift`) |
| A dealer corrupted after it sent | code, then proof | the code kept every share of the dealer's own key for the whole epoch; fixed in two commits; the statement is for a dealer honest until it has decided |
| Count for a losing layer in every earlier state | proof | `losing_layer_below_threshold` (machine-checked) |
| Hybrid over dealers and rounds to `sealed_once_decided_otherwise` | neither | **not done** (§6) |

One layer of one honest dealer is now secret as a theorem, with everything the layer publishes in the
adversary's view. The composition to the slot statement is still missing, so there is still no theorem
that says "the slot key of a losing outcome is sealed" for the round-key construction.

## 1. What the tags are for

`crates/pqtr-tske/src/roundkey.rs`. A dealer's sealing key for a round is P(0) for a polynomial of
degree 2f through the pads of the first 2f+1 seats. Seat m's share is derived by anyone from seat m's
seed of the round (plus the public correction for a later seat). The dealer received every pad privately
at setup and cannot check one: only the holder knows the seed (`RoundBook::receive`: "A grant cannot be
checked against the holder's commitment").

- The one check that uses the tags is in `RoundKeys::open_with_pads`:
  `if setup.tag(&salt, index, bind.seat, m, &share) == layer.tags[m as usize] { valid.insert(m, share) }`.
  A share enters the interpolation only if the dealer's tag for that seat matches.
- Without it: a holder that granted a pad other than the one its seed yields makes its own share of that
  dealer's keys wrong. A decision certificate holds 2f+1 votes, hence 2f+1 seeds, and degree 2f leaves no
  redundancy: the opener interpolates a wrong P(0), the key-committing AEAD rejects (`LayerError::Key`), and
  the opener cannot tell which of the 2f+1 shares was the wrong one. One false grant by one corrupt seat
  would close the fast path of every layer of that dealer whenever that seat's seed is among the 2f+1. With
  more seeds at hand the opener would have to try subsets.
- With it the opener drops exactly that share and takes the next valid one (`TooFew` only when fewer than
  2f+1 are valid). The same check voids a seat that granted nothing (its share is a stand-in the dealer
  derives from a secret of its own) and a seed that is not the committed one.
- The salt (`tag_salt`, a hash of the dealer's own seed of the round) is unknown to everyone else until
  the layer is sent, so a holder cannot have prepared a false pad whose share passes.

So the tags are an availability mechanism for the fast path. They are not needed for secrecy, and they
are what audit-4 P2-5 says cannot be covered information-theoretically: with 2f shares known, the f+1
unknown shares are functions of P(0), and their tags determine it.

## 2. The choice: keep the tags, prove the layer secret in the random-oracle model

- What the tags are for cannot be had from hashes without publishing some hash of every share. The
  alternative the round-key report lists (the holder commits to a tree of pad hashes, the dealer verifies
  each pad at setup) also puts a public hash on every pad, needs the same random-oracle step, and
  multiplies the setup traffic by about 1 + log2 n. A check that reveals nothing about an unknown share
  would be a proof system, which this hash-only layer exists to avoid.
- The layer already depends on the random-oracle model in two other places that no code change removes:
  the pads are hash outputs of seeds, and the sealing key is a hash output of P(0). Once those are oracle
  values, a tag is one more oracle value on a share that is uniform in a space of about 2^253.4
  (13 elements of Z_q, q = 737281), and it costs the same kind of term.
- A tag is 8 bytes, but its length plays no part in secrecy: the bound is in the number of tag queries
  against the size of the share space, whatever the tag length.

So the tags stay as they are and the proof moves to the code. The code did change, for a different
reason (§3).

## 3. What was wrong in the code: the dealer kept every share of its own keys

Audit-4 P2-2 and audit-4-astra P1-5 observe that a dealer holds every seat's pad for its own key, and
that the decision erases seeds but no pads. Followed through, that was a hole, not a remark:

- `RoundBook.pads` held, for every round of the epoch, every seat's pad for this validator as dealer.
  Those are all the shares of its own sealing keys. `Node::decide` called `rb.seeds.erase_height` only.
- A validator corrupted after a height was decided therefore still opened every layer it had sent at
  that height. A layer's payload is the validator's shares of the slots its block realises, including
  shares of slots that lost and that `decide` had just erased from its books (`book.erase(i)`).
- No checked statement was false: the model counts a corrupted seat's share as exposed whenever the seat
  is corrupted, within f corruptions in total. What failed is the erasure claim, which is about corruption
  after the height and beyond that count: the test `six_rounds_of_relocking_leave_the_losing_slot_sealed`
  asserted "A validator corrupted after the decision has nothing left to give" and checked only the seeds
  and the bare shares, while the node's state still opened its own layers.
- Second instance of the same thing: the stand-in pad for a holder that granted nothing came from one
  secret per epoch (`RoundSeeds.spare`), kept until drop. After the first fix a dealer's state still
  yielded the stand-in shares of its own keys. They count toward the threshold together with the shares
  that are public anyway (the dealer's own seat, the corrupt seats' pads, the seeds released in the round,
  up to 2f in all for a losing layer), so one missing honest grant could be enough for a late corruption of
  the dealer to open its layer again.

**Fixes (pqtr, two commits).**

| Commit | Rule |
|---|---|
| `eb32b79` | `RoundBook::erase_height` destroys the pads this validator was granted for the height's rounds (its own included) together with the seeds; `Node::decide` calls it |
| `ed7b89f` | the stand-in seed is one per enumerated round (`RoundSeeds.spares`), destroyed by `RoundSeeds::erase_height`; `RoundBook::layer` returns `None` once it is gone |

After a decision a validator's state says nothing about the layers it sent at that height. Before its
decision a dealer holds its own shares of the height's slots anyway, so corrupting it then gives the
payload directly; that case is outside what a layer can protect and outside the statement (§5).

**The grant that is stored without a check against the seed commitment** (astra P1-5: `seed_ok` checks
commitment and path, `receive` stores the first well-formed grant). For secrecy this does not matter
and the code is unchanged: a false grant is a pad of the holder's choice at a seat the adversary
controls, and the theorem quantifies over every such choice (`a` in the locale, any function of the public
values). It cannot be checked with hashes alone, since the dealer never learns the seed before the round.
What it costs is that seat's share of the fast path, which is what the tags handle. Making a false grant
attributable (signed grants) is open item 2 of the round-key report and is not done here.

**Tests** (bench host, `cargo test --release -p pqtr-tske --lib -- tests_roundkey`): 14 passed, 0 failed,
2 ignored (measurements), 58 filtered out.
- `six_rounds_of_relocking_leave_the_losing_slot_sealed` now also takes every honest node's state after
  the decision and tries to open each layer that node sent at the height from the pads it still holds:
  `TooFew { valid: 0, need: 5 }` for each, at least five layers.
- `seeds_are_erased_by_height_and_absent_outside_the_epoch` opens a layer from the dealer's own pads
  before `erase_height` and gets `TooFew { valid: 0, need: 3 }` after; the next height's pads still open
  that height's layer.
- `stand_in_pads_are_erased_with_the_height` (new): n = 4, two of the dealer's grants missing. Its two
  granted pads give `TooFew { valid: 2, need: 3 }`; its whole state opens the layer before the erasure and
  gives `TooFew { valid: 0, need: 3 }` after; no stand-in seed it still holds reproduces the erased pad;
  the next height is untouched.

**Mutation runs** (`python3 -I crates/pqtr-tske/research/mutations.py granted erasing kept stand-in absent`,
on the lane's private copy of the tree on the bench host): 7 of 7 killed, control run ok.

| Mutation | Killed by |
|---|---|
| round seeds of a decided height are kept (`bft.rs`) | six rounds |
| granted pads of a decided height are kept by the node (`bft.rs`) | six rounds |
| erasing a height leaves the granted pads (`roundkey.rs`) | erasure test, six rounds |
| erasing a height leaves the seeds (`roundkey.rs`) | erasure test, six rounds |
| erasing a height leaves the stand-in seeds (`roundkey.rs`) | stand-in test |
| one stand-in seed for every round (`roundkey.rs`) | stand-in test |
| an absent holder's pad derives from the released seed (`roundkey.rs`, existing entry, anchor updated) | false-or-missing-grant test |

`crates/pqtr-tske/research/mutations.py` is **not committed**: the working copy carries a hunk of another
lane (an entry about `refuted`), and a commit by path would take it. My entries are the six around
"round seeds of a decided height" and the changed anchor of "an absent holder's pad".

## 4. The statements

### 4.1 `Round_Layer.thy` (new, session `Consensus_Release_A`; imports `Round_Pad`, `Secrecy_Adaptive`)

Locale `round_layer` = `round_pad` (points, n, threshold t, any finite field) plus:
- `K0`, fewer than t seats known from the start: the dealer's own seat and the corrupt seats that granted
  it pads;
- `a`, those seats' pads: any function of the public parts of all seeds' oracle values (commitments are
  published before grants are made);
- `Op`, disjoint from K0: the seats whose seed the adversary may obtain later;
- `seal`, the payload sealing, and two payloads.

A seat in neither set has a pad of the dealer's own that never leaves (the code's stand-in: a corrupt
seat that granted nothing, or an honest one whose grant did not arrive). The dealer's own pad is a hash
of its own seed, which the layer shows: a known value, covered by fixing it (the theorem holds for every
`a`, hence for every value of that pad, with the adversary depending on it).

`layer_game b A`, as the code computes a layer:
1. One uniform seed per seat. Three uniformly random functions per seat or layer: the pad oracle (seed ↦
   a public part and the pad for this dealer), the tag oracle (share ↦ tag), the key oracle (value at
   zero ↦ sealing key).
2. The layer: pads of the seats in Op from their seeds, the polynomial through the first t pads, the
   corrections, the tag of every one of the n shares, the payload `m_b` sealed under the key oracle's
   value at P(0).
3. The adversary gets the public parts of all seeds' oracle values, the corrections, the n tags and the
   sealed payload, and then asks, in any order and number: pad queries, tag queries, key queries, and
   `QOpen j`, which returns seat j's seed if j ∈ Op and the known seats with j stay below t, and refuses
   otherwise. It outputs a guess.

The public part stands for everything else a seed yields that is or may become public: the commitment
leaf, and the pads it yields for other dealers (which those dealers, corrupt or not, know).

```isabelle
theorem layer_game_run:
  "layer_game b A = map_spmf fst (run True {} b A)"

theorem run_shift:
  "map_spmf (shx δ) (run False N b A) = run False N b A"

theorem layer_secrecy:
  assumes ll: "⋀v. lossless_gpv ℐ_full (A v)" and qb: "qbound A qp qt qk"
  shows "layer_adv A ≤ ot_adv (ot_red A)
     + 2 * (real qk / real CARD('m ⇒ 'f)
            + (real n * (real qt / real CARD('m ⇒ 'f)) + real n * (real qp / real CARD('sd))))"
```

- `layer_adv A` = |Pr[guess = 1 | m_1] − Pr[guess = 1 | m_0]| in `layer_game`.
- `ot_adv (ot_red A)`: the one-time advantage against `seal` under a uniform key, for the explicit
  adversary `ot_red A` that samples everything else and runs A once.
- `qbound A qp qt qk`: on every run, A asks at most `qk` key queries, at most `qt` tag queries at seats
  not known at the time of the query, and at most `qp` pad queries at seats of Op not known at the time.
  Queries at known seats are free.
- `CARD('m ⇒ 'f)` is the size of the share space (q^13 ≈ 2^253.4 in the code), `CARD('sd)` the number of
  seeds (2^256).

For the code's sizes: 2(qk + n·qt)/2^253.4 + 2n·qp/2^256 + the one-time advantage of the body sealing.

**The proof.**

| Step | Lemma | Cost |
|---|---|---|
| The game with three random functions is the game in which the values the layer uses are drawn separately and programmed in | `prog_swap`, `prog_drop`, `layer_game_run` | 0 (exact) |
| Real and ideal oracle agree until a pad query names an unopened seat's seed, a tag query names an unknown seat's share, or a key query names P(0) | `orc_until`, `run_until_bad` | Pr[bad] in the ideal game |
| In the ideal game, moving the unknown pads along the polynomial that is 1 at zero and 0 at the seats known **at the end of the run** changes nothing | `exec_shift`, `cut_shift`, `run_shift` | 0 (exact) |
| P(0) is hit | `key_hit` | qk / \|F\|^m |
| the share of a seat that is never opened is hit | `tag_hit_decl` (the shift moves it by a nonzero multiple, `vq_nz`) | qt / \|F\|^m |
| the seed of a seat that is never opened is hit | `exec_seed`, `iid_split`, `pad_hit_decl` | qp / \|seeds\| |
| a seat that is opened later: the hit came before the opening | `decl_le`, `hit_decl` | 0 |
| the ideal game is the one-time game of the sealing | `ideal_ot` | `ot_adv` |

- `run_shift` is the adaptive version of `pad_sharing_hides_secret`. The known set is not fixed: the proof
  splits the runs by the set they end with, as `irun_indep` of `Secrecy_Adaptive` does for formula
  sharing, and uses that the oracle reads a pad only at a known seat.
- `decl_le` handles the seats whose status changes during the run. A logged query at seat j was made
  while j was unknown. The game that declines to open j agrees with the real one until j is opened, and
  afterwards the real one logs nothing more for j. So "a logged query hits j's hidden value" is at least as
  likely in the declining game, where j is never opened and the two guessing lemmas apply. It is a
  bisimulation up to a bad event (`exec_gpv_oracle_bisim_bad_plossless`).
- `Round_Pad.thy` is unchanged. `pad_sharing_hides_secret` stays as the fixed-set, information-theoretic
  statement about the corrections; its closing text about what is not formalized is out of date in the
  three points this theory covers (not edited: see §7).

Instance: `Round_Layer_Instance.thy`, `ex_round_layer`: GF(3329), four seats, threshold 3, seat 0 the
dealer, seats 1 to 3 openable, a one-bit payload sealed by adding the key bit; and `qbound` holds for the
adversary that asks nothing.

### 4.2 `coupling/Round_Key.thy` (one theorem added, session `Consensus_Coupling`)

```isabelle
theorem losing_layer_below_threshold:
  assumes "execution.reach hinit (hstep f) x" "rk.later x y"
    and "dec (ps (fst y) q) = Some (r', w)" "(i, r, v) ∈ snd x" "v ≠ w"
  shows "card {j. j < 3 * f + 1 ∧ (j ∈ corr (fst x) ∨ seed_out x j r)} ≤ 2 * f"
```

In every state x from which a state with a decision of w is reached, a layer of round r for another
value has at most 2f seats that are corrupt or have their round-r seed out. `losing_layers_sealed` gave
this for the deciding state and later ones; the game needs it for every earlier state, because that is when
the adversary asks for seeds. It follows by monotonicity of corruption and of the history.

**How the two fit.** The opening oracle of `layer_game` refuses when the known seats would reach t = 2f+1.
The known seats of a layer are among the corrupt seats and the seats whose seed of the round is out (the
dealer's own seat is one of the latter). By `losing_layer_below_threshold`, in an execution in which the
layer's value loses, that refusal is never exercised: the game's restriction is what the consensus
enforces. This identification is by inspection of the two theories; they are in different sessions and no
lemma joins them (§6).

## 5. What `layer_secrecy` covers and what it does not

Covered, and matching the code:
- the tags of all n shares, under a salt treated as public from the start;
- the pads as oracle values of seeds, with the seed's other outputs public;
- the sealing key as an oracle value of P(0);
- seeds obtained one by one after the layer is seen, in any order, interleaved with hash queries;
- corrupt seats that granted false pads, or none;
- any finite field and any n, t with t ≤ n (the code allows n beyond 3f+1 with t = 2f+1).

Not covered:
- **A dealer corrupted before it has decided.** The dealer's state then holds the payload itself. The
  statement is for a layer whose dealer is honest until it has decided the height; after that its state
  holds neither pads nor stand-in seeds for the height (§3). Corrupting it later is then covered trivially:
  its state is independent of the layer's secrets, and its own seat was in K0 from the start.
- **Hash queries before the layer.** The adversary has no oracle access before it sees the layer, and the
  false pads `a` are a function of the public values only. With earlier queries the same three events would
  be counted from the start; not formalized.
- **One layer.** Seeds of different rounds are independent uniform values here; in the code they are
  outputs of one master under SHAKE256 (the master is destroyed after generation). The Merkle path in a
  layer shows hashes of the other rounds' leaves. Layers of several dealers in one round share the seeds:
  the model gives the adversary each seed's pads for all other dealers outright, which is more than their
  layers show, so a hybrid over dealers has what it needs, but it is not written.
- **The three hashes as independent oracles**, separated from each other, from the commitment hash and
  from the hashes inside the body sealing by their labels. That separation is the model's assumption.
- **Quantum queries.**
- **Time.** Losslessness and the query bound are premises, as in `adaptive_secrecy`.

## 6. Not done: the hybrid to the slot statement

`tendermint_locked_vote_sealed_once_decided_otherwise` is about one KEM key per (round, value) shared at
degree 2f over GF(3329). The round-key construction reaches the same slot key through layers. What a
composed theorem needs, and where each piece now stands:

1. `layer_secrecy` for every honest layer of a losing value at once: a hybrid over (dealer, round), with
   the seeds shared between the layers of a round and the consensus execution deciding which seeds come
   out. Needs a game in which `QOpen` is driven by `hstep`, and `losing_layer_below_threshold` to show the
   refusal is never taken. Both sides exist; the joint game does not. It also needs `Round_Layer`
   (session `Consensus_Release_A`, for `Polynomial_Interpolation`) and `Round_Key` (session
   `Consensus_Coupling`) in one session: a session on `Consensus_Release_Base` with
   `sessions Consensus_Coupling` would do.
2. With every losing layer's payload replaced by a fixed one, the adversary's shares of a losing slot are
   those of the corrupt seats and of the seats that released after deciding, which is the exposure
   `coupled_release` assumes for rule (a) of the inner key. Then `sealed_once_decided_otherwise` applies.
3. The inner shares in a payload are shares of the threshold KEM key of `pqtr-tske`, whose own release
   statement (`TSKE_Release`) has a different shape from `coupled_release` (audit-4 P1-9). The composition
   inherits that.

I stopped here on budget. Nothing in 1 to 3 is known to fail.

## 7. For the paper-1 owner (`papers/consensus-release/main.tex`, "What is proved" and "Limits" of the layer section)

This lane edits no `main.tex`. Replacement sentences:

**What is proved**, after the sentence on `pad_sharing_hides_secret`, add:

> A fifth statement is a security statement about one layer (`layer_secrecy`). The pad, tag and
> sealing-key hashes are random oracles. The adversary sees the layer of an honest dealer, with the
> corrections and the tags of all n shares, then obtains seeds one at a time, as long as the seats it
> knows stay below 2f+1, and queries the oracles. Its advantage in telling two payloads apart is at most
> the one-time advantage against the sealing plus 2(q_K + n q_T)/|F|^13 + 2n q_P/2^256, for q_K, q_T, q_P
> queries to the three oracles. In an execution in which the layer's value loses, the bound of 2f known
> seats holds in every state (`losing_layer_below_threshold`), so the restriction is the one consensus
> enforces.

and change "at most 2f seats' shares of a layer for another value can be computed while its dealer is
honest (`losing_layers_sealed`)" to "at most 2f seats are corrupt or have released their seed of the
layer's round (`losing_layers_sealed`)".

**Limits**: replace from "Its security is not proved." through "only a random-oracle argument could cover
them." with:

> One layer is proved secret in the random-oracle model, including its tags and against seeds released
> adaptively. The statement is for a layer whose dealer stays honest until it has decided the height; a
> dealer corrupted earlier holds the sealed shares itself. The composition is not proved: a hybrid over the
> honest dealers and rounds of a height, driven by the consensus execution, that would end in the game of
> Section 5. The tags cannot be covered without the oracle: with 2f shares known, the tags of the other
> f+1 determine the key.

and replace "The checked statements do not use the erasure of seeds at decision. It matters only for
corruptions beyond the model's bound after the height, and the harness performs it in memory only." with:

> At decision a validator destroys its seeds of the height and the pads it was granted for the height's
> rounds, which are the shares of its own sealing keys; without the second erasure a validator corrupted
> after the decision could open the layers it had sent, and with them its shares of slots that lost. The
> layer statement relies on that erasure for a dealer corrupted after it decided. The harness performs it
> in memory only.

Paper 3 (`silent-release`) does not mention the round-key layer; no note was added to its
`OUTLINE-NOTES.md`.

`Round_Pad.thy`'s closing text ("What is not formalized here") still says the random-oracle step, the
adaptive conditioning and the tags are not formalized. I left the file byte-identical because other
lanes build it under several names tonight; a pointer to `Round_Layer` belongs there once the tree is
quiet.

## 8. Build

Bench host, Isabelle2026, lane-private session names (the heap store is shared), one build at a time
behind the lane family's lock.

```
Finished CSY_RK (0:00:20 elapsed time, 0:00:14 cpu time, factor 0.71)
Finished at Tue Dec 22 04:22:54 GMT-5 2026

CSY_RKC: theory CSY_RKC.Consensus_Coupling 100% (3.300s cumulated time)
CSY_RKC: theory CSY_RKC.Round_Key 100% (18.698s cumulated time)
CSY_RKC: theory CSY_RKC.Tendermint_Model 100% (221.518s cumulated time)
Finished CSY_RKC (0:01:23 elapsed time, 0:00:51 cpu time, factor 0.62)
```

- `CSY_RK` = `Round_Layer`, `Round_Layer_Instance` on the heap `CSY_A`, which is all 19 theories of
  `Consensus_Release_A` as the workshop tree had them at 02:16 (`Round_Pad` and `Secrecy_Adaptive` among
  them). Log: `/home/ember/mdpool/isabelle/work/consA-sync/rk/build-9.log`.
- `CSY_RKC` = `Consensus_Coupling`, `Tendermint_Model`, `Round_Key` (the delivered one) on `CSY_T`. Log:
  `…/rk/build-6.log`. The other four theories of `Consensus_Coupling` do not import `Round_Key` and were
  not rebuilt.
- The built `Round_Layer.thy` (md5 `5f9ca70a…`) imports `CSY_A.Round_Pad CSY_A.Secrecy_Adaptive`; the
  delivered file differs in that one line (`imports Round_Pad Secrecy_Adaptive`). `Round_Layer_Instance.thy`
  and `coupling/Round_Key.thy` are byte-identical to the built ones.
- **Not built by this fork:** `Consensus_Release_A` and `Consensus_Coupling` under their own names (the
  parent's gap 7). `Round_Layer` takes from `Secrecy_Adaptive` only `exec_gpv_until`, `spmf_eq_by_index`,
  `spmf_keep`, and from `Secrecy_ROM`/`Primitives` `until_bad`, `abs_bind_le`, `spmf_bind_mono`,
  `spmf_bind_le_const`, `spmf_map_pred_mono`, `spmf_pred_conv_measure`. If another fork's version of
  `Secrecy_Adaptive` moves the first three, the import line follows. Its query constructors (`QPad`,
  `QOpen`, `RPad`, `ROpen`) have the same names as `Secrecy_Adaptive`'s; inside `Round_Layer` the later
  ones win, and a theory importing both would have to qualify.

## 9. Files

| File | State |
|---|---|
| `isabelle/Round_Layer.thy` | new |
| `isabelle/Round_Layer_Instance.thy` | new |
| `isabelle/coupling/Round_Key.thy` | one theorem and its text added before the final `end` of the `context`; nothing else touched |
| `isabelle/Round_Pad.thy` | unchanged |
| `isabelle/ROOT` | **not edited by this fork.** For the parent: add `Round_Layer` and `Round_Layer_Instance` to `Consensus_Release_A`, after `Round_Pad` and `Secrecy_Adaptive` (both are imported). `Consensus_Coupling` needs no change. |
| pqtr `crates/pqtr-tske/src/{roundkey,bft,tests_roundkey}.rs` | commits `eb32b79`, `ed7b89f` |
| pqtr `crates/pqtr-tske/research/mutations.py` | edited, not committed (another lane's hunk in the file) |
| pqtr `docs/reports/pqtr-roundkey.md` | section 11 added |

## Machines

Bench host, `/home/ember/mdpool/isabelle/work/consA-sync/rk/` (theories, logs `build-1.log` to the last).
Stopped: my own build 5 (a looping `fastforce` at `bad_cases`), by its PID-file group
(`kill -- -1483959`); the PID file held the `flock` wrapper, so the `timeout` process of the same build
(PID 1779011, command line read first: `timeout 2h … isabelle build … -d ../main -d . CSY_RK CSY_RKC`)
survived and was stopped by that exact PID. The build helper now records the group leader.
Rust: `pqtr-lanes/consA-sync-rk` and `target-consA-sync-rk` on the bench host.
