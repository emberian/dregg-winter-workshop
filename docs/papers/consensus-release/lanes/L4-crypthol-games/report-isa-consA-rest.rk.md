# consA-rest, part RK: the round-key layer joined with the consensus and the slot keys (item 2)

22 December 2026. Fork RK of lane `consA-rest`. Isabelle2026, AFP 2026-12-20.

## The answer first

| Piece | Status |
|---|---|
| One game with the consensus, every honest layer of every round, the three hashes from the start, corruption, and the slot keys | **defined and checked** (`Round_Joint.thy`, locale `round_joint`) |
| The opening oracle with a refusal rule replaced by what the execution releases; the refusal shown never to matter | **proved** (`gate`, from `lost_not_crossed`, from `losing_layers_sealed`) |
| With the losing value's layers holding a constant, the game is the protocol game of `Coupled_Release` and its theorem applies | **proved** (`dummy_is_inner`, an equality; `round_key_release`) |
| The hybrid over (dealer, round) | **split, not bounded**: `layer_hop ≤ Σ_k layer_step k` is proved (`layer_hop_steps`); the bound of one `layer_step` by `layer_secrecy` is **not written** |
| Code | **one change found and requested, not made by me** (the files are under two other lanes' uncommitted edits): a dealer's pads of a round must go when its layer is made |

Item 2 is therefore **not closed**. What exists now is one theorem for the protocol as a whole with a
single quantity left on its right-hand side, and that quantity is a sum of one-layer steps:

```isabelle
corollary round_key_release_steps:   (* locale round_joint, no premise *)
  "rk_adv A ≤ (∑k<nn * Rn. layer_step k True A) + (∑k<nn * Rn. layer_step k False A)
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
```

Missing is `layer_step k b A ≤ ot_adv(…) + 2(q_K + n q_T)/|F|^m + 2 n q_P/|seeds|` from `layer_secrecy`.
Section 5 says what that proof is and why it did not fit.

## 1. The game (`Round_Joint.thy`)

A slot is a value v (one height); the code's slot is (height, outcome). Its key is shared among the
3f+1 validators by `shr` (any sharing that meets `threshold_release` at degree d ≥ f). This differs from
`tendermint_locked_vote_sealed_once_decided_otherwise`, whose key belongs to (round, value): here one
share of one key goes into every layer its holder sends for that outcome, in whatever round, as
`Node::layer_for` does.

The adversary's queries (`jquery`) and what answers them (`cv`):

| Query | Answer | Code |
|---|---|---|
| `JP (PStep e)` | the event is run on `hstep f`; if it is an honest precommit of p for v in a round r < `Rn`, the answer is p's layer of round r with p's share of v as payload | `Node::progress`, `layer_for`, `RoundBook::layer` |
| `JP (PShare j v)` | j's share of v when j is corrupted or has decided v | corruption; `Node::decide` releases bare after the decision |
| `JP (PChallenge s)` | real-or-random key for `s = vs`, once, when some party has decided another value | the statement's challenge |
| `JP (PEk/PRelease/PDecaps …)` | as in `Coupled_Release` | |
| `JPad r j x`, `JTag r i j w`, `JKey r i w` | the three hashes, any time, from the first query on | `RoundSetup::pad`, `tag`, `sealing_key` |
| `JSeed r j` | seat j's seed of round r when j is corrupted or has sent a non-nil precommit of round r | the seed is in the layer; a corrupted validator's `RoundSeeds` |
| `JGrant r i` | the pads dealer i was granted for round r, when i is corrupted, has not decided, and (with `spent`) has not sent its layer of round r | a corrupted validator's `RoundBook.pads` |
| `JLeaves` | the seed commitments | the registry's roots (the leaves are more) |

The layer (`layer W r i msg`): seat i's seed of round r; the corrections of `Round_Pad` for the pads
`pads W r i`; the tag hash of every seat's share; `seal` of the payload under the key hash of the
polynomial's value at zero. Seat j's pad for dealer i is component `dl i` of the pad hash of seat j at
its seed; one seed yields the pads for every dealer, as in the code. Seats corrupted in the starting
state `x0` granted pads of their own choice (`afalse`, any function of the commitments).

Nothing limits which seeds come out. `JSeed` and `JGrant` read the consensus state; there is no
opening oracle.

Three points where the game gives the adversary more than the code: a corrupted validator's seeds of
all rounds (the code has destroyed those of a decided height); the commitment leaves instead of the
roots; a tag salt that plays no part (the tag hash is per round, dealer and seat). One point of
structure: the protocol code is written as a program over the game of the slot keys (`jorc` =
`cv` run against `inn.prot_oracle`), and it keeps its own copy of the consensus state. `run_sync`
proves the copy equals the state in every run.

`md p r` says whether the layer of dealer p in round r holds the share (when it is for `vs`) or the
constant `None`. The protocol is `md = (λ_ _. True)`.

## 2. Statements

`coupling/Round_Slot.thy` (session `Consensus_Coupling`):

```isabelle
kn f x r = {j. j < 3*f+1 ∧ (j ∈ corr (fst x) ∨ seed_out x j r)}
crossed f v x ⟷ (∃i r. (i, r, v) ∈ snd x ∧ 2*f+1 ≤ card (kn f x r))
lost v x ⟷ (∃q r w. dec (ps (fst x) q) = Some (r, w) ∧ w ≠ v)

theorem lost_not_crossed:
  assumes "execution.reach hinit (hstep f) x" "lost v x"  shows "¬ crossed f v x"
theorem lost_slot_exposure:
  assumes "execution.reach hinit (hstep f) x" "lost v x"
  shows "card {j. j < 3*f+1 ∧ (j ∈ corr (fst x) ∨ (∃r. dec (ps (fst x) j) = Some (r, v)))} ≤ f"
corollary crossed_never_lost:
  assumes "execution.reach hinit (hstep f) x" "crossed f v x" "execution.later (hstep f) x y"
  shows "¬ lost v y"
```

`crossed`: some round in which an honest validator sent a layer for v has 2f+1 seats whose seed is with
the adversary. `lost_not_crossed` is `losing_layers_sealed` for a key that belongs to the value. Both
predicates are stable (`crossed_step`, `lost_step`).

`Round_Joint.thy` (locale `round_joint`; sublocale `inn: coupled_release_stable` with exposure
"corrupted, or decided the value, or precommitted a value other than `vs`" and the challenge for `vs`
once it has lost):

```isabelle
theorem run_sync:
  assumes "(g, c, s) ∈ set_spmf (exec_gpv (jorc md chk b K W) A (c0, (x0, {}, None)))"
  shows "cx c = fst s"

theorem gate: "spmf (jgame md False b A) True = spmf (jgame md True b A) True"

theorem dummy_is_inner: "jgame (λ_ _. False) chk b A = inn.prot_game False b (sim chk A)"

theorem round_key_release:
  "rk_adv A ≤ layer_hop True A + layer_hop False A
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"

theorem layer_hop_steps: "layer_hop b A ≤ (∑k<nn * Rn. layer_step k b A)"
```

- `jgame md chk b A`: slot keys, seeds and hashes are drawn; A plays; it wins when its guess is true
  and the challenge was given. With `chk`, the first event after which a layer for `vs` could be opened
  is refused and the run is lost.
- `rk_adv A`: the difference between b = True and b = False in `jgame (λ_ _. True) False`, the protocol
  with no refusal.
- `gate`: the refusal changes nothing. The two games agree until such an event (`jorc_until`,
  `exec_gpv_until`); in the game without refusal a run that has such an event has no challenge, by
  `lost_not_crossed` on the invariant `jinv` (the challenge needs `lost vs`, and `lost` excludes
  `crossed`). This replaces the predecessor's "the game's restriction is what the consensus enforces,
  by inspection".
- `dummy_is_inner`: an equality of games. `sim chk A` draws the seeds and hashes itself and runs the
  protocol code around A; it reads the shares of other values after their precommits (which the inner
  exposure allows) and never a share for `vs` of an honest validator.
- `layer_hop b A`: shares against constant in all honest layers for `vs`, in the game with refusal.
  `layer_step k b A`: the same for the one layer numbered k = round · (3f+1) + dealer.
- `inn.coupled_secure_unchecked` gives the last term: the number of slots times the IND-CCA advantage
  of the reduction of `Threshold_Release` against the KEM. The inner exposure assumption is met by
  `lost_slot_exposure` (at most f shares of a lost value are out).

Instance: `Round_Joint_Instance.thy`, `ex_joint` (f = 1, four validators, Shamir of degree 1 over
GF(3329) with a trivial KEM, two values, two rounds with a round key, `spent`), and the theorem for it.

## 3. What these do not cover

- **The layer step itself** (section 5).
- **The adversary picks the challenged value in advance.** `vs` is a locale parameter; a challenge for
  another slot is refused. For an adversary that chooses the slot during the run, sum over the slots
  (the two-sided argument: the run's challenge slot is one of them); not written.
- **The random-oracle form of the inner statement** (`coupled_rom_secure_unchecked`, seeded key
  generation, the rejection value as an oracle): the plain form `coupled_secure_unchecked` is used. The
  same proof applies with `coupled_rom_stable` in place of `coupled_release_stable`; `sim` would pass
  the oracle queries through.
- **The shape of pqtr-tske's own release statement** (`TSKE_Release`, audit-4 P1-9): the inner key
  here is any KEM with a sharing that meets `threshold_release`. What the inner side must provide to be
  plugged in is exactly locale `threshold_release` at degree d ≥ f for n = 3f+1.
- A grant that did not arrive (the dealer's stand-in pad): every seat not corrupted at the start
  granted its true pads. `layer_secrecy` covers the stand-in for one layer.
- Seeds of different rounds are independent uniform values; in the code they are SHAKE outputs of a
  master that is destroyed after generation.

## 4. The code: one change is needed, requested, not made

**What.** `RoundBook::layer` should destroy the round's granted pads (every holder's, its own included)
and the round's stand-in seed when it has made the layer, not only `erase_height` at decision.

**Why.** Between sending a layer and deciding, a dealer's state opens its own layers. The payload is its
own shares, so a corruption in that window learns nothing it does not get anyway. But the proof replaces
the payload of a losing value's layers by a constant, and a dealer corrupted in that window hands over
the pads, hence the sealing key, together with the true share: the constant shows. With the pads gone
at sending, the dealer's state after the vote is independent of the layer's key and the step needs only
one-time secrecy of `body::seal`. Without the change it needs a sealing that can be opened to any
payload afterwards (non-committing in the random-oracle model), which a key-committing AEAD is not.
This is the selective-opening problem for one sender; erasure removes it.

**In the game** this is the parameter `spent`: with it, `JGrant r i` is refused once dealer i has sent
its layer of round r. Every theorem above holds for both values. The layer step can be proved from
`layer_secrecy` only for `spent = True`. For the code as it is today the game is `spent = False`.

**Why not made here.** `crates/pqtr-tske/src/{roundkey,bft,tests_roundkey}.rs` carry large uncommitted
edits of lanes `tske-code` and `tske-audit` (wiping, resource bounds; 789 lines in `bft.rs`, modified
minutes before I looked). A commit by path would take their hunks, and `layer(&mut self)` reaches into
`Node::layer_for` and about forty test call sites they are editing. I sent the request with the tests
and the mutation to the owning lane (xbus `send#19009`, 05:35): tests to flip are the two that open a
sent layer from `dealer.held(first)` before `erase_height` (must become `TooFew { valid: 0, .. }`), a
second `layer()` call for one round returns `None`, the next round is untouched; mutation "making a
layer leaves the round's pads". **Open until that lane lands it.** No Rust file was changed by this
fork, so no test or mutation run.

## 5. The step that is left, and how it goes

`layer_step k b A`: for k = (r, i), the games `jgame (hyb k) True b A` and `jgame (hyb (k+1)) True b A`
differ in one expression, the payload of dealer i's layer of round r when it is for `vs`.

The reduction `R_k` to `layer_game` of `Round_Layer` for dealer i with K0 = {i} ∪ corr x0 and Op the
other seats: it draws the slot keys, runs the consensus, the other rounds, and the other dealers'
layers of round r itself. The pads of round r for another dealer i' are the `dl i'` component of the
public parts in the view; i' ≠ i's own seed comes from `QOpen i'` when i' precommits. `m0` is i's share
of `vs`, `m1` the constant; both and the dealer's own pad depend on what `R_k` drew, so the locale
`round_layer` is instantiated per value of that randomness (its theorem is used in exported form).

Four things that proof has to do, none of which is in `layer_secrecy` as stated:

1. **The layer may never be sent, or be sent for another value, or the dealer may be corrupted first.**
   `layer_game` shows the layer at the start with fixed payloads. `R_k` holds it back until dealer i
   precommits `vs` in round r (hash queries before the layer are therefore covered at no cost). If i
   precommits another value in round r, or `JGrant r i` is asked, or round r reaches 2f+1 known seats,
   `R_k` cannot continue faithfully. On those runs the two hybrid games are the same program, so the
   difference of the winning probabilities is the difference on the other runs: an identical-until
   argument like `gate` (the tools are `exec_gpv_until` and `keep_event_eq` of this theory), with
   `R_k` answering arbitrarily and returning False afterwards so that it stays lossless, which
   `layer_secrecy` requires.
2. **The world is drawn in another order.** `jgame` draws one pad hash per round and seat with all
   dealers' pads in its value; `layer_game` draws (public part, pad for this dealer). With the public
   part a full table and an unused entry, the two are related by swapping one table entry with the pad,
   an involution, so `uniform_invol` of `Round_Layer` applies; the seeds of K0 seats are `R_k`'s own
   (again an involution on pairs of lists). The target is `run True` (`layer_game_run`), where the
   layer's oracle values are already drawn separately.
3. **The query bound.** `qbound (R_k …) qp qt qk` from interaction bounds on A (the pattern of
   `exec1_count_pad` in `Secrecy_Adaptive`).
4. **`spent`** (section 4), for `JGrant`.

I estimate 700 to 900 lines. I spent the lane's first third on finding a composition that avoids the
single-layer embedding (a multi-layer ideal game, key indistinguishability, a per-round virtual
dealer); each either needs the same embedding or changes what is hashed. The game, `gate` and
`dummy_is_inner` then took about an hour of builds. Nothing in 1 to 3 is known to fail.

## 6. For the paper

Paper 1 (`papers/consensus-release/main.tex`, the layer section). Baseline: the predecessor's RK report
§7. Change its "Limits" paragraph to:

> One layer is proved secret in the random-oracle model, including its tags and against seeds released
> adaptively (`layer_secrecy`). For the protocol as a whole there is one game: the adversary schedules
> the consensus, sees every honest layer of every round, queries the three hashes from the start, and
> corrupts adaptively; the seeds it obtains are the ones the execution releases. In that game, refusing
> every step that would open a layer for the challenged outcome does not change the adversary's success
> (`gate`): once another outcome is decided no such step exists, and once such a layer is open no other
> outcome is decided. With a constant in place of the shares in those layers the game is the game of
> Section 5 (`dummy_is_inner`). The step between the two, one layer at a time (`layer_hop_steps`), is
> not proved: it is the reduction of each layer to `layer_secrecy`. That reduction needs a validator to
> destroy its pads of a round when it sends its layer of that round; the harness destroys them at
> decision.

and keep the sentence on the tags. In "What is proved" add `lost_not_crossed` next to
`losing_layers_sealed`: "for a key that belongs to the outcome and not to the round, an outcome that
has lost has no layer that can be opened".

Silent-release paper: it does not mention the round-key layer; nothing to add. It must not cite a
composed secrecy theorem for the round-key path.

## 7. Files, builds, machines

Delivered in `<scratch>/rk/deliver/` (scratch = the lane's scratchpad
`/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`):

| File | Lines | State |
|---|---:|---|
| `coupling/Round_Slot.thy` | 105 | new; imports `Round_Key` |
| `Round_Joint.thy` | 601 | new; imports `Round_Pad Secrecy_Adaptive Consensus_Coupling.Coupled_Release Consensus_Coupling.Round_Slot` |
| `Round_Joint_Instance.thy` | 48 | new |
| `Round_Pad.thy` | 296 | closing text replaced ("Where the rest is"); nothing formal changed; lines 1 to 258 identical to the tree's |
| `ROOT-lines.txt` | | `Round_Slot` after `Round_Key` in `Consensus_Coupling`; a `sessions Consensus_Coupling` block and `Round_Joint`, `Round_Joint_Instance` at the end of `Consensus_Release_A` |

Builds and md5s: section 8.

`coupling/Round_Key.thy`, `Round_Layer.thy`: unchanged. `ROOT` of the workshop tree: not touched.
pqtr: nothing committed, nothing edited.

Processes. I stopped one job, my own: PID 1569936 on the home server (`timeout 2h … swarm-slot --lane
consA-rest-rk … isabelle build … CAR_RK_J`, started from `consA-rest/rk`, still waiting for a slot, 3
minutes old), by its PID-file group, to resubmit through the lane's single-queue helper when the
coordinator introduced it. One Mac build of mine (`build-j9`, PID 79058) ended without a result line
when the Mac's Isabelle processes were stopped by ember at load above 300; I did not look for it or
touch it. Earlier builds ran on the Mac (c1 to c4, j1 to j8; j7 was green for the version before the
per-layer split); after the coordinator's rule, only on the home server.

## 8. Build

Home server, Isabelle2026, through the lane helper (lane lock, then a build slot, 24G cap), log
`/home/hbox/lanes/consA-rest/rk/build-k1.log`, command
`isabelle build -v -o threads=6 -b -d ../base -d . CAR_RK_J CAR_RK_P`:

```
CAR_RK_J: theory CAR_RK_C.Round_Slot 100% (1.085s cumulated time)
CAR_RK_J: theory CAR_RK_J.Round_Joint_Instance 100% (6.006s cumulated time)
CAR_RK_J: theory CAR_RK_J.Round_Joint 100% (77.534s cumulated time)
Finished CAR_RK_J (0:03:38 elapsed time, 0:02:46 cpu time, factor 0.76)
Finished CAR_RK_P (0:01:58 elapsed time, 0:00:53 cpu time, factor 0.45)
Finished at Tue Dec 22 06:15:32 GMT-5 2026
```

- `CAR_RK_J` = `Round_Joint`, `Round_Joint_Instance` on the heap `CAR_A` (the 34 theories of
  `Consensus_Release_A` as the workshop tree had them at 04:41), with `sessions CAR_RK_C`; it loads
  `Consensus_Coupling`, `Tendermint_Model`, `Coupled_Release`, `Round_Key` (the tree's files) and
  `Round_Slot` from the coupling directory. `CAR_RK_P` = the changed `Round_Pad.thy` on `CAR_Base`.
- md5 of the built files (same on the server and in the scratch directory):
  `Round_Joint.thy` 24f4e8263d976a152f3c3db40d923b2a, `Round_Joint_Instance.thy`
  d953c9fb9d00de455257da1dd5bcd8ab, `coupling/Round_Slot.thy` 2a3e2bebfac4add982cde0ae3073628a,
  `padcheck/Round_Pad.thy` f4702f00f3c0f4f452cdf15f08996103.
- md5 of the delivered files, which differ from the built ones in the import line only
  (`ROOT-lines.txt` lists the three substitutions): `deliver/Round_Joint.thy`
  1e90b8af9c393a648c021b53f144ab48, `deliver/Round_Joint_Instance.thy`
  d953c9fb9d00de455257da1dd5bcd8ab (identical), `deliver/coupling/Round_Slot.thy`
  07c89e96e43d14423c38216d8be6ffb9, `deliver/Round_Pad.thy` 4ff75f84f2eca2fa57a0652681ab1fa9.
- **Not built by this fork:** `Consensus_Release_A` and `Consensus_Coupling` under their own names with
  these files in them (the parent's item 7). Names taken from other theories: `exec_gpv_until`,
  `spmf_pred_conv_measure`, `keep`, `restrict_conv_keep` (`Secrecy_Adaptive`, `Primitives`,
  `Exec_Stop`); `coupled_release_stable`, `prot_oracle`, `prot_game`, `coupled_secure_unchecked`
  (`Coupled_Release`); `hstep`, `hinit`, `seed_out`, `losing_layers_sealed`, `hstep_mono`,
  `hreach_inv` (`Round_Key`); `ex_round_pad` (`Round_Pad`). If another part changes
  `Secrecy_Adaptive`'s `exec_gpv_until`, the proof of `gate` follows.
