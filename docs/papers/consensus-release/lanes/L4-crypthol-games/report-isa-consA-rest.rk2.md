# consA-rest, part RK2: the layer step and the closed release theorem of the round-key construction

22 December 2026. Fork RK2 of lane `consA-rest`, on top of part RK (`report-isa-consA-rest.rk.md`).
Isabelle2026, AFP 2026-12-20.

## The answer first

**Item 2 is closed for `spent = True`.** `layer_step k b A ≤ (the right-hand side of layer_secrecy)` is
proved (`layer_step_bound`), and with it the closed statement (`round_key_release_bound`): the advantage
against the key of a losing slot in the joint game of the round-key construction is bounded by one-time
advantages against the sealing, counting terms, and the inner KEM term. Both are checked by Isabelle
(build a23, §6), with an instance. The theorems are stated for the game parameter `spent = True`, and
their proof uses it in exactly one place (§1.2). They are not built under the workshop tree's session
names yet.

| Piece | Status |
|---|---|
| The two hybrids of one layer agree until its dealer sends it (`until_snt`, `step_snt`) | **proved**, checked (`Round_Joint_Step.thy`) |
| A run that wins after the layer was sent never passes a state the reduction cannot serve (`final_not_GU`, `snt_zero`) | **proved**, checked (`Round_Joint_Step.thy`) |
| The explicit reduction `Rk` to the layer game of `Round_Layer`; one query simulated (`sim_step`), the whole run (`sim_run`) | **proved**, checked (`Round_Joint_Sim.thy`) |
| `Rk` is lossless and within the query bound (`Rk_lossless`, `Rk_qbound`) | **proved**, checked (`Round_Joint_Sim.thy`) |
| The world of the joint game with one layer's draws made again (`wgen_redraw`) | **proved**, checked (`Round_Joint_Release.thy`, `Round_Joint_Release_Instance.thy`) |
| `layer_step_bound` (one step, by the right-hand side of `layer_secrecy`) | **proved**, checked (`Round_Joint_Release.thy`, `Round_Joint_Release_Instance.thy`) |
| `round_key_release_bound` (the closed statement) and its instance | **proved**, checked (`Round_Joint_Release.thy`, `Round_Joint_Release_Instance.thy`) |

All statements are for the game parameter `spent = True`: a dealer's granted pads of a round are gone
once it has sent its layer of that round. The code: at HEAD of `pqtr` (read, `git show HEAD:…/roundkey.rs`)
`RoundBook::layer` takes `&self` and keeps the pads until `erase_height`, which is `spent = False`. In the
working tree (read, 22 Dec, uncommitted; made by part RKC, `report-isa-consA-rest.rkc.md`)
`RoundBook::layer` takes `&mut self` and calls `spend(index)` after making the layer: every granted pad
of the round, the round's stand-in seed and the validator's seed of the round are zeroized, and a second
call for the round returns `None`. That is `spent = True`. It is in the code once lane `tske-finish`
commits it (claimed by the RKC report; not checked by me).

## 1. Statements

Three new theories and an instance, all in locale `round_joint` of RK's `Round_Joint.thy`, which is
unchanged (no copy was made).

### 1.1 `Round_Joint_Step.thy`: what holds in the joint game alone

For a dealer `i0` and a round `r0`:

```isabelle
snt i0 r0 c ⟷ (i0, r0, vs) ∈ snd (cx c)
fullS i0 r0 x ⟷ 2 * f + 1 ≤ card (insert i0 (kn f x r0))
gux i0 r0 x ⟷ fullS i0 r0 x ∨ (i0 ∈ corr (fst x) ∧ ¬ seed_out x i0 r0) ∨ (∃v. v ≠ vs ∧ (i0, r0, v) ∈ snd x)
GU i0 r0 c ⟷ cdead c ∨ gux i0 r0 (cx c)

theorem step_snt:
  assumes md: "⋀p r. p < nn ⟹ r < Rn ⟹ (p, r) ≠ (i0, r0) ⟹ md p r = md' p r"
  shows "spmf (jgame md True b A) True - spmf (jgame md' True b A) True
       = spmf (map_spmf (λz. jout True z ∧ snt i0 r0 (fst (snd z))) (jrun md b A)) True
         - spmf (map_spmf (λz. jout True z ∧ snt i0 r0 (fst (snd z))) (jrun md' b A)) True"

lemma final_not_GU:
  assumes i0: "i0 < nn"
    and run: "(g, c, s) ∈ set_spmf (exec_gpv (jorc md True b K W) A (c0, (x0, {}, None)))"
    and w: "cch c" "¬ cdead c" "snt i0 r0 c"
  shows "¬ GU i0 r0 c"
```

- `snt`: the dealer has sent its layer of the round for `vs` (the history of honest precommits has the
  entry). `jrun md b A` is the distribution of the runs of the hybrid game; `jgame md True b A` is the
  event `jout True` of it.
- `step_snt`: two hybrids whose payload rule differs only at (dealer `i0`, round `r0`) differ in winning
  probability exactly by the difference on the runs in which that layer was sent. This is RK §5 item 1
  (the layer may never be sent): the two games are one program until the dealer's precommit for `vs` in
  round `r0` (`jorc_until_snt`, `exec_gpv_until`).
- `gux`: the three conditions under which the layer cannot be embedded in the one-layer game: with the
  dealer's own seat, the seats whose seed of the round is out reach 2f+1; the dealer is corrupted and
  has not sent a layer of the round (its granted pads are then the adversary's); the dealer has sent a
  layer of the round for another value (its sealing key is used for another payload).
- `final_not_GU`: a run that has the challenge, was not refused, and in which the layer was sent, ends
  in a state with none of them. The first is excluded by `lost_not_crossed` (which is
  `losing_layers_sealed`, hence `round_key_rule_b`): the challenge needs a decision for another value,
  and then no round in which a layer for `vs` was sent has 2f+1 known seats. The second holds because
  the layer was sent. The third is `history_agrees`: honest precommits of one round are for one value.

### 1.2 `Round_Joint_Sim.thy`: the reduction

`Rk i0 r0 K W' b A` is an adversary of `layer_game` of `Round_Layer` for the locale instance
`round_layer pt (3f+1) (2f+1) (Kz i0 r0) (Oz i0 r0) (aR …) seal (Some (sh_of K vs ! i0)) None`, where
`Kz i0 r0 = insert i0 (kn f x0 r0)` (the dealer, and the seats whose seed of the round was out or that
were corrupted when the game starts) and `Oz` is the other seats. It is given the slot keys K and a full
world W' of seeds and hashes. It uses W' for everything except the seeds of round `r0` of the seats in
`Oz`, their pad hashes, and the tag and key hash of (round `r0`, dealer `i0`); those are the layer
game's. It runs the protocol code (`jpre`, the slot-key game with K) around A and:

- holds the layer game's layer back until the dealer precommits `vs` in round `r0`, then hands it out
  with the dealer's own seed;
- forwards a pad-hash query of round `r0` at a seat of `Oz` (`QPad`), a tag-hash query of
  (`r0`, `i0`) (`QTag`), a key-hash query of (`r0`, `i0`) (`QKey`), at any time; answers every other
  hash query from W';
- opens a seat in the layer game (`QOpen`) when A is entitled to that seat's seed of round `r0`
  (`JSeed`), or when that seat sends its own layer of round `r0`;
- computes another dealer's pads of round `r0` (for its layer, or for `JGrant`) from the public parts
  in the layer game's view: a pad-hash value of the joint game is a leaf and one pad per dealer, the
  layer game's public part is the leaf and the whole table, and its pad goes into the table at the
  dealer's name (`padin`);
- from a state in which `GU` holds, answers nothing more and returns False.

```isabelle
lemma sim_run:   (* W is W' with the layer game's draws in the places named above; spent *)
  assumes ll: "lossless_gpv ℐ_full A"
    and le: "vs ∈ slots ⟹ lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
  shows "map_spmf fst (L.hrun bb Rk σ ys0 fp ft fk)
       = map_spmf (λz. jout True z ∧ snt i0 r0 (fst (snd z)))
           (exec_gpv (jorc (λp r. if p = i0 ∧ r = r0 then ¬ bb else hyb (r0 * nn + i0) p r) True b K W) A (c0, (x0, {}, None)))"

lemma Rk_qbound:
  assumes qp: "interaction_bounded_by' (λq. ∃j x. q = JPad r0 j x) A qp"
    and qt: "interaction_bounded_by' (λq. ∃j w. q = JTag r0 i0 j w) A qt"
    and qk: "interaction_bounded_by' (λq. ∃w. q = JKey r0 i0 w) A qk"
  shows "L.qbound Rk qp qt qk"
```

- `sim_run`: for fixed draws, the layer game's output for `Rk` (`hrun`, the game "as the code runs it")
  is the event "A wins and the layer was sent" of the joint game in the world assembled from W' and the
  layer game's draws. An equality of distributions. Its proof is a bisimulation up to `GU`
  (`exec_gpv_oracle_bisim_bad` of CryptHOL) with `sim_step` as the step, and `final_not_GU` to drop the
  condition "not `GU`" on the joint side.
- Where `spent` is used: `sim_step`, query `JGrant r0 i0`. With `spent` an allowed query needs the dealer
  corrupted with no layer of the round sent, which is `GU`. Without it the query is allowed after the
  layer was sent, `Rk` does not have the pads, and the statement is false for the code that keeps them
  (RK §4).
- `Rk_qbound` is the premise `qbound` of `layer_secrecy`, from interaction bounds on A
  (`interaction_bounded_by'_exec_gpv_count`): one joint query adds at most one entry to one log.

### 1.3 `Round_Joint_Release.thy`: the step and the closed statement

```isabelle
definition sot_game :: "bool ⇒ ('sh option × 'sh option × 'st) spmf × ('st ⇒ 'ct ⇒ bool spmf) ⇒ bool spmf" where
  "sot_game bb B = bind_spmf (fst B) (λ(m0, m1, st).
     bind_spmf (spmf_of_set (UNIV :: 'kk set)) (λky. snd B st (seal ky (if bb then m1 else m0))))"
definition "sot_adv B = ¦spmf (sot_game True B) True - spmf (sot_game False B) True¦"

definition seal_adv where
  "seal_adv k b A = (bind_spmf f_keygen (λK. bind_spmf wgen (λW'. return_spmf (Some (sh_of K vs ! (k mod nn)), None, (K, W')))),
      λ(K, W' :: ('sd::finite, 'lf, 'd, 'm ⇒ 'f, 'tg::finite, 'kk) rworld) ct.
         otR TYPE('sd::finite) TYPE('tg::finite) (k mod nn) (k div nn) K W' b A ct)"
   (* otR = L.ot_red Rk, defined in Round_Joint_Sim for the dealer, round, slot keys and world *)

theorem layer_step_bound:
  assumes k: "k < nn * Rn" and sp: spent and ll: "lossless_gpv ℐ_full A"
    and le: "⋀ek dk. (ek, dk) ∈ set_spmf keygen ⟹ lossless_spmf (encaps ek)" and lg: "lossless_spmf kem_key_gen"
    and qp: "interaction_bounded_by' (λq. ∃j x. q = JPad (k div nn) j x) A qp"
    and qt: "interaction_bounded_by' (λq. ∃j w. q = JTag (k div nn) (k mod nn) j w) A qt"
    and qk: "interaction_bounded_by' (λq. ∃w. q = JKey (k div nn) (k mod nn) w) A qk"
  shows "layer_step k b A ≤ sot_adv (seal_adv k b A)
     + 2 * (real qk / real CARD('m ⇒ 'f) + (real nn * (real qt / real CARD('m ⇒ 'f)) + real nn * (real qp / real CARD('sd))))"

theorem round_key_release_bound:
  assumes sp: spent and ll: "lossless_gpv ℐ_full A"
    and le: "⋀ek dk. (ek, dk) ∈ set_spmf keygen ⟹ lossless_spmf (encaps ek)" and lg: "lossless_spmf kem_key_gen"
    and qp: "⋀k. k < nn * Rn ⟹ interaction_bounded_by' (λq. ∃j x. q = JPad (k div nn) j x) A qp"
    and qt: "⋀k. k < nn * Rn ⟹ interaction_bounded_by' (λq. ∃j w. q = JTag (k div nn) (k mod nn) j w) A qt"
    and qk: "⋀k. k < nn * Rn ⟹ interaction_bounded_by' (λq. ∃w. q = JKey (k div nn) (k mod nn) w) A qk"
  shows "rk_adv A ≤ (∑k<nn * Rn. sot_adv (seal_adv k True A) + sot_adv (seal_adv k False A))
     + real (nn * Rn) * (4 * (real qk / real CARD('m ⇒ 'f) + (real nn * (real qt / real CARD('m ⇒ 'f)) + real nn * (real qp / real CARD('sd)))))
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
```

Reading of the terms:

- `rk_adv A` (RK): the advantage of A in telling the key of the slot of `vs` from a random key, in the
  joint game with real payloads and no refusal, where the challenge is given once another value is
  decided.
- `nn = 3f+1`, `Rn` the rounds that have a round key; `k` numbers a layer, dealer `k mod nn`, round
  `k div nn`. `layer_step k b A` (RK): the difference between the hybrids that differ in that layer.
- `sot_game`, `sot_adv`: one-time secrecy of `seal`. The adversary names two payloads and a state, sees
  one payload sealed under a uniform key, guesses. `seal_adv k b A` is explicit: it draws the slot keys
  and a world, names the dealer's share of `vs` and the constant `None`, and runs `ot_red` of
  `Round_Layer` (the ideal layer game around `Rk`) on the sealed payload. This is `ot_adv (ot_red …)` of
  `layer_secrecy` with the payload drawn by the adversary instead of fixed in the locale; it is needed
  because the payload (a share) and the reduction depend on the slot keys, and an average of advantages
  is not an advantage.
- `2 * (qk/|F^m| + n·qt/|F^m| + n·qp/|seeds|)`: the guessing term of `layer_secrecy`, unchanged. `qp`
  counts A's pad-hash queries of the layer's round, `qt` its tag-hash queries of the layer's round and
  dealer, `qk` its key-hash queries of the layer's round and dealer, at any time in the run. A bound on
  all pad, tag and key queries of A gives all three for every k, but that implication is not stated as
  a lemma (CryptHOL's `interaction_bounded_by` has no monotonicity in the predicate that I found).
- `le`, `lg`: encapsulation under a generated key and the random-key generator terminate. They are
  needed because `layer_secrecy` wants a lossless adversary and `Rk` runs the challenge itself.
- The last term (RK): the number of slots times the IND-CCA advantage of the reduction of
  `Threshold_Release` against the KEM, for the adversary `sim True A` that runs the protocol with a
  constant in the layers for `vs`.

`layer_step_bound` in words: with `spent`, the layer numbered k holding the share or the constant
changes A's success by at most the one-time advantage of an explicit adversary against the sealing plus
twice the probability that one of A's hash queries names the layer's key input, a seat's share, or an
unopened seat's seed. The proof: `step_snt` restricts to the runs with the layer sent; if `fullS` holds
at the start no such run wins (`snt_zero`); otherwise `wgen_redraw` draws the layer's seeds and hashes
again, `sim_run` identifies the joint game on those runs with `layer_game` for `Rk`, and the parts of
`layer_secrecy`'s proof (`run_until_bad`, `ideal_bad`, `layer_game_run`, `ideal_ot`) are applied for
each value of the slot keys and of W' and averaged (`abs_bind_le`, `spmf_bind_le_const`).

Instance: `Round_Joint_Release_Instance.thy`, `ex_release_bound`: `round_key_release_bound` for the
instance of `Round_Joint_Instance` interpreted again as `exr` with three rounds (f = 1, `spent`; an
interpretation made before the new theorems existed does not receive them) and an adversary `exA` that asks one key-hash, one pad-hash and
one tag-hash query before any layer exists, corrupts a validator and asks for the challenge; it meets
every premise with `qp = qt = qk = 1`. No new locale was introduced.

## 2. The cold reader's questions

**Is there one theorem whose left side is the adversary's advantage against a losing slot's key in the
joint game and whose right side has only assumptions on primitives and counting terms?**
Yes: `round_key_release_bound`. Left: `rk_adv A`. Right: the one-time advantages of the explicit
adversaries `seal_adv k True A`, `seal_adv k False A` against `seal` for each of the (3f+1)·Rn layers;
(3f+1)·Rn · 4 · (qk/|F^m| + (3f+1)·qt/|F^m| + (3f+1)·qp/|seeds|); and the number of slots times the
IND-CCA advantage of an explicit adversary against the KEM. Premises: `spent`; A lossless; encapsulation
under a generated key and the random-key generator terminate; the three query counts. Nothing on the
right refers to a game of the construction itself.

**For which value of `spent`, and what does the code do today?** `spent = True`. HEAD keeps the pads
until the decision (`spent = False`); the working tree spends the round in `RoundBook::layer`
(`spent = True`), uncommitted (first section).

**What can the adversary corrupt and when?** Any seat at any time through the consensus event
`Corrupt`, up to f seats in total including those corrupted in the starting state `x0` (the Tendermint
model's bound). A corrupted seat gives: its share of every slot (`PShare`), its seeds of every round
(`JSeed`), and the pads it was granted as dealer for a round (`JGrant`) while it has not decided and,
with `spent`, has not sent its layer of that round. Seats corrupted in `x0` granted pads of their own
choice (`afalse`). The dealer of the layer under consideration may be corrupted before it votes (the
layer is then never sent by an honest dealer; the step is zero by `step_snt`) or after it has sent the
layer (its pads of the round are gone; its seed was in the layer; its share of `vs` is given, and the
inner theorem accounts for it).

**Which hash queries may it make before a layer is seen?** All three kinds, at any point of the run,
from the first query on. `Rk` holds the layer back and forwards the queries to the layer game's
oracles, which are defined from the start; the counts in the bound are over the whole run.

## 3. What is not covered

- The adversary picks the challenged value in advance (`vs` is a locale parameter). The sum over slots
  for an adversary that chooses during the run (RK §3) is not written.
- The inner term is the plain form (`coupled_secure_unchecked`), not the random-oracle form
  (`coupled_rom_stable`); `tendermint_locked_vote_sealed_once_decided_otherwise` is not reached.
- The premises count queries per layer. The reduction from one bound on all hash queries is not a
  lemma.
- A grant that did not arrive: every seat not corrupted in `x0` granted its true pads (RK §3). The
  stand-in pad is covered for one layer by `layer_secrecy` and not in the joint game.
- Seeds of different rounds are independent uniform values in the game; in the code they are SHAKE
  outputs of a master seed.
- The sealing is assumed one-time secret in the sense of `sot_adv` for the adversaries `seal_adv`; no
  instance for `pqtr_core::body` is given here.
- `rk_adv` is for a lossless A. Nothing is said about adversaries that may diverge.
- The RKC report records a limit of the layer itself ("the layer's collusion threshold is f", its §4).
  I did not read that section; the theorems here are for at most f corrupted seats, as the model has it.

## 4. What I did not read

- `/Users/ember/swarm/BRIEFS.md`, `~/loore-profile.txt`.
- `bft.rs` (`Node::layer_for`, `Node::decide`), `docs/reports/pqtr-roundkey.md`: not opened. Of
  `roundkey.rs` I read `RoundBook::receive`, `spend`, `erase_height`, `layer`, `layer_unspent` and the
  start of `make` in the working tree, and the head of `layer` at HEAD. Everything else about the code
  in this report is taken from RK's report (claimed by a document).
- The RKC report beyond its summary table and §1.
- `Coupled_ROM.thy`, `Dispute.thy`, `Secrecy_Adaptive.thy` beyond `exec_gpv_until`, `keep_keep`,
  `exec1_count_der`, `exec1_count_pad`; `Round_Layer.thy` lines 500 to 845 and 875 to 1225 (the proofs of
  the guessing bounds), `Round_Pad.thy` beyond line 80 and the definition of `mrg`,
  `Tendermint_Model.thy` beyond `tstep`, the invariant names and `step_mono`, `Coupled_Release.thy`
  beyond `prot_oracle`, `prot_game` and the outline.
- The theory `Round_Curious.thy` that the coordinator says is now in the tree.
- The papers. The sentences in §5 are written from the theorems, not checked against `main.tex`.

## 5. For the paper

Paper 1, the layer section, on top of RK §6. Replace the last two sentences of RK's "Limits" paragraph
("The step between the two … the harness destroys them at decision.") by:

> The step between the two is proved one layer at a time. For the layer of one dealer and one round,
> the game in which it holds the dealer's share and the game in which it holds a constant are the same
> program until the dealer sends that layer, and on the runs in which it is sent the joint game is the
> one-layer game played by an explicit adversary that holds the layer back until the dealer's vote and
> forwards the hash queries that name the layer, whenever they are asked (`sim_run`). So each layer
> costs the one-layer bound (`layer_step_bound`), and the advantage against the key of an outcome that
> has lost is at most the sum over the (3f+1)·R layers of two one-time advantages against the sealing,
> plus (3f+1)·R·4·(q_K + (3f+1)·q_T)/|F|^m + (3f+1)·R·4·(3f+1)·q_P/|seeds|, plus the bound of
> Section 5 (`round_key_release_bound`). Here q_P counts pad-hash queries of one round, q_T and q_K
> tag-hash and key-hash queries of one round and dealer. This needs a validator to destroy its pads of a
> round when it sends its layer of that round: a validator corrupted between its vote and its decision
> would otherwise hand over the key of a layer it has sent, and the sealing is committing.

State the last sentence as a rule of the protocol (the code follows it once the RKC change is
committed), not as a limit. The factor (3f+1)·R on the guessing terms comes from counting per layer;
with per-layer counts q(r, i) the theorem `layer_step_bound` gives the sum of the per-layer terms
instead.

## 6. Files, builds

In `S/rk2/` (S = the lane's scratchpad
`/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`):

| Built file | Lines | md5 (same on the server and in the scratch directory) |
|---|---:|---|
| `s1/Round_Joint_Step.thy` | 641 | 3ec5b40daf305ff0ae6f046d75e6e3e5 |
| `s2/Round_Joint_Sim.thy` | 803 | c0e02fd40e1e15ecc60a11e17cf48f32 |
| `s3/Round_Joint_Release.thy` | 272 | ef2e684a43f16e601aba0f337ea96a3e |
| `s3/Round_Joint_Release_Instance.thy` | 32 | 6210c19e061a4cae298d86078137ed81 |

`S/rk2/deliver/` holds the same four files with the import lines of the workshop tree (written by
`S/rk2/mkdeliver.sh`, a `sed` on the import line only) and `ROOT-lines.txt`. md5 of the delivered files:
`deliver/Round_Joint_Release_Instance.thy` c56cc146a4a8abd071a5d314a1f7fd7a;   `deliver/Round_Joint_Release.thy` c0ae108719138de51db403486af70795;   `deliver/Round_Joint_Sim.thy` 94e9bfd1cf542b96a7f45a9e8ab63fc6;   `deliver/Round_Joint_Step.thy` c0ab22160f055a96d7273c42e6231292;   `deliver/ROOT-lines.txt` 73f4d5d9ec8f450b6e7b314eef16a3b2;

Build (home server, lane helper, lane lock then a build slot), last green:
`./isa.sh -rk2 /home/hbox/lanes/consA-rest/rk2 a23 -b -d ../base -d ../rk -d . CAR_RK2_3`, log
`/home/hbox/lanes/consA-rest/rk2/build-a23.log`:

```
CAR_RK2_3: theory CAR_RK2_3.Round_Joint_Release 100% (2.009s cumulated time)
CAR_RK2_3: theory CAR_RK2_3.Round_Joint_Release_Instance 100% (0.735s cumulated time)
Finished CAR_RK2_3 (0:00:14 elapsed time, 0:00:21 cpu time, factor 1.46)
Finished at Tue Dec 22 14:44:36 GMT-5 2026
```

`CAR_RK2_3` is built on the heaps `CAR_RK2_2` (`Round_Joint_Sim`, finished in build a16, 14:32,
"Finished CAR_RK2_2 (0:00:22 elapsed time…)") and `CAR_RK2_1` (`Round_Joint_Step`, finished in build
a6, 13:23, "Finished CAR_RK2_1 (0:01:38 elapsed time…)"), which sit on RK's heap `CAR_RK_J`. The two
earlier files did not change after those builds (Isabelle reuses a heap only for unchanged sources, and
a23 did not rebuild them).

**Not done:** the four files under `Consensus_Release_A` in the workshop tree's `ROOT` (session names
`Consensus_Release_A`, `Consensus_Coupling`). The delivered files were not themselves built; they differ
from the built ones in one line each. Things a reader of the theories should know: inside
`Round_Joint_Sim` the simp rule `One_nat_def` is switched off in the context of the reduction, because
the layer game's parameters are written `3 * f + 1`, `2 * f + 1`; the constants `otR`, `lgR`, `bdR`
take two `TYPE` arguments (seed and tag types).

## 7. Processes, machines

Builds ran only on the home server through the lane helper (`isa.sh -rk2 … <tag>`, tags a1 to
a23), one at a time. I stopped no process. Build a4 had one proof step running for 95 s; it ended
by itself with the build. On the home server I removed two files of my own, stale copies of
`Round_Joint_Step.thy` and `Round_Joint_Sim.thy` at the top of `rk2/` from before the theories moved
into `s1/`, `s2/`. Nothing was built on the Mac. No Rust file was touched. `S/rk/`, `S/base/` and the
workshop tree (except this report) were not edited.
