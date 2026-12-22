# consA-rest, part RCPT: several challenges per recipient key; the whole cascade (item 6)

22 December 2026. Lane `consA-rest`, the parent's own part. Isabelle2026, AFP 2026-12-20. No Rust changed.

## The answer first

| Item | Status | Side that changed |
|---|---|---|
| Several challenge ciphertexts to one recipient key | **proved**: `recipient_multi`, `recipient_multi_cca` (theory `Recipient_Multi`) | proof |
| The whole cascade from the one-layer statement | **proved**: `cascade_unlinkable`, `cascade_unlinkable_layer` (theory `Cascade_Whole`): any number of honest buyers, the honest mixer at any position, `Cascade::hide` written out | proof |
| Instances | `Cascade_Instances`: `ex_cascade_whole` (locale `cascade`), `ex_recipient_multi` | |

Neither theorem has a premise on the adversary. Every reduction is a definition.

## 1. Several challenges per recipient key (`Recipient_Multi.thy`, in locale `recipient_cca`)

**Game** `mrcca_game b n 𝒜1 𝒜2 𝒜3 𝒜4`. The recipient's key pair comes from a fresh seed. Stage 1 sees the
public key and has the decryption oracle (`dec`, the whole result of `decrypt_as` on any (x, aad, c_R, body)).
Then n rounds, one per challenge. In a round the sender encapsulates with fresh coins; stage 2 sees the
recipient ciphertext and names x, the associated data and two messages (as in the single game: in the code x
holds the digest, and the digest covers the recipient ciphertext); stage 3 gets the body and has the decryption
oracle, which refuses every challenge made so far, this round's included, and answers everything else; it ends
with the state for the next round. Stage 4 turns the last state into the guess. One hidden bit selects the
first or the second message in every round.

```isabelle
theorem recipient_multi:
  "mrcca_adv n 𝒜1 𝒜2 𝒜3 𝒜4 ≤ (∑k<n. rcca_adv (R1 k 𝒜1 𝒜2 𝒜3) (R2 𝒜2) (R3 (n - Suc k) 𝒜2 𝒜3 𝒜4))"

corollary recipient_multi_cca:
  "mrcca_adv n 𝒜1 𝒜2 𝒜3 𝒜4 ≤ (∑k<n. rterm (R1 k 𝒜1 𝒜2 𝒜3) (R2 𝒜2) (R3 (n - Suc k) 𝒜2 𝒜3 𝒜4))"
  (* rterm ℬ1 ℬ2 ℬ3 = 2 * K.fail_prob + K.cca_adv (kB1 ℬ1) (kB2 True ℬ2 ℬ3) + K.cca_adv (kB1 ℬ1) (kB2 False ℬ2 ℬ3)
       + prf_adv (pD True ℬ1 ℬ2 ℬ3) + prf_adv (pD False ℬ1 ℬ2 ℬ3) + dem_adv (dE1 ℬ1 ℬ2) (dE2 ℬ3),
     the right-hand side of recipient_cca_secrecy *)

lemma single_is_multi:
  "mrcca_game b (Suc 0) 𝒜1 𝒜2 𝒜3 return_spmf = rcca_game b 𝒜1 𝒜2 𝒜3"
```

- `rcca_adv` is the single-challenge advantage of `Recipient_CCA`. The adversary for round k (`R1 k`, `R2`,
  `R3 (n − k − 1)`) plays the k rounds before the challenge itself with the first messages and the rounds
  after it with the second, sealing with the public key, and passes decryption queries on through a filter
  that refuses the challenges it made (`flt`). It runs each given stage once per round. No guess is drawn and
  nothing is divided: the cost is the sum of n terms.
- In words, with `recipient_multi_cca`: for n ciphertexts to one recipient key the advantage is at most n
  times (2 fail_prob + 2 KEM IND-CCA + 2 PRF(combine) + one-time IND-CCA of the body), each term for an
  explicit adversary.
- `single_is_multi`: the single game is the one-round game, so nothing was lost in the restatement.

**Proof.** `exec_grounds`: the rounds, written as a program against a decryption oracle (`gsteps`), run to the
game's rounds (`rsteps`) whenever the filter in front of the oracle is the game's refusing oracle (`ans_pre`
for the oracle of stage 1, which answers everything; `ans_post` for the oracle after the challenge). `red_hyb`:
the single game for the round-k adversary is the hybrid with k first-message rounds, one round with the game's
bit and the rest second-message rounds, as an equality. `telescope_abs` over the n + 1 hybrids.

**Against the code** (`crates/pqtr-sched/src/envelope.rs`, `Access::encrypt_to`, `decrypt_as`): one long-lived
recipient key, any number of senders. A query is (x, aad, c_R, body) with x free, although in the code x is
fixed by the wraps and the releases; that gives the adversary more. The model's sender draws fresh coins per
ciphertext, as `encrypt_to` does.

**Not covered.** Recipient anonymity (whether two ciphertexts are for the same recipient). The number of
rounds is fixed at n; an adversary that wants fewer pads with rounds it ignores. The other direction (the
recipient without a qualified set) is the late-corruption theorem's subject.

## 2. The whole cascade (`Cascade_Whole.thy`, locale `cascade`)

**What was abstract before.** `cascade_layer_unlinkable` is about one honest mixer and two buyers; the payload
of the honest layer (`pay`) and the outer layers were abstract functions, identified with the code's nested
sealing by inspection, and the cascade itself was not defined.

**Model.** Locale `cascade` is `mixer` plus: the buyer's bytes `bs_gen`; the layer coins
`lc k cm j` (the code's SHAKE256(label, k, cm, j)); `emb`, which writes an item as a payload; `cmm`, which
writes a commitment as the innermost payload; `nb` mixers before the honest one and `na` after it.

```isabelle
primrec hl :: "'pk list ⇒ nat ⇒ 'bs ⇒ 'cm ⇒ 'msg" where        (* Cascade::hide for the mixers from index j on *)
  "hl [] j k cm = cmm cm"
| "hl (pk # ks) j k cm = emb (item pk (lc k cm j) (hl ks (Suc j) k cm))"
```

Assumptions of the locale: `bs_gen` is lossless; `pay_valid`: two payloads of the honest layer made with the
same later keys are a valid message pair. In the code `valid_msgs` is equal length, a commitment is 32 bytes
and every layer adds the same number of bytes (`Cascade::hidden_len`), so it holds there. The one-layer
setting is a sublocale (`L: cascade_layer` with the expansion `xp k cm = (lc k cm nb, the coins of layers
0..nb−1, the coins of layers nb+1..nb+na)` and `py ik oi cm` the nested layers of the later keys);
`inner_eq` and `full_eq` say that `hl` over all the mixers is the outer layers around the honest layer's item
around `py`.

**Game** `ngame`. The honest mixer's key from a fresh seed. Stage 1 sees it and names the keys of the nb
mixers before and the na mixers after, a list of commitments (one per honest buyer, any number) and a list of
swaps of two buyers. Every buyer draws fresh bytes and posts `hl (before @ honest # after) 0 k cm` for its
commitment. Stage 2 sees every posted value in buyer order and chooses the batch the honest mixer is handed.
If the batch holds all the buyers' items as they reach the honest mixer, or none of them, stage 3 sees the
set of results of the honest mixer on the whole batch (`dec` of every item: the code's sorted list without
repeats is a function of that set, and the set also holds the failures, which the code drops). The adversary
plays every other mixer, so it needs nothing else: it holds their keys. `nadv T`: the advantage in telling
"buyer i hides the i-th commitment" from "the buyers hide the commitments after the first T swaps".

```isabelle
theorem cascade_unlinkable:
  "nadv T 𝒜1 𝒜2 𝒜3 ≤ (∑t<T. L.cadv (N1 t 𝒜1) (N2 t 𝒜2) 𝒜3)"

corollary cascade_unlinkable_layer:
  "nadv T 𝒜1 𝒜2 𝒜3 ≤ (∑t<T. lterm (N1 t 𝒜1) (N2 t 𝒜2) 𝒜3)"
  (* lterm ℬ1 ℬ2 ℬ3 = L.xadv (L.xD1 True True ℬ1) (L.xD2a True ℬ2 ℬ3) + L.xadv (L.xD1 False True ℬ1) (L.xD2b True ℬ2 ℬ3)
       + L.xadv (L.xD1 True False ℬ1) (L.xD2a False ℬ2 ℬ3) + L.xadv (L.xD1 False False ℬ1) (L.xD2b False ℬ2 ℬ3)
       + mix_adv (L.cA1 ℬ1) ℬ2 ℬ3,   the right-hand side of cascade_layer_unlinkable *)
```

- `L.cadv` is the advantage in the one-layer game of `Cascade_Layer`. The adversary for swap t (`N1 t`,
  `N2 t`) names the two commitments the swap exchanges, hides every other buyer's commitment itself, wraps the
  two challenge items in the earlier layers from the earlier layers' coins the one-layer game hands it, and
  passes the batch on if it holds all buyers' items or none.
- Any reassignment of N commitments to N buyers is a product of at most N − 1 swaps, so T = N − 1 covers
  every permutation; that count is not a lemma here (the game takes the swaps as given).
- In words, with `mixer_unlinkable_cca` substituted into `mix_adv`: per swap, four advantages against the
  expansion of the buyer's bytes (a PRF keyed by the 32 bytes, asked at one commitment and every layer
  index), 8 fail_prob, four KEM IND-CCA, four PRF(combine) and two one-time IND-CCA advantages of the body.

**Proof.** `step_game`: for a swap that names two different buyers, the one-layer game for (`N1 t`, `N2 t`) is
the many-buyer game restricted to that case, with the assignment before or after the swap by the game's bit,
as an equality (`cT_step`: the two fresh draws of the one-layer game are two entries of the buyers' sampler,
`sampf_update_bind`; `mtail_n2`: the all-or-none condition implies the one-layer game's both-or-neither
condition). `step_adv`: on the other outputs of stage 1 the two hybrids are the same experiment, so the
difference is the one-layer advantage exactly (`bind2_split_if`). `telescope_abs` over the T + 1 hybrids.

**Against the code** (`crates/pqtr-sched/src/mint.rs`).

| Code | Model |
|---|---|
| `Cascade::hide`: for i from the last mixer to the first, layer coins SHAKE256(LAYER, coins, commitment, i), `kem::encapsulate` to mixer i, body sealed under `layer_key(ss, ct)` with associated data LAYER, item = ct ‖ sealed | `hl`; `item pk r m` of locale `mixer` with x = c and the fixed associated data `la` |
| `Mixer::peel`: open every item of the batch, drop failures and repeats, sort, erase the key | the set of `dec sk (toq it)` over the batch; one batch per key (the game has one) |
| `Cascade::open`: the mixers in turn | the adversary is every mixer but one and chooses the honest mixer's batch |
| `validate_public_key` on each mixer key | not modelled: the other keys are any values the adversary names |

**Not covered.**
- **Dropping.** A batch with some but not all honest items ends the game. The honest mixer cannot tell honest
  items from others and would open such a batch; the adversary then learns which commitment is missing, that
  is, the link for the buyer it dropped. The module text's answer is that buyers whose keys are missing
  discard the list and buy again with fresh keys; the game gives no credit for a link to a key that is then
  never spent, and says nothing about whether buyers do discard.
- Robustness (any mixer can stop the cascade), and that a mixer kept every item.
- The output as a sorted list without repeats; an item that fails to open is in the adversary's view here.
- More than one batch per mixer key (the code erases the key after one).
- `validate_public_key`; the byte lengths behind `pay_valid`.

## 3. Files and build

| File | Lines | Imports | md5 (as delivered) |
|---|---:|---|---|
| `Recipient_Multi.thy` | 335 | `Recipient_CCA` | `80c4f1c7f685de7e086e1b8e07ab07c3` |
| `Cascade_Whole.thy` | 484 | `Cascade_Layer` | `d3fd5c06ad352159f565ffc8446e6b93` |
| `Cascade_Instances.thy` | 30 | `Cascade_Whole`, `Recipient_Multi`, `Leaf_Instances` | `da7f4cf1eb4f52c846020ad8dfbf0174` |

Lane-private build on the Mac (session `CAR_RCPT_1` on `CAR_A`, the frozen snapshot of all 34 theories; the
built files differ from the delivered ones in the `CAR_A.` qualifier of three import lines):

```
Finished CAR_RCPT_1 (0:00:10 elapsed time, 0:00:08 cpu time, factor 0.86)
Finished at Tue Dec 22 05:19:12 GMT-5 2026
```

Stopped by this part: its own build `c2` on the Mac (PID 55895, `timeout 2h … isabelle build … CAR_RCPT_1`,
read with `ps` first), a rewrite that looped at `step_adv`; stopped by its PID-file group.

## For the paper

- Recipient mode: "For n ciphertexts to one recipient key, with the recipient's decryption of every other
  ciphertext throughout, the advantage is at most n times the single-ciphertext bound (machine-checked:
  `recipient_multi_cca`)." Recipient anonymity is not claimed.
- Mixer cascade: "With one honest mixer at any position of the cascade and the adversary playing every other
  mixer, seeing every hidden value and choosing the honest mixer's batch, no reassignment of the honest
  buyers' commitments is detected except with advantage at most N − 1 times the one-layer bound, for N honest
  buyers (machine-checked: `cascade_unlinkable_layer`; `Cascade::hide` is written out in the model)." Keep the
  limit: an adversary that drops an honest buyer's item learns that buyer's link; the buyer must then discard
  the list. Not robust.
