# consA-sync, part LEAF: the seed hashes (gap 2, static half) and keys that open others' ciphertexts (gap 6)

22 December 2026. Fork LEAF of lane `consA-sync`. Isabelle2026, AFP 2026-12-20.

## The answer first

| Item | Side that changed | Status |
|---|---|---|
| 2a. Which part of the ML-KEM seed the encapsulation key depends on | neither; checked | d, the first 32 bytes. z, the last 32, enters the decapsulation key only. FIPS 203 and libcrux-ml-kem 0.0.13 quoted below. |
| 2b. Leaf hiding in the random-oracle model | proof | **machine-checked**, inside 2c: the hash is a random function the adversary queries; the bound is (atoms + hash queries)/\|Z\| per honest atom. |
| 2c. Static secrecy with the seed hash in the public key | proof | **machine-checked**: `leaf_secrecy` (fresh seeds) and `leaf_ggm_secrecy` (tree-derived seeds). Ends in IND-CPA of the KEM whose public key is ek alone. One hiding term per honest atom and bit, not eight. |
| 2d. Seed hash on keys that members decapsulate with | code (by the parent, pqtr `1b21b90`) | No theorem: the CPA lemma does not transfer, and Aggregate leaves no longer hold a seed hash. |
| 6. Recipient key with a decryption oracle | proof | **machine-checked**: `recipient_cca_secrecy`, from IND-CCA of the KEM, a PRF and one-time IND-CCA of the body. Code unchanged. |
| 6. Mixer key | proof | **machine-checked**: `mixer_unlinkable` (independent coins) and `cascade_layer_unlinkable` (coins expanded from the buyer's 32 bytes, as the code does). One honest mixer, two honest items. |

All six new theories build (lane-private sessions on the bench host, and once more together under the import lines
as delivered; see Build). No Rust file was changed by this part.

## 2a. The fact about the seed

**FIPS 203** (August 2024; fetched from nvlpubs.nist.gov, sha256 of the PDF begins `fe1f12f32a7e44ec`).

> Algorithm 16 ML-KEM.KeyGen_internal(d, z)
> Input: randomness d ∈ B^32. Input: randomness z ∈ B^32.
> 1: (ek_PKE, dk_PKE) ← K-PKE.KeyGen(d)
> 2: ek ← ek_PKE
> 3: dk ← (dk_PKE ‖ ek ‖ H(ek) ‖ z)
> 4: return (ek, dk)

> The decapsulation key consists of the decryption key of K-PKE, the encapsulation key, a hash of the
> encapsulation key, and a random 32-byte value. This random value will be used in the "implicit rejection"
> mechanism of the internal decapsulation algorithm (Algorithm 18).

> Algorithm 13 K-PKE.KeyGen(d). Input: randomness d ∈ B^32. 1: (ρ, σ) ← G(d ‖ k)

> Algorithm 18 ML-KEM.Decaps_internal(dk, c) … 4: z ← dk[768k + 64 : 768k + 96] … 7: K̄ ← J(z ‖ c) …
> 9: if c ≠ c′ then 10: K′ ← K̄

**The code.** `libcrux-ml-kem` 0.0.13, `src/ind_cca.rs:228-229`, in `generate_keypair(randomness: &[u8; 64])`:

```rust
let ind_cpa_keypair_randomness = &randomness[0..CPA_PKE_KEY_GENERATION_SEED_SIZE];   // 32
let implicit_rejection_value = &randomness[CPA_PKE_KEY_GENERATION_SEED_SIZE..];
let (mut ind_cpa_private_key, public_key) = crate::ind_cpa::generate_keypair::<…>(ind_cpa_keypair_randomness);
let mut secret_key_serialized = serialize_kem_secret_key::<…>(&ind_cpa_private_key, &public_key, implicit_rejection_value);
```

`pqtr-sched/src/master.rs`: `seed_from` is 64 bytes of SHAKE256 over the tree leaf, the member and the tag;
`commit_ticketed` computes `seed_hash = keccak(&[seed.as_ref()])` and `kem::generate_key_pair(*seed)`, and commits
`slot_leaf(member, tag, seed_hash, keccak(pk))`. `src/tickets.rs`: a ticket's leaf is
`keccak("pqtr/v2/ticket-seed-leaf", j, seed)`; the tag's leaf holds a commitment to the Merkle root of the 2^bits
seed leaves, and a release shows leaves with a multiproof.

So: the seed is d ‖ z, ek is a function of d, and z is used for nothing but the rejection value. A party that
never decapsulates under a key never evaluates anything on z except the seed hash.

## 2b, 2c. Static secrecy with the seed hash published (`Leaf_Hiding.thy`, `Leaf_Hiding_GGM.thy`)

**Model.** Locale `secrecy_leaf` is the setting of `Secrecy_ROM` (same formula, opened set, rogue atoms, derivation
oracle) with three changes that follow the code:
- a seed is a pair (d, z): `seed_gen = pair_spmf d_gen (spmf_of_set UNIV)`, key generation
  `λσ. (ekf (fst σ), skf σ)`. That ek depends on d alone is in the shape of the locale; it is what §2a shows;
- every public key is a pair (ek, label). Rogue keys and the header are over pairs;
- the hash is a uniformly random function F : tw × d × z → label. Both stages of the adversary query it through an
  oracle beside the derivation oracle (`por (hor F) ro`). The label of atom a is `F (tw a, seed a)`; `tw a` is
  the public value hashed with the seed (nothing for a plain key, the ticket index for a ticket key).

Game `lgame b`: fresh seeds for every listed atom, uniform F, stage 1 gets all labelled keys and the opened seeds,
the challenge is that of `rom_game`, stage 2 gets the ciphertext. `ladv` is the difference between b = True and
b = False.

```isabelle
theorem leaf_secrecy:   (* locale secrecy_leaf *)
  assumes l1: "⋀P os. lossless_gpv ℐ_full (𝒜1 P os)" and l2: "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)"
    and hq: "⋀b Pe os u F r. r ∈ set_spmf (lrun True b 𝒜1 𝒜2 Pe os u F) ⟹ finite (snd r) ∧ card (snd r) ≤ qH"
    and qb: <at most q points of the derivation oracle in any run>
  shows "ladv 𝒜1 𝒜2 ≤ P.rom_bound q (W1 𝒜1) (W2 𝒜2)
      + 2 * (real (length hs) * (real (length atoms + qH) / real CARD('z)))"

theorem leaf_ggm_secrecy:   (* locale secrecy_leaf_ggm *)
  shows "lggm_adv 𝒜1 𝒜2 ≤ P.rom_bound q (W1 (with_aux 𝒜1)) (W2 𝒜2)
      + 2 * (real (length hs) * (real (length atoms + qH) / real CARD('z)))
      + T.gbF forest (lggm_dist True 𝒜1 𝒜2) + T.gbF forest (lggm_dist False 𝒜1 𝒜2)"
```

- `P.rom_bound` is the bound of `rom_secrecy` for the setting **without labels**: its KEM has public key `ekf d`,
  so its `cpa_adv` terms are plain IND-CPA of ML-KEM. `W1`, `W2` are definitions: the adversary that draws the
  honest labels and the hash function itself, hashes the opened seeds, and answers the hash queries (`cv`,
  `inline`).
- `hs` is the list of honest listed atoms, `qH` a bound on the hash points asked in any run, `'z` the type of z
  (2^256 values for ML-KEM).
- The second theorem takes the seeds from the members' GGM trees with the cut values given to stage 1, exactly
  as `ggm_secrecy` does, and costs the same two forest terms.

**Count of hiding terms.** Audit-4-astra P1-9 counted eight hiding terms per honest leaf occurrence when
`labelled_cpa` is substituted into `rom_bound`. Here the hash is removed once, in the outer game, before any
hybrid: one term per honest atom and challenge bit, each (|atoms| + qH)/|Z|. The |atoms| part is the chance
that two listed atoms have the same hash point.

**Proof.** (`hop_fixed`, `bad_bound`, `clash_bound`, `ideal_plain`.)
1. A uniform function is a uniform function overwritten at the honest atoms' points with independent uniform
   values (`fun_resample_list`). For seeds with distinct points the labels are then those independent values
   (`lab_resampled`).
2. The run against the overwritten function and the run against the function itself are the same experiment
   until the adversary asks a point of an honest atom (`exec_hor_stop`, `lrun_agree`, `until_bad`).
3. In the second run nothing depends on an honest z: the key is `ekf d`, the label is an independent value, the
   seed is not opened. So each honest atom's point is among the at most qH asked points with probability at
   most qH/|Z| (`seed_hit`), and a union bound over `hs` gives `bad_bound`.
4. The second run is `rom_game` of the unlabelled setting for `W1`, `W2`, as an equality (`ideal_plain`).

The reusable part, for the adaptive game and for tickets: `fun_resample`, `fun_resample_list`, the logging hash
oracle beside any other oracle (`hor`, `hor_stop`, `por`, `exec_hor_stop`, `exec_hor_hit`, `exec_cv`), `z_guess`,
`seed_hit`.

**What it assumes that the code does not prove.** The seed hash (Keccak-256 on 64 bytes, or with the ticket label
and index) is a random function independent of the hash calls inside ML-KEM (SHA3-512, SHAKE), of the seed
derivation (SHAKE256) and of the derivation oracle. The Merkle nodes over the leaves are Keccak-256 on other
inputs (`"pqtr/v1/node"` and two hashes, `"pqtr/v2/slot-leaf"` …), all of public values, so the adversary
computes them with its oracle; they are counted in qH.

**What it does not cover.**
- Corruption after the ciphertext (fork ADAPT's `adaptive_secrecy`; the generic lemmas above are there for it).
- Tickets: `ticket_static_secrecy` still carries `lh_adv` terms through `labelled_cpa`. With `tw` the ticket
  index, `secrecy_leaf` models a ticket key's leaf, and giving every leaf is at least the published root and any
  multiproof; but the ticket theorem's game is `leak_game`, not `rom_game`, and the step was not redone for it.
- Stage 1 must now be lossless too (`l1`); `rom_secrecy` needs that of stage 2 only.
- A key that its owner decapsulates with before the seed is released (§2d).

## 2d. Keys that members decapsulate with

The lemma does not transfer. Decapsulation evaluates J(z ‖ c) on a malformed ciphertext, and in summed release a
member's sum contains the pad derived from that value for any ciphertext a batch builder supplies. A statement
would need the KEM opened up: decapsulation as a core function of d with rejection value J(z, c), J and the seed
hash both random oracles, the bad event "the hash asked at (d, z) or J asked at (z, ·)", on top of IND-CCA of a
KEM with a private rejection function. That is not a black-box consequence of IND-CCA of ML-KEM. The parent
removed the seed hash from Aggregate leaves instead (pqtr `1b21b90`): their seeds are never released, so the hash
committed to nothing anyone opens. The route M game's `kem_pk σ` is then what the code publishes for those keys.

## 6. The recipient key (`Recipient_CCA.thy`)

**What the code gives an attacker.** `Access::decrypt_as` (`src/envelope.rs`) takes any ciphertext and releases,
checks the policy layer, decapsulates the recipient ciphertext c_R with the recipient's key, derives the body key
`SHAKE256("pqtr/v2/recipient-body", K, ss, h)` and opens the body. The recipient's key is long-lived. What the
recipient's application does with the plaintext or the error is outside the library. `recipient_secrecy`
(theory `Modes`) has no such oracle and assumes IND-CPA.

**Game** `rcca_game b 𝒜1 𝒜2 𝒜3` (locale `recipient_cca` = `recipient` + the body's decryption function):
1. Key pair from a fresh seed. Stage 1 sees the public key and has the oracle `dec sk (x, aad, c, body) =
   aead_dec (combine x (decaps sk c)) aad body`, on anything. x (message key and digest) is free in a query; in
   the code it is fixed by the wraps and releases, so the adversary here has more.
2. The sender encapsulates with fresh coins. Stage 2 sees c and names x, the associated data and two messages.
   It has no oracle: in the code c and the body leave the sender together.
3. Stage 3 sees the body and has the oracle, refused on the challenge (x, aad, c, body) only.

```isabelle
theorem recipient_cca_secrecy:
  "rcca_adv 𝒜1 𝒜2 𝒜3 ≤ 2 * K.fail_prob
     + K.cca_adv (kB1 𝒜1) (kB2 True 𝒜2 𝒜3) + K.cca_adv (kB1 𝒜1) (kB2 False 𝒜2 𝒜3)
     + prf_adv (pD True 𝒜1 𝒜2 𝒜3) + prf_adv (pD False 𝒜1 𝒜2 𝒜3)
     + dem_adv (dE1 𝒜1 𝒜2) (dE2 𝒜3)"
```

- `K.cca_game` (added to locale `kem`'s context in this theory): key pair from a fresh seed, adaptive
  decapsulation queries before the challenge, one real-or-random challenge with fresh coins, adaptive
  decapsulation queries after it, refused on the challenge ciphertext. This is IND-CCA2 of the KEM.
- `prf_game`: `combine` keyed by a uniform KEM secret against a uniformly random function, adaptive queries.
- `dem_game`: one encryption under a fresh uniform body key, then decryption queries under that key, refused on
  the challenge (one-time IND-CCA of the body; the code's body is an AEAD with key commitment).
- `K.fail_prob`: a fresh key pair does not decapsulate a fresh encapsulation to it.
- No hypothesis on the adversary. Every reduction is a definition (`kB1`, `kB2`, `pD`, `dE1`, `dE2`, built from
  one-query converters `via`).

The mode is not changed: with the oracle, IND-CPA of the KEM would not be enough, and ML-KEM is the IND-CCA KEM
the code already uses. New locale assumption: `bk_gen = spmf_of_set UNIV` (the body key is uniform), needed to
resample one value of the random function.

**Not covered.** The other direction (the recipient without a qualified set) is fork ADAPT's subject. Several
challenge ciphertexts to one recipient key (a hybrid; not written). Recipient anonymity.

## 6. The mixer key (`Mixer_CCA.thy`)

`Mixer::peel` (`src/mint.rs`) opens every item of one batch with the mixer's key, drops what does not open and
what repeats, sorts, erases the key. An item is the recipient construction with x = c and fixed associated data.
The batch is whatever the previous party hands over, so the mixer decapsulates ciphertexts others chose, once.

**Game** `mix_game b` (locale `mixer` = `recipient_cca` + AEAD correctness `dec_enc`): stage 1 sees the mixer's
public key and names two payloads; two items with fresh coins hold them, in order (b) or swapped; stage 2 sees
both items and chooses the batch; stage 3 gets the set of opened results of the whole batch. A batch that holds
exactly one of the two honest items ends the game (the module text says a mixer does not protect against that:
buyers whose keys are missing discard the list).

```isabelle
theorem mixer_unlinkable:
  "mix_adv 𝒜1 𝒜2 𝒜3 ≤ 4 * K.fail_prob
     + rcca_adv (mA1 𝒜1) mA2 (mA3 True 𝒜2 𝒜3) + rcca_adv (mA1 𝒜1) mA2 (mA3 False 𝒜2 𝒜3)"
```

and `mixer_unlinkable_cca` with `recipient_cca_secrecy` substituted. The constructed recipient adversaries ask no
query before the challenge and one list of queries after it.

**The coins as the code makes them (`Cascade_Layer.thy`).** `Cascade::hide` takes 32 uniform bytes k from the
buyer and uses SHAKE256(label, k, commitment, j) as the coins of layer j. ML-KEM's coins are the encapsulated
message, so every mixer learns the coins of its own layer. Locale `cascade_layer` adds to `mixer`:
`expand k cm = (coins of the honest mixer's layer, coins of the layers before it, coins of the layers after it)`
and `pay ik oi cm`, the payload of the honest layer (the item of the later layers, made with the later mixers'
keys `ik`). Game `cgame b`: the adversary sees the mixer's key and chooses `ik` and two commitments; two buyers
with fresh bytes hide them in order (b) or swapped; the adversary gets both items as they reach the mixer **and
the earlier layers' coins of each**, chooses the batch, and sees the output.

```isabelle
theorem cascade_layer_unlinkable:
  "cadv 𝒜1 𝒜2 𝒜3 ≤ xadv (xD1 True True 𝒜1) (xD2a True 𝒜2 𝒜3) + xadv (xD1 False True 𝒜1) (xD2b True 𝒜2 𝒜3)
     + xadv (xD1 True False 𝒜1) (xD2a False 𝒜2 𝒜3) + xadv (xD1 False False 𝒜1) (xD2b False 𝒜2 𝒜3)
     + mix_adv (cA1 𝒜1) 𝒜2 𝒜3"
```

`xgame`: for one commitment of the adversary's choice, the whole triple `expand k cm` under fresh bytes against
three independent values (`egen`). That is the assumption on SHAKE256 here: a pseudorandom function keyed by
the 32 bytes, asked at one commitment and every layer index. All three parts have to be replaced, not only the
honest layer's coins: the earlier layers' coins stay with the item and the later ones are in the payload, so a
relation between them would link the two. `cA1` is the mixer-game stage 1 that draws the other layers' coins
itself and names the two payloads; `mix_adv (cA1 𝒜1) 𝒜2 𝒜3` is then bounded by `mixer_unlinkable_cca`.

**Not covered.** The cascade as a whole is not defined in Isabelle: several mixers in sequence, more than two
honest buyers (a hybrid over pairs), the sort and the dropped repeats as a list, robustness. `pay` is an
abstract function: that it is the code's nested sealing is by inspection. An item that fails to open is in the
adversary's view here and is silently dropped in the code.

## Files

In `docs/papers/consensus-release/isabelle/`, not committed. Import order for session `Consensus_Release_A`,
after `Instances`:

| File | Lines | Imports | Content |
|---|---:|---|---|
| `Leaf_Hiding.thy` | 774 | `Secrecy_ROM` | `fun_resample_list`, the logging hash oracle, `seed_hit`, **`leaf_secrecy`** |
| `Leaf_Hiding_GGM.thy` | 121 | `Leaf_Hiding`, `Secrecy_GGM` | **`leaf_ggm_secrecy`** |
| `Recipient_CCA.thy` | 400 | `Modes`, `Leaf_Hiding` | `K.cca_game`, one-query converters, **`recipient_cca_secrecy`** |
| `Mixer_CCA.thy` | 394 | `Recipient_CCA` | **`mixer_unlinkable`**, `mixer_unlinkable_cca` |
| `Cascade_Layer.thy` | 248 | `Mixer_CCA` | **`cascade_layer_unlinkable`** |
| `Leaf_Instances.thy` | 57 | `Instances`, `Leaf_Hiding_GGM`, `Cascade_Layer` | `ex_leaf`, `ex_leaf_ggm`, `ex_recipient_cca`, `ex_mixer`, `ex_cascade` |

`Modes.thy`: six lines of text added to the recipient section, pointing to `Recipient_CCA` and `Mixer_CCA`. No
formal content changed.

`ROOT` is not edited by this fork (the six names go into `Consensus_Release_A` in the order of the table).
`Tickets.thy` and `Instances.thy` are untouched: the new locales' instances are in `Leaf_Instances.thy`
(trivial primitives over GF(3329), z a bit, a two-of-two policy with one rogue atom, the tree of `ex_ggm`).

## Build

Bench host, Isabelle2026, `threads=6`, 16G cap, one build at a time behind the lane lock. Directory
`persvati:/home/ember/mdpool/isabelle/work/consA-sync/leaf/`.

```
build-5.log   CSY_LEAF: theory CSY_LEAF.Leaf_Hiding 100% (77.461s cumulated time)
              CSY_LEAF: theory CSY_LEAF.Leaf_Hiding_GGM 100% (7.042s cumulated time)
              Finished CSY_LEAF (0:01:49 elapsed time, 0:00:48 cpu time, factor 0.45)
build-8.log   CSY_LEAF2: theory CSY_LEAF2.Mixer_CCA 100% (4.111s cumulated time)
              CSY_LEAF2: theory CSY_LEAF2.Cascade_Layer 100% (2.566s cumulated time)
              CSY_LEAF2: theory CSY_LEAF2.Leaf_Instances 100% (2.520s cumulated time)
              Finished CSY_LEAF2 (0:00:16 elapsed time, 0:00:26 cpu time, factor 1.65)
build-9.log   CSY_LEAF_R: theory CSY_LEAF_R.Leaf_Hiding 100% (26.297s cumulated time)
              CSY_LEAF_R: theory CSY_LEAF_R.Leaf_Hiding_GGM 100% (7.926s cumulated time)
              CSY_LEAF_R: theory CSY_LEAF_R.Recipient_CCA 100% (29.809s cumulated time)
              CSY_LEAF_R: theory CSY_LEAF_R.Mixer_CCA 100% (14.056s cumulated time)
              CSY_LEAF_R: theory CSY_LEAF_R.Cascade_Layer 100% (13.728s cumulated time)
              CSY_LEAF_R: theory CSY_LEAF_R.Leaf_Instances 100% (8.535s cumulated time)
              Finished CSY_LEAF_R (0:01:37 elapsed time, 0:01:17 cpu time, factor 0.79)
              Finished at Tue Dec 22 04:27:09 GMT-5 2026
```

- `CSY_LEAF` (parent `CSY_A`, the frozen snapshot of all 19 theories) and `CSY_LEAF2` (parent `CSY_LEAF`) are
  the working sessions, with session-qualified imports.
- `CSY_LEAF_R` (parent `CSY_Base`) is the rehearsal: the six files **as delivered to the workshop tree**, with
  their unqualified import lines, in one directory with the frozen snapshot's theories, so they load beside
  `Instances`, `Tickets`' ancestors and each other in one session. Only `Threshold_MLKEM_Release.` in the
  snapshot's own imports reads `CSY_T.` there.
- Not built by this part: `Consensus_Release_A` under its own name (the parent's gap 7), and the six files
  against the workshop tree's current `Route_M_CCA`, `Tickets` and `Modes` (changed by other parts after the
  snapshot; none of the six imports a name that changed, and the `Modes` change is text).

md5 of the delivered files:

```
8d7e4bfb3bf6a8ea0a97493a6525360b Leaf_Hiding.thy
4b6e6294ed06831f87f9c01b79e42227 Leaf_Hiding_GGM.thy
dfd5829f05c36345c58c828082b2e689 Recipient_CCA.thy
28a47a939bab34591516bdbd229050dd Mixer_CCA.thy
ea71c7977a30a54d284ad847803949d3 Cascade_Layer.thy
ac9d257dd8ff5d72aee355e4c88e9bd9 Leaf_Instances.thy
```

Stopped by this part on the bench host: its own `build-6` (a looping `by`), first by the PID-file group, which
with the build script as it then was left the prover running; the parent stopped the `timeout` process (2740630)
and this part the prover (2748042), each by exact PID after reading its command line and working directory.

## Not done

- Tickets over the random-oracle hash (§2c, "What it does not cover"); the adaptive game with labels (the
  lane's adaptive part).
- The whole cascade; several challenges to one recipient key.
- No Rust file was changed by this part, so it ran no tests and no mutation runs. Gap 6 is closed on the proof
  side: the code already uses an IND-CCA KEM and an authenticated, key-committing body for both paths.
- pqtr: `docs/reports/pqtr-tickets-proof.md` and `papers/silent-release/OUTLINE-NOTES.md` are committed
  (`da91b9a`). The section added to `docs/reports/pqtr-a-2.md` is in the working tree, uncommitted, because the
  file also carries another part's uncommitted section.
