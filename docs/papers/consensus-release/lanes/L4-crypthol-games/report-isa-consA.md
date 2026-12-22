# Construction A in Isabelle/CryptHOL, brought up to pqtr-sched as built

21 December 2026. Lane `isa-consA`.

## The answer first

**Is construction A's static secrecy and agreement now proved for the code as built, and what does the proof assume about the hash and the KEM?**

- **Agreement: yes**, for a model that follows `Access::open` step by step (admission by key regeneration, first-k plan, interpolation, re-encryption of every wrap, body). No `sorry`.
  - Hash: nothing for two openers of the same policy and context. For openers with different policies, one collision of the header map (policy digest and context digest).
  - KEM: no decapsulation failure on the K-derived coins, for a key pair whose seed the adversary chose. This is a "find a failing ciphertext" game, not IND-CPA. The step "in the random-oracle model this is at most about q·δ" is **not** proved.
- **Static secrecy: yes in the random-oracle model, with four modelling gaps** listed in "What is not covered". No `sorry`.
  - Hash: the K-derivation X(label ‖ K ‖ h ‖ index) is one random oracle on (K, h) that returns the whole tuple (all gate coefficients, all leaf coins, the body key). The header digest is an arbitrary function. Keccak/Merkle play no role in secrecy.
  - KEM: IND-CPA with seeded key generation and fresh coins, one term per leaf and challenge bit. No IND-CCA: no party decapsulates on request.
  - Also assumed, as explicit advantage terms: the wrap mask is one-time secure under a uniform KEM key; the body is one-time indistinguishable under a fresh body key.
  - The adversary must be lossless in stage 2 and ask at most q oracle points per run (stated as a premise on the runs, not derived from `interaction_bounded_by`).
- **Evidence soundness: yes**, with Keccak as one function on four preimage kinds. DuplicateSlot and FraudProof against an honest member always give a collision. Equivocation additionally needs one-wayness of σ ↦ (H(σ), pk(σ)): collision resistance alone is not enough there.

Late corruption (opening after the ciphertext exists) is out of scope in every secrecy statement: the opened set is a locale parameter fixed before key generation.

## Build

Final build, the build host, Isabelle2026, no `quick_and_dirty` on my sessions:

```
Started at Mon Dec 21 18:41:31 GMT-5 2026 (polyml-5.9.2_x86_64_32-linux on the build host)
Consensus_Release_A: theory Consensus_Release_A.Primitives 100% (1.133s cumulated time)
Consensus_Release_A: theory Consensus_Release_A.Formula_Sharing 100% (4.254s cumulated time)
Consensus_Release_A: theory Consensus_Release_A.Construction_A 100% (5.045s cumulated time)
Consensus_Release_A: theory Consensus_Release_A.Secrecy 100% (3.703s cumulated time)
Consensus_Release_A: theory Consensus_Release_A.Secrecy_ROM 100% (3.928s cumulated time)
Consensus_Release_A: theory Consensus_Release_A.Evidence 100% (13.729s cumulated time)
Consensus_Release_A: theory Consensus_Release_A.Instances 100% (2.070s cumulated time)
Finished Consensus_Release_A (0:00:21 elapsed time, 0:01:00 cpu time, factor 2.77)
```

- The base heap `Consensus_Release_Base` was rebuilt at 18:19–18:20 (`build-a16.log`), after the 18:18 rewrite of `threshold_mlkem/`. I use `shamir_eval`, `shamir_share`, `shamir_shares_uniform`, `degree_Poly_less`, `lossless_iid`, `iid`, `set_iid_length`, `keep`, `exec_gpv_stop`, `restrict_conv_keep`; none was renamed. I do not use `shamir_points_uniform`.
- `grep -c "sorry\|oops"` is 0 in all seven theories.
- Command: `cd /home/the build host/lanes/isa-consA/isabelle && SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane isa-consA /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -d . -o threads=6 Consensus_Release_A`. Logs: `/home/the build host/lanes/isa-consA/build-*.log`.

## Files

All in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/`. Nothing is committed.

| File | Lines | Content |
|---|---:|---|
| `Primitives.thy` | 228 | rewritten: bind/event bounds, `sampf`, KEM with seeded keygen and explicit coins, IND-CPA, `fails`, CR game |
| `Formula_Sharing.thy` | 379 | new: threshold-gate formulas, sharing along a formula, reconstruction correct, privacy |
| `Construction_A.thy` | 365 | rewritten: the envelope as built, agreement |
| `Evidence.thy` | 575 | rewritten: the pqtr-core Merkle tree, the three evidence types, framing game |
| `Secrecy.thy` | 491 | rewritten: static secrecy with fresh randomness, hybrid over leaves |
| `Secrecy_ROM.thy` | 450 | new: random-oracle step, final theorem |
| `Instances.thy` | 42 | new: every locale has an instance |
| `base/Base.thy` | 10 | new: heap of the imported sibling and AFP theories |
| `ROOT` | | my two sessions only: `Consensus_Release_Base in base`, `Consensus_Release_A` (parent changed, `quick_and_dirty` removed) |
| `attic-2026-12-20-adaptive-model.tar.gz` | | the four 2026-12-20 theories (adaptive game, 9 `sorry`), which I replaced. Also at `<scratch>`. |

The old adaptive game (front layer, PRF hybrids, `late` flag) is gone from the session. Its two proved PRF bisimulations are only in the tarball.

## 1. Model of the code

- **Formula** (`policy.rs`): `datatype 'a formula = Atom 'a | Gate nat "'a formula list"`. An atom is one member of one roster; several leaves may name one atom. Nodes are named by their path from the root instead of the code's preorder numbers.
- **Sharing**: secret and shares are vectors `'m ⇒ 'f` over a finite field (16 limbs of GF(2^16) in the code). Gate (k, children) evaluates a degree k−1 polynomial at distinct nonzero points `pt i` (locale `formula_sharing`). `dist f s ρ p` is the secret arriving at node p. `recon A f sh` takes the first k satisfied children at each gate and interpolates at zero (Lagrange, AFP `Polynomial_Interpolation`).
- **Envelope** (`envelope.rs`): `canon_wrap pol h K l` is the encapsulation to leaf l's atom with coins `coins K h l`, and the share masked under the encapsulated key. `open_ct` checks the header, unwraps with the admitted seeds, reconstructs K, compares all canonical wraps, then opens the body. `admit` keeps a release only if `kem_pk σ = pkf a` and stops when the formula holds.
- **KEM**: `kem_keygen :: 'seed ⇒ 'pk × 'sk`, `encaps_det :: 'pk ⇒ 'coin ⇒ 'kc × 'k`, total `decaps`.

## 2. Linear secret sharing for threshold-gate formulas (`Formula_Sharing.thy`)

```isabelle
theorem recon_dist:
  assumes "wf f" "sat A f"
    and "⋀p. p ∈ set (leaf_paths f) ⟹ atom_at f p ∈ A ⟹ sh p = dist f s ρ p"
  shows "recon A f sh = s"

theorem share_private:
  assumes "wf f" "¬ sat A f"
  shows "map_spmf (λρ. view A f (dist f s ρ)) (rcoef f) = map_spmf (λρ. view A f (dist f s' ρ)) (rcoef f)"
```

- `recon_dist`: if A satisfies the formula and the shares at A's leaves are the distributed ones, reconstruction returns the root secret, whatever the coefficients were.
- `share_private`: if A does not satisfy the formula, the joint distribution of the shares at all leaves of atoms in A is the same for every secret, when each k-gate has k−1 independent uniform coefficient vectors. Proved by induction on the formula from the sibling's `shamir_shares_uniform`. This replaces the code's exhaustive small-formula rank check with a proof for all well-formed formulas.

## 3. Agreement (`Construction_A.thy`)

```isabelle
theorem agreement_core:
  fixes pol ctx
  defines "h ≡ digest (header pol ctx)" and "ls ≡ leaf_paths (fst pol)"
  assumes "FS.wf (fst pol)" "authorized pol ks1" "authorized pol ks2"
    and "⋀l. l ∈ set ls ⟹ ¬ leaf_fails pol h (opened_key pol h ks1 (fst (snd ct))) ks2 l"
    and "⋀l. l ∈ set ls ⟹ ¬ leaf_fails pol h (opened_key pol h ks2 (fst (snd ct))) ks1 l"
  shows "open_ct pol ctx ks1 ct = open_ct pol ctx ks2 ct"

theorem agreement:
  "spmf (agreement_game 𝒜) True
     ≤ cr_adv (λ(pol, ctx). header pol ctx) (header_reduction 𝒜) + ffc_adv (failure_reduction 𝒜)"

theorem seal_opens: (* honest sealing opens to m, given no failing leaf and a correct body *)
```

- `agreement_core` (deterministic): for any ciphertext, two openers of one policy and context, each holding seeds that regenerate the policy's keys for a satisfying set, get the same outcome (same plaintext, or the same one of `Wrong_Header`, `Inconsistent`, `Body_Error e`), unless some leaf "fails": an opener's seed for that leaf does not decapsulate the encapsulation made with the coins derived from the key the other opener reconstructed.
- `agreement` (game): the adversary is the sender and every member. It outputs a ciphertext and two openers (policy with keys of its choice, context, release list). It wins if both have sufficient admitted releases, both accept the header, and their outcomes differ. Its probability is at most a header collision plus `ffc_adv`: outputting (σ, K, h, l) with `K.fails σ (coins K h l)`.
- Admission is modelled by its last check (the seed regenerates exactly the policy's key). The Merkle and key-hash checks that precede it only reject more, and the theorem holds for every release list.
- Not proved: the bound of `ffc_adv` by about q·δ in the random-oracle model, where δ must be the worst case over key pairs the adversary can generate, not ML-KEM's average 2^−164.

## 4. Evidence soundness (`Evidence.thy`)

```isabelle
lemma merkle_binding:
  assumes "length xs = w" "i < w" "length sibs = depth w" "go w i h sibs = Some (mroot xs)"
  shows "h = xs ! i ∨ colliding (path_pres i h sibs) (tree_pres xs)"

theorem evidence_sound:
  assumes "distinct ts" "valid_evidence (commitment me ts sd) evd"
  shows "colliding (evidence_pres evd) (honest_pres me ts sd)
       ∨ (∃a b i j. evd = Equivocation a b ∧ i < length ts ∧ j < length ts ∧ conflicts (ts ! i) (ts ! j)
            ∧ r_tag a = ts ! i ∧ r_tag b = ts ! j ∧ r_seed a = sd i ∧ r_seed b = sd j)"

theorem framing_bound:
  "spmf (frame_game 𝒜1 𝒜2) True ≤ cr_adv H (cr_red 𝒜1 𝒜2) + (∑i<n. ow_adv (ow_red i 𝒜1 𝒜2))"
```

- The tree is pqtr-core's: pairs, an unpaired last node paired with itself, `Path::verify` with index, width and the duplicate check.
- `colliding xs ys` means a collision between a preimage in list xs and one in list ys. The lists are explicit: what the verifier hashes for the evidence, and what the honest member hashed. So the statement is not the empty "a collision exists".
- `evidence_sound` (deterministic): valid evidence against an honest record yields such a collision, unless it is an Equivocation carrying the honest seeds of two conflicting slots. No valid DuplicateSlot or FraudProof exists against an honest member without a collision.
- `framing_bound` (game): one honest member with n tags and independent fresh seeds. The adversary sees every public key and seed hash, names a set R of slots to be released that contains no two conflicting tags, gets those seeds, and outputs evidence. It wins with probability at most a collision of H (found by searching the two lists) plus, per slot, inverting σ ↦ (H(σ), pk(σ)) on a fresh seed.
- Limits: the seeds are independent, not GGM outputs; one round of adaptivity in choosing R; the chain/epoch comparison is left out (it only rejects more); the release rule is a condition of the game, as in the README.

## 5. Static secrecy

### Fresh randomness (`Secrecy.thy`)

```isabelle
theorem fresh_secrecy:
  "fresh_adv 𝒜1 𝒜2
     ≤ (∑i<length ls. step_adv i True 𝒜1 𝒜2 (λK h out. out)) + (∑i<length ls. step_adv i False 𝒜1 𝒜2 (λK h out. out))
       + aead_adv (aead_red1 (Hp (length ls)) (Hp (length ls)) 𝒜1) (aead_red2 𝒜2 (λK h out. out))"
step_adv i b 𝒜1 𝒜2 D = K.cpa_adv (cpa_red (Hp i) (Hp i) (ls ! i) b 𝒜1 𝒜2 D)
   + dem_adv (dem_red1 (ls ! i) 𝒜1) (dem_red2 ((Hp i)(ls ! i := True)) (Hp i) (ls ! i) b 𝒜2 D)

theorem fresh_key_hidden:
  assumes "⋀h out. spmf (map_spmf (λK. D K h out) (spmf_of_set UNIV)) True ≤ ε"
  shows "spmf (hyb (λ_. False) (λ_. False) b 𝒜1 𝒜2 D) True ≤ (∑i<length ls. step_adv i b 𝒜1 𝒜2 D) + ε"
```

- Game: keys for all atoms from fresh seeds. Stage 1 gets every public key and the seeds of the opened atoms, and outputs a context, two messages and a state. The challenger draws K, coefficients, coins and a body key, and encrypts one message. Stage 2 gets header, wraps and body. Locale assumption: `¬ sat opened formula`.
- `fresh_secrecy`: the advantage is at most, per leaf and challenge bit, one IND-CPA advantage and one one-time mask advantage, plus one one-time body advantage. Every reduction is a definition. At opened leaves the two games of a step are equal.
- `fresh_key_hidden`: any test that a uniform K passes with probability at most ε is passed in the game with probability at most ε plus the hybrid terms. This is where `share_private` is used.

### Random oracle (`Secrecy_ROM.thy`)

```isabelle
theorem rom_until_bad:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)"
  shows "¦spmf (rom_game b 𝒜1 𝒜2) True - spmf (hyb (λ_. False) (λ_. False) b (wrap1 𝒜1) (wrap2 𝒜2) D_guess) True¦
       ≤ spmf (hyb (λ_. False) (λ_. False) b (wrap1 𝒜1) (wrap2 𝒜2) D_bad) True"

theorem rom_secrecy:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)"
    and "⋀sd z ct y. z ∈ set_spmf (exec_gpv ro (𝒜1 (pkf sd) (osd sd)) Map.empty)
      ⟹ y ∈ set_spmf (exec_gpv ro (𝒜2 (snd (snd (snd (fst z)))) ct) (snd z))
      ⟹ finite (dom (snd z) ∪ dom (snd y)) ∧ card (dom (snd z) ∪ dom (snd y)) ≤ q"
  shows "rom_adv 𝒜1 𝒜2
     ≤ (∑i<length ls. step_adv i True (wrap1 𝒜1) (wrap2 𝒜2) D_guess)
       + (∑i<length ls. step_adv i False (wrap1 𝒜1) (wrap2 𝒜2) D_guess)
       + aead_adv (aead_red1 (Hp (length ls)) (Hp (length ls)) (wrap1 𝒜1)) (aead_red2 (wrap2 𝒜2) D_guess)
       + (∑i<length ls. step_adv i True (wrap1 𝒜1) (wrap2 𝒜2) (D_cap q))
       + (∑i<length ls. step_adv i False (wrap1 𝒜1) (wrap2 𝒜2) (D_cap q))
       + 2 * (real q / real CARD('m ⇒ 'f))"
```

- `rom_game`: both stages query a lazily sampled oracle on points (K', h'). The challenger draws K, takes the oracle's value at (K, h) (the existing entry if stage 1 already asked it) and encrypts with it (`enc_with`, readable form in `enc_with_explicit`). In stage 2 the oracle answers (K, h) with that value.
- `rom_until_bad`: the game and the fresh experiment (adversary with the oracle run inside it, `wrap1`/`wrap2`) differ by at most the probability that the adversary asks (K, h) in the fresh experiment. Proved with the sibling's `exec_gpv_stop`.
- `rom_secrecy`: for every opened set that does not satisfy the formula, the advantage is at most the fresh bound, plus the same per-leaf terms for reductions that test whether (K, h) was asked, plus 2q/|𝒦|. In the code |𝒦| = 2^256.
- One oracle query returns the whole tuple for a prefix. That gives the adversary at least what the code's labelled per-value queries give.

## What is not covered

1. **`enc_with` and `Construction_A.seal` are not tied by a lemma.** They are the same formula by inspection (`enc_with_explicit` against `canon_wrap` and `seal`), with coefficients, coins and body key read from the oracle value. The two theorems therefore speak of the same scheme only by reading.
2. **Seeds are independent and fresh** in both the secrecy and the framing game. In the code they are GGM outputs of one master per member. The PRF/GGM step is not done (the old theory had it for the adaptive game).
3. **Rogue keys.** In the secrecy game every key is honestly generated and the opened seeds are revealed. Opened members who register keys of their own choice are not modelled. (Agreement does cover adversarial keys.)
4. **Rosters, tags, recipient mode, branches.** Atoms abstract (roster, position); "count opened members per roster tag" is the caller's reading of `opened`. `encrypt_to`, `seal_branches` and the lanes are not modelled.
5. **Task 4 not started**: GGM puncturable-PRF forward security and route M.
6. **Field.** The locale needs any finite field with N distinct nonzero points. The instance is GF(3329) from the sibling session, not GF(2^16).
7. **Query bound** is a premise on the support of the runs, and stage 2 must be lossless.
8. The mask assumption is on X(`wrap` ‖ ss ‖ h ‖ l) keyed by a uniform 32-byte key; the body assumption covers the key-commitment tag and ChaCha20-Poly1305 together as one `aead_enc`.

## Satisfiable locales (`Instances.thy`)

`formula_sharing` (GF(3329), points 1..3328), `construction_a`, `secrecy_rom` (hence `secrecy`; formula `Gate 1 [Atom ()]`, nothing opened) and `framing` (hence `evidence`) each have an interpretation. The KEM, mask, body and hash in them are trivial functions on `unit`: they show consistency, not a meaningful scheme.

## the build host

- My directory: `/home/the build host/lanes/isa-consA` (736 KB). I touched no other lane's directory.
- One new heap in the shared store: `~/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/Consensus_Release_Base`, 30 MB, plus the session databases `Consensus_Release_Base.db` and `Consensus_Release_A.db` (the latter overwrites the 2026-12-20 one of the same name).
- Root disk was at 96% when I started (22 GB free), 75–85% later. I wrote about 31 MB.
- I stopped six of my own builds that had a looping proof step, each by its process group after reading its command line: 528395, 542421, 561503, 631007, 662778, 722825. The first PID file named a wrapper shell (`bash -c`, PID 528394); I read its child and stopped the group of the child. I fixed the launcher after that.

## Changes to my own statements during the work

- `sat`, `leaf_paths` and friends are defined by index so that gate lemmas are simple; no statement was weakened to get a proof through.
- The real random-oracle game answers (K, h) through `ro_at` instead of writing the value into the table first. For a lazily sampled oracle these are the same oracle; I did not prove that equivalence as a lemma.
- The DEM and AEAD games sample their key before the adversary's first stage. The first stage does not see the key, so this is the usual one-time game.
