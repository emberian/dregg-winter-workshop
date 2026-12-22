# TSKE in Isabelle/CryptHOL: report

21–22 December 2026. Lane `isa-tske`. Isabelle2026 + AFP 2026-12-20 on hbox. Not committed.

Question (ember): "what do you think about the prospect of proofs regarding C1 and TSKE?" This lane took TSKE.

Every theorem quoted in §2 is proved: the last build (t10) is green. What is not proved is listed in §4. One caveat on the build is in §1: it ran under lane-private session names, not under the ROOT's own.

## 0. Answer

TSKE is largely an instance of what the tree already had, plus three new pieces. The release theorem carried over unchanged. The new pieces are a perfect simulation of the generation transcript, a soundness bound for release-share verification, and evidence soundness.

**Main statement, in English.** Take n = 3f+1 validators and slot keys shared by Shamir at degree 2f. The adversary schedules every consensus event, corrupts up to f validators adaptively, and in addition reads all shares of a fixed set of up to f further validators that follow the protocol. Honest validators send a slot's share only after deciding that slot. Then for a slot that no validator has decided, or a slot whose competing outcome has been decided, the adversary's advantage in telling an encapsulated key from a random one is at most

  (number of slots) × (IND-CCA advantage of an explicit reduction against the slot KEM, with keys from the linear generation).

"Keys from the linear generation" means: the public key carries every honest dealer's publication (t_i and its 256 projection values), and the secret key includes whichever of its own committed contributions the adversary chose to let count after seeing those publications.

What stands next to it:
- **Generation transcript.** What a coalition of at most 2f receivers sees of an honest dealer's dealing is produced, with exactly the same distribution, by a simulator given only that dealer's public contribution. Telling the real transcript from one simulated on a uniform t is exactly winning a Hint-MLWE game.
- **Bias.** The adversary's late choice among its committed contributions multiplies the probability of any event on the key pair by at most the number of candidates (2^b for b corrupt dealers).
- **Release shares.** A share other than the true one is accepted with probability at most 1/q^r over the challenge (r fingerprint rows; r = 8 in the code), unless a hash collision is exhibited.
- **Evidence.** If `BadRelease`, `LosingRelease` or `EarlyRelease` evidence verifies against an honest validator, then one of four things is exhibited from the evidence and that validator's records: a forged signature, a hash collision, two valid certificates for different blocks at one height, or a cycle of hash references.

**The configuration the proofs cover (the audit's P1).** Secrecy needs at least one honest dealer whose dealing the coalition does not hold. The theorems are stated for h such dealers; with h = 0 they still hold but the IND-CCA term is then against a key the adversary knows. With every validator dealing at n = 3f+1, a coalition of 2f leaves at least f+1 such dealers. With a dealer committee of at most 2f seats the coalition can contain every dealer, and nothing here applies. The counting step "all validators deal ⇒ h ≥ f+1" is not formalized. The crate now refuses rosters above n = 108 (commit 0705e3c); the theorems do not depend on n beyond n = 3f+1.

## 1. Files and build

**Green.** Build t10 on hbox, rc 0, finished 22 December 01:15 EST. No `sorry`, no `quick_and_dirty`.

```
Finished TK_Threshold (0:00:59 elapsed time, 0:02:05 cpu time, factor 2.10)
Finished TK_Coupling (0:00:50 elapsed time, 0:01:50 cpu time, factor 2.19)
TK_TSKE: theory TK_TSKE.TSKE_DKG 100% (4.050s cumulated time)
TK_TSKE: theory TK_Lattice.Lattice_Assumptions 100% (1.326s cumulated time)
TK_TSKE: theory TK_TSKE.TSKE_Generation 100% (1.928s cumulated time)
TK_TSKE: theory TK_TSKE.TSKE_Verify 100% (13.969s cumulated time)
TK_TSKE: theory TK_TSKE.TSKE_Release 100% (3.511s cumulated time)
Finished TK_TSKE (0:00:23 elapsed time, 0:00:35 cpu time, factor 1.53)
```

**What was built, exactly.**
- The four TSKE theories and `Lattice_Assumptions.thy` as they are on the Mac now. After the build I compared md5 sums of the hbox copies with the Mac files passed through the rename below: all five match.
- The sessions were built under lane-private names: `TK_Threshold`, `TK_Coupling`, `TK_Lattice`, `TK_TSKE` for `Threshold_MLKEM_Release`, `Consensus_Coupling`, `Lattice_Assumptions`, `TSKE_Release`. The only change to the sources is those names in `imports` lines and in the lane's ROOT.
- **Not built:** the session `TSKE_Release` under its own name from the shared ROOT, and the C1 lane's `Lattice_Sampling.thy`, which the shared ROOT lists in session `Lattice_Assumptions` and which I left out of my lane's ROOT. If that theory is red, `isabelle build TSKE_Release` from the shared ROOT is red too, for a reason outside these files.

**Why private names (for the coordinator).** Every Isabelle lane on hbox writes heaps to one directory, `~/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux`. Several lanes build `Threshold_MLKEM_Release` and `Consensus_Coupling` from their own copies. In my build t2 another lane's build replaced those heaps while mine was running: `SQLITE_READONLY_DBMOVED` on every export, then `Missing heap image for session "Threshold_MLKEM_Release"`. Any lane that builds a shared session name can lose a build this way, or load a parent heap made from another lane's sources. Private session names avoid it; a per-lane `ISABELLE_HEAPS` would too.

**Builds.** Ten.
- t1 never ran: my wrapper script waited for a slot in the foreground and I edited the script file while it ran.
- t2: lost its parent heap as above.
- t3: stopped by its own 20-minute cap on one looping `auto` in `Lattice_Assumptions.thy` (my proof of `long_accepted_bound`).
- t4–t9: red on proof steps and typing (an undefined lemma name, a missing `let`, three unresolved monad overloadings, a rule instantiated in the wrong order).
- t10: green.

Most of the wall time was the build-slot queue: 10 to 40 minutes per build.

**Statements changed after the first draft**, none to get a proof through:
- `linear_dealing` got public parameters `pp`, so that the slot matrix and the projection matrix can be sampled by the game of §2.2.
- `hint_mlwe` got the redraw (audit-3) and arbitrary laws for s and e (the C1 lane's request).
- `dkg_keygen` got the coefficients `wt` (for beacon signs).
- `dealer_view_independent` and `generation_secrecy` are written with `bind_spmf` and `map_spmf` instead of `do` blocks: the `do` form did not type-check (it also parses as a bind in the `pmf` monad).

Logs and scripts: `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L4-crypthol-games/isa-tske-logs/` (`build-t10.log`, `launch.sh`, `check.sh`). All ten logs are on hbox in `/home/hbox/lanes/isa-tske/logs/`.

Sizes: `TSKE_DKG` 441 lines, `TSKE_Generation` 99, `TSKE_Verify` 477, `TSKE_Release` 305, `Lattice_Assumptions` 281.

| Theory | Content |
|---|---|
| `isabelle/lattice/Lattice_Assumptions.thy` | shared with the C1 lane: games `mlwe`, `hint_rlwe`, `hint_mlwe`; `projection_proof`; `lattice_facts` |
| `isabelle/tske/TSKE_DKG.thy` | locale `linear_dealing`: the dealing, the coalition's view, the simulator |
| `isabelle/tske/TSKE_Generation.thy` | locale `tske_generation`: the transcript against the Hint-MLWE game |
| `isabelle/tske/TSKE_Verify.thy` | fingerprint bound, share verification, evidence, locale `honest_validator` |
| `isabelle/tske/TSKE_Release.thy` | `dkg_keygen`, bias bound, the end-to-end locales |

`ROOT`: I added the sessions `Lattice_Assumptions` and `TSKE_Release` (parent `Consensus_Coupling`). The C1 lane has since added `Lattice_Sampling` to the first.

## 2. Statements

### 2.1 Generation privacy (`TSKE_DKG.thy`)

Model of one honest dealer and one slot (dkg.rs phases 1–2 and 6, validator.rs):
- The shared vector is `join k mu z`. `k` is the key part: the coordinates of s, e and of the projection mask y. `mu` and `z` are the release mask and the degree-test mask, uniform, one entry per fingerprint row.
- Every coordinate is shared on its own random polynomial of degree ≤ d.
- `pp` are public parameters (the slot matrix, the projection matrix). `base pp k` is the public contribution (t, v).
- The view of a coalition with evaluation points `pts` (nonzero, at most d of them):
  - `base pp k`;
  - its shares of every coordinate;
  - the coefficient lists of g = ⟨cg, (k, mu)(Y)⟩ + z(Y), of w = ⟨ww, k(Y)⟩ and of h = ⟨ρ, k(Y)⟩ + mu(Y).
- The weights cg and ww are any functions of `pp` and the public contribution. The release challenge ρ is **any function of everything the coalition held before it** (`chal pp (view1 …)`), so an adversarial beacon is covered.

```isabelle
locale linear_dealing =
  fixes pts d base ww wval cgk cgm chal pre
  assumes pts_nonzero: "0 ∉ set pts" and pts_le: "length pts ≤ d"
    and w_public: "dot (ww pp (base pp k) a) k = wval pp (base pp k) a"
    and pre_base: "base pp (pre pp (base pp k)) = base pp k"

theorem deal_cong:               "base pp k = base pp k' ⟹ deal pp k = deal pp k'"
theorem dealer_view_simulatable: "deal pp k = sim pp (base pp k)"         (sim pp p = deal pp (pre pp p))
corollary dealer_view_independent:
  "bind_spmf K (λk. map_spmf (Pair k) (deal pp k)) = bind_spmf K (λk. map_spmf (Pair k) (sim pp (base pp k)))"
theorem generation_view_simulatable: "deal_all xs = sim_all (map (λx. (fst x, base (fst x) (snd x))) xs)"
```

In English.
- `w_public`: the value of w at the secret is a public function of (t, v). In the code it is ⟨c_t, t⟩ + ⟨c_v, v⟩.
- `pre`: any vector with a given public contribution. For t = A s + e and v = R(s, e) + y take s = 0, e = t, y = v − R(0, t). It need not be short, so the simulator is efficient.
- `deal_cong`: two key parts with the same public contribution give the coalition the same view, exactly.
- The simulator is given the public contribution only. Jointly with the secret, the view is independent of the key part given the public contribution, for any distribution of key parts.
- Several honest dealers: the list of their views is simulated from the list of their public contributions.

Proof idea: a change of the masks and of the polynomials (subtract a multiple of the polynomial that is 1 at 0 and vanishes on `pts`) that maps dealings of k to dealings of k' with the same view. It is injective because the view determines the challenge.

Instance: `toy_dealing` over GF(3329), t = A·s + e, a challenge that depends on the view.

**Not in the model.**
- The Merkle commitments to other receivers' leaves. Their hiding is a random-oracle property of salted hashes.
- The complaint phases. A complaint by a coalition member publishes that member's own shares, which the view has. The audit's P2-2 (a forged or late private opening makes an honest dealer publish an honest receiver's share) is outside the model: private channels are assumed authenticated and timely.
- The coalition is fixed before the dealing. The release game below lets the adversary corrupt adaptively, but against the ideal generation, not against this transcript (see §4).
- This says nothing about what (t, v) itself reveals. That is §2.2.

### 2.2 Generation secrecy under Hint-MLWE (`TSKE_Generation.thy`, `Lattice_Assumptions.thy`)

The game `hint_mlwe` is new (not among the survey's drafts) and needs ember's review against ENP24 Theorem 1 and §6:

```isabelle
locale hint_mlwe =
  fixes sec :: "('r,'k) vec pmf" and err :: "('r,'m) vec pmf" and proj_gen :: "'M pmf" and mask :: "'y pmf"
    and hint :: "'M ⇒ ('r,'k) vec ⇒ ('r,'m) vec ⇒ 'y ⇒ 'v" and ok :: "'v ⇒ bool"
definition "accepted s e = cond_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) {(M, y). ok (hint M s e y)}"
definition "game b 𝒜 = do {
   A ← spmf_of_set UNIV; s ← spmf_of_pmf sec; e ← spmf_of_pmf err; u ← spmf_of_set UNIV;
   (M, y) ← accepted s e;
   𝒜 A (if b then A *v s + e else u) M (hint M s e y) }"
definition "adv 𝒜 = ¦spmf (game True 𝒜) True − spmf (game False 𝒜) True¦"
```

- (A, t, M, v) against (A, u, M, v). The hint v is about the same (s, e) in both worlds.
- **The redraw is modelled** (audit-3). The code's dealer recommits with a fresh mask until its own projection passes the norm check, and a new commitment gives a new M. `accepted s e` is the law of (M, y) conditioned on `ok v`, which depends on (s, e). With `ok = (λ_. True)` it is the game without a redraw. Relating the two games (a factor 1/Pr[accept], or a divergence term) is not done.
- `sec` and `err` are arbitrary laws on vectors and `mask` is a law on an arbitrary type, so every coordinate may have its own width. (The C1 lane asked for this: its Hyb5 hands p1 to Hint-RLWE at a second width. With one column, M a list of challenges and y a list of masks, `hint_mlwe` has the shape of A4 with per-coordinate widths. I did not change `hint_rlwe`, which stays as drafted.)
- `hint` stands for M·(s, e) + y on coefficients. The coefficient embedding is a parameter, so the strength of the assumption depends on how `hint`, `mask`, `ok`, `sec` and `err` are instantiated.
- Not modelled: the code derives M by a hash of the dealer's commitment (a random-oracle step), and stops redrawing after a fixed number of attempts.

```isabelle
locale tske_generation = D: linear_dealing … + H: hint_mlwe sec err proj_gen mask hint ok +
  fixes enc assumes base_enc: "base (A, M) (enc s e y) = (A *v s + e, hint M s e y)"

theorem generation_secrecy:
  "¦spmf (bind_spmf real_view Dst) True − spmf (bind_spmf ideal_view Dst) True¦ = H.adv (view_reduction Dst)"
```

In English. `real_view` is the coalition's view of an honest dealing whose key part is `enc s e y` with (M, y) redrawn as above. `ideal_view` is the simulator of §2.1 run on a uniform t and the hint of the same (s, e). For every distinguisher, its advantage between the two equals the Hint-MLWE advantage of the reduction that runs the simulator. So an honest dealer's t_i stays pseudorandom to 2f colluders who saw its whole dealing, with no loss.

Instance: `toy_generation` over GF(3329) with one-entry vectors.

### 2.3 Keys and bias (`TSKE_Release.thy`)

```isabelle
definition "dkg_keygen contrib h hpub hsec wt asec mk_ek sel = do {
   xs ← iid h contrib;
   let ps = map hpub xs; let a = sel ps;
   return_spmf (mk_ek ps a, (λm. (∑j<h. wt ps a j * hsec (xs ! j) m) + asec ps a m)) }"

theorem bias_bound:
  "⟦⋀ps. sel ps ∈ cands; finite cands⟧ ⟹
   measure (measure_spmf (dkg_keygen … sel)) E ≤ (∑a∈cands. measure (measure_spmf (dkg_keygen … (λ_. a))) E)"
corollary bias_bound_card:  … ≤ card cands * ε   when every fixed candidate gives at most ε
```

In English.
- h honest dealers; `hpub` is what a dealer publishes, `hsec` its part of the secret.
- The corrupt dealers' contributions are committed before any honest publication. What the adversary still chooses afterwards is which of them count: `sel` maps the honest publications to a candidate.
- The secret is a linear combination of the contributions that count. In the code every coefficient `wt` is 1. The coefficients may depend on the publications and the choice, so signs from a beacon after the commitments (the scaling lane's ε_j) fit without a change.
- No trapdoor, in this form: the adversary's part `asec ps a` is a function of its choice and public data only. Whether it knows anything about the honest part is the IND-CCA term of §2.4.
- Limit: the choice is per slot. In the code the qualified set is per pool, so the same choice applies to every slot of a pool and may depend on all of them. The statement is exact for pools of one slot.
- That committed contributions cannot be changed later (binding of the phase-1 root, soundness of the w check) is taken as the model, not proved.

### 2.4 Release security, end to end (`TSKE_Release.thy`)

```isabelle
locale tske_release_after_decision =
  shamir_release keygen encaps decaps kem_key_gen "3 * f + 1" "2 * f" xs slot_list +
  release_after_decision cinit cstep f corrupted decided conflict shared +
  fixes curious :: "nat set"
  assumes curious_le: "card curious ≤ f" and curious_fin: "finite curious"

theorem tske_sealed_while_undecided:
  "undecided.prot_adv True 𝒜 ≤ length slot_list * cca_adv (release_reduction (undecided.couple True 𝒜))"
theorem tske_sealed_once_decided_otherwise:
  "otherwise.prot_adv False 𝒜 ≤ length slot_list * cca_adv (release_reduction (otherwise.couple True 𝒜))"
```

In English.
- Any finite field, any evaluation points; n = 3f+1, d = 2f.
- The consensus is the `release_after_decision` locale of the coupling lane: at most f Byzantine, adaptive; decisions taken while honest agree; a share is sent only after local decision. The Tendermint model is an instance.
- `curious`: up to f further validators that follow the protocol and give the adversary all their shares of every slot at any time. This is how the 2f collusion claim is stated next to a consensus that tolerates f. The protocol game's share-read query allows seats in `corrupted st ∪ curious`.
- First theorem: challenge on a slot nobody has decided; the game refuses a step in which a validator decides it.
- Second theorem: challenge on a slot whose competitor is decided; no step is refused afterwards. Uses agreement.
- Key generation is the ideal functionality of `Threshold_Release`: one key pair per slot from `keygen`, a fresh Shamir sharing of the secret part.

With keys from §2.3 (locale `tske_dkg_release`), and the hints named:

```isabelle
definition "sim_keygen hs = do { (ek, dk) ← dkg_keygen …; ek' ← hs ek; return_spmf (ek', dk) }"
definition "hint_adv hs D = dist_adv (dkg_keygen …) (sim_keygen hs) D"

theorem tske_sealed_while_undecided_hints:
  "undecided.prot_adv True 𝒜 ≤ length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen ℬ
      + hint_adv hs (cca_run (λx. x) encaps decaps kem_key_gen True ℬ)
      + hint_adv hs (cca_run (λx. x) encaps decaps kem_key_gen False ℬ))"      (ℬ = release_reduction (undecided.couple True 𝒜))
```
and the same for `otherwise`.

In English. `hs` is any resampling of the public key (intended: keep the slot's t, replace the dealers' publications by simulated ones). The bound is the IND-CCA advantage against the KEM with the resampled public key, plus the advantage of the IND-CCA experiment itself, run as a distinguisher, between the real and the resampled key pair.

**This `hint_adv` is not the Hint-MLWE game of §2.2.** Its distinguisher holds the slot's secret key (it answers decapsulations). A generic distinguisher with the secret key and one honest dealer can check v against (s, e), so the term is only small for distinguishers that use the key the way the experiment does. I know no black-box reduction from it to Hint-MLWE; the route is the FO proof in the random-oracle model, not formalized. Instances: `tske_release_after_decision_instance`, `tske_dkg_release_instance` (Tendermint model, f = 1, GF(3329), validator 0 curious, two honest dealers).

### 2.5 Release-share verification, route F (`TSKE_Verify.thy`)

```isabelle
definition "fpr ρ σ μ = (λa. dot (ρ a) σ + μ a)"
theorem fingerprint_coincidence:
  "σ' ≠ σ ⟹ measure (measure_spmf (spmf_of_set UNIV)) {ρ. fpr ρ σ' μ' = fpr ρ σ μ} = 1 / real CARD('k ⇒ 'f)"
lemma card_fingerprints: "CARD('k ⇒ 'f) = CARD('f) ^ CARD('k)"

(in route_f, H any function)
definition "mask_of ρ ψ σ = (λa. ψ a − dot (ρ a) σ)"
definition "share_ok c ρ ψ sl j σ ⟷ H (PLeaf sl j σ (mask_of ρ ψ σ)) = c"
lemma share_ok_complete: "share_ok (H (PLeaf sl j σ μ)) ρ (fpr ρ σ μ) sl j σ"
theorem wrong_share_detected:
  "measure (measure_spmf (spmf_of_set UNIV))
     {ρ. ∃σ'. σ' ≠ σ ∧ share_ok (H (PLeaf sl j σc μc)) ρ (fpr ρ σ μ) sl j σ'
            ∧ ¬ collides (PLeaf sl j σ' (mask_of ρ (fpr ρ σ μ) σ')) (PLeaf sl j σc μc)}
   ≤ 1 / real CARD('k ⇒ 'f)"
```

In English.
- A pair (share, mask) fixed before the challenge whose share is not the true one has the true fingerprint with probability exactly 1/q^r.
- The true share of a validator that committed to it is always accepted.
- Wrong share: the commitment is the leaf of some pair (σc, μc), chosen before the challenge and otherwise arbitrary. The true share and mask are σ, μ. The probability over the challenge that some other share, chosen after seeing the challenge, is accepted without its leaf colliding with the committed leaf, is at most 1/q^r.

Limits.
- The commitment is taken to be the hash of a pair. A validator that posts a value it knows no preimage of is not covered (it cannot open without finding a preimage; that is a random-oracle statement).
- The code commits all slots of a pool under one Merkle root; here the commitment is the leaf hash. Binding of that tree is `merkle_binding` in the construction A session, not composed.
- That Ψ at a seat equals the fingerprint of the true share and mask (dealers' polynomials pinned by 2f+1 honest receivers, rebuild on refutation) is an input, not proved.
- Reconstruction from 2f+1 accepted shares (interpolation gives the key) is not stated.

### 2.6 Evidence (`TSKE_Verify.thy`)

`names` is bft.rs `Evidence::verify` for `BadRelease`, `LosingRelease`, `EarlyRelease`, with certificates and signatures abstract. Locale `honest_validator` says what an honest validator j does:
- `rel_rule`: a release it signed is for its own seat, carries its true share, and names a block it decided that realises the slot;
- `gen_commit`, `gen_psi`: its commitment is the leaf of its true share and mask, and the public fingerprint value at its seat is theirs;
- `dec_cert`, `dec_parent`: it holds a certificate for each decided block, and a decided block above height 0 has its parent among them.

```isabelle
theorem bad_release_never_names_honest:
  "names (BadRelease r sg) = Some j ⟹ forgery r sg ∨ collision_in (insert (PRel r) msgs)"
theorem losing_release_never_names_honest:
  "names (LosingRelease r sg B c) = Some j ⟹ forgery r sg ∨ collision_in (known r B) ∨ fork c"
theorem early_release_never_names_honest:
  "names (EarlyRelease r sg B c) = Some j ⟹ forgery r sg ∨ collision_in (known r B) ∨ fork c ∨ cycle_in (known r B)"
```

In English. Each alternative is exhibited from the evidence and j's own records (`known r B` is the evidence's release and block, everything j signed, and j's decided blocks):
- `forgery`: the evidence holds a valid signature of j on a digest j never signed;
- `collision_in`: two distinct preimages in the set with one hash;
- `fork`: the evidence's certificate and one of j's are both valid, for one height and different blocks;
- `cycle_in`: a cycle of hash references. `EarlyRelease` needs it: an honest release names the block j decided, and the evidence block carries that release's digest at or below that height, so the block's hash would be inside its own preimage chain.

Nothing is assumed about the hash or the signature scheme. `fork` is a consensus safety failure; it is not reduced to "more than f Byzantine" here (the Tendermint model's agreement theorem is about decisions, not about certificates as data).

Instance: `example` (one decided block, one release; the hash is constant, because the locale says what the validator does, not that the hash is good).

Not covered: `DoubleVote`, the round-key lane's `WrongLayer`, chain and pool identifiers (the audit's P2-3 is about two pools; the model has one), the generation-phase blame rules.

### 2.7 The shared lattice file (`Lattice_Assumptions.thy`)

Created by this lane on the coordinator's instruction, from `lattice-formalizations.md` §3.
- `close`, `rho`, `dgauss`, `dgauss_vec`, `eta_Z`: as drafted.
- `mlwe` (A1) and `hint_rlwe` (A4): as drafted, except the parameter is `chi` (χ is the vector binder) and the bit is `b` (`real` is a constant).
- `hint_mlwe`: new, §2.2.
- `projection_proof`: ENP24 Lemma 2 as a named assumption with explicit ε, and one consequence:

```isabelle
locale projection_proof = fixes proj_gen accept short ε
  assumes sound: "¬ short x ⟹ measure_pmf.prob proj_gen {M. accept M x} ≤ ε" and eps_nonneg: "0 ≤ ε"
theorem long_accepted_bound: "pmf (long_accepted xs) True ≤ length xs * ε"
```
  For a list of commitments fixed in advance, each checked under its own independent projection, the probability that one that is not short is accepted is at most (number of commitments) × ε. Adaptive grinding (the next commitment chosen after seeing earlier projections) is not covered. Instance: `exact_check`. No TSKE theorem above uses this locale: the norm bound matters for correctness and for the size of the adversary's part of the key, and neither is among the statements here.
- `lattice_facts`: G1, G4, G5 as drafted, with coercions written out and a parameter `dim` that only carries the dimension type. It has no instance by design (an instance is a proof of the facts). No TSKE theorem uses it.
- MLWE (A1) does not appear in any TSKE bound. The KEM is abstract and IND-CCA is its game; the step from IND-CCA to MLWE is the FO proof.

## 3. Assumptions, by name

| Name | Where | Kind |
|---|---|---|
| IND-CCA of the slot KEM with generation keys | right-hand side of §2.4 | game, advantage term |
| `hint_adv` (real against resampled public key, inside the IND-CCA experiment) | §2.4, optional split | advantage term |
| Hint-MLWE with projection hint and redraw | §2.2 | game, advantage term |
| `release_after_decision` (≤ f Byzantine, agreement, rule a) | §2.4 | locale; proved for the Tendermint model by the coupling lane |
| `linear_dealing` (w is public, a preimage exists, ≤ d nonzero points) | §2.1 | locale with instance |
| `honest_validator` | §2.6 | locale with instance |
| `projection_proof` | §2.7 | locale with instance; unused by the TSKE theorems |
| no forgery, no collision, no fork, no hash cycle | §2.5, §2.6 | disjuncts of the conclusions, not assumptions |

## 4. Open

- **The generation transcript is not composed with the release game.** §2.4 is against the ideal generation whose public key carries the dealers' publications. §2.1 simulates the rest of the transcript for a coalition fixed in advance. A release later opens honest shares, and they must agree with the published fingerprint polynomials; the adaptive argument for that (the analogue of `adaptive_shares_free` with public masked polynomials) is not done.
- The pool-wide choice of the qualified set (§2.3).
- h ≥ 1 from the dealer-set size; binding of committed contributions; that Ψ is the true fingerprint polynomial; the generation-phase blame rules.
- Hint-MLWE with redraw against Hint-MLWE without; Hint-MLWE ≤ MLWE; M from a hash; the attempt cap.
- IND-CCA of the concrete KEM (FO, worst-case δ with adversarial contributions: the spec's O5). Correctness (G-COR) and robustness of release (liveness) are not stated at all.
- Merkle aggregation of the share commitments; reconstruction from accepted shares.
- A field type for q = 737281. The theorems are for any finite field; the instances use GF(3329).

## 5. Process

**hbox.**
- Lane directory `/home/hbox/lanes/isa-tske/` (828 KB: sources and logs).
- Removed after the green build, all created by this lane: heaps `TK_Threshold` (35.2 MB) and `TK_Coupling` (28.8 MB), and the log databases `log/TK_{Threshold,Coupling,TSKE}.{db,gz}` (3.0 MB), in the shared heap directory. A re-check needs about two minutes of rebuild.
- No process was stopped. Builds t2–t10 ran detached with a PID file (`logs/job-<tag>.pid`) and a 20-minute cap inside the slot. t1's remote wait ended by its own `timeout 25m` without ever holding a slot.

**Shared files.**
- `isabelle/ROOT`: added the sessions `Lattice_Assumptions` and `TSKE_Release`. The C1 lane later added `Lattice_Sampling` to the first.
- `isabelle/lattice/Lattice_Assumptions.thy`: created by this lane. The C1 lane overwrote it at 02:07Z and restored it a minute later. I re-checked afterwards: the file built in t10 is the one on the Mac now.
- Nothing in pqtr. Nothing committed.

**Not read.**
- ENP24 (2024/959) itself. `hint_mlwe` and `projection_proof` are written from the L6 spec, the cold audit, the crate report and the survey's summary of Theorem 1 and Lemma 2. ember should compare them with the paper.
- `roundkey.rs` and the fix lane's diff (by instruction). The crate report changed during my run; I did not re-read it. Commit 0705e3c is cited from the coordinator's message only.
- Of the crate: I read `dkg.rs` 1–140 and 280–520, `validator.rs` 60–300, `release.rs` in full, `bft.rs` 60–145 and 185–420. Not `params.rs`, `kem.rs`, `sim.rs`, or the generation verdict (`Public`).
- `MLKEM_Keygen`, `Random_Function`, `ROM_Release`, `Coupled_ROM`, `Dispute`, the `mpc_adaptive` session and the construction A theories beyond the first 200 lines of `Evidence.thy`. The Tendermint model I used through its two instance lemmas only.

## 6. Prospect (my estimate, unchecked)

- What is information-theoretic or structural went through in one session: about 1,600 lines, and the release theorem needed no change.
- Next in cost: composing the generation transcript with the adaptive release game (first item of §4). The pattern exists in `Threshold_Release` (`adaptive_shares_free`) and in the `mpc_adaptive` session. Weeks, not months.
- The expensive part is the one every lattice KEM proof has: IND-CCA of the concrete KEM by Fujisaki–Okamoto, here with keys the adversary helped generate and with the dealers' hints in the public key. In the classical ROM this is a known but long proof; in the QROM the survey (§2.9) finds nothing reusable in Isabelle.
- Hint-MLWE ≤ MLWE: the survey puts it at 3–5 months with no reuse and recommends against. I agree: the game is the honest place to stop.
