# TSKE in Isabelle/CryptHOL, second round: the four gaps

22 December 2026. Lane `isa-tske-2`, continuing `report-isa-tske.md`. Isabelle2026 + AFP 2026-12-20 on persvati. Not committed.

**Two of the four gaps are closed (3, and 4b–c). Gap 1 is not closed. Gap 2 is closed only at the IND-CPA level: the Fujisaki–Okamoto step is not proved, so there is still no IND-CCA statement under Hint-MLWE (gap 4a).** Everything quoted below as proved is in the green build of §1. §6 answers the four P1 findings of `audit/audit-4.md`.

## 0. What can be said end to end now

There is still no single composed theorem. What is proved is a set of statements that stand next to each other:

1. **Release, against an ideal generation** (first round, unchanged): n = 3f+1, Shamir degree 2f, f adaptive Byzantine seats plus f fixed honest-but-curious seats, shares sent only after local decision. The advantage on an undecided slot, or on a slot whose competitor is decided, is at most (number of slots) × (IND-CCA advantage against the slot KEM). The key pair of a slot may have any distribution; its shares come from a trusted Shamir dealer.
2. **The slot encryption with the dealers' hints public** (new): the IND-CPA advantage, with a key that contains one honest dealer's contribution, is at most the IND-CPA advantage with that contribution uniform plus two Hint-MLWE advantages of explicit reductions.
3. **The key is short** (new): with the code's sign selection, a slot takes a key outside the norm bound with probability at most (candidates) × ε, and (tries) × that if the seed can be tried several times; ε is the error of the detection lemma, an assumption.
4. **Decryption** (new): under a key within the bound, an honest ciphertext of any message decrypts to it except with probability δ; δ is an assumption on the tail of the noise, with the noise term written out.
5. **Availability** (new, conditional): if 2f+1 seats have sent the share they committed to, any 2f+1 accepted shares give the slot key and no wrong share is accepted, outside an event of probability n/q^r over the fingerprint challenge and barring a hash collision.
6. **Who deals** (new): a coalition within min(2f, D−1) seats leaves a dealer outside it; with every validator dealing and a coalition of 2f, at least f+1.

What is missing between them: (a) the dealing protocol is not shown to realise the ideal generation of 1; (b) IND-CPA to IND-CCA (Fujisaki–Okamoto in the random-oracle model); (c) the ciphertext step from the uniform-contribution game of 2 to Module-LWE. So a sentence "TSKE release is secure under Hint-MLWE and Module-LWE" is **not** supported by these theories.

## 1. Files and build

New theories, all in the build:

| Theory | Lines | Content |
|---|---|---|
| `isabelle/tske/TSKE_Dealers.thy` | 97 | gap 3 |
| `isabelle/tske/TSKE_Signs.thy` | 224 | sign selection, key norm (gaps 1, 4b) |
| `isabelle/tske/TSKE_KEM.thy` | 259 | the slot encryption: decryption identity and failure, IND-CPA with hints (gaps 2, 4b) |
| `isabelle/tske/TSKE_Avail.thy` | 317 | reconstruction, route F for all seats, the fingerprint relation (gap 4c, audit P1-10) |
| `isabelle/tske/TSKE_FO.thy` | 105 | the KEM of kem.rs as a construction and its random-oracle game: definitions only (gap 4a) |
| `isabelle/lattice/Lattice_Hints.thy` | 224 | Hint-MLWE with the redraw against without (gap 2) |

Text only (no statement or proof changed): `TSKE_Release.thy` (header, the note on `hint_adv`, signs), `TSKE_Generation.thy` (the redraw is the old code), `Lattice_Assumptions.thy` (paper statements named at `hint_mlwe` and `projection_proof`). `ROOT`: `Lattice_Hints` added to session `Lattice_Assumptions`; the five TSKE theories added to session `TSKE_Release`.

**Build p7, persvati, rc 0, 22 December 02:04 EST.**

```
TK2_TSKE: theory TK2_TSKE.TSKE_Dealers 100%     TK2_TSKE: theory TK2_Lattice.Lattice_Hints 100%
TK2_TSKE: theory TK2_TSKE.TSKE_Signs 100%       TK2_TSKE: theory TK2_TSKE.TSKE_KEM 100%
TK2_TSKE: theory TK2_TSKE.TSKE_FO 100%          TK2_TSKE: theory TK2_TSKE.TSKE_Avail 100%
TK2_TSKE: theory TK2_TSKE.TSKE_DKG / TSKE_Generation / TSKE_Verify / TSKE_Release 100%
Finished TK2_TSKE (0:00:54 elapsed time, 0:00:41 cpu time, factor 0.77)
```

What was built, exactly:
- The eleven files as they are in the tree now (checked with `cmp` after the sync), under lane-private session names (`TK2_Threshold`, `TK2_Coupling`, `TK2_Lattice`, `TK2_TSKE`); the only change is those names in `imports` and in the lane's ROOT.
- `threshold_mlkem/` and `coupling/` as they were at 01:24 EST. Other lanes were editing them; later edits are not in this build.
- **Not built:** session `TSKE_Release` under its own name from the shared ROOT, and the C1 lane's `Lattice_Sampling.thy`.

Seven builds (p1–p6 red on proof steps and typing, p7 green), one at a time, each about 90 seconds. Log, scripts and the lane ROOT: `lanes/L4-crypthol-games/isa-tske2-logs/`.

Instances: `toy_signs` (`signed_generation`), `toy_pke` (`slot_pke`). `slot_cpa`, `fo_kem` and `hint_mlwe` have no assumptions.

## 2. Gap 1: generation composed with release — NOT closed

### What is proved (`TSKE_Signs.thy`)

The part of the generation of commit 8d88df8 that decides the key. Contributions `x j` and masks `y j` of the closed dealer set are arbitrary; then a matrix M and N sign vectors; each dealer publishes `proj M (x j) (y j)`; a candidate passes if the signed sum of the publications is small; the slot takes the first that passes.

```isabelle
locale signed_generation = P: projection_proof proj_gen accept short ε + fixes proj small
  assumes proj_add: "proj M (a + b) (c + d) = proj M a c + proj M b d"
    and proj_neg: "proj M (- a) (- c) = - proj M a c"
    and accept_proj: "accept M xy = small (proj M (fst xy) (snd xy))"

lemma signed_projection: "ssum D eps (λj. proj M (x j) (y j)) = proj M (ssum D eps x) (ssum D eps y)"
lemma signed_public_key: "ssum D eps (λj. A *v s j + e j) = A *v ssum D eps s + ssum D eps e"
theorem long_key_passes_bound:
  "measure_pmf.prob proj_gen {M. ∃c<N. passes M D eps x y c ∧ ¬ short (key D eps x y c)} ≤ real N * ε"
corollary selected_key_short:
  "measure_pmf.prob proj_gen {M. ∃c. chosen M D N eps x y = Some c ∧ ¬ short (key D eps x y c)} ≤ real N * ε"
theorem selected_key_short_tries:
  "measure_pmf.prob (Pi_pmf {..<T} dflt (λ_. proj_gen))
     {F. ∃i<T. ∃c<N. passes (F i) D (eps i) x y c ∧ ¬ short (key D (eps i) x y c)} ≤ real T * (real N * ε)"
```

In English.
- The signed sum of the published projections is the projection of the signed sums, so the public test is a test of the key. The slot's public key is the key equation of the signed sums.
- Whatever the dealers committed and whatever the sign vectors are, a candidate passes with a key that is not short with probability at most N·ε over the matrix. The code has N = 128 and takes ε = 2^-136 from the crate's own lemma (crate report §3), which nobody but its author has read.
- If the seed can be tried T times (a last poster without an unpredictable beacon), the bound is multiplied by T. This is the only place where "the matrix comes from a hash" is treated, and only for the norm.
- **Ordering it needs.** Contributions, masks and sign vectors fixed before the matrix: the dealer set closes after phase 4, a dealer silent afterwards stays in, the matrix is a hash of the posts up to then. That a dealer's committed pair is well defined (binding of the phase-1 roots, the degree test) is the model, not a theorem.
- Not modelled: the oversize rule (a dealer whose own projection is too large is named and the pool is lost), and the case where no candidate passes.

### Why the composition is not done

I could not instantiate `mpc_adaptive.adaptive_keygen`, and I do not think it can be instantiated for this protocol as coded. Two reasons, both [INFERRED] from the locale's assumption and the crate report, not from a failed proof:

1. **The public key is on the board before anything is erased.** `pre_open_static` asks that the coalition's view before the opening be the view of an independent run, with the key supplied afterwards. In TSKE every t_j is posted in phase 2, while receivers still need their shares for the complaints of phases 3 and 7. So the view before any erasure determines the public key.
2. **The published polynomials pin linear functionals of every seat's share.** Each dealer posts w(Y) = ⟨c, R·X(Y) + Y(Y)⟩ and the phase-2 polynomial that ties t to the shares, with all 2f+1 coefficients. The first round's ideal functionality hands out a fresh Shamir sharing independent of the public key. For the full share vector that is not what the protocol gives: the share of a seat that releases later satisfies public linear equations. It can still be true for the part that is kept and released, the s-coordinates, if the shares of e, of the projection mask and of the two fingerprint masks are erased after phase 8 and the challenge functionals have full rank on them: those coordinates then act as pads. That needs either a release theorem for shares that are uniform on a public affine subspace (`adaptive_shares_free` proved again), or a proof of the pad statement. Neither is done.

**Erasure, stated.** For adaptive corruption after generation, a seat must have erased, for every dealer, its shares of e, y, μ, z, keeping the signed sums of its s-shares and of its release masks. Without that, corrupting a seat late gives 2f+1 linear equations per dealer on data that the simulation would have to explain.

**Per slot against per pool.** The closure does not remove the mismatch. The choice of which corrupt dealers stay is made once per pool, after the honest t of all its slots are posted, so the keys of one pool are correlated through it, and the release theorem takes independent keys per slot. What the closure adds is that nothing chosen after the matrix and the signs exist changes the key. `bias_bound` is generic in the contribution type, so read with pool-wide contributions it bounds events on the pool's whole key vector by the sum over the candidates; that reading is not a new theorem, and it does not give a release bound for a pool-wide choice.

## 3. Gap 2: the hint term and Hint-MLWE — closed at IND-CPA, not at IND-CCA

### Proved: IND-CPA with the hints public (`TSKE_KEM.thy`, locale `slot_cpa`)

Model of one slot key. One honest dealer outside the coalition has (s0, e0), publishes t0 = A s0 + e0 and the hint v0 under the common matrix M. `rest A M v0` is everything else and is public: the other dealers, the sign vectors, their publications. After t0 is posted the adversary still chooses which of its dealers stay (`sel w t0`). The slot key is `t = sg (cs w a) t0 + tau w a`. The adversary gets (A, t, t0, M, v0, w), names two messages and gets the encryption of one.

```isabelle
theorem cpa_hint_mlwe:
  "cpa_adv 𝒜 ≤ cpa_ideal_adv 𝒜 + H.plain_adv (tail_game True 𝒜) + H.plain_adv (tail_game False 𝒜)"
```

- `cpa_ideal`: the same game with t0 uniform and independent of the (s0, e0) the hint is about. No hint about the key is left in it.
- `H.plain_adv`: the advantage in the Hint-MLWE game without a redraw. The two reductions are the rest of the game itself. The step is an equality of games (`cpa_is_hint_real`, `cpa_ideal_is_hint_rand`), so nothing is lost.
- The coins are drawn before the adversary's first stage, which does not see them.
- **Not proved:** `cpa_ideal_adv` ≤ Module-LWE on the ciphertext. It is the textbook step. Here it costs two advantages per candidate of `sel`, because the adversary picks one of several uniform keys; I did not formalize it. The AFP entry CRYSTALS-Kyber_Security has the step for Kyber's types.

### Proved: the redraw (`Lattice_Hints.thy`)

```isabelle
theorem redraw_vs_plain:
  assumes "⋀s e. s ∈ set_pmf sec ⟹ e ∈ set_pmf err ⟹ 1 - ε ≤ acc s e"
  shows "adv 𝒜 ≤ plain_adv (gate 𝒜) + 2 * ε"
lemma no_check_plain: "(⋀v. ok v) ⟹ game b 𝒜 = plain b 𝒜"
```

If every (s, e) is accepted at the first draw with probability at least 1 − ε, the advantage in the game with the redraw is at most the advantage, in the game without, of the adversary that answers False on a rejected hint, plus 2ε. Since 8d88df8 the code has no redraw, so its game is `plain`.

### Not proved

- **Fujisaki–Okamoto.** No development exists in the AFP (I looked for one in `Game_Based_Crypto`, `CRYSTALS-Kyber_Security`, `CryptHOL`, `Oneway2Hiding`). `TSKE_FO.thy` has the construction (`fo_kem.encaps`, `decaps`), the random-oracle game (`rom_cca`) and one lemma; the theorem's form is in a comment there, with constants left open because no proof was checked. I worked out a proof plan and stopped at one step: the term for a valid ciphertext of an unqueried message. The adversary may guess several ciphertexts for one message, so the bound per oracle call that CryptHOL's `interaction_bounded_by_exec_gpv_bad` needs does not hold; it needs a deferred check with a count-dependent bound, or a guessing lemma. My estimate for the whole proof, unchecked: 600 to 900 lines.
- **The matrix from a hash, for secrecy.** `hint_mlwe` draws M independently. A last poster who picks among T seeds is covered for the norm only (§2).
- Hint-MLWE ≤ MLWE: as before, not attempted.

## 4. Gap 3: the honest-dealer count — closed (`TSKE_Dealers.thy`)

```isabelle
definition "privacy_threshold f D = min (2 * f) (D - 1)"
theorem dealer_outside_coalition:
  assumes "finite C" "0 < card dealers" "card C ≤ privacy_threshold f (card dealers)"
  shows "card dealers - card C ≤ card (dealers - C)" and "1 ≤ card (dealers - C)" and "∃j∈dealers. j ∉ C"
theorem all_deal_honest_outside:
  assumes "C ⊆ {..<3 * f + 1}" "card C ≤ 2 * f"  shows "f + 1 ≤ card ({..<3 * f + 1} - C)"
corollary dealers_outside_count:  … shows "max 1 (card dealers - 2 * f) ≤ card (dealers - C)"
lemma full_threshold: "2 * f + 1 ≤ D ⟹ privacy_threshold f D = 2 * f"
lemma threshold_at_least_f: "f < D ⟹ f ≤ privacy_threshold f D"
```

- `privacy_threshold` is params.rs's function with f = (n−1)/3.
- A coalition within the threshold of a dealer set leaves a dealer outside it. Every validator dealing, coalition of 2f: at least f+1 outside.
- For D dealers in general the number h of dealers outside is at least max(1, D − 2f). The secrecy statements are parametrized by h and need h ≥ 1, so a small committee is covered at its lower threshold D − 1.
- On the dealer side the threshold is tight: the coalition of all D dealers leaves none. `Setup::new` (≥ 2f+1 dealers) gives 2f; `with_privacy` (> f dealers) gives at least f.
- Pure counting. It does not say that a dealer outside the coalition keeps its contribution secret; that is §3 and the first round's generation privacy.

## 5. Gap 4

### (a) IND-CCA of the concrete KEM — not closed

Only the definitions of `TSKE_FO.thy` and the IND-CPA step of §3.

### (b) Correctness — closed, conditional on a tail assumption (`TSKE_KEM.thy`)

```isabelle
theorem decrypt_identity:
  "dcmp (snd (enc encode cmp A (A *v s + e) msg r e')) - ip s (fst (enc encode cmp A (A *v s + e) msg r e'))
   = encode msg + noise encode cmp dcmp A s e msg r e'"
-- noise = ip e r + e' $ None - ip s (χ i. e' $ Some i) + (dcmp (cmp x) - x),  x the value before compression

locale slot_pke = … assumes decode_tol: "tol w ⟹ decode (encode msg + w) = msg"
  and tail: "good s e ⟹ measure_pmf.prob coins {(r, e'). ¬ tol (noise encode cmp dcmp A s e msg r e')} ≤ δ"
theorem decryption_failure:
  assumes "good s e"
  shows "measure_pmf.prob coins {(r, e'). dec decode dcmp s (enc encode cmp A (A *v s + e) msg r e') ≠ msg} ≤ δ"
```

- Any finite commutative ring. u = Aᵀr + e1, v = compress(⟨t, r⟩ + e2 + encoded message), as kem.rs. What decryption decodes is the encoded message plus ⟨e, r⟩ + e2 − ⟨s, e1⟩ plus the compression error: proved.
- **The inequality the parameters must satisfy** is `tail`: for every key with ‖(s, e)‖ ≤ NOISE_CAP and every message, Pr over honest coins [some coefficient of ⟨e, r⟩ + e2 − ⟨s, e1⟩ + c_v is at least q/4 in absolute value] ≤ δ, with |c_v| ≤ q/2^(DV+1). This is params.rs's claim for NOISE_CAP = 12538 at δ = 2^-128. It is assumed, not proved: no binomial tail is formalized. `decode_tol` is a property of the decoder (threshold q/4), also assumed for the abstract one.
- With §2: the key a slot takes is `good` except with probability N·ε, when `short` implies `good`. The two bounds are separate theorems; their sum (failure ≤ N·ε + δ over the matrix and the coins) is not stated as one.
- This is correctness of the encryption. Correctness of the KEM follows by `fo_kem.decaps_encaps`.

### (c) Availability — closed, conditional (`TSKE_Avail.thy`)

```isabelle
theorem rebuild_shares:
  assumes "distinct ps" "length ps = Suc d" "length cs = d"
  shows "rebuild d ps (map (shamir_eval s cs) ps) = s"
theorem wrong_shares_identified:
  assumes "finite W"
  shows "measure (measure_spmf (spmf_of_set UNIV)) (misjudged W sl σ μ σc μc) ≤ card W / real CARD('k ⇒ 'f)"
theorem slot_key_available:   (Acc = seats below 3f+1 that sent a share that passes route F)
  assumes "length cs = 2 * f" "inj_on pt {..<3 * f + 1}" "Hn ⊆ {..<3 * f + 1}" "2 * f + 1 ≤ card Hn"
    and "⋀j. j ∈ Hn ⟹ sent j ∧ rcv j = σ j ∧ σc j = σ j ∧ μc j = μ j"
    and "ρ ∉ misjudged {..<3 * f + 1} sl σ μ σc μc"
    and "⋀j. j ∈ Acc ⟹ ¬ collides (leaf of the received share) (committed leaf)"
  shows "2 * f + 1 ≤ card Acc" and "⋀j. j ∈ Acc ⟹ rcv j = σ j"
    and "⋀G. ⟦distinct G; set G ⊆ Acc; length G = 2 * f + 1⟧ ⟹ rebuild (2 * f) (map pt G) (map rcv G) = s"
```

In English. If at least 2f+1 seats (with at most f wrong or missing among 3f+1, the others are that many) have sent the share they committed to, then at least 2f+1 received shares pass, every share that passes is the true one, and any 2f+1 that pass give the key. This holds for every fingerprint challenge outside an event of probability at most n/q^r, and as long as no accepted leaf collides with a committed one.
- No claim that a slot is decided or that shares arrive.
- `rebuild` is "the secret that the shares determine" (a definite description), not the code's interpolation; the two agree on shares of one sharing.
- Still an input: that all seats' committed shares and masks lie on one sharing of degree 2f fixed before the challenge. See P1-10 below.

## 6. The four P1 findings of audit-4 on TSKE

**P1-7, the pieces are not composed though the header says "end to end".** Still not composed (§2). The header of `TSKE_Release.thy` now says "against an ideal key generation", "Not end to end", and names what is unused.

**P1-8, `hint_adv` is not a Hint-MLWE advantage.** Correct, and unchanged: the theorems with `hint_adv` are a triangle inequality for any `hs`. A note at its definition now says so. The Hint-MLWE game enters at IND-CPA (`cpa_hint_mlwe`), and the IND-CCA step is missing. No sentence "under IND-CCA plus Hint-MLWE" should be written.

**P1-9, the release hypothesis with round keys on.** I took the first option: the theorems are for release after decision only, and the header says that the precommit layer path is not covered. I did not add the round-key case. One thing to know before someone does [INFERRED, from `release_on_locked_vote` and the counting in `tske_release_after_decision`]: under rule (b) the seats exposed for a losing slot are up to f honest ones that locked plus f corrupt, which is already 2f. The f honest-but-curious seats of the first round's theorem do not fit under degree 2f there; with round keys the collusion claim would have to be f Byzantine and no further readers, or the degree higher. `DoubleVote` and `WrongLayer` evidence: not done.

**P1-10, `wrong_share_detected` assumes the relation.** Partly answered, in `TSKE_Avail.thy`:

```isabelle
theorem public_fingerprint_is_true:
  assumes "length cs = d" "length ms = d" "length ψs = d" "distinct ps" "length ps = Suc d"
    and "⋀y. y ∈ set ps ⟹ shamir_eval ψ0 ψs y = fpr ρ (shamir_eval s cs y) (shamir_eval m0 ms y)"
  shows "shamir_eval ψ0 ψs x = fpr ρ (shamir_eval s cs x) (shamir_eval m0 ms x)"
theorem wrong_share_detected_checked:
  "measure … {ρ. ∃ψ0 ψs σ'. length ψs = d
        ∧ (∀y∈set ps. shamir_eval ψ0 ψs y = fpr ρ (shamir_eval s cs y) (shamir_eval m0 ms y))
        ∧ σ' ≠ shamir_eval s cs xj ∧ share_ok (H (PLeaf sl j σc μc)) ρ (shamir_eval ψ0 ψs xj) sl j σ' ∧ ¬ collides …}
   ≤ 1 / real CARD('k ⇒ 'f)"
```

- The public value at a seat is no longer assumed to be the true fingerprint. Any polynomial of degree at most d may be posted after the challenge; if d+1 receivers find it equal to the fingerprint of their own share and mask (the check they run in phase 7), it has the right value at every point, corrupt seats included. The soundness bound then holds with that check as the hypothesis.
- **What remains assumed:** the shares and masks of all seats are the values of one sharing of degree at most d, fixed before the challenge. That is the conclusion of the phase-2 degree test and the complaints, which is not proved; it is also where "the secret matches t" and "the key is short" would have to enter (`selected_key_short` gives the last one for the sum, under the detection lemma). `honest_validator.gen_psi` is still an assumption of the evidence theorems.
- The challenge is uniform in the theorem and a hash of the board in the code. Grinding is not modelled here.

## 7. Assumptions, by name

| Name | Where | Kind |
|---|---|---|
| Hint-MLWE without redraw, `hint_mlwe.plain` | `cpa_hint_mlwe` | game, advantage term. ENP24 Definition 3 with Q = 1 (comment at `hint_mlwe`) |
| `cpa_ideal_adv` | `cpa_hint_mlwe` | game term; its reduction to Module-LWE is not formalized |
| `projection_proof` (ε) | `signed_generation` | locale assumption, instances `exact_check`, `toy_signs`. ENP24 Lemma 2 in form; the crate uses its own lemma with other constants |
| `slot_pke.tail` (δ), `decode_tol` | `decryption_failure` | locale assumptions, instance `toy_pke` |
| no hash collision; challenge outside `misjudged` | `slot_key_available` | premises; the second has probability at least 1 − n/q^r |
| one sharing of degree 2f behind all committed shares | `slot_key_available`, `wrong_share_detected_checked` | premise (the form of the statements) |

`lattice_facts` and `mlwe` are used by no TSKE theorem.

## 8. Process

- **Read.** The first report and the four TSKE theories and `Lattice_Assumptions.thy` in full; `kem.rs` and `params.rs` in full; the crate report's newest section and the audit-fixes section; `Threshold_Release.thy` (definitions and theorems), `Random_Function.thy`, `KEM_Steps.thy` step B, `Coupled_Release.thy`, `Coupled_ROM.thy` (first 140 lines), `Adaptive_Core.thy` (the locale and the real game); the TSKE section of `audit-4.md`.
- **Not read.** `dkg.rs`, `validator.rs`, `release.rs`, `bft.rs`, `roundkey.rs` in this round: the model of §2 is from the crate report's description of 8d88df8, not from the code. `tske-audit/audit.md`. The L5 and L7 notes beyond the survey's FO row. Eprint 2026/1920. Of ENP24 only Definition 3 and the heading of Lemma 2; of 2023/623 only Definition 7. HHK17 was not reread: the form of the FO bound in `TSKE_FO.thy` is from memory.
- **Machines.** persvati only, lane directory `/home/ember/mdpool/isabelle/work/isa-tske2/` (sources and logs). Heaps `TK2_Threshold` and `TK2_Coupling` and the six `TK2_*` log files in the shared heap store were made by this lane and removed by it after the green build (about 65 MB); a re-check rebuilds them in about four minutes. No process was stopped. The Mac was loaded (load average 20 to 48), so nothing was built there.
- **Shared files.** `isabelle/ROOT`: seven theory lines added, nothing else. `Lattice_Assumptions.thy`: three comment blocks changed. Nothing in pqtr. Nothing committed.
