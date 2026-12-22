# L7: what exists for QROM proofs in Isabelle, and a plan for a clean QROM IND-CCA proof of FIPS 203 ML-KEM-768

20 December 2026.

Tags:
- [READ] means I read the source named, at the place given.
- [CLAIMED] means a third party says it and I did not check.
- [INFERRED] means my own reasoning.

Nothing was built. I read AFP sources copied from the Isabelle2026 AFP release on the build host (`/home/the build host/tools/Isabelle2026/afp/afp-2026-12-20/thys`, per ISABELLE_READY).

Working copies are in this directory:
- `afp-src/` holds Oneway2Hiding, Compressed_Oracles and parts of Registers and Kraus_Maps.
- `txt/` holds paper text extracted with pdftotext.
- `dl/` holds web downloads: the qrhl-tool and hksu-verification READMEs, Unruh's ITP 2026 paper and Heidler's thesis.

## Short answer

**Recommended route: (c), a hybrid inside one Isabelle/HOL development.** There is no external tool and no trusted tactic.
- **Quantum layer.** The QROM steps live in a thin library on top of the AFP quantum stack:
  - Complex_Bounded_Operators → Hilbert_Space_Tensor_Product → Registers → Kraus_Maps → Oneway2Hiding;
  - Compressed_Oracles later, if needed.
- **Classical layer.** K-PKE, its IND-CPA proof from Module-LWE, and the correctness analysis live in CryptHOL / HOL-Probability.
- **Interface.** The two layers meet at one stated interface: a quantum algorithm with classical input and classical output denotes an spmf kernel `'in ⇒ 'out spmf`. Every assumption that crosses from CryptHOL into the quantum layer is a non-interactive game, so its adversary is such a kernel.

**The FO step follows Jiang–Zhang–Ma, ePrint 2019/134, Theorem 1.** That theorem covers "KEM-I = FO⊥̸_m[PKE, G, H, f]" with PRF-based implicit rejection, from IND-CPA plus δ-correctness, in the QROM. It is the only published QROM proof of FO⊥̸_m that I found which needs neither of the following:
- injectivity (BHH+19), or
- γ-spreadness and the Punc transform (HKSU).

FIPS 203's transform is exactly FO⊥̸_m in this sense, once two facts are used:
- the H(ek) suffix is constant in the single-user game;
- the 64-byte output of G splits into two independent random oracles (Barbosa–Hülsing 2023/755, §1, [READ]).

**Cold question: has anyone already machine-checked FO with implicit rejection in the QROM? Yes, once.** Unruh, ASIACRYPT 2020 (ePrint 2020/962), did it in qrhl-tool.
- **Which variant:** HKSU's FO⊥̸_m ∘ Punc. It has separate oracles for coins and key and a PRF for rejection, and it follows the February 2019 HKSU proof.
- **Extra assumption:** that proof needs an axiom that the base scheme's encryption is injective (`enc0_injective`).
- **Trusted parts:** the development is not foundational. qrhl-tool's rules and its o2h tactic are trusted Scala code, and Isabelle sees programs and `Pr[...]` only as axiomatized constants. Adversary termination and query bounds are `admit`ted.
- **Scheme:** it is generic. It has no ML-KEM instance, no H(ek) prefix and no combined G.

Ours would differ in three ways:
1. It would be the first foundational QROM proof of a deployed post-quantum scheme. Heidler's 2025 thesis says no such proof existed as of February 2025 [READ].
2. It would follow FIPS 203's final transform exactly, with no injectivity, spreadness or Punc assumption.
3. It would be instantiated end to end with FIPS 203 K-PKE under Module-LWE.

Details at the end.

## 1. What exists

### 1.1 Unruh's qRHL work and the HKSU FO verification

- **Paper.** "Post-Quantum Verification of Fujisaki-Okamoto", ASIACRYPT 2020, ePrint 2020/962. [READ: abstract, §1, §3, §4 opening, App. A, App. B]
  - **What is verified:** the IND-CCA security of HKSU's FO variant, built in three steps: Punc (remove one message from the message space), then T (derandomize with G), then U⊥̸_m (key K = H(m), implicit rejection K = PRF(k, c)) (§3, Figs. 2–4).
  - **Proof followed:** the February 2019 version of HKSU, which requires injective encryption. Footnote 7 says later HKSU versions dropped that requirement but are "an almost complete rewrite", so the formalization cannot simply be updated.
  - **Size:** 3455 lines of qRHL plus 1727 lines of Isabelle and 136 programs (§1).
  - **Main theorem:** Fig. 6. The bound has two PRF terms and two IND-CPA square-root terms of the form 2·√(1+q)·√(|Adv| + 4q/|M|). The correctness term is 8·√(4(q+qD+2)(q+qD+1)·correctness) + 2·correctness.
  - **Trusted parts:**
    - Termination and query-count facts about the adversary are axioms closed with `admit` (App. A). The tool cannot quantify over programs.
    - Injectivity of the base scheme is an axiom (`enc0_injective`, §4).
    - The `o2h` tactic implements the semi-classical O2H theorem of Ambainis–Hamburg–Unruh (AHU), Theorem 1 (App. B.2). The tactic is hard-coded.
- **The tool, in Unruh's own description.** "Developing a Quantum Crypto Theorem Prover from Scratch", ITP 2026 invited paper, LIPIcs vol. 382, art. 2. [READ, whole paper, `dl/unruh-itp2026.txt`]
  - qrhl-tool is a hybrid: Scala implements the qRHL judgements, and Isabelle/HOL handles the ambient logic.
  - It is **not foundational.** "Program constructors (such as assign, sample, while, ...) are simply axiomatized constants. This means, Isabelle cannot prove anything about these programs." `Pr[...]` is also an axiomatized constant. Tactics correspond to rules "proven secure ... but not implemented foundationally" (§4.4, §5).
  - The tool has no runtime reasoning.
  - Local variables and procedures are handled ad hoc. A refactoring on the `topic-registers` branch is "currently in an unusable state" (§6).
  - Unruh is considering a rewrite in Lean.
  - The same paper states that "the implementation of EasyPQC does not match the theory in the paper, and is not sound". [READ that this claim is in the paper; CLAIMED as to its truth]
- **Maintenance.** [READ: GitHub README and releases API, `dl/`]
  - qrhl-tool's latest release is v0.7.5 (9 March 2026). v0.7.4 (February 2026) moved to "Isabelle2025-2", as the release notes call it.
  - The hksu-verification repository was last pushed 3 July 2025 and targets qrhl-tool v0.7.3. So the FO proof has been kept running, on an Isabelle release before Isabelle2026.
- **Relation to CryptHOL:** none. qrhl-tool loads its own Isabelle theories (`QRHL.QRHL`) and does not use CryptHOL. In Unruh's POPL 2019 qRHL paper, CryptHOL and EasyCrypt are the tools shown to accept a protocol that is insecure against quantum adversaries (the CHSH example). [READ: citation in 2020/962 §1]

### 1.2 AFP quantum entries (Isabelle2026 AFP, read on the build host)

| Entry | What it gives | Relevance |
|---|---|---|
| Complex_Bounded_Operators (Caballero, Unruh) | bounded operators, ℓ², subspaces | base of everything below [READ ROOT] |
| Hilbert_Space_Tensor_Product (Unruh) | tensor products, trace class, partial trace | base [READ ROOT] |
| Registers (Unruh) | "quantum references": compatible subsystems `X`, `Y`, pairs `(X;Y)`, `Fst`/`Snd` | the register model the O2H uses [READ ROOT, file list] |
| Kraus_Maps (Unruh) | Kraus families, quantum channels | mixed adversaries [READ ROOT] |
| **Oneway2Hiding** (Heidler, Unruh; CPP 2025) | semi-classical O2H (AHU Theorem 1), six variants, mixed and non-terminating adversaries | the main reusable QROM lemma [READ: O2H_Theorem.thy, Definition_O2H.thy, Mixed_O2H.thy, Run_Adversary.thy (parts)] |
| **Compressed_Oracles** (Unruh, December 2025) | Zhandry's compressed oracle, `standard_query_is_ro`, hardness of finding a zero and of finding a collision | not needed for the recommended route; needed for HHM-style or tight-δ variants [READ: abstract, definition list, Oracle_Programs datatype] |
| QHLProver, Isabelle_Marries_Dirac | quantum Hoare logic and quantum circuits over Jordan_Normal_Form matrices | separate finite-matrix stack with no oracle or crypto support; not useful here [READ ROOT only] |
| CryptHOL, Game_Based_Crypto | classical spmf/gpv games, PRF locale, ROM | classical layer [READ by L5; I read nothing new] |
| CRYSTALS-Kyber, CRYSTALS-Kyber_Security (Kreuzer = Heidler) | Kyber PKE, NTT, IND-CPA from MLWE (classical), δ-correctness for HHK's δ | partial reuse, see §3 [L5 READ; I checked the NTT instance] |

Facts about Oneway2Hiding that shape the plan. All are [READ] in `afp-src/Oneway2Hiding/`.

- **Adversary model.** An adversary is `'mem kraus_adv`: a sequence of d+1 Kraus maps interleaved with oracle unitaries `Uquery H : |x,y⟩ ↦ |x, y + H x⟩` acting on registers `(X;Y)` (`run_mixed_adv`, Run_Adversary.thy l.81). Queries are sequential only; parallel queries are omitted because the type would need dependent types.
- **Main theorems.** The main theorem `mixed_o2h_term` (O2H_Theorem.thy l.704) is |Pleft − Pright| ≤ 4·√((d+1)·Pfind). The paper has 2·√(...). The factor-2 loss comes from the mixed-state proof that avoids Bures distance and fidelity (Heidler thesis §7.4). The variant with "b = 1 ∧ ¬Find" (`mixed_o2h_term_3`, l.844) gives 2·√((d+1)·Pfind).
- **No auxiliary input to the adversary.** The locale fixes the adversary `E`, the initial state `init` and the final projector `P` independently of the sampled `(H, G, S, z)`. `ρleft = Σ distr(H,S,z) · run_mixed_A E H`, so `z` is sampled but never given to the adversary (Mixed_O2H.thy l.16–72). FO proofs need the adversary's input (pk, c*, K*) to be correlated with the reprogrammed point. This is a real gap, but a cheap one: for each fixed z, instantiate the locale with the distribution conditioned on z and with `E_z`, `init_z`, `P_z`. Then average, using |E X| ≤ E|X| and concavity of √ (Jensen). [INFERRED]
- **Distribution.** It must have finite support (`finite_carrier`). That is fine for ML-KEM, whose types are all finite.
- **What is missing.** AHU Theorem 2 / Corollary 1 ("search in a semi-classical oracle": Pr[Find] ≤ 4q·Pmax when S and the input are independent) is **not** formalized. I grepped for it and found nothing. Heidler's thesis §7.4 lists it as future work [READ].

Compressed_Oracles models oracle programs as lists of `ProgramStep U | QueryStep X Y` on pure states (Oracle_Programs.thy l.11). It is a second, simpler adversary datatype; it should be unified with the O2H one, not duplicated. [READ, INFERRED]

The AFP Kyber NTT is the complete negacyclic NTT, instantiated at q = 7681 (Kyber_NTT_Values.thy: `fin7681`, `62^256 = −1`). FIPS 203 uses q = 3329, which has no 512th root of unity (3328 = 2⁸·13), and therefore the incomplete NTT with base-case multiplication (FIPS 203 Algorithms 9–12). **The FIPS 203 NTT is not in the AFP.** [READ the instance; INFERRED the arithmetic]

### 1.3 Other QROM mechanizations, any tool

- **qrhl-tool / HKSU FO (Unruh 2020):** see §1.1. It is the only machine-checked FO in the QROM that I found. [READ]
- **EasyPQC** (Barbosa, Barthe, Fan, Grégoire, Hung, Katz, Strub, Wu, Zhou; CCS 2021; ePrint 2021/1253). [READ abstract and case-study list]
  - It extends EasyCrypt with a post-quantum interpretation of pRHL (cq-couplings) and QROM proof principles stated as axioms.
  - The case studies are a PRF-based MAC, Full Domain Hash and GPV08 IBE. There is **no FO.**
  - Its stated limitation: "quantum queries to the QROM [must] not involve measurements", so semi-classical oracles are handled only indirectly.
  - Unruh (ITP 2026) says the implementation is unsound [CLAIMED].
- **EasyCrypt "Formally verifying Kyber, Episode V"** (ePrint 2024/843) is classical ROM only, and QROM is listed as future work. [READ by L5]
- **EasyCrypt-KEMs** (sandbox-quantum, GitHub) covers binding properties of ML-KEM and of HHK's FO. The README says the HHK transform "is accompanied by a security analysis against quantum adversaries"; I read that as describing the paper, not the mechanization. [CLAIMED, from a search snippet; not read]
- **CryptoVerif, post-quantum sound** (Blanchet–Jacomme, CSF 2024). Per the manual snippet, the post-quantum library is "essentially all assumptions from the default library except the Random Oracle Model". So it has no QROM. [CLAIMED]
- **PQ-Squirrel** (Cremers–Fontaine–Jacomme, ePrint 2022/401) is a post-quantum sound protocol logic. I did not check whether it has a QROM. [not read beyond title page]
- **Lean / Rocq:**
  - Heidler's thesis (Feb 2025) says "CryptoVerif, Lean or Coq do not have any formalizations of post-quantum cryptography yet" [READ, her claim].
  - A thesis proposal by Quang Dao says they are "working on a proof in the quantum random oracle model" for proof systems [CLAIMED, search snippet].
  - ember's `~/dev/qsag` (Lean): not read, as instructed.
- **Heidler, "Formalization and Verification of Post-Quantum Cryptography"** (TUM PhD thesis, 2025). [READ: abstract, §4.3, §7.3–7.4, §8 future work]
  - The same person wrote the AFP Kyber entries (as Kreuzer) and the O2H entry.
  - The thesis states: "there is no full and foundational proof of any security property of a PQC system against quantum adversaries."
  - It lists "can we, ultimately, foundationally prove security properties for Kyber in the quantum setting?" as open.

### 1.4 Which published QROM proof fits FIPS 203's transform

**FIPS 203's transform.** [READ, `paperbin/2024-nist-fips-203-ml-kem-standard.txt`, Algorithms 17–18]
- Encaps: (K, r) ← G(m‖H(ek)), then c ← K-PKE.Encrypt(ek, m, r).
- Decaps: m′ ← Decrypt; (K′, r′) ← G(m′‖h); K̄ ← J(z‖c); c′ ← Encrypt(ek, m′, r′); output K̄ if c ≠ c′.
- There is no hash of m first and no hash of c in the key.

In HHK notation this is FO⊥̸_m with three features:
- G's output split into an r-oracle and a K-oracle;
- PRF rejection J(z, ·);
- a constant H(ek) input in the single-user game.

Barbosa–Hülsing 2023/755 §1 gives the argument for both reductions (ignore H(pk) when there is one key; split a product-codomain random oracle) and calls the move to this transform "a good choice from a provable security point of view". [READ]

| Proof | Variant | Extra conditions | Tools needed | Fit |
|---|---|---|---|---|
| **Jiang–Zhang–Ma 2019/134, Thm 1** [READ statement, Fig. 1, games G0–G9] | FO⊥̸_m, K = H(m), reject with PRF f(k,c) | δ-correct and IND-CPA only | AHU Thm 1, AHU Cor 1, generic Bernoulli distinguishing lemma | **exact** |
| HKSU 2018/928 (Jan 2020 version), Thm 3.2 / 3.6 [READ statements] | FO⊥̸_m ∘ Punc (or DS) | γ-spread, Punc, ε_dis-disjointness | AHU Thm 1, GDPB lemma (Lemma 2.9) | needs Punc, which costs about 1/\|M\| statistically [INFERRED], plus spreadness of K-PKE |
| Unruh 2020/962 (mechanized HKSU, 2019 version) [READ] | FO⊥̸_m ∘ Punc | injectivity axiom | o2h tactic | not FIPS 203; injectivity unproven for K-PKE |
| BHH+19, 2019/590, Thm 2 + Thm 5 [READ statements] | U⊥̸ with K = H(m,c), then ↔ U⊥̸_m | ε-injective dPKE | double-sided O2H | injectivity of ML-KEM's derandomized K-PKE would have to be proved; I found no such proof |
| Hövelmanns–Hülsing–Majenz 2022/365, Cor. 8/9 [READ §7, App. A] | FO⊥_m (explicit rejection); implicit follows by BHH+19 Thm 3 | γ-spread, FFP-NG analysis, decryption-error variance/tail | extractable QROM (compressed oracles with extraction), semi-classical OWTH in eQROM | better δ dependence (no q²δ) but heavy machinery; a second-phase target |
| Grubbs–Maram–Paterson 2021/708, Maram–Xagawa 2022/1696, Barbosa–Hülsing 2023/755 | round-3 Kyber transform (K = KDF(K̃‖H(c)), m pre-hashed) | collision terms, injectivity | — | **not** FIPS 203; final FIPS 203 dropped those steps [READ BH note; GMP/MX titles only] |
| Jiang–Zhang–Chen–Wang–Ma 2017/1096 (CRYPTO 2018) [READ abstract, theorem list] | FO⊥̸, FO⊥̸_m from OW-CPA | — | original O2H, q-factor loss | superseded by 2019/134 |

On the δ term:
- JZM state 4·qG·√δ, using a 2q·√γ Bernoulli-distinguishing lemma (their Lemma 2).
- HKSU use the tighter 8(q+1)²·λ (their Lemma 2.9, citing Ambainis–Rosmanis–Unruh FOCS 2014 Lemma 37 and Hülsing–Rijneveld–Song 2016 Lemma 3) for the same game hop. [READ both statements]
- The hop is the same in both proofs: replace G by a G′ that samples only "good" coins. So the δ term depends on which generic-distinguishing lemma we formalize, not on which paper we follow.
- With δ = 2^-164.8 and q = 2^64, the term 4q√δ is about 2^-16.4, while 16(q+1)²δ is about 2^-32.8. [INFERRED arithmetic]
- The plan formalizes the weak lemma first, because it follows from AFP O2H plus AHU Cor. 1. The tight lemma is a separate item.

## 2. Routes compared

**(a) Extend CryptHOL itself with a QROM layer.**
- CryptHOL's `gpv` is a classical interaction tree, and its `spmf` is classical. Neither can carry superposition queries, so a QROM layer cannot live inside `gpv`.
- A "quantum gpv" (a monad of completely positive maps with oracle calls) would be a new program logic. It would duplicate Unruh's foundational quantum stack rather than reuse it.
- What *can* be kept from CryptHOL is all classical reasoning about distributions. That is route (c). [INFERRED]

**(b) Use or port qrhl-tool.**
- For: it is maintained, it has a relational program logic with tactics, and it holds the only prior FO proof.
- Against, given ember's goal of clean artifacts:
  - It is non-foundational: the programs and `Pr` are axiomatized constants, and the rules are trusted Scala.
  - The adversary's facts are `admit`ted.
  - It runs on an Isabelle release before Isabelle2026, and the planned refactor is unusable today (Unruh, ITP 2026).
  - The HKSU proof there is for a different variant, an older proof, and has an injectivity axiom; a FIPS 203 proof would be a new development anyway.
  - The o2h tactic is not connected to the AFP O2H proof (Heidler thesis §7.4: "the most interesting follow-up work is the connection of the O2H formalization to the qrhl-tool").
- Porting the hksu-verification files would import those axioms. [READ facts; INFERRED conclusion]

**(c) Hybrid with a stated interface (recommended).**

Every quantum game in the JZM proof has the same shape:
1. Sample classical values (keys, oracle functions, challenge) from an spmf.
2. Run a quantum adversary against oracles that are fixed functions of those values.
3. Measure a classical outcome.

Every hop is one of four kinds:
- (i) an equality of distributions of classical oracle tuples. These are classical and belong in CryptHOL/HOL-Probability. They lift by a "quantum run depends only on the distribution of the classical tuple" lemma.
- (ii) a PRF hop.
- (iii) semi-classical O2H.
- (iv) a search or Bernoulli-distinguishing bound.

Only (iii) and (iv) need quantum mathematics, and the AFP already supplies most of (iii).

The K-PKE side is a straight-line proof whose adversaries are non-interactive. A quantum algorithm with classical input and output is semantically just a Markov kernel, so CryptHOL proofs over adversaries typed `'in ⇒ bool spmf` hold for quantum adversaries without change, provided every reduction uses the adversary exactly once, straight-line. That is checkable by reading the reduction definitions. [INFERRED; this is EasyPQC's and Unruh's observation that classical proofs fail only with rewinding or quantum oracle access]

**Design rule:** everything that crosses from CryptHOL into the quantum layer is a non-interactive game. The one interactive assumption, PRF security of J with qD adaptive classical queries, is stated directly in the quantum layer as PRF security against quantum algorithms making classical queries.

**Risk.** CryptHOL and the Registers/Complex_Bounded_Operators stack may clash on notation or names when imported into one theory (for example `⊕`, `Fst`/`Snd`, `⊗`). I did not test this. The first task is a two-line theory importing both, built on the build host. [INFERRED risk]

## 3. The plan: lemma list in dependency order

Notation:
- M = {0,1}^256 (messages).
- G : M × {0,1}^256 → {0,1}^256 × {0,1}^256 is the FO random oracle (SHA3-512 on 64-byte inputs).
- The adversary makes q_G quantum G-queries and q_D classical decapsulation queries.

All counts include the queries the games make themselves (JZM's convention, §2 of 2019/134).

### Part Q: quantum layer (new theories over Registers, Kraus_Maps and Oneway2Hiding)

- **Q1. Oracle algorithms with auxiliary classical input.**
  - **Definitions:**
    - An algorithm is a family, indexed by its classical input z, of initial states and Kraus-map sequences.
    - Steps are labelled as either a quantum query to a named oracle or a classical query, meaning measure the input register, apply a classical function, write the answer.
    - Query counting is per oracle.
    - `qalg_kernel :: alg ⇒ 'in ⇒ 'out spmf`: the outcome distribution of the final measurement.
  - **Reuse:** generalize `run_mixed_adv` (Oneway2Hiding/Run_Adversary.thy). Unify with Compressed_Oracles' `program_step` rather than adding a third adversary type.
  - **Source:** AHU 2018/904 §2 for the model; Heidler–Unruh CPP 2025 for the formal choices.
- **Q2. Congruence.**
  - **Statement:** the outcome probability of a game "sample (z, oracles) from an spmf, run the algorithm, measure" depends only on the spmf.
  - **Consequence:** classical distribution equalities proved in CryptHOL lift to quantum games.
  - **Corollary:** classical queries to an oracle that the hop does not change can be folded into the z-indexed Kraus maps.
  - **Source:** none; it is a definitional lemma.
- **Q3. Semi-classical O2H with auxiliary input** (AHU 2018/904, Thm 1).
  - **Statement:** for an arbitrary joint distribution of (O₁, O₂, S, z) with O₁ = O₂ outside S, and an algorithm A(z) of query depth d:
    - |Pr[A^{O₁}(z)=1] − Pr[A^{O₂}(z)=1]| ≤ 4√((d+1)·Pfind);
    - the ¬Find variant has bound 2√((d+1)·Pfind).
  - **Proof:** for each z, instantiate `o2h_theorem` with the conditional distribution and with `E_z`, `init_z`, `P_z`; then average and apply Jensen to √. The FO proof's |Pr[G5] − Pr[G6 ∧ ¬Find]| comes from `mixed_o2h_term_3` together with the AFP fact that the ¬Find branch is the same for O₁\S and O₂\S (O2H_Theorem.thy l.581).
- **Q4. Search in a semi-classical oracle** (AHU 2018/904, Thm 2 and Cor. 1, §5.3).
  - **Statement:** if S and z are independent and A makes q queries, then Pr[Find : A^{O_S^SC}(z)] ≤ 4q·max_x Pr[x ∈ S].
  - **Proof:** the pure-state proof is a potential-function induction, r_{i+1} − r_i ≤ 4g_{i+1} (about 1.5 pages). Extend to mixed adversaries with the purification machinery already in Oneway2Hiding/Purification.thy.
  - **Status:** new; not in the AFP.
- **Q5. Puncturing hides the punctured values.**
  - **Statement:** the Find probability and the ¬Find branch of A^{O\S} do not depend on O's values on S.
  - **Use:** JZM games G6 → G7 → G8 are equalities.
  - **Reuse:** AFP lemmas `Pfind_G_H_same` and the ¬Find-equality at O2H_Theorem.thy l.581–600.
- **Q6. Generic Bernoulli distinguishing.**
  - **Setup:** F(x) ~ Bernoulli(λ_x) with λ_x ≤ λ, independently for each x. N ≡ 0. A makes q queries.
  - **Q6a (weak):** |Pr[A^F=1] − Pr[A^N=1]| ≤ c·(q+1)·√λ. This follows from Q3 with S = F⁻¹(1), together with Q4 applied with Pmax ≤ λ. The constant c will be larger than JZM's 2 because of the AFP factor 4 and because each G-query costs 2 F-queries (compute and uncompute). Source: JZM 2019/134 Lemma 2.
  - **Q6b (tight):** ≤ 8(q+1)²·λ. Source: HKSU 2018/928 Lemma 2.9, from ARU FOCS 2014 Lemma 37 and HRS 2016 Lemma 3. The proof route is not yet chosen: either ARU's argument or a compressed-oracle argument starting from Compressed_Oracles' `zero_finding_is_hard`.
  - **Order:** Q6a first. Q6b only tightens the δ term.
- **Q7. Random-function facts.** These are classical, proved over spmf, and lifted by Q2.
  - **(a) Product split:** a random function into Y₁ × Y₂ is two independent random functions (Barbosa–Hülsing 2023/755 §1).
  - **(b) Composition with an injection:** a random function composed with an injective map is a random function (JZM, G2 → G3).
  - **(c) Disjoint restrictions:** restrictions of one random function to disjoint domains are independent (JZM, G3 → G4).
  - **(d) Point reprogramming** (JZM, G5 → G6).
  - **(e) Good-coin sampling:** G′ samples coins from R_good(pk, sk, m). G′ equals "G drawn through a Bernoulli F", which turns the G → G′ hop into Q6.

### Part F: FO⊥̸_m with FIPS 203's G(m‖h) and J(z‖c)

This follows JZM 2019/134 §3, Theorem 1, games G0–G9, rewritten for a single oracle G on M × {0,1}^256 with S = {(m*, H(ek))}.

- **F0. Definitions.**
  - `ml_kem_fo` over an abstract inner scheme (key_gen, enc with explicit coins, dec).
  - The IND-CCA game in the QROM:
    - the adversary has quantum access to G on all of M × {0,1}^256;
    - it makes classical decapsulation queries;
    - decapsulation refuses c*.
  - J is a PRF keyed by z, defined in Q-layer form.
  - The HHK δ-correctness `δ = E_keys[max_m Pr_r[dec(enc(m;r)) ≠ m]]`, the same quantity as L5's `delta_correct` and AFP's `expect_correct`.
  - The IND-KPA game ("IND-CPA with random messages", single-stage): the adversary is a kernel `pk × msg × msg × cipher ⇒ bool spmf`. BHH+19 footnote 7 notes that IND-KPA suffices for this use [READ].
- **F1 (G0 → G1). PRF hop.** J(z, ·) becomes a random function. The cost is Adv^PRF_J of an explicit quantum distinguisher that simulates G and makes ≤ q_D classical queries. Uses Q1.
- **F2 (G1 → G2).** G becomes G′, which samples good coins on the H(ek) slice. The cost is E_keys of Q6 at λ = δ(pk, sk), followed by Jensen. With Q6a it is about (q_G+q_D+1)·√δ; with Q6b it is about (q_G+q_D+1)²·δ. Uses Q6, Q7e.
- **F3 (G2 → G3).** On the H(ek) slice, the key half of G becomes Hq ∘ g with g(m) = enc(pk, m; r(m)). This is an exact equality because g is injective when coins are good. Uses Q7b, Q2.
- **F4 (G3 → G4).** Decapsulation of c ≠ c* becomes Hq(c), so the secret key is not used. This is an exact equality by JZM's two-case argument, as a distribution equality of the tuple (G, Decaps-function). Uses Q7c, Q2.
- **F5 (G4 → G5).** G′ goes back to G, at the same cost as F2.
- **F6 (G5 → G6).** Reprogram G at (m*, H(ek)) and add the semi-classical puncture. This gives |Pr[G5] − Pr[G6 ∧ ¬Find]| ≤ 2√((q+1)·Pfind), and Pr[G6 ∧ ¬Find] = ½(1 − Pfind). Uses Q3, with the ¬Find variant.
- **F7 (G6 → G8).** Pfind is unchanged when the challenge's (K, r) become fresh and when the original G is restored. Uses Q5.
- **F8 (G8 → G9).** Swap m* for an independent m′. |Pfind(G8) − Pfind(G9)| = 2·Adv^IND-KPA(B) for an explicit quantum algorithm B that simulates G, Hq and the puncture and outputs Find. B's kernel (Q1) is the CryptHOL adversary.
- **F9 (G9).** Pfind ≤ 4(q+1)/|M|, because m* is independent of the view. Uses Q4.
- **F10. Main FO theorem.**
  - **Bound:** Adv^IND-CCA ≤ Adv^PRF_J(B₁) + 2·GD(q_G+q_D+1, δ) + 2√((q+1)·(2·Adv^IND-KPA(B₂) + 4(q+1)/2^256)), up to constants. Here q = q_G + q_D + 1 and GD is the Q6 bound.
  - **Reductions:** B₁ and B₂ are explicit, not existentially quantified.
  - **Forbidden shapes:** no hypothesis that the scheme is injective, spread or punctured. Statement audit: the conclusion must mention the real IND-CCA game of F0, and the hypotheses must be only losslessness and the query bounds.
- **F11. KEM correctness.** Pr[K′ ≠ K] ≤ δ. This is classical and belongs in CryptHOL; L5's `kem_correct` is the same statement.

The classical skeleton of F1–F9 matches L5's draft `FO_Implicit_Rejection.thy`: its `hyb_G` "linked" oracle is F3, its `hyb_D_nodead` is F4, and its `cpa_reduction` is F8's B. L5's ROM bad-event hops (`hop_link`, `bad_bound_game1`, `hop_unlink`) are what F2/F5, F6 and F9 replace with Q6, Q3 and Q4. [READ L5 draft; INFERRED correspondence] L5's lazy-sampling gap (`hop_dead`) does not arise here: in the QROM games, oracles are sampled whole, so Q2 makes dead queries free.

### Part K: FIPS 203 K-PKE and IND-KPA from Module-LWE (CryptHOL)

- **K1. Specification, line by line after FIPS 203 Algorithms 3–15.**
  - Components:
    - BytesToBits / ByteEncode_d / ByteDecode_d;
    - Compress_d / Decompress_d;
    - SampleNTT (rejection sampling from SHAKE128, with a total, fuel-bounded or `while_spmf` semantics stated explicitly);
    - SamplePolyCBD_η;
    - the **incomplete** NTT and NTT⁻¹ with MultiplyNTTs / BaseCaseMultiply;
    - K-PKE.KeyGen / Encrypt / Decrypt;
    - ML-KEM.KeyGen_internal / Encaps_internal / Decaps_internal;
    - ML-KEM-768 parameters: k=3, η₁=η₂=2, d_u=10, d_v=4.
  - Reuse: AFP CRYSTALS-Kyber's ring types, `compress`/`decompress` and their error lemmas. **Not** its NTT (q = 7681, complete NTT).
  - New: the incomplete-NTT ring isomorphism R_q ≅ ∏ Z_q[X]/(X² − ζ^{2·BitRev₇(i)+1}). It is needed only for correctness.
- **K2. Assumptions, each an explicit game with a non-interactive adversary.** These follow EasyCrypt 2024/843 Theorem 6's modelling (per L5 [READ by L5]; I did not read §4–6 myself):
  - (i) G on 33-byte inputs, (ρ, σ) = G(d‖k), as a PRG;
  - (ii) SHAKE256(σ‖N) and SHAKE256(r‖N) as a PRF for the noise. These are fixed-point, non-adaptive queries, so the adversary is a kernel;
  - (iii) two "hashed Module-LWE" games in FIPS form, Â = SampleNTT(ρ‖j‖i) with ρ public:
    - (Â, Â∘NTT(s) + NTT(e)) ≈ (Â, uniform);
    - ([Â^T; t̂^T], NTT⁻¹ of the products + (e₁, e₂)) ≈ uniform, with t̂ already uniform.
  - **Index order:** final FIPS 203 swapped the matrix indices back relative to the ipd, so the assumption must be stated with the final standard's j‖i order (FIPS 203 App. C.2, per L5).
- **K3. IND-KPA theorem.**
  - Adv^IND-KPA(A) ≤ ε_PRG(R₁) + ε_PRF(R₂) + ε_PRF(R₃) + ε_MLWE1(R₄) + ε_MLWE2(R₅) for every kernel A, with explicit reductions.
  - Message encoding is μ = Decompress₁(ByteDecode₁(m)), one bit per coefficient.
  - Compression of uniform values is independent of the message.
  - Reuse: the hop structure of AFP `concrete_security_kyber` (Kyber_gpv_IND_CPA.thy l.173), rewritten for the single-stage game, FIPS encodings and NTT-domain keys.
- **K4. Interface lemma.** F10's B₂ kernel instantiates K3. This is the only place the two layers meet, and the statement there is that B₂ satisfies K3's adversary type.

### Part D: δ for ML-KEM-768

- **D1. Exact error event (rigorous).**
  - **Statement:** for the idealized scheme (uniform Â, ideal CBD noise), decryption fails iff ‖e^T y − s^T(e₁ + c_u) + e₂ + c_v‖∞ ≥ ⌈q/4⌋, with c_u and c_v the compression errors.
  - **Needs:** K1's NTT isomorphism and the compression-error lemmas from AFP CRYSTALS-Kyber.
- **D2. From the real scheme to the idealized one.**
  - **Problem:** the FO theorem needs the δ of the real scheme, whose coins pass through SHAKE256. That δ is a well-defined number but cannot be computed.
  - **Option 1 (follow EasyCrypt):** bound δ_real ≤ δ_ideal + a PRF/PRG advantage of a distinguisher that is given (pk, sk). This is EasyCrypt's Q·(δ + ε_hs + 2ε_prf) shape. The max over m inside the expectation has to be handled with care.
  - **Option 2:** state F10 with δ_real and give the numeric value as an assumption.
- **D3. Numeric value: an open problem, stated as such.**
  - FIPS 203 §3.2 gives 2^-164.8 for ML-KEM-768. It is defined over uniform m, so it is an *average-case* number, and it is "under the heuristic assumption that hash functions and XOFs behave like uniformly random functions", citing Bos et al. and the Kyber scripts [READ].
  - The FO bound needs the worst case over m inside an expectation (HHK δ).
  - The usual computation treats compression errors as uniform and independent of s. They are not independent: u and t share Â. [INFERRED]
  - A naive rigorous bound with worst-case |c_u| ≤ 2 fails: ‖s‖₁ is about 576 over 768 coefficients, so 2‖s‖₁ > q/4 = 832. [INFERRED arithmetic, rough]
  - Kreuzer/Heidler showed that the original Kyber δ claim was wrong and list a correct, formalized bound as open (thesis §8) [READ].
  - **Plan:** prove D1 and D2, state F10 parametric in δ, and cite the heuristic value. Treat a rigorous numeric bound as research.
  - ePrint 2025/1641 (FO under average-case decryption error) may allow the average-case number instead [CLAIMED, abstract snippet only].
- **D4. Final theorem.** ML-KEM-768 is IND-CCA in the QROM, single-user: F10 instantiated with K1, its CPA term replaced by K3, and δ from D2.
  - **Not modelled:**
    - FIPS 203 §7 input checks;
    - multiple users (a follow-up using Duman–Hövelmanns–Kiltz–Lyubashevsky–Seiler, ePrint 2021/1351, prefix hashing);
    - running time (reductions are explicit, so efficiency is checked by reading them, as in CryptHOL and qrhl-tool);
    - quantum access to J, H, the XOF or the noise PRF. These are standard-model PRF/PRG/hashed-MLWE assumptions, which is the same modelling as EasyCrypt.

### Dependency order

```
Q1 ─ Q2 ─────────────── Q7 ──────────┐
 ├─ Q3 (AFP O2H + conditioning)      │
 ├─ Q4 (new: AHU Thm 2)              │
 ├─ Q5 (AFP lemmas)                  │
 └─ Q6a (Q3+Q4) [Q6b later]          │
F0 ─ F1 ─ F2/F5 (Q6,Q7e) ─ F3 (Q7b) ─ F4 (Q7c) ─ F6 (Q3) ─ F7 (Q5) ─ F8 (K4) ─ F9 (Q4) ─ F10
K1 ─ K2 ─ K3 ─ K4                    D1 (K1) ─ D2 ─ D3 (open)
F10 + K3 + D2 ─ D4
```

Parts Q and K are independent and can run in parallel. F needs Q. D needs K1.

## 4. Effort estimate (a guess, for one person fluent in Isabelle and willing to learn the AFP quantum stack; nothing has been built)

| Part | Guess |
|---|---|
| Test that CryptHOL and the quantum stack import together; build the Registers, Kraus_Maps and Oneway2Hiding heaps on the build host | 1–3 days (Kraus_Maps pulls in Ordinary_Differential_Equations, which is heavy) |
| Q1 + Q2 semantics and congruence | 4–8 weeks |
| Q3 O2H with auxiliary input, by conditioning | 2–4 weeks |
| Q4 search in a semi-classical oracle | 4–8 weeks |
| Q5 | 1–2 weeks |
| Q6a / Q6b | 1–2 weeks / 1–3 months (proof route not chosen) |
| Q7 random-function lemmas | 2–4 weeks |
| F0–F11 game sequence | 2–3 months |
| K1 FIPS 203 spec, including the incomplete NTT | 1–2 months |
| K2–K4 IND-KPA from hashed MLWE + PRF/PRG | 1–2 months |
| D1–D2 | 1 month |
| D3 rigorous numeric δ | unknown; research, may fail or give a weaker number |
| D4 assembly and statement audit | 2–4 weeks |
| **Total without D3 and Q6b** | **about 9–14 person-months** |

This is larger than L5's classical estimate (5–10 months), because the QROM lemmas Q1, Q3, Q4 and Q6 replace CryptHOL's identical-until-bad.

## 5. What I did not read

- **JZM 2019/134:**
  - Appendix D (other transforms);
  - the precise layout of the final bound. pdftotext mangled the fraction in Theorem 1, and the constants above are from the proof text, not the typeset statement;
  - their Lemma 2's source and proof.
- **HKSU 2018/928:** only Theorems 3.2 and 3.6, the opening of the Theorem 2 proof, and Lemma 2.9. I did not read the proofs, and not the AKE part.
- **ARU FOCS 2014 Lemma 37 and HRS 2016 Lemma 3** (the tight generic-distinguishing bound): not read. Q6b's proof route is open.
- **HHM 2022/365:** only the abstract, §7 and App. A. I did not read the eQROM sections (4–6) or §8 (spreadness of Kyber).
- **BHH+19 2019/590:** statements of Lemmas 1–6 and Theorems 1–5 only. I did not check whether ML-KEM's derandomized K-PKE is ε-injective.
- **GMP 2021/708, Maram–Xagawa 2022/1696, Jiang et al. 2017/1096:** titles, abstracts or theorem lists only.
- **Unruh 2020/962:** §5 (the proof itself) and the hksu-verification sources. I did not open the `.qrhl` files.
- **qrhl-tool's Isabelle theories** (`QRHL.QRHL`, the topic-registers branch, Registers2): not read.
- **AFP Oneway2Hiding:** I read the statements and locales, not the proofs. Same for Compressed_Oracles: CO_Invariants, Compressed_Oracle_Is_RO and Collision bodies not read.
- **AFP Registers / Kraus_Maps / Hilbert_Space_Tensor_Product:** ROOT files and file lists only.
- **EasyCrypt 2024/843 §4–6** (the hashed-MLWE statement and its treatment of δ with PRF terms): I relied on L5's summary.
- **EasyPQC beyond its abstract and case-study list. PQ-Squirrel, the CryptoVerif post-quantum paper, and the Helsinki thesis on ML-KEM in the QROM** (hdl 10138/594617, seen only as a search snippet).
- **ePrint 2025/062, 2025/1641, 2024/777** (explicit vs implicit rejection; average-case δ; measure-rewind-extract O2H): search snippets only.
- **FIPS 203:** I read Algorithms 17–18 and §3.2's failure definition. I did not read Algorithms 3–15 myself (L5 did).
- **ember's `~/dev/qsag`:** not read, as instructed.

**Searches and downloads:** I ran 10 Kagi searches. I fetched:
- the qrhl-tool README and its release API;
- the hksu-verification README and repository metadata;
- Unruh's ITP 2026 PDF;
- Heidler's thesis PDF.

All papers came from the local IACR mirror (2017/1096, 2018/904, 2018/928, 2019/134, 2019/590, 2020/962, 2021/1253, 2021/1351, 2022/365, 2023/755) and from paperbin (FIPS 203).

## 6. The cold reviewer's question

> "Has anyone already machine-checked FO-with-implicit-rejection in the QROM, in any tool, and for which variant? Why is yours not a duplicate?"

**Yes, once, and only once as far as I found.** Unruh (ASIACRYPT 2020, ePrint 2020/962) checked it in qrhl-tool. I found no other: EasyPQC's case studies are a MAC, FDH and an IBE; EasyCrypt's ML-KEM proof is classical ROM; CryptoVerif's post-quantum mode excludes random oracles; the AFP has O2H and compressed oracles but no scheme.

What Unruh verified:
- **Variant:** HKSU's FO⊥̸_m ∘ Punc. Separate random oracles G (coins) and H (key, K = H(m)), implicit rejection by PRF(k, c), and one message removed from the message space.
- **Assumptions:** IND-CPA, plus the February 2019 HKSU proof's requirement of **injective encryption, taken as an axiom**.
- **Bound:** the correctness term is of the form 8·√(4(q+qD+2)(q+qD+1)·δ).
- **Trust base:** it is a development in a tool whose program semantics and `Pr` are axiomatized constants in Isabelle. Its qRHL rules and o2h tactic are trusted Scala. Its adversary facts are `admit`ted.

Why ours is not a duplicate:
1. **Different transform.** FIPS 203 derives (K, r) from one oracle on m‖H(ek), has no Punc, and uses J(z‖c). The proof we follow (JZM 2019/134 Thm 1) needs neither injectivity nor spreadness, and injectivity has not been established for ML-KEM's K-PKE as far as I found.
2. **Foundational.** Every step reduces to the Isabelle/HOL kernel. That includes the semi-classical O2H, through Heidler–Unruh's AFP proof, and the search bound (AHU Thm 2), which we would formalize for the first time. qrhl-tool trusts both. Unruh's own ITP 2026 paper lists foundationality as unfinished, and Heidler's thesis lists connecting the O2H formalization to schemes as open.
3. **Concrete scheme.** It is instantiated with FIPS 203 (final) K-PKE for ML-KEM-768 under hashed Module-LWE, with byte encodings, compression and the incomplete NTT. No QROM mechanization covers a concrete standardized scheme; EasyCrypt's ML-KEM proof is classical and targets the August 2023 draft.

**Limits of our claim:**
- single-user;
- FIPS input checks not modelled;
- the numeric δ is a heuristic value cited, not proved (FIPS 203 itself calls it heuristic);
- running time is not modelled.
