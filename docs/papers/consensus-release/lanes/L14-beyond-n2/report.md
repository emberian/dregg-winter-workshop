# L14: beyond n² for dealer-free threshold key generation and release

L14, 21 December 2026. Research lane for the consensus-release paper.

**Tags**
- [READ]: I read the body myself; the section or theorem is given.
- [READ-S]: one of my five sub-readers read the body and returned the quoted statement with its section or theorem number. I did not re-read it. I spot-checked four of these myself (DLN19 Thm 1, DIK10 Thm 1, 2026/1948 §1, 2026/2311 Functionality 1), and all four matched.
- [RAN]: a command, with its output in `scripts/*.out`.
- [INFERRED]: my own reasoning or arithmetic.

**Files**
- Sub-readers' extracted texts: `txt/`.
- Arithmetic and simulation: `scripts/cost_beyond_n2.py` → `cost_beyond_n2.out`, and `scripts/h1_packed_bits.py` → `h1_packed_bits.out`. Run both with `python3 -I`.

## 0. Verdict

1. **In our setting, the "n² barrier" is an additive, per-run term. It is not a per-key cost** [INFERRED from §2].
   - Every quadratic lower bound I found is per instance of agreement, broadcast, coin or VSS, or per execution of an MPC: Dolev–Reischuk, Abraham et al. PODC'19, the 2026/2311 Thms 6–7, and the asynchronous coin and BA bounds.
   - The chain pays the agreement bounds once per block. A batched MPC pays the rest once per batch of keys.
   - What survives per key is two things:
     - (a) the multiplication cost, about 6,400 multiplications per key;
     - (b) the share-size floor of at least one field element per validator per key (ramp bound, §2).
2. **The root's ~9.6 KB per-party floor for square-root bits is refuted under packing, and confirmed without it** [RAN `h1_packed_bits.py`; INFERRED].
   - A party never needs the opened squares. It needs one evaluation, at its own point, of the interpolant of the ℓ public inverse roots: one element per packed block. That is hypothesis H1. It works in simulation, a sign-flipping collector is harmless, and the check that catches anything else is the batched b² = b test (§3.1).
   - The floor is real in exactly one regime: strict honest majority (n = 2t + O(1)) with information-theoretic security. There DLN19 Thm 1 [READ] gives total Ω(|C|·t/s) with s = n − 2t, which is Ω(|C|) per party. Our chain's t ≤ n/3 leaves s ≈ n/3 of slack, and packing uses it.
3. **Best candidate (design A, §4.1): packed honest-majority MPC among all validators.** No committees, no YOSO, no PCGs. It has four ingredients:
   - (i) the H1 king step;
   - (ii) GF(3329²) shares once n + ℓ > 3328 (square-root bits still land in GF(3329) [RAN]);
   - (iii) per-key storage packing ℓ_s = min(ℓ, 800);
   - (iv) leader-collected, self-certifying release.

   Model cost per validator per key, in a day-sized batch (K = 7,200):
   | n | per validator per key | total per key | unpacked L9 per validator |
   |---|---|---|---|
   | 100 | 8.2 kB | 0.82 MB | ~100 kB |
   | 2,000 | 0.55 kB | 1.1 MB | ~100 kB |
   | 10⁴ | 0.92 kB | 9.2 MB | ~200 kB (24-bit field) |

   At n = 10⁴, more than half of the 0.92 kB is per-batch all-to-all link overhead and a per-batch n² check. The total per key is roughly constant in n apart from those terms. That constancy is the scale-free property: per-party cost per key falls like 1/n until it reaches the one-share storage floor (at about n = 4,800, where ℓ_s hits 800).
4. **Committees, YOSO, recursion and compressed correlations all lose at n ≤ 10⁴** [READ-S; INFERRED].
   - **Committees and YOSO.** Honest-majority committees at a 1/3 corrupt fraction need about 850–2,600 members for 2⁻⁴⁰ (my script), or 2,641–11,268 (2026/919 Fig. 2, f = 0.25) [READ-S]. Nominator-based YOSO role assignment tops out at f < 0.29 [READ-S 2020/464 Thm 3.1], below our 1/3. Adaptive YOSO compilers need N ≥ R^{2+δ} machines [READ-S 2023/1077, 2026/919 Thm 4]. Every efficient instantiation is Paillier, class-group or CDH, so none is post-quantum [READ-S].
   - **Recursion and gap amplification.** 2026/475's committee step fires only after about 3g(n) eliminations, which never happens at n = 10⁴ [READ-S]. 2026/2311's adaptive samplers need more total seats than there are validators at our n, and its privacy is void when all of its o(n) input parties are corrupted [READ-S].
   - **PCGs for threshold sharing.** They exist only for t = O(1) or n − t = O(1) [READ-S 2026/255 Thms 23, 25].
5. **Cold question.** See §7. The assumption that does it is the **slack between the corruption bound and the multiplication threshold**: t ≤ n/3, versus the n/2 that degree-2D products need with statistical checks. Packing spends that slack on ℓ = Θ(n) slots. The design also needs batching across keys (to amortize the additive n² terms) and a big enough field.
   - Adaptivity comes from there being no committee to target. DIK10 Thm 1 [READ] is an existence proof: packed, perfect, guaranteed output, adaptive, at t < δn, extended to (1/3 − ε)n by virtualization [READ-S §6].
   - For our concrete king/HIM/statistical-check stack, adaptive security is not proven. CDDIM [READ-S, from OCR] rules out a generic static-to-adaptive upgrade for active adversaries.

## 1. Mechanisms: what the main theorems say

### 1.1 Committees as virtual players, recursion and gap amplification

**eprint 2026/2311, Bienstock–Efron–Yeo, "Breaking the n² Barrier"** [READ-S §§4–10]
- **Theorem 5.** "Π_Main UC-realizes F_MPC … total communication of Õ(|I|(n+κ) + n^1.5) bits and Õ(n^1.5 + |I|(n + √n·|C|) + n·(depth(C)+σ)) elements."
- **Model.** Synchronous, point-to-point only (no broadcast, no PKI), statistical. Security with abort only. t ≤ (1/2 − ε)n adaptive. |F| ≥ 2^κ.
- **Carve-out** [READ Functionality 1 line; READ-S]: "If the input parties are all corrupted, I ⊆ T … F_MPC lets A decide the output y." All randomness comes from the input parties I.
  - A DKG has no inputs. With |I| = o(n), an adaptive adversary corrupts all of I, and secrecy is void.
  - With |I| > t, the |I|·n term is n², and the per-party cost of random values is about √n. That is worse than DN07/HIM [INFERRED].
- **Committees.** Adaptive security comes from a sampler that is good for every corrupt set (Thm 4: η ≥ 6(n+λ)/(α²βγm)).
  - At n = 10⁴ with α = β = 0.05, γ = 0.4, m = 100, that gives η ≈ 1.2×10⁷ > n per committee [READ-S + their arithmetic].
- **King load.** A king P1 carries about Θ(√n·|C|).
- **Lower bounds.** Thm 6: tn/4 against strong-adaptive rushing (takeback) adversaries, even for |C| = 1. Thm 7: (t+1)n/2 with a deterministic communication pattern. Both are per execution [READ-S].
- **Overstatement.** The title holds only when |I| = o(n), |C| = o(n^1.5/|I|), depth = o(n) and σ = o(n). Heavy batching (our regime) leaves that regime [READ-S; INFERRED].

**eprint 2026/475, Hamilis–Nof, "Robust Recursive Search and Gap Amplification"** [READ-S §§1.2, 6.3]
- **Thm 6.10.** Static only, t = n/3 − 1, statistical. Fully secure via player elimination.
- **Cost.** |C|·Comm(π_mult) + O(n^{5/2}) in the honest case. With cheating, + O(n^{5/2} log(|C|/n^{1.5})) and O(√n log log n) rounds.
- **The barrier they break** is the n³ additive term of player elimination, not n².
- **Committee step.** It fires only after 3g(n) pair eliminations. At n = 10⁴, σ = 40 that is g ≈ 1,066–1,440, so 3g ≳ t and the recursion never triggers. The authors' own applicability bound is n > ~1,000.
- **Overstatement.** Thm 1.2 drops the word "static", which appears only in Remark 1.3 and Thm 6.10.

**DIK10, eprint 2010/106** [READ Thm 1; READ-S §§3, 5, 6]
- **Thm 1.** "There exists 0 < δ < 1/3 such that … EvalCircuit realizes F_C with perfect security in the UC model against an active and adaptive adversary corrupting up to t < δn servers. Total communication O(log n log|C|·|C|) + poly(n, log|C|)·depth(C)²." Bracha virtualization extends it to (1/3 − ε)n.
- **Model.** Synchronous, broadcast, guaranteed output. Circuits at least Ω(n) wide. Packing ℓ = Θ(n), p > 2n. Minimum batch about n² values per RobustShare call. Additive O(n³) broadcasts per invocation.
- **Erasures.** None needed: the sub-reader found no use of them, and Prop. 1 re-samples dummy views.
- **Relevance.** The existence proof that packed, all-party MPC can be adaptive at a constant fraction with total cost per gate polylog [INFERRED].

**Dani–King–Movahedi–Saia, "Quorums quicken queries"** [Kagi snippet only; not read]
- Static, t < (1/8 − ε)n, asynchronous. Õ(m/n + √n) per player.

**Baron–El Defrawy–Lampkins–Ostrovsky, eprint 2015/304** (packed proactive resharing) [READ-S §§1.2, 4.2, 6]
- Perfect, t/n < 1/3 − ε, mobile adversary. Statistical up to 1/2 − ε.
- Cost: O(1) total per secret, amortized.
- Batch: a multiple of 4ℓ²(n − 3t) = Θ(n³) secrets.
- **Party count may change by at most a factor of 2 per redistribution.**

### 1.2 YOSO role assignment

**YOSO, eprint 2021/210** [READ-S]
- Thm 1 (information-theoretic): adaptive random τ-point corruptions for τ < 1/2, over (F_BC, F_SPP).
- Thm 2 (CDN/Paillier): t < N/2·(1−ε) random corruptions.
- Thm 3: compiles to chosen machine corruptions ρ < τ, but needs M = R^{2+c} machines. Adaptive security needs non-committing PKE.
- **Hand-over.** Each member sends c sub-shares plus one NIZK. That is Θ(c²) per hand-over, independent of N.
- **F_RA (Fig. 9).** dk_R is output to the machine "when (ra, t′, m) is later added to Ordered". In words, role keys are released by a ledger ordering event.
- **Overstatement.** "Practically efficient" comes with no numbers and a trusted Paillier key generation.

**Nested YOSO, eprint 2025/2313** [READ-S]
- (1/2 + ε)N honest. Committee of m² members in m sub-committees.
- Role assignment needs no MPC: nominators use VRF sortition, KMNCE encryption of fresh role keys, and every party trial-decrypts m² ciphertexts.
- Lower bound, Thm 3: polylog broadcasters at N/2 + o(N/polylog) honest is impossible.
- The size of m is "omitted". Not post-quantum (CDH KMNCE; Paillier or class groups).

**eprint 2025/635, Escudero–Masserova–Polychroniadou (packed YOSO)** [READ-S Thm 1, Table 1]
- Online cost O(1) per gate; offline O(n) per gate (CDN). Trusted setup. Committee threshold t < n/2·(1−ϵ).
- Table 1, selected rows:

  | committee c | corrupt fraction f | packing k |
  |---|---|---|
  | ≈ 4,925 | 0.10 | 741 |
  | ≈ 10,319 | 0.20 | 175 |
  | ≈ 40,911 | 0.25 | 47 |

- At f ≥ 0.10 the committee must be at least about 5,000.

**eprint 2026/919, Kędzior–Mielniczuk–Venturi** [READ-S Thms 2–4, Fig. 2]
- Exact-size committees via VRF plus beacon. Time-lock puzzles identify nominators. Per-seat corruption is f(2 − f), the explicit doubling.
- At β = 0.5 (honest majority), f = 0.25: committees of 2,641 at Δ = 30, or 11,268 at Δ = 128.
- The "~100" headline needs β = 0.8 secrecy thresholds and robustness only through penalties.
- Thm 4 needs N = R_max^{2+δ}.

**eprint 2025/128, asynchronous YOSO à la Paillier** [READ-S Thm 1]
- T < M/(3+c), fully adaptive.
- Role assignment is done inside the MPC by PIR over Damgård–Jurik. There are no role keys.
- Cost per multiplication is linear in the whole population M. Trusted setup plus a circular-security assumption.

**Role-assignment constructions** [READ-S]
- **2020/464 (Benhamouda et al.), Thm 3.1.** f < 1 − √0.5 ≈ 0.29, because the nominator knows the role key.
  - Committee 7,759 at f = 0.20; 38,557 at f = 0.25; impossible at f = 0.30.
- **2020/1248 (random-index PIR).** f < 1/2 with no nominator. Needs an FHE or mixnet PIR client run in MPC, plus a one-time trusted setup.
- **2021/1423 §7 (Encryption to the Future via threshold IBE).** Committee members derive the key for identity (slot, role) "whenever the winner of role R in slot sl is defined in the blockchain", and deliver it privately over ECW. Static proof, honest dealer at setup.
- **The ESORICS 2026 MPC-based role-assignment chapter was not read**: it is not on eprint and the publisher blocked the fetch.

### 1.3 Packed sharing (the mechanism that matters)

**What packing does.** ℓ secrets per sharing. With privacy t, degree D = t + ℓ − 1. Products are degree 2D ≤ n − 1 (with abort) or ≤ n − t − 1 (guaranteed output from honest parties alone). So ℓ ≈ (n − 2t)/2 with abort, or ℓ ≈ (n − 3t)/2 with guaranteed output [INFERRED; L9 §4.2 READ].

**Constraints.**
- **Field.** Evaluation points must be distinct: n + ℓ ≤ |F| − 1. CGR18 eq. (3) [READ-S] shows that over F_q, single-element threshold shares are impossible for n ≥ 2q − 2. GF(3329) stops at n ≈ 3,300 for Shamir.
- **Fix.** Shares in GF(3329²). The square-root bit of a uniform x ∈ GF(3329²)* is still an exactly uniform bit in {0, 1} ⊂ GF(3329) [RAN `h1_packed_bits.py`: 20,000 samples, 10,066/9,934, all checks pass]. CBD, NTT and Â∘ have GF(3329) coefficients and act linearly. Released values lie in GF(3329) [INFERRED].

### 1.4 Compressed correlations and PCFs for threshold sharing

**eprint 2026/255, Couteau et al.** [READ-S Thms 23, 25; Table 1]
- Threshold-shared PCGs only for n − t = O(1) (Thm 23: seed O(C(n,t)^d k^d λ³)) or t = O(1) (Thm 25: "composed" non-Shamir shares, C(n−1, t−1) elements each).
- Gen is a trusted dealer. LPN+MQ.
- No impossibility is proven: t = Θ(n) is listed as open.
- **Overstatement.** "Degree-1 Shamir" means 1-privacy.

**eprint 2025/2305, Jain–Lin–Sun** [READ-S Thms 1.1, 7.1, §8]
- Sparse-LPN noisy PCFs. Semi-honest, trusted reusable setup, additive (n-out-of-n) sharing.
- §2.6 leaves distributed generation of Bernoulli noise open.
- Concrete figure at N = 1,000: 56 bits per party per AND gate, 240 MB storage per party.

**eprint 2026/1948, Du–Song–Ye** [READ-S Thm 2]
- Guaranteed output with O(|C|) total from pairwise OLE, plus additive P2P n⁶ and BC n⁶ log|F|, with |F| ≥ 2^κ.
- The abstract and Thm 1 "omit the circuit-independent cost". This overstates.
- It cites SY25a for an extension of DLN19: information-theoretically preparing Θ(|C|) OLE correlations costs Θ(|C|·n) at t < n/2 [READ §1]. That is again the strict-majority regime.

### 1.5 Non-linear secret sharing

**eprint 2025/1007, Garg–Jain–Mukherjee–Wang** [READ-S Thm 3]
- Semi-honest only. t < (1/2 − δ)n. CRT (Mignotte) sharing.
- Total O(log P_all·|C|), but it needs log p0 = Ω(n² log n): a ring of about 10⁹ bits at n = 10⁴.
- Useless for GF(3329) circuits.

### 1.6 DKG, resharing and committee election papers

**eprint 2025/1946 (LADKG)** [READ-S Alg. 3, App. D]
- The key is a sum of t + 1 Gaussian contributions: the wrong distribution, and biasable.
- O(λn³ log n) total. Static. Concrete runs at n ≤ 121.
- "Scalable" overstates.

**eprint 2025/006 (PODC'26), Abraham–Bacho–Loss–Stern** [READ-S Thm 21]
- Asynchronous DKG, O(λ² n^{2+1/k}) bits, strongly adaptive with erasures, f < n/3. DLog key, unpredictability-only secrecy.
- Single key per run. About 20 MB per party per key at n = 10⁴ [INFERRED].

**arXiv 2605.18086 (PODC'26) renaming** [READ-S Thm 1.2]
- Static. Subquadratic only when f = O(n^{1−α}) or faulty nodes are quiet; Θ̃(n²) otherwise.
- Elected members reveal themselves.

**eprint 2025/880 (asynchronous DPSS, S&P'26)** [READ-S §8.1]
- Batched hand-off is O(λn) per secret amortized: O(λ) per party per secret, batch only O(n).
- Committees are of equal order. Static. KZG/BLS, so not post-quantum.

**eprint 2026/1072** [READ-S Thm 1]
- Classical proactive secret sharing without erasures is impossible for any f > 0.
- The constructions need quantum one-shot signatures.

**Circular Dragon, eprint 2026/2534** [READ-S Thms 2, 3]
- This is the "first strongly adaptive and optimally resilient BA with subcubic communication" of the IACR news item.
- O(κλn² log n) per instance, t < n/2, PKI + URS, AGM.
- DKG: erasures needed for robustness; full secrecy against static adversaries only.

**eprint 2026/2627** [READ-S Thm 3]
- O(nκ²) asynchronous BA. Its trusted-dealer BLS setup, whose cost is excluded, is itself a DKG output.

## 2. Lower bounds and which ones bind us

Condensed from the sub-reader's table. Statements are [READ-S], except DLN19 Thm 1, which I read. "Binds us?" is [INFERRED].

| Bound | Exact assumptions | Binds us? |
|---|---|---|
| Dolev–Reischuk (PODC'82 Thm 1: n(t+1)/4 signatures; Thm 2: max{(n−1)/2, (1+t/2)²} messages) | Broadcast/BA; synchronous; **deterministic**; static; total, worst case | No. Per agreement instance; the chain pays it per block. |
| Abraham et al. PODC'19 Thm 4: (εf)² expected messages | Broadcast/BA; randomized; **strongly adaptive with after-the-fact removal**; any setup; adversary sees who talks to whom | No per key. Never run a BA per key or per dealer. Also 2026/2311 Thm 6 (tn/4) for MPC with abort under takeback: per execution, so n²/K per key. |
| DLN19 Thm 1 [READ]: total ≥ ntI/(2s) − ε for n = 2t + s, \|C\| = O(nI) | Statistical, passive, static; a specific inner-product function with inputs | Only near n = 2t. At t = n/3, s ≈ n/3, it gives Ω(\|C\|) total, which is O(\|C\|/n) per party. It does not directly cover input-free key generation. SY25a (as cited by 2026/1948 §1) extends it to input-free OLE preparation, still at t < n/2 strict. |
| DNPR16 Cor. 1: Ω(n\|C\|) | Gate-by-gate (non-packed) protocols, t = Θ(n) | Binds unpacked generation: about 6,400 elements per party per key. This is the root's floor, and it is real for ℓ = 1. |
| 2020/251, 2021/278: Ω(ng/s), n = 3t + s | Perfect malicious | Binds perfect security at exactly n = 3t + 1. Our statistical checks escape it. |
| GIOZ17 Thm 5 / Thm 4 | o(n) total messages; adaptive without erasures impossible; with erasures t < 0.29n | Only for committee designs (B). Design A has Ω(n) messages per key anyway. |
| BCDH18 Thm 5.2; 2024/1489 Thm 1 | Locality under adaptive corruption, CRS only or no erasures | No. The chain plus PKI gives a complete graph. |
| Ramp bound (Stinson 2017/428 §1) | Any scheme: \|share\| ≥ \|secret\|/(r − t) | **Yes, as a floor.** A key released alone has 800 secret coefficients, so r − t ≤ 800 and each validator holds at least 1 element per key. The total per key is at least n elements: 3 B per validator, 30 kB total at n = 10⁴. |
| CGR18 eqs. (2)–(3) | One F_q element per share | Yes. GF(3329) cannot hold an exact threshold for n > 6,656; Shamir stops at n ≈ 3,300. Use GF(3329²). |
| BDK12 Lemma C.3 (VSS needs broadcast messages) | Asynchronous VSS | No; absorbed by chain broadcast. The "optimal O(λn²)" claims in the DKG literature rest on this. |
| 2020/851 Thm 17; 2026/998 Thm 10; 2026/479 Thms 1, 13 | Setup-free or CRS-only | No; we have a PKI. |
| 2026/1072 Thm 1 | Proactive secret sharing without erasures | Yes, for refresh against mobile adversaries. Erasure is required. |

What the table shows [INFERRED]:
- Chain broadcast plus PKI removes every agreement-type bound from the per-key accounting.
- Point-to-point share traffic with commitments-only on chain avoids the "each party receives every dealing" n-factor.
- What remains is multiplication cost (Ω(|C|) per party unless there is a constant gap) and storage (at least 1 element per party per key).
- Stake weighting enters through n_virtual = total share units. It tightens the field constraint and does not change the shape.

## 3. The root's floor, and the two hypotheses H1 and H2

### 3.1 H1: one evaluation per party per packed block

**Mechanism** [RAN `h1_packed_bits.py`, GF(3329), n = 16, ℓ = 3 and n = 31, ℓ = 6, 300 trials].
- The king reconstructs the ℓ squares from the masked degree-2D sharing.
- It sends each party j only U(α_j), where U is the degree-(ℓ−1) interpolant of the canonical inverse roots.
- Party j computes (U(α_j)·x_j + 1)/2.
- Reconstruction at the slots gives bits in {0, 1}: 598 zeros and 602 ones overall.

**Malicious king** [RAN; INFERRED].
- Negating one slot's root yields 1 − b in that slot and nothing else (all trials). The king knows only x², not the sign of x, so a flip it chooses is independent of b and the bit stays uniform.
- Any multiplier other than ±1 gives a non-bit. A batched random-linear-combination check of b² − b = 0 (or pqtr's U·C = 1 with x² = C²) catches it.
- So the parties never need the squares themselves.

**Already in progress.** The pqtr working tree's `crates/pqtr-mpc/src/active.rs` (uncommitted, modified 14:29 today by another lane) already implements a "2-element (U_m(α_i), C_m(α_i)) collector dissemination + degree ≤ (w−1) check + U_m·C_m = 1 check + Goyal–Song … proving x_m² = C_m²", plus a batched inter-key pool with a w × w transpose into per-key storage [READ module doc]. I did not build or run it. Its measured numbers are not yet in a doc.

**Effect.**
- Per-party inbound for squares goes from 6,400 elements per key to 2·6,400/ℓ.
- The old 37 kB measurement at n = 2,000 (MPC_BENCH.md, committed) is an artifact of three things: (1+ℓ)(n−1) openings, unamortized (f+1)-dealer transforms, and single-key runs [READ MPC_BENCH.md "Openings" and "Packed tail" bullets].

**Verdict on the floor.** About 9.6 KB per party per key is a genuine floor for ℓ = 1 (DNPR16). It is not a floor for ℓ > 1. Bit generation therefore does not need per-bit public values at the party level; only the king sees them.

### 3.2 H2: sampled committee generates, then reshares to all

**Committee size** [RAN `cost_beyond_n2.py`]. For a 1/3 corrupt fraction and 2⁻⁴⁰ failure, an honest-majority-with-gap committee needs:
- c = 845 at τ = 0.45, with packing ℓ_c = 43;
- c = 2,545 at τ = 0.40.

At n = 100 that is larger than n. That matches YOSO's tables (§1.2).

**Resharing to all n** [RAN; INFERRED; mechanism as in 2025/880 §8.1 bDPSS and the sub-reader's c → n sketch].
- Double sharings dealt by all n validators (HIM over n): one half to the committee, one half packed ℓ_n = min(n/6, 800) to everyone. The committee opens s − r.
- Cost per key, K = 7,200, model:

  | n | reshare per validator | overall average per validator | per member while serving |
  |---|---|---|---|
  | 2,000 | 51 B | 1.6 kB | 3.7 kB |
  | 10⁴ | 152 B | 0.46 kB | 3.7 kB |

- So resharing does come down to about the share size times a small constant.

**But it does not buy what it is for.**
- (a) The HIM double sharings need all n validators dealing anyway. The all-to-all links of design A remain.
- (b) Secrecy during generation rests on the sample. At n = 10⁴, f = 3,333, an adaptive adversary needs only about 380 committee members (τc), and 845 known validators hold every key in the batch.
- (c) Making the committee anonymous needs YOSO role assignment. Nominator-based schemes cap at f < 0.29 < 1/3. The rest need FHE or mixnet PIR or Paillier, and none is post-quantum (§1.2).

**Verdict.** H2 is cheaper than A in bandwidth only at n = 10⁴, and only by about 2× in this model (0.46 vs 0.92 kB, all from link overhead). It fails the "threshold a fraction of all stake" requirement during generation [INFERRED].

## 4. Candidate designs

All numbers are model output from `scripts/cost_beyond_n2.py`. The model assumes:
- active-security factor 2;
- HIM randomness at n(n−1) per run of n − t outputs;
- a king gather plus 2 evaluations back per square;
- GPS22-style transforms;
- a per-batch extension-field ek check of 22n(n−1) elements;
- 12 rounds per batch;
- 32 B of framing per link per round.

None of these constants is measured; the pqtr active engine is the place to measure them. At K = 1, my model is far above pqtr's single-key 37 kB, because it charges whole HIM runs and per-batch terms. It is for batches only.

### 4.1 Design A: all-validator packed MPC (recommended)

**Protocol.**
- L9's MPC over all validators, with:
  - (i) H1 kings, rotating per row;
  - (ii) inter-key packing ℓ ≈ (n − 2f)/2 during generation, then a transpose or transform into per-key storage sharings with ℓ_s = min(ℓ, 800) (pqtr already does this);
  - (iii) GF(3329²) once n + ℓ > 3328;
  - (iv) chain broadcast only for commitments, the batch ek Merkle root, and disputes.
- Release:
  - Each vote carries ⌈800/ℓ_s⌉ shares to the leader.
  - The leader decodes (unique decoding, or GS plus KeyValid per L9 §2.4) and posts dk.
  - Every validator checks dk against ek by KeyValid. Uniqueness is about 2⁻⁵⁴²³ per L9 §2.4 [READ L9; INFERRED]. So nobody but the leader needs the n votes.

**Cost per key** (model, active):

| n | f | ℓ / ℓ_s | field | per validator, K = 100 | per validator, K = 7,200 | total per key (K = 7,200) | vote payload | leader receives | dk to all |
|---|---|---|---|---|---|---|---|---|---|
| 100 | 33 | 17 / 17 | 12-bit | 8.7 kB | 8.2 kB | 0.82 MB | 72 B | 7.2 kB | 2.4 kB |
| 2,000 | 666 | 334 / 334 | 12-bit | 9.6 kB | 0.55 kB | 1.1 MB | 4.5 B | 9.0 kB | 2.4 kB |
| 10⁴ | 3,333 | 1,667 / 800 | 24-bit | 54 kB | 0.92 kB | 9.2 MB | 3 B | 30 kB | 2.4 kB |

Guaranteed-output variant at f′ = (1/4)n (ε = 1/12): per validator 10.1 kB, 0.66 kB and 0.95 kB respectively, at K = 7,200. Compare L9 unpacked in the same model: about 99 kB, 101 kB and 202 kB per validator, and 120 kB, 2.4 MB and 24 MB per validator if every validator receives every vote.

**Security.**
- Statistical. Privacy against f = ⌊(n−1)/3⌋ of stake (as virtual share units).
- Active with identifiable abort.
- Adaptive in the sense that no subset is special: kings see only squares and masked values.
- The adaptive proof for this exact stack is open. DIK10 gives a perfect, adaptive, packed analogue at (1/3 − ε) [READ Thm 1; READ-S §6].
- Erasure of intermediates is required for refresh (2026/1072).

**Most likely failure.** Liveness under the abort regime.
- With ℓ ≈ n/6 there is no slack for silent parties. Every abort costs a batch re-run, or a segment re-run under dispute control.
- Up to f eliminations per epoch: 3,333 at n = 10⁴.
- Second risk: n² link fan-out per round per batch. At n = 10⁴ that is 10⁴ peers per validator per round, and framing overhead (533 B per key) already exceeds payload (386 B per key).

**Mitigations.**
- The guaranteed-output variant (gap ε). Or L9's privacy-first (P), with an unpacked fallback (design C).
- Slashing of attributable aborts.
- Bigger batches, or relaying through the chain's gossip layer.

### 4.2 Design B: sampled (ideally YOSO-anonymous) committee generates, packed reshare to all

**Cost.** §3.2:
- n = 2,000: 1.6 kB per validator on average, 3.7 kB per member while serving.
- n = 10⁴: 0.46 kB average.
- Does not exist at n = 100 (c ≥ n).

**Security.**
- Static: 2⁻⁴⁰ per committee at a 1/3 corrupt fraction. This accumulates over committees: about 2⁻²⁷ per year at 7,200 keys per day if each batch uses a fresh committee [INFERRED].
- Adaptive: none, unless roles are anonymous.

**Most likely failure.** An adaptive or bribing adversary targets the c ≈ 845 visible members. YOSO-style anonymity at f = 1/3 has no post-quantum, nominator-free, practical construction [READ-S §1.2]. The threshold during generation is a fraction of the sample. That violates ember's definition.

### 4.3 Design C: optimistic packed, pessimistic unpacked (L9's recommendation, kept honest)

**Protocol.** Run design A. When packed generation of a batch fails to complete (more silent parties than the packed slack), re-run that batch unpacked, with guaranteed output at f through BGW-type degree t and n ≥ 3t + 1.

**Cost.** Design A in the common case. About 100–200 kB per validator per key for batches forced into fallback.

**Security.** Exact chain threshold f for both privacy and liveness. Same adaptivity status as A.

**Most likely failure.** An adversary that stays silent is not always distinguishable from a slow honest party under partial synchrony, so it can force the fallback cheaply. That gives a 100–200× cost amplification. The defence is slashing missed rounds, as for missed votes [INFERRED].

### 4.4 YOSO role assignment and release-on-consensus

**What role assignment must provide** [READ-S 2021/210 Fig. 9; 2023/1077; 2025/2313]:
- a role public key posted early;
- the secret key held by one hidden random machine, delivered when an assignment is ordered on the ledger;
- forward security and erasure;
- non-committing encryption for adaptivity.

**Does our primitive relate to it?** Yes, it is half of it [INFERRED].
- Our primitive is "a threshold-held key pair (ek, dk) per slot, with dk **published** when the slot finalizes". YOSO's F_RA is "a key pair per role, with dk delivered **privately to one anonymous machine** when the assignment is ordered".
- 2021/1423 §7 is the bridge [READ-S]. A threshold committee derives the identity key for (slot, role) once the winner is on chain, then delivers it privately via ECW.

**Could our primitive serve as YOSO's role assignment?** Only with a private-delivery step that it does not have. Two consequences [INFERRED]:
- **Positive.** Our MPC generates role keys with no nominator ever knowing dk. That removes exactly the doubling f → f(2 − f) that caps nominator schemes at 0.29.
- **Missing.** Private delivery to a hidden random validator. See hypothesis X3 for a post-quantum way to add it inside the same MPC.

**Converse** [INFERRED]. YOSO could make the holders of our release keys anonymous. But in design A every validator already holds a share and nothing is targetable, so YOSO only pays off when all-to-all links become the bottleneck: n ≫ 10⁴.

## 5. Breakthrough hypotheses (unproven; first experiment for each)

**X1. GF(3329²) sharing removes the n ≤ 3,328 wall at 2× element cost.**
- Simulated for bits [RAN].
- First experiment: add an Ext2 share type to pqtr-mpc and run the packed pool at n = 4,000 on a remote build host, filtered to that one test. Check that the χ² of CBD outputs matches, and measure bytes.
- Proof: a short lemma that the canonical root of x² in GF(q²) is a function of x² and that the sign map is uniform. The script asserts both.

**X2. Self-certifying release makes release traffic O(1) per validator** (2.4 kB of dk plus 3 B of vote) instead of n·|share|.
- First proof attempt: show that KeyValid (s, e ∈ [−2, 2]^{1536} with t̂ = Âŝ + ê) accepts at most one dk per ek, except with probability ≤ 5^{1536}/3329^{768}. Then any leader output is checkable, and a lying leader is just a liveness fault.
- Watch for: z is not bound by ek (MPC_BENCH notes this). It needs its own commitment, for example H(z) in the pool leaf, which pqtr's `z_tag` appears to be.

**X3. Post-quantum, nominator-free YOSO role assignment inside our MPC.**
- Generate the role key pair by our MPC. Compute a shared one-hot vector [u] over the validator PKI. Evaluate ML-KEM Encaps(Σ_j u_j·ek_j, dk_role‖tag) inside the MPC. This needs about 7,200 more CBD bits plus 768 products; Σ u_j ek_j is linear. Publish the ciphertext. Every validator trial-decapsulates.
- Anonymity needs ML-KEM to be key-private.
  - Grubbs–Maram–Paterson (eprint 2021/708 §5.4) [READ §5.4 and its footnote 5]: for round-3 Kyber, ANO-CCA security is "open" because of the nested hash of the ciphertext in key derivation. They propose single hashing, which would let their pSaber anonymity proof extend under module-LWE.
  - FIPS 203 derives K without hashing c (G(m‖H(ek)), with implicit rejection J(z‖c)). That looks like the fix they proposed, but whether a published proof covers ML-KEM's ANO-CCA is unchecked [INFERRED].
  - ANO-CPA of the underlying PKE (ciphertexts pseudorandom under MLWE) may be enough against passive observers [INFERRED].
- First experiment: count the multiplications for the one-hot sample plus Encaps at n = 10⁴ (about n/ℓ packed rows for [u]), and search the mirror for an ML-KEM anonymity proof after 2023.
- If it works, it gives f < 1/3 role assignment with no trusted setup and no doubling, and it sidesteps 2020/464's 0.29.

**X4. A slashing-backed abort regime is as good as guaranteed output.**
- With signed, attributable messages, every abort in design A identifies at least one validator. Hypothesis: with dispute control in segments of about √K keys, total re-run work over an epoch is at most f·(segment cost), which is negligible against K.
- First experiment: write down the PEiP / dispute-control bound from 2026/3231 §1.2 for packed degree D, and simulate an adversary that aborts once per identity.

**X5. "Fractal" designs only pay beyond 10⁴.**
- The genuinely scale-free object is design A's per-key total of O(|C|/ε), plus O(n·rounds·hdr/K) per party per key for links.
- Recursion (virtual players = committees, DIK10 §6 / Bracha) helps only when the all-to-all term dominates: per-party framing ≈ ROUNDS·n·HDR/K > payload. In this model that already happens at n = 10⁴ for K = 7,200.
- First experiment: replace the flat all-to-all in the cost model by two-level packed virtualization (√n groups of √n), with adaptive-safe explicit samplers (2026/2311 Thm 4; Feng–Mai–Tang 2026/998 communities). Find the crossover n.
- Expected outcome: crossover above 10⁵ once the samplers' seat counts are included, because 2026/2311 Thm 4 gives more seats than n at 10⁴ [READ-S].

**X6. Noisy-PCF bootstrapping from CBD bits.**
- 2025/2305 leaves distributed generation of Bernoulli noise open [READ-S]. Our MPC produces exactly that noise, at one multiplication per bit and an exact distribution.
- Hypothesis: our generator can produce the sparse-LPN PCF setup without a dealer.
- The obstacle: those PCFs are additive (n-out-of-n), not threshold, so outputs would need conversion.
- First experiment: read 2025/2305 §§4–6 and 2025/1644 for the exact setup shape.

## 6. What I did not read

**Not read by anyone in this lane**
- The ESORICS 2026 YOSO role-assignment chapter (bot wall).
- DKMS "Quorums quicken queries" (snippet only). BGT13 (not in the mirror). BBK+24.
- SY25a (EUROCRYPT 2025). I know its lower bound only through 2026/1948 §1, which I read.
- SY25b (2025/1406): abstract only.
- GPS22 (2022/831), GSZ20, DN07, BH08, TurboPack's active section.
- Grubbs–Maram–Paterson 2021/708 beyond §5.4.
- Papers not in the mirror or paperbin are listed in `../WANTED.md`, and were not fetched by browser.
- McFly (2022/433), 2021/1290, 2023/1651, 2022/242, 2022/187, 2024/2059, 2025/1574, 2025/2078, 2026/905, 2025/1016, 2026/608, 2026/1101.
- Rambaud's partially synchronous PKI bound.

**Read only in part (sub-readers)**
- 2026/2311 App. A, D.1 and some proofs.
- 2026/475 §§5.1–5.2 and App. C–G.
- 2021/210 §§3.1–3.9.
- 2025/2313 App. B–C.
- 2025/635 §5.2 and App. B.
- 2026/919 App. E–K.
- 2025/128 §6 and appendices.
- 2020/464 §6. 2020/1248 §§3, 5. 2021/1423 §§4–6. 2023/1077 statements only.
- 2026/255 §4 proofs and §6. 2025/1007 §§3.1, 3.3, 4.3 and 5. 2026/1948 §§4–5. 2025/2305 §§4–5.
- 2025/880 App. C–F. 2025/006 §§4–5. Renaming paper §§4–7. 2026/1072 §§4–6.
- DIK10 App. A–C. Baron et al. §5 and App. B.
- CDDIM: OCR of pp. 1–8 only.
- Dolev–Reischuk: PODC'82 version, not JACM'85.
- Abraham et al. §§5–6. GIOZ17 App. C. BCDH18 §4. BCG20 §§5–6.
- Circular Dragon proofs. 2026/2627 §4. 2026/2504 beyond §1. Bingo and Lattice Bingo bodies.

**Read by me directly**
- L9 report (full).
- pqtr MPC_BENCH.md (full).
- pqtr `active.rs` module doc and `traffic.rs` openings.
- DLN19 §1 and Thm 1.
- DIK10 Thm 1 and its following paragraph.
- 2026/1948 §1.
- 2026/2311 Functionality 1 (one line).

Everything else above tagged [READ-S] is a sub-reader's reading.

**Not checked**
- Adaptive security of the king/HIM/GF(3329^11)-check stack.
- Asynchronous variants.
- pqtr's current measured numbers (the active engine is mid-edit by another lane; I did not build it, per the no-macOS-builds rule).
- The model's constants (the factor of 2 for active security, 32 B of framing, 12 rounds) against any implementation.

## 7. Cold question

> "Which design gets per-validator cost per key below O(n) at n = 10⁴ while tolerating a constant fraction of corrupt stake against an adaptive adversary, and what assumption makes it possible?"

**Below O(n) is already reached by plain batched honest-majority MPC (DN07/HIM).** Unpacked L9 is about 100–200 kB per validator per key, flat in n [INFERRED, model]. The O(n) per party in DKG folklore comes from three sources, and none is needed here:
- per-dealer VSS with broadcast;
- single-shot (unbatched) agreement terms;
- every validator receiving every release vote.

**Below O(1), down to the one-share floor, needs design A: all-validator packed sharing.**
- At n = 10⁴: about 0.9 kB per validator per key in a day-sized batch (model), with 3 B of stored share and 3 B per vote.
- Tolerates f < n/3 of stake: privacy at f, identifiable abort. Or (1/3 − ε) with guaranteed output.
- Adaptive because no subset is privileged. DIK10 Thm 1 proves this property for a packed, perfect, guaranteed-output protocol at (1/3 − ε). For our exact stack it is still to be proven.

**The enabling assumption is a constant gap between the corruption bound and the multiplication threshold.**
- t ≤ n/3 against the n/2 that degree-2D products allow with statistical verification. Packing spends that slack on ℓ = Θ(n) slots.
- DLN19 Thm 1 shows that without such a gap (n = 2t + O(1)) the per-party cost is Ω(|C|): the 9.6 KB floor.

**Plus two operational assumptions.**
- Batching across keys: at least about n/ℓ·(n − t) outputs per HIM run, i.e. thousands of keys at n = 10⁴. This amortizes the additive n² terms that every adaptive lower bound charges per execution.
- A field with more than n + ℓ points: GF(3329²) at n = 10⁴.

**Not needed:** committees, sortition, YOSO, PCGs or computational assumptions beyond those of the release path.
