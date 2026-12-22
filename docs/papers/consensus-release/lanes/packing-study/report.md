# Packed secret sharing for dealer-free exact ML-KEM-768 key generation and release

Packing lane, 21 December 2026. Scratch directory: `<scratch>`.

**Tags**
- [READ]: I read the text myself; lines read and lines in file are in §9.
- [READ-S]: one of three sub-readers read it and returned quotes with line numbers; I did not re-read. Their line counts are in §9.
- [RAN]: a command in `proto/`, output saved beside it.
- [INFERRED]: my own reasoning or arithmetic. Every cost figure is [INFERRED] from `proto/cost.py`; nothing was measured in the Rust crate.

## 0. Answer

**Recommended design: PK** ("pack across keys, transpose once, verify end to end"). It is Carbon's P2 with five changes that remove most of its checks and all three audit failures:

1. Slot = key, in chunks of ℓ keys, ℓ = ⌊f/3⌋ + 1 rounded down to a divisor of 768: **ℓ = 12 at n = 100, ℓ = 192 at n = 2000**. Then CBD, NTT and Â∘ are local, t̂ is a native packed sharing, and stored blocks have no padding slots.
2. **No check on dealt pairs and no check on zero masks.** One end-to-end check says "stored blocks = transpose of the bit-checked rows", and one inner-product check says "every opened square is a square". Pair errors, king errors and mask errors are all caught by those two.
3. **Nothing of degree above 2f is ever used as evidence.** Product openings (degree 2D) go only to a collector and are treated as attackable.
4. **Every sharing that was multiplied by a public interpolant is re-randomised before any share of it is opened.** Without this, one share beyond f reveals all ℓ bits of a row [RAN].
5. **t̂ is opened to a king from hash-committed shares, after all abortable checks**, and the king's posted key is verified with a coin drawn after the post. A lying king is replaced; the key cannot change.

**Cost** (per validator per key, model, batch of about 7,200 keys):

| n | ℓ | sent, plain dealing | sent, with D1′ | received from chain | release vote | today (unpacked) |
|---|---|---|---|---|---|---|
| 100 | 12 | 5.25 KB | 3.50 KB | 1.19 KB (1.18 KB is ek itself) | 96 B | 38.1 KB sent, 136 KB from chain, 1,152 B vote |
| 2000 | 192 | 331 B | 222 B | 1.28 KB (1.18 KB is ek) | 6 B | 38.2 KB sent, 2.72 MB from chain, 1,152 B vote |

Total traffic per key is about 350 to 660 KB at every n, so per-validator cost falls like 1/n.

**P1 (pack along one key's NTT fibres), corrected, is 9 to 18 % dearer** (5.75 KB and 383 B plain), not 30 %. It needs two slot-mixing steps per key where PK needs one, and it has no chunk constraint. It is the fallback when keys must be generated fewer than ℓ at a time.

**D1′** generalises D1 to packing: a dealer and most recipients derive the share from a pairwise key, and only the rest get a message. It cuts dealing by 46 % for random rows and 88 % for masks, and applies to today's unpacked protocol too (21.3 KB → 16.5 KB).

**The price of packing that the earlier documents understate is at release.** Stored degree f + ℓ − 1 cannot be uniquely decoded against f wrong votes. List decoding plus `KeyValid` still covers f, but at the widths above it needs Guruswami–Sudan multiplicity 50 (n = 100) or 27 (n = 2000). §6 gives the trade line and three ways out.

## 1. Four rules that the three audit failures violate

The cold audit's P0-2, P0-4 and P1-1 are instances of four rules. Each is exercised by a prototype test (§7).

**Rule 1. Only polynomials of degree ≤ 2f = n − f − 1 can be checked by posting shares.**
- Above that, the 2f + 1 honest shares do not fix the polynomial. Corrupt parties who post last add Z_H(X)·E(X), which vanishes on honest points and moves the slot values wherever they like.
- A product of two packed sharings has degree 2D = 2f + 2ℓ − 2. The attack works for every ℓ ≥ 2 [INFERRED; RAN `MUTATION naive degree-2D square check`].
- Committing shares before opening does not help: the adversary knows the error it introduced and needs no honest share to cancel it [INFERRED]. 2025/1676 states the same obstacle [READ-S lines 468-472].
- Consequence: a zero-slot check on a degree-2D mask is vacuous. Reader B found the same in GPS21 B.3 [READ-S lines 4899-4903].

**Rule 2. Check the map, not the pairs.**
- A step that moves secrets between slots (transpose, NTT, re-blocking) is run semi-honestly: pairs ([R], [L(R)]), masked input opened to a king, king returns the image.
- Then one blinded opening verifies output = L(input) on the sharings themselves. A bad pair, a bad king and a shifted share all show up as the same error.
- Privacy does not depend on pair validity: the mask always contains honest dealers' full-degree randomness, and the check's outcome depends only on the adversary's own offsets [INFERRED].
- GPS22 itself never verifies a pair; it lets the adversary add an error and relies on MACs and abort [READ-S lines 1821-1827, 112-113]. TurboPack verifies only low-degree sharings and a degree check on the king [READ-S lines 2464-2528, 3136-3175].

**Rule 3. A sharing multiplied by a public interpolant is not fresh.**
- U(X)·x(X) has ℓ − 1 non-slot coefficients that are fixed functions of the secret bits. Opening one share beyond f reveals all ℓ bits of the row [RAN: 1 of 16 sign patterns survives].
- Fix: add Z(X)·r(X) before opening, with Z the vanishing polynomial of the slots and r a random sharing. The mask is zero on the slots by construction, so it needs no zero check.

**Rule 4. After t̂ is visible, only erasures may remain.**
- Each party hash-commits to the shares it will open; a fingerprint with a coin drawn after the commitments binds them to the true shares. Then a wrong opening is detected individually and the 2f + 1 honest openings suffice (degree ≤ 2f).

## 2. Candidates

Costs are sent bytes per validator per key at K ≈ 7,200, plain dealing / with D1′.

| Design | Idea | n = 100 | n = 2000 | Vote | Verdict |
|---|---|---|---|---|---|
| Unpacked (today) | degree-f Shamir | 38.1 KB | 38.2 KB | 1,152 B | Sound. Chain posts cost every validator 136 KB and 2.72 MB per key to receive. |
| Unpacked + D1 | pairwise zero masks | 21.3 KB | 21.3 KB | 1,152 B | In progress. |
| Unpacked + D1 + D1′ | also compress x dealing | 16.5 KB | 16.7 KB | 1,152 B | New here; same key infrastructure as D1. |
| **PK** | slot = key; one transpose | **5.25 / 3.50 KB** | **331 / 222 B** | 96 B / 6 B | Recommended. Needs chunks of ℓ keys. |
| PF (P1 corrected) | slot = coefficient, then NTT fibre | 5.75 / 3.88 KB | 383 / 263 B | 99 B / 9 B | Sound. Two slot-mixing steps (s and e); no chunks; fibre blocks cap at 128 slots. |
| P2 as specified by Carbon | PK plus pair check, trilinear king check, w up to 223 | about PK | about PK | 96 B / 6 B | Checks are redundant; w = 223 reintroduces padding; its numbers were inferred. |
| Inter-key storage, no transpose | release whole polynomial | 4.7 KB | 0.3 KB | 96 B per ℓ keys | Broken: one release exposes the other ℓ − 1 keys. |
| Store unreduced rows, no storage step | stored degree f + 2ℓ − 2 | not costed | not costed | same | Release then needs per-share anchors: n × 17 to 32 B on chain per key. Small n only. |
| Wider packing, ℓ up to f/2 + 1 | 17 and 334 slots | −25 % | −25 % | 72 B / 4.5 B | t̂ exceeds degree 2f, the map check must be posted in groups, release needs anchors. Not worth it. |
| TurboPack-style ℓ ≈ n/3 | degree-(n−k) sharings | n/a | n/a | n/a | Its products are made unpacked, about 8 elements per party per secret [READ-S 2022/1316 lines 479-502]. |
| Dealer-known packed squares + sacrifice | 2024/1479 Proc. 10 | n/a | n/a | n/a | The dealer knows the bit; combining dealers costs a multiplication per pair. |
| Shares in GF(3329²) | more points | ×2 bytes | ×2 bytes | ×2 | Only when n + ℓ > 3,329. Zero slots then never occur. |
| Folded or multiplicity storage | several evaluations per validator | — | — | maybe ⅓ | Hypothesis for release only (§10). |

**Why the key axis.** The key index is the only axis on which every operation is slot-wise. CBD is slot-wise everywhere; the NTT mixes coefficient indices; Â∘ mixes the two coordinates of a fibre and the three polynomials, with constants that depend on ρ. So packing across keys needs exactly one slot-mixing step (into per-key storage), and any intra-key packing needs at least the NTT for both s and e [INFERRED].

**Why P2 beats P1 by 9 to 18 %, not 30 %.** The bit rows are 79 to 86 % of the bytes in both. P1's extra cost is one more pair family and one more masked opening per key. The fibre cap of 128 slots only affects P1's storage blocks at n = 2000 (9 B vote instead of 6 B), because bit rows can be packed at ℓ = 192 in any layout [INFERRED, `cost.py`].

## 3. The recommended protocol (PK)

**Parameters.** n = 3f + 1 parties, ℓ slots, party points α_j, slot points β_u, challenge field K = GF(3329¹¹).
- D = f + ℓ − 1: fresh packed sharing, privacy f.
- D_c = f + 2ℓ − 2: after one public interpolant (bit sharings, NTT rows).
- D_t = f + 3ℓ − 3: after two (t̂ rows; the map check).

**Constraints, all met at ℓ = ⌊f/3⌋ + 1** [RAN `cost.py`]:

| | n = 100, ℓ = 12 | n = 2000, ℓ = 192 |
|---|---|---|
| D, D_c, D_t (2f) | 44, 55, 66 (66) | 857, 1048, 1239 (1332) |
| Squaring needs 2D + 1 live parties | 89 of 100 | 1,715 of 2,000 |
| List-decodable release: D ≤ (n − f)²/n | 44 ≤ 44.9 | 857 ≤ 889.8 |
| ℓ divides 768 | 64 blocks per key | 4 blocks per key |

At n = 100 the bound D_t = 2f is tight: opening t̂ needs all 67 honest openings.

**Rounds, per batch of K keys (K a multiple of ℓ).**

1. **Deal.** Vandermonde extraction, n − f outputs per n dealt, as today. Families:
   - x rows: degree D, random slots, 6,144 per chunk plus a few spares;
   - square masks Z·r, r of degree 2D − ℓ, defined on the collector's basis of 2D + 1 parties;
   - transpose pairs: 768 rows [R]_{D_c} and 768 blocks [Rᵀ]_D per chunk;
   - t̂ re-randomisers r of degree D_t − ℓ, 768 per chunk;
   - double sharings and blinds over K for the checks.
2. **Squares.** Each basis party sends x_j² + mask_j to the row's collector.
3. **Roots.** The collector interpolates y on the slots, takes the canonical root c and u = 1/c, and sends each party U(α_j) and C(α_j), the degree-(ℓ−1) interpolants. Bit sharing: (U·x + a)/2, degree D_c.
   - Zero slots (1.85 per key on average): every row has a public activity mask a ∈ {0,1}^ℓ, the collector sends U with U∘C = a, and a spare row patches the dead slot. Coverage of every bit position exactly once is public.
4. **Local.** CBD (four rows per coefficient), NTT across rows, T̂ = Â(ρ₀..ρ_{ℓ−1})∘Ŝ + Ê with per-slot interpolants (degree D_t), then T̂ ← T̂ + Z·r.
5. **Transpose.** Each party sends Ŝ_row + R_row to a king. The king transposes each ℓ × ℓ tile and returns the block interpolants G(α_j). Stored block: G − Rᵀ, a fresh degree-D sharing of ℓ coefficients of one key.
6. **Commit.** Each party posts a hash of (salt, its T̂ shares, its blind share) and its coin commitment.
7. **Coin, then checks** (all abortable; a failure goes to the existing replay dispute):
   - **C-pub:** U, C have degree ≤ ℓ − 1 and U∘C = a on the slots. Public data, one posted combination each.
   - **C-sq:** Σ γ_m x_m² = Σ γ_m C_m² on every slot, by Goyal–Song compression on degree-D sharings; the final tuple is opened and checked at degree D.
   - **C-map:** Ω = Σ Λ_r(X)·Ŝ_r − Σ Ψ_o(X)·stored_o + blind is posted; degree ≤ D_t and the sum of its slot values is 0. Λ, Ψ interpolate random weights. A second posting checks stored blocks have degree ≤ D.
   - **C-fp:** Φ_j = blind_j + ⟨η, T̂ shares_j⟩ is posted; degree ≤ D_t.
8. **Open.** Parties send (salt, shares, blind share) to the king. The king keeps openings whose hash and fingerprint match, interpolates from any D_t + 1 of them, and posts the ℓ keys.
9. **Claim check.** A fresh coin; every party posts the same combination of its T̂ shares.
   - All posts on one polynomial of degree ≤ D_t: its slot values decide the claim.
   - Posts inconsistent: the king publishes the authentic opening of each poster whose post does not match; those posts are dropped (and the posters slashed) and the rest decide.
   - Claim rejected: the king is slashed and the next king repeats step 8. The key is the same.
10. **Erase** everything except the stored blocks.

**Soundness per check** [INFERRED; each line has a test in §7].

| Check | Statement | Why the adversary cannot pass it wrongly | Error |
|---|---|---|---|
| C-pub | U, C low degree; U∘C = a | Posted polynomial has degree ≤ 2ℓ − 2 ≤ 2f; honest posts fix it. | 1/\|K\| |
| C-sq | each opened y is x² | All inputs and the opened tuple have degree D ≤ 2f. Additive errors in the collector opening or in the check's own products change a polynomial identity that is tested at a coin drawn after they are fixed (GS20 Lemmas 6-9 [READ]). | (1 + 2L(k−1))/\|K\| for L levels of k-ary compression; about 2⁻¹¹⁹ at k = 155, L = 3 |
| C-map | stored = transpose(rows), degree D, no padding | Degree D_t ≤ 2f; the error is a nonzero vector tested against weights drawn after stored blocks are fixed. | 1/\|K\| |
| C-fp | committed shares are the true shares | Φ is fixed by honest posts; a committed (share, blind) ≠ truth matches its Φ_j only if the coin hits. | 1/\|K\| per party |
| Claim | posted t̂ is the committed t̂ | Coin after the post; posts of degree ≤ 2f. | 1/\|K\| |

- Sign flips by the collector are harmless: it knows only x², and every public operation is symmetric in the sign [RAN].
- No check's outcome depends on a secret, so there is no selective-failure leak [INFERRED].
- Blame is unchanged: any failed check before step 8 discards the batch and replays signed messages. GLS19 Procedure 1 is the published form of that referee [READ-S lines 510-537].

**What the adversary sees.** f shares of each fresh sharing; uniformly masked values at collectors and kings; blinded check openings whose only content is 0; and, after step 8, T̂ rows that are uniformly random given t̂ [INFERRED]. The Goyal–Song opening in packed form needs a written proof (§10).

## 4. PF, the corrected P1

Per key, not per chunk:
- Bit rows hold ℓ coefficients of one key. One step maps coefficient blocks to fibre blocks (slot = NTT fibre): for s the image is both the stored sharing and the input of Â∘; for e it is only added.
- Â∘ in the fibre layout multiplies by per-fibre constants, so t̂ has degree D + ℓ − 1, lower than in PK.
- Fibre blocks hold at most 128 slots. When ℓ does not divide 128, the last block is shorter or has padding slots, which the map check binds to zero [RAN `PF-pad`].
- Checks are the same five. The map check runs once per key over both steps.
- Extra cost over PK: 2 × 768/ℓ more dealt sharings and 2 × 768/ℓ more opened and returned elements per key.

## 5. Costs

[RAN `python3 -I proto/cost.py` → `proto/cost.out`.] Elements are 1.5 B, K elements 16.5 B, hashes 32 B. "Sent" is p2p plus the validator's own chain posts. "Chain" is what each validator must download per key.

**Breakdown for PK, bytes per validator per key:**

| Item | n = 100 plain | n = 100 D1′ | n = 2000 plain | n = 2000 D1′ |
|---|---|---|---|---|
| x rows dealt | 1,149 | 620 | 72.1 | 41.1 |
| square masks dealt | 1,149 | 138 | 72.1 | 6.9 |
| squares to collector | 685 | 685 | 41.2 | 41.2 |
| U, C from collector | 1,539 | 1,539 | 96.2 | 96.2 |
| transpose pairs dealt | 287 | 156 | 18.0 | 10.3 |
| masked rows to king, images back | 192 | 192 | 12.0 | 12.0 |
| t̂ re-randomisers dealt | 143 | 63 | 9.0 | 4.3 |
| t̂ shares to king | 96 | 96 | 6.0 | 6.0 |
| per-batch checks, amortised | 11 | 11 | 4.2 | 4.2 |
| **total sent** | **5,250** | **3,500** | **331** | **222** |
| chain per key | 1,189 | 1,189 | 1,278 | 1,278 |

- With small batches (8 chunks: 96 and 1,536 keys) sent rises to 5.44 KB and 339 B, and chain to 1.54 KB and 1.63 KB.
- Per-batch chain posts are about 345 B per validator (coins, ten check values, one root), so every validator downloads n × 345 B per batch.
- After D1′ the collector round trip (3 elements per row) is 64 % of the bytes. Sending only U halves the usable width (the check then needs degree 2f + 4ℓ − 4 ≤ n − 1), and the two effects cancel [INFERRED].
- No paper read gives a random shared bit over an odd prime field for less than one opened square [READ-S, reader C Q5]. 2026/038 has the semi-honest packed square-root bit [READ-S lines 232-246].
- **Rounds:** about 17 to 20 per batch against 7 today: deal, 2 for squares, 2 for the transpose, commit, coin, 3 per compression level, check posts, open, post, claim coin, claim posts [INFERRED].
- **Simpler first milestone:** post all committed t̂ shares on the chain and skip steps 8-9's king. That costs every validator 9.6 KB (n = 100) or 12 KB (n = 2000) of chain download per key.

**D1′** [RAN `proto/d1prime.py`]. For a dealt sharing of degree d with c fixed slot values, d + 1 − c recipients take their share from a pairwise PRF and the rest get a message.
- x rows: n − D − 2 explicit shares of n (54 of 100).
- Square masks: only the 2D + 1 basis members need a share, so ℓ explicit shares per dealt mask. At ℓ = 1 this is one message, which matches D1.
- 2026/038 uses the same trick semi-honestly and cites ATLAS for it [READ-S lines 247-251, 515-516]. No paper read combines seed-defined shares with cheater identification [READ-S]; the dispute opening of pairwise keys that D1 needs is exactly what D1′ needs.
- D1 itself does not extend to packing (L25 §4.3 [READ]).

## 6. Release and the trade line

Stored width ℓ_s gives degree D = f + ℓ_s − 1 and a vote of 768/ℓ_s elements. With privacy p, width w and all n votes present:

- learn nothing: up to p parties; reconstruct: p + w;
- wrong votes corrected by unique decoding: e ≤ (n − p − w)/2;
- wrong votes corrected by list decoding plus `KeyValid`: (n − e)² > n·(p + w − 1).

[RAN `cost.py`:]

| n | width | vote | unique radius | list radius | GS multiplicity needed for f wrong votes |
|---|---|---|---|---|---|
| 100 | 1 | 1,152 B | 33 | 42 | (unique suffices) |
| 100 | 8 | 144 B | 29 | 36 | 9 |
| 100 | 10 | 115 B | 28 | 35 | 15 |
| 100 | 12 | 96 B | 27 | 33 | 50 |
| 100 | 16 | 72 B | 25 | 30 | impossible |
| 2000 | 128 | 9 B | 603 | 740 | 9 |
| 2000 | 160 | 7.2 B | 587 | 715 | 13 |
| 2000 | 192 | 6 B | 571 | 690 | 27 |
| 2000 | 223 | 5.2 B | 555 | 667 | 500 |
| 2000 | 256 | 4.5 B | 539 | 642 | impossible |

- Any packing loses unique decoding against f wrong votes (it needs D ≤ f).
- The common case (all votes consistent) is one interpolation. Up to 27 or 571 wrong votes are corrected by Berlekamp–Welch. Between that and f, the decoder is Guruswami–Sudan near the Johnson bound, which is heavy. Wrong voters are slashed with evidence afterwards, so the attack buys delay only.
- Evidence stays sound with every slot bound: 2f signed witnesses on one degree-D polynomial carrying the released slots [RAN: the audit's padding construction frames an honest validator when padding is free and fails when it is bound].
- **Ways out:** (a) store narrower than you generate (the map step can output any block width): 144 B and 9 B votes need multiplicity 9; (b) per-share anchors on chain, n × 17 to 32 B per key, acceptable only at small n; (c) folded storage (§10).
- Above f: all generation-time shares must be erased. With them, f + 1 colluders read whole bit rows; with only stored blocks they learn one relation per block.

## 7. Prototype

`proto/` models both PK and PF over GF(3329) and K = GF(3329¹¹) with n = 31, f = 10, ℓ = 4 (and ℓ = 3 for padding), a toy ML-KEM ring F[X]/(X⁸+1) with four quadratic fibres and rank 2, real dealing and extraction, a `KeyValid` check, and hooks through which corrupt parties rewrite dealt shares, messages to kings, king outputs and posted check values, with corrupt posts chosen after honest ones.

[RAN `python3 -I proto/tests.py` → `proto/tests.out`: **53 of 53 as expected**.]

| Attack | Result |
|---|---|
| Honest runs: PK, PF, and both with padding | all checks pass, all toy keys valid |
| Off-polynomial x share to an honest party | abort |
| One corrupt share shifted in a degree-2D square opening | abort (squares) |
| Collector: wrong U; consistent wrong (U, C); off-polynomial U | abort (product; squares; degree) |
| Collector flips root signs | accepted, keys valid |
| Zero mask with a nonzero slot | abort (squares) |
| Additive error inside the check's own multiplication | abort |
| **Mutation:** degree-2D square check with corrupt posts last | wrong root accepted |
| **Mutation:** compression coin known early | wrong square hidden, invalid key accepted; with a fresh coin: abort |
| **Mutation:** product sharing opened without re-randomising | one extra share leaves 1 of 16 sign patterns |
| Bad pair (PK transpose, PF NTT) | abort (map) |
| King returns wrong image; off-polynomial image; party shifts masked share | abort |
| **Mutation:** kernel shift of the pair with the challenge known at dealing | key without secret key accepted; with a coin after the outputs: abort |
| Wrong image plus corrupt posts chosen last | abort (degree ≤ 2f) |
| Nonzero padding via king or via pair (PK, PF) | abort (map) |
| **Mutation:** padding unbound at release | honest validator framed by verifying evidence; bound: rejected; true evidence still verifies |
| **Mutation:** king shifts 12 coefficients of t̂ in the kernel of a known challenge | accepted; with the coin after the post: rejected, next king posts the same t̂, keys valid |
| Wrong commitment with matching fingerprint | abort before t̂ is visible |
| Wrong commitment with true fingerprint; f parties withhold; f parties open wrong shares | t̂ opens from the rest, keys valid |
| Corrupt parties post wrong claim-check values | liars identified, claim accepted |

**Not modelled:** signatures and replay blame (the Rust engine has them; a prototype that names the culprit from its own injected fault would be tautological); slot-level activity masks (rows with a zero slot are dropped); D1′ inside the protocol run; the Guruswami–Sudan decoder; n beyond 31.

## 8. What the build lane should implement

In order; each step is testable alone.

1. **Now, unpacked:** D1′ on the x family (PRF-defined shares for f + 1 recipients per dealer). It reuses D1's keys and dispute openings. Model: 21.3 → 16.5 KB.
2. **Packed share type** with degrees D, D_c, D_t tracked in the type, and a rule that nothing of degree above 2f is accepted as a posted check.
3. **Packed bit rows:** collector returns (U, C); activity masks; checks C-pub and C-sq. Drop the degree check on x and the mask check: C-sq's final opening subsumes the first and makes the second pointless.
4. **Re-randomise before opening** (Z·r). Regression test: the 1-of-16 leak.
5. **One generic step `map(L)`** with the end-to-end check C-map, used for the transpose. Pairs unchecked. Regression tests: bad pair, wrong king image, kernel shift with predicted coin, nonzero padding.
6. **Committed opening of t̂** (C-fp), first with all openings posted on chain, then with the king and claim check.
7. **Parameters:** ℓ = 12 (n = 100), ℓ = 192 (n = 2000), keys in chunks of ℓ; reject any ℓ that does not divide 768.
8. **Release:** consistent-votes fast path, Berlekamp–Welch, then the list decoder; evidence threshold 2f with all slots bound. Decide the stored width with ember (§6).
9. Mutation runs as in the fix report: predictable coin for each check, skipped re-randomisation, skipped map check, degree-2D square check.

**For ember to decide:** PK or PF; stored width (96 B or 144 B votes at n = 100; 6 B or 9 B at n = 2000); whether the king opening is worth its extra rounds over posting t̂ shares.

## 9. Sources

**Read by me**
- `pqtr/docs/reports/pqtr-mpc-fix.md`: 203 of 203 lines.
- `pqtr/docs/mpc-design-alternatives.md`: 116 of 116 lines as it stood at the start; the file changed on disk during this lane and I did not re-read it.
- L21 audit: 322 of 322. L14 report: 469 of 469. L22 §3.3: lines 178-213 of 514. L12 §6: lines 295-314 of 391. L25 §4.1-4.4 and §8: lines 252-316 and 381-393 of 406.
- Goyal–Song 2020/134: lines 618-690 and 776-935 of 1,407 (Protocols 3-9, Lemmas 3-9).
- Not read: `protocol.rs` (0 of 1,274), `pqtr/docs/hss-pcf-research-note.md`, L9 `cost.py`.

**Read by sub-readers** (lines read / lines in file, as they reported)
- A: TurboPack 2022/1316 ≈880/3,961; SuperPack 2023/307 ≈310/3,803; Song–Ye 2024/242 ≈355/2,056; 2024/1479 ≈330/3,338; 2026/1307 ≈265/1,357; Chida 2018/570 ≈90/1,539; GSZ20 2020/189 ≈130/2,758; DIK10 ≈75/1,501.
- B: GPS22 2022/831 ≈1,380/3,182; GPS21 2021/834 ≈865/5,133; ramp HIM 2023/1369 ≈810/1,847; 2025/2018 ≈735/2,147; 2026/1119 ≈325/1,903; Haven++ 2024/326 ≈300/1,812; 2026/2793 ≈275/1,487; GLS19 2019/646 ≈480/1,796.
- C: 2026/2220 ≈420/1,689; 2026/2482 ≈640/4,266; 2025/283 ≈320/3,732; 2025/1676 ≈290/2,512; 2026/1296 ≈200/4,310; 2026/038 ≈320/1,482; Coral 2024/1372 ≈160/1,151; 2025/035 ≈125/4,183.

**What they established** [READ-S]
- 2026/2220 runs only decapsulation in MPC, semi-honest, with a trusted dealer; no key generation.
- Song–Ye 2024/242 works at t = (n−1)/3 with packing (n+5)/6 because a degree-2t polynomial is fixed by honest shares; it caps degrees at 2t and uses dispute control. 2026/1307 uses the same fact unpacked.
- Ramp hyper-invertible matrices need a field that is an even prime power; not usable over GF(3329).
- 2025/2018 has a hash-only per-dealer check with a named cheater, at one broadcast polynomial per dealer.
- 2026/1296 has a verifiable p2p channel (broadcast a hash, open on complaint) that would shrink the dispute payload.
- All mirror papers asked for were present; `WANTED.md` was not touched.

## 10. Open problems

1. **Release decoder.** The gap between the unique radius and f is covered only by heavy list decoding. Hypothesis: store a folded or multiplicity sharing (each validator holds several evaluations or derivatives of one polynomial), which is list-decodable by linear algebra close to capacity; the limit would be about f + 1 secrets per element instead of n/9. I state this from memory of Guruswami–Wang and Kopparty and read nothing for it. Folding needs n·c ≤ 3,328 points; multiplicity codes do not. First experiment: a decoder at n = 31 against f rank-one wrong votes.
2. **Proof of the packed Goyal–Song opening** (privacy of the opened tuple's non-slot coefficients) and of the claim that pair validity is not needed for privacy.
3. **D1′ disputes.** Seed-defined shares with identification are unpublished. A dispute must open per-session subkeys bound at setup; this is the D1 design question.
4. **Liveness of squaring.** 2D + 1 basis members must answer: 11 may be silent at n = 100 and 285 at n = 2000 before a row is re-run with another basis.
5. **D_t = 2f exactly at n = 100.** Opening t̂ needs every honest opening. ℓ = 8 gives slack 12 for 1.5× the bytes.
6. **Worst-case cost of a forced fallback** in the claim check, and the number of kings per batch (each needs its own fingerprint on chain).
7. **Adaptive corruption** is unproven, as for the unpacked protocol.
8. **Soundness is about 2⁻¹¹⁹ per batch** with three compression levels at k = 155; binary compression or GF(3329¹²) restores the margin.
9. **Beyond n ≈ 3,000** shares must live in GF(3329²) (n + ℓ ≤ 3,329).

## 11. Files

- `<scratch>`: this report.
- `<scratch>`: field, packed sharing, extraction, coins, Goyal–Song check, bit stage, toy ML-KEM.
- `<scratch>`: map step and its check, committed opening, claim check, release, evidence.
- `<scratch>`: `run_pk`, `run_pf`.
- `<scratch>` and `tests.out`: 53 adversarial tests.
- `<scratch>` and `cost.out`: cost model.
- `<scratch>`: PRF-compressed dealing counts.
- `<scratch>`: paper texts; `briefs/common.md`: the sub-readers' shared brief.
