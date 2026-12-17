# What the direct Plonky3 payment masks cover

The [constructive simulator and Lean distribution theorem](p3-privacy.md) now test the actual mask corrections and formalize their fixed-tape distribution under explicit map assumptions. The accelerated wallet rank check takes about 8.8 seconds in Chrome. General privacy of the hashed packet remains open.

**December 17.** The statement of hiding and the list of open hypotheses now live in [P3Hiding](../../dreggference/lean/Dreggference/Evm/P3Hiding.lean). The measurement argument of section 2 below was prose. It is now checked on the stock opening by cargo tests in [the rank module](../../dreggference/crates/dreggference-p3/src/p3_native_hiding.rs): at a real S03 packet's coins the opening is unchanged on uniform samples of the kernel of the high and low projections, and sampled witness-free views are reproduced by the real gate, wiring and opening code. The S03 build always runs the rank screen. The option described below no longer exists. The Python drivers in the reproduction section are historical.

**Fixed challenge tapes only.** I found sufficient linear conditions for shifting one valid direct wallet witness to another while keeping the algebraic messages fixed. All seven checked tapes meet them. This includes the two browser transfers and two independent withdrawals at log inverse rates 5 and 8. There is no zero-knowledge theorem for the hashed protocol here. Do not treat a passing rank screen as permission to put real credentials in the prover.

The test reads the program, 352-byte statement and public proof. It does not read wallet secrets. The [Python replay](../../dreggference/scripts/p3_native_hiding.py) recovers the challenges and ordered sample positions. The [Rust diagnostic](../../dreggference/scripts/p3_native_hiding.rs) checks the ranks in the actual Plonky3 Poly64 and Poly192 fields. The test is neither an admission check nor an independent verifier of the proof.

| Public tapes, second layout | Minimum block rank | High rank on available masks | High rank on S alone | Conditional wire rank in bits |
|---|---:|---:|---:|---:|
| Rate 5, transfer and two withdrawal controls | 3/3 | 272/272 | 256 | 8,256/8,256 |
| Rate 5, folded browser transfer and withdrawal | 3/3 | 272/272 | 256 | 8,256/8,256 |
| Rate 8, folded browser transfer and withdrawal | 3/3 | 247/247 | 247 | 8,256/8,256 |

The second layout moves three groups of sixteen ordinary words into holes. In the old layout three 256-word blocks were completely occupied. That made the minimum rank of the low projection zero. This refutes that particular sufficient condition for the old layout. It does not establish witness recovery. Another useful control is to remove every random logical spare word. At rate 5 the high map then loses sixteen ranks on the tested tapes. Sharing the witness by XOR alone does not justify hiding. In particular the final WHIR polynomial still carries both halves after twelve suffix folds.

## The conditioning and the goal

Let K be Poly64 and F its cubic extension Poly192. Fix the public program and statement and **externally fix all challenges**. These include both sumchecks, the bit ring switch and WHIR. Start with independent uniform random mask words. Take two private witnesses of the same public statement, each satisfying every gate.

Write X for the 65,536 logical words with all unused positions filled independently at random. The first logical X words can be private. The [direct prover](../../dreggference/scripts/p3_native.rs) commits to Z = (X + S, S), with S independent and uniform in K^65536. The argument below concerns the algebraic transcript under this fixed tape, including the actual opened field elements and excluding digests. A sufficient test is an invertible translation of the masks between the two witnesses that preserves a collection of measurements containing this transcript. Bijection here is over ideal independent uniforms. A single real wallet CSPRNG seed does not give this many statistically independent bits.

We use three steps. Fix the nonlinear gate messages. Preserve a stronger collection of linear measurements than the opening sends. Then correct the wiring messages within the kernel of those measurements.

## 1. Mask the gates and their three endpoints

The [gate prover](../../dreggference/scripts/p3_native_gate.rs) uses 71 independent F elements in X. Mask j takes words 65024 + 4j through 65026 + 4j. No ordinary form reads these 213 words. The fourth word in each slot is available for other randomization.

For x in F^22 put D(x) = x₀² + x₀. Replace A(x), B(x), C(x) by A′ = A + D μA and analogously B′ and C′. On the Boolean cube D vanishes. Add to the outer summand eq(r,x)(A′B′ + C′) a polynomial

    M(x) = Σᵢ mᵢ(xᵢ) ∏_{j>i} xⱼ
    mᵢ(t) = aᵢ₀ + Σ_{k=2..dᵢ} aᵢₖ (tᵏ + t)

where d₀ = 5 and the other 21 degrees are 3. Each mᵢ has equal endpoint values, so its contribution sums to zero. The gate sumcheck sends the constant and powers two through degree d, reconstructing the linear term. At round i, prior masks affect the linear term only and later masks sum away. The dᵢ fresh coefficients translate the entire transmitted message. At the final point u, requiring u₀ outside {0,1} makes the map from μA, μB, μC to the three terminals invertible. Thus first choose the three new μ to match the old endpoints. Then choose 68 coefficients to restore all the messages, with a unique inverse for the reverse change. The verifier derives M(u) from the terminal equation and checks all four readings through [the same wiring sumcheck](../../dreggference/scripts/p3_native_wire.rs).

## 2. Preserve WHIR and the bit opening together

Arrange the 131,072 committed words as 512 blocks of 256. The first two sets of four Poly192 suffix folds reduce one block to a single F value. A shift preserving that entire 512-element polynomial automatically preserves the third tree, last polynomial and their subsequent algebra, provided the earlier claims are preserved too.

**Low projection.** On each block the fold is a 3 × 256 matrix over K, obtained by unpacking the equality weights of the eight suffix challenges. The restriction to unused, non-mask X positions has rank three on every logical block. We can therefore correct each logical difference to preserve the second folded polynomial, initially holding S fixed. The previous layout's three fully occupied blocks prevented this step.

**High projection.** Work down each of the 256 columns independently. Form a K-valued matrix H on the 512 high indices. The rows are

- 192 binary coordinates of the high nine-variable equality vector at the actual wiring endpoint, including the share selector. These preserve the transpose used in the bit-ring tensor. For each fixed low index, multiplying an F element by its known low equality factor is binary-linear.
- Three K coordinates for each of the first two out-of-domain equality vectors, restricted to the same nine high variables. Use powers beginning at z₀^256 and z₁^16 respectively.
- One nine-coordinate novel-basis evaluation for each distinct high position among the first query set shifted right by four and the second query set unchanged. This uses Wⱼ(domain_point(i)) = domain_point(i shifted right by j) in the Cantor basis. Duplicated positions need only one constraint.

The measurement keeps H times the whole array, not merely one opening value. At the tested rates the 74 and 49 distinct queried high positions give 272 and 247 rows respectively. The first two trees return selected rows before folding, so evaluating their high positions for every low column fixes those rows. The [WHIR opening](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/boolean.rs#L560-L598) uses a deferred bit weight. In the first eight folds its high dependence is through binary coordinates of the high equality vector, the out-of-domain equality factors and the already listed query point selectors. Low-coordinate folding, at zero, one, infinity or the actual challenge, leaves this span unchanged. This is why the high restriction also fixes the earlier WHIR sumcheck messages. The argument is specific to one current reading, this layout and this suffix order. Adding a successor reading, bus, second opening or another layout requires rechecking it.

Each high correction may use all 256 S positions by adding the same shift to both halves, plus 64 *entirely free* X blocks. The test compares the restricted rank on these 320 directions with the unrestricted rank of H. Equal ranks give a K-linear right inverse on the image. Apply that same right inverse to every low column. It preserves the previous low projection because the two K-linear transformations act on different axes. All columns of H times the difference can now be zeroed. The gate masks and occupied logical data remain untouched.

## 3. Restore the wiring messages

At fixed gate endpoints and challenges the wiring check is linear over bits in Z. It sends one selector coefficient followed by 22 pairs, 45 F values in total. The last pair is determined by the preceding sum and the final reading of Z. Indeed, writing w₀,w₁ for the last folded coefficient pair, its two witness inputs y₀,y₁ satisfy

    w₀ y₀ + w₁ y₁ = preceding sum
    (1 + t)y₀ + t y₁ = Z(v).

The diagnostic checks the determinant t w₀ + (1 + t) w₁ is nonzero. The tensor already fixes Z(v). It remains to restore the first 43 elements, or 8,256 bits.

Choose D in the restricted high kernel. For the tested profiles the last free coordinate of the eliminated system sufficed. Take shifts D ⊗ E with E in K^256. In each 16-word group of E, keep the first four positions zero and force the entire first fold to zero. The first fold on the remaining twelve positions has rank three over K, leaving nine free per group. That gives 16 × 9 × 64 = 9,216 binary shift columns. These preserve H and every first folded coefficient. Compute the 43 wire responses to each column directly from the linear gate forms and the mask polynomial. Check a superposition of columns against the actual wire prover at the same challenges, including a zero endpoint. Then eliminate over GF(2). The resulting rank was 8,256 on every tape. Thus one more linear right inverse restores the wiring messages without touching earlier measurements. This correction can be reversed by swapping the witnesses.

### What about unqueried Merkle leaves?

A raw Merkle commitment can reveal data through guesses even when the opened algebra is masked. The extra diagnostic checks a useful entropy condition. Evaluate D over the high-coordinate Cantor domain, 65,536 points for rate 5 and 524,288 for rate 8. In all seven trials the roots were exactly the conditioned high positions. The other evaluations were nonzero and pairwise distinct.

At a conditioned high position the stronger high measurement already fixes all its low readings. At an unconditioned high position, allow a general E preserving the second fold, then use the preceding wire correction. For the base tree the first four corresponding low positions per group remain available. Varying them while restoring the first fold through the other twelve positions leaves 4 × 64 = 256 free bits in that row, even after restoring the wire. For the second tree each of the 16 first-fold outputs can vary over F, subject to the one F-valued second fold. The wire correction leaves these outputs unchanged. The third tree is already fixed. These arguments concern a hidden row taken individually before observing hashes. They do not establish that every hidden row is simultaneously uniform after disclosing hashes.

## Check before releasing a packet

The native test is a library called by every S03 proof in
[the crate](../../dreggference/crates/dreggference-p3/build.rs). It replays the proposed public transcript, checks the low and high
projection ranks, the endpoint determinant, the 8,256-bit wiring rank and
the unused high-point condition. A refusal returns an error before proof
bytes leave WASM. It does not retry automatically.

On the recorded rate-5 Chrome payment and withdrawal, the option increased
proving time from roughly 1.23 seconds to 18.53 and 18.61 seconds. Both
checked packets settled through the all-Lean verifier. Native replay of two
public packets took 0.79 and 0.70 seconds and matched the independent Python
challenge tape. Deliberately degenerate gate, high and low challenges were
refused. The check was opt-in when these timings were taken.

A successful sufficient rank screen has the conditioning described above.
It does not supply a Fiat–Shamir simulator or a joint privacy proof. A
failed screen need not mean that a real disclosure exists.

## Remaining obligations

The translated witness generally changes the Merkle roots, hence real Fiat–Shamir draws. Externally fixed coins are not the conditional distribution obtained by fixing the output of a hash on the witness. The test does not prove a simulator for the hash transcript, a bound on bad tapes or an adaptive or quantum random-oracle reduction. It also omits the cost of fresh entropy, seed compromise and rollback, side channels, memory clearing, user metadata and availability. An entropy statement about individual unobserved leaves is only an ingredient in a random-oracle proof. The rate-8 masked wallet should remain a local experiment. These probes are not enforced at acceptance and a failed sufficient screen alone would not prove an actual disclosure.

## Reproduce

Use the same warm Poly64/Poly192 release library as the [direct prover](../../dreggference/scripts/p3_native.rs), the compiler's second plan and its public proof directory. Each fixture contains only `program.bin`, `public.bin` and `proof.bin` as inputs to this diagnostic. The folded variant uses the same opening challenges and a separate program tag. Its extra advice is derived from the already public quantities. The test ignores that advice and the Merkle path bytes. Validate the complete proof independently.

```sh
export DSIG_THREADS=2 RUSTUP_TOOLCHAIN=nightly
deps="$P3_TARGET/release/deps"
d=/tmp/dww-direct-v2
out=$(mktemp -d)
python3 -B dreggference/scripts/p3_native_hiding.py --kernel "$out/rank" \
  --rlib "$deps"/libp3_binary_field-*.rlib --plan "$d/plan.bin" \
  "$d"/{transfer,partial,withdraw}
for rate in 5 8; do
  python3 -B dreggference/scripts/p3_native_hiding.py --kernel "$out/rank" \
    --plan "$d/plan.bin" --folded --rate "$rate" \
    "$d/export$rate"/{transfer,withdraw}
done
```
