# A Keccak-only payment on Osaka

*15 December 2026 · Follow-up to the [settlement report](../foundations/ethereum-settlement-critique.md)*

I would keep independent exit and a small common set of hashes. The best experiment so far combines ordinary Keccak-256 with a fixed address scheme for all 43 private hashes. A compiler can put the public arithmetic in deployed bytecode. This removes the interpreter from the experiment and substantially reduces the cost of locating the Keccak states. The cost of *proving the other checks* still dominates the decision.

## What actually settled

The [unchanged browser and vault](joined-row.md) settled a transfer for 101,589,007 gas and an independent recipient withdrawal for 101,649,933 gas on local Osaka Anvil. With 76,021 gas to publish the intervening root that is 203,314,961 gas. The $5 ceiling here means 4,711,373 gas at the report's fixed 0.758122594 gwei and $1,399.855 per ETH. This is a scenario, not a fresh market quote.

At Ember's $56/SOL, the [local native SOL run](solana-terminal.md) prices the 54-packet Everyday80 transfer at $0.01512 in base fees plus $0.08306 in durable reserve. The largest refundable stage requires $37.70614 up front. Through the independent recipient exit, base fees total $0.03024 and durable reserve $0.16612. The peak is unchanged when the stage closes before the next spend. These estimates omit priority bids.

The EVM replay alone cost 101,471,079. The first five pages including prefix work account for **58,160,824**, followed by 34,404,312 for the bank, lanes, scalar, seeds, basis and projection, then 8,905,943 for the opening. Subtracting an estimated cost of 7,719 products from the entire first eight stages misattributes the last three stages to dispatch. The five linked programs are **106,615 bytes**. A string of continuations, duplicate inputs, the opening and ABI framing account for much of the 385,284 bytes transported. The sum of receipt floors does not get added a second time to execution.

## One-block hashes on both hosts

Ethereum's KECCAK256 and Solana's sol_keccak256 hash byte strings. The [Solana host oracle](../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs) implements the same padding. Neither interface exposes the arbitrary 200-byte state, selected round constants, or a six-round transition. The EVM can hash public notes, nodes and transcript bytes cheaply. A verifier cannot hand these hosts a hidden preimage while preserving the privacy of that preimage. Inside the proof the cost includes the relation that links the private state to the public digest.

The [current spend](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs) inherited the [key, guardian and nullifier derivations](../../dreggference/crates/dreggference-wire/src/pool5.rs) from shared custody. Per input those are three private 12-round calls. There are two independently owned inputs. Replacing six such calls by two per spend would change the authorization relation. A recipient needs a usable public owner identifier and recovery policy. The nullifier depends on the note commitment, absolute index, key and pool scope.

The test changes all six to domain-separated Keccak-256 while preserving the three distinct functions and their dependencies. Five 143-byte notes become five one-block notes. The 32 path hashes stay one block each. Total work changes from 42 full and six half permutations to **43 full permutations**, or 1,080 to 1,032 rounds. This small round saving has a larger structural benefit. Every input state starts with zero capacity and every port uses exactly the same four segments.

| Field | EVM candidate | Native Solana candidate |
|---|---|---|
| Domain | DRGEV6K | DRGSL6K |
| Asset and amount | 4 zero bytes, 20-byte token, big-endian u128 | 32-byte asset, little-endian u64 |
| Common tail | owner 32, app tag 32, salt 24 | owner 32, app tag 32, salt 24 |
| Total | 135 bytes | 135 bytes |

The EVM domain allows only a canonical 160-bit asset or native zero. Omitting the four zeros gives a 131-byte variant. The 135-byte pair aligns every later field and exercises the single-byte 0x81 padding case. The native Solana amount is a proposed width for this framing. A joint circuit would need to pin the host and range checks. This keeps the destination's full 32-byte binding separate from asset encoding.

I ran the [uniform reference](../../dreggference/scripts/row_uniform.py) on two small 75 + 25 → 70 + 29 + 1 examples. Each has two different owners and two paths into one depth-16 quaternary tree. The EVM opcode and compiled Rust Solana host hash agreed on all 130 vectors, including setup and maximum amounts. A dense Keccak round implementation matched every digest and all 256 six-round transitions per example. This tests the hash schedule and addresses. It does not exercise a Solana syscall on-chain, regenerate the word circuit, emulate the passkey provider, or authorize an exit.

## Make the address polynomial small

The existing [Quarter prover](../../dsig-v2/crates/dsig-slab/src/keccak_in_place.rs) already groups all ports in a shared six-round GKR and combines eight boundary claims. Both 180 old segments and 172 proposed segments pad to 256. Switching to a loop alone gives no reason to expect 320 products. The better change is to move the states.

Use the same 19 host bit-address coordinates. Each port gets four rows of 32 words. In each row the first 25 words hold the state after another six rounds. Put the 17 initial rate words into the gaps in rows 0, 1 and 2, seven, seven and three respectively. Capacity contributes the constant zero. This uses 43 × 117 = 5,031 distinct words of the logical 8,192-word host. Unused addresses still need the word circuit, masking and a checked allocation.

For port p, lane l and state s from 1 to 4, the address is 128p + 32(s−1) + l. For initial l below 17, use 128p + 32⌊l/7⌋ + 25 + (l mod 7). On logical ports 43 to 63, read physical ports 11 to 31 respectively. These copies satisfy every round including iota and remove the need for a separate public evaluation of six-round images of zero. They introduce no independently supplied state.

This turns a sum over dozens of irregular addresses into one bounded equality on port coordinates, one on lanes, one equality on bits, and a short sum over three groups of input lanes. The mirror term checks equality of the low five port bits on 11 through 31 with logical high bit one and physical high bit zero. The 206-product stand-alone expression agreed with explicit enumeration of 12,800 lane terms twice, including the first mirrored port. With earlier subexpressions shared it adds 176 products.

**What still has to change together.** The prover, pointer sumcheck, descriptor, word constraints, Fiat–Shamir domains and key, recursive reader, wire encoders and host verifiers must agree on the same layout. Existing notes require their original owner and nullifier derivations. A new pool or a separately proved migration must define how old notes exit. A relay cannot choose which nullifier function applies. No active protocol or accepted key changed in this test.

## What the compiled arithmetic costs

The [Lean emitter](../../dreggference/lean/Dreggference/Evm/RowBinary.lean) specializes the register addresses and operation of each live instruction at deployment. EvmDsl checks the stack, internal calls and bytecode size. The page theorem connects successful compilation to Jaune execution. It proves compiler refinement only. The [driver](../../dreggference/scripts/row_binary.py) synchronously calls immutable arithmetic pages in a single transaction. The only calldata is a prepared 371-word input tape. No program bytes go through the user transaction.

The kernel works over GF(2³²) with modulus x³²+x⁷+x³+x²+1, then t²=t+x²⁵ and v²=v+x²⁵t. The two trace-one checks support these quadratic extensions. A field element occupies four bit planes in one EVM word. Integer MULMOD at radix 256 computes the unreduced parity lanes in each base product. With both inputs all ones, reduction gives maximum integer coefficient 128, too small to carry into the next byte. Masking at subsequent multiplication and output boundaries leaves XORs cheap. Three quadratic products and two final constant products take 14 MULMODs.

| Local Osaka control | Original addresses | Uniform addresses |
|---|---:|---:|
| Live GF128 products | 7,719 | 5,813 |
| Live XORs | 12,580 | 8,078 |
| Word map gas | 1,814,812 | 1,814,812 |
| Keccak map gas | 1,654,134 | 1,654,134 |
| Pointer map gas | 1,621,098 | 138,051 |
| Layout map gas | 149,286 | 148,992 |
| Bank and residual gas | 654,531 | 653,817 |
| All page calls | 5,893,861 | 4,409,806 |
| **Whole arithmetic receipt, first tape** | **6,097,997** | **4,613,802** |
| Second tape | 6,097,949 | 4,613,754 |
| Input bytes | 11,872 | 11,872 |
| Deployed pages | 20 | 15 |
| Total runtime bytes across pages | 406,267 | 287,669 |
| Largest page | 24,086 | 23,994 |
| One-time deployment gas including router | 89,107,046 | 63,175,014 |

Group costs include each subcall and charge shared expressions on first use. The call totals exclude transaction framing and driver overhead. The first uniform receipt costs **$4.90 just for arithmetic**. That leaves only 97,571 gas before the $5 ceiling, less than the measured 118,132 gas difference between full transfer and replay. Pricing the whole revised payment will need a working end-to-end prover and verifier.

A reference evaluation in Python checked the residual before the send dot and all 578 coefficients for two random input tapes per variant. The common control specializes the original operation graph to this new field. The second changes just the pointer polynomial. Its old word equations are placeholders for the work of a future matching word circuit. The sample values do not form a valid proof. The two runs measure the effect of a specific cut at fixed arithmetic cost.

The missing work includes transcript and statement derivation, the final 571-term dot, hidden equations, bank and lane binding, scalar and basis contraction, projection, authentication, quotient, proof transport, delivery and vault effects. The calldata and input preparation would also change. Adding old receipts to this one would double-count overhead and mix incompatible fields.

## What Everyday64 would buy

The [workshop accounting](../../dsig-v2/crates/dsig-binfield/src/accounting.rs) defines Everyday80 with 80 QROM bits at 2⁴⁰ queries and 104 classical bits at 2⁶⁴. The [row experiment](../foundations/row-argument.md) has a separate conditional bound with 42 draws and 18 grinding bits. The two should not be silently identified.

Consider just a single 1/|E| event in the QROM envelope. Ignoring all other errors and finite-round overhead leaves about b − 2 log₂ T − log₂ 320 − 0.023 bits for a b-bit field. GF(2¹²⁸) gives 39.65 bits in that screen at T = 2⁴⁰. Even a hypothetical Everyday64 at T = 2³² gives 55.65. The latter would need at least 137 bits for this term alone. This calculation describes the guarantee available from this bound. It does not estimate an attack cost. Grinding after Y does not amplify every earlier algebraic challenge.

A deliberately lower target may reduce query bytes. It cannot reduce the 5,813 products in the measured graph. I would retain Everyday80 as the demo target and keep the stronger controls. Treat GF128 as a useful lower-cost experiment until a composition argument establishes a profile. A field compatible with recursion remains a separate requirement. The proof lane currently needs GF320 for Qrom148.

## What survives from the compression proposal

### Transcript

I replayed the bank graph on the Everyday80 transfer, a withdrawal and the Standard128 control. All 578 coefficients and the residual matched on every trace. I also checked all 2,890 index and weight expansions per trace and compared the fixed port words to the descriptor. These are deterministic once the statement, schedule and upstream checks are fixed. The existing frame binds those choices. Removing it requires a new transcript and new proofs.

A conservative model replaces the 5,748 static port words with a 32-byte fixed digest. It retains each absorb and squeeze boundary, keeps the point, values, count and lanes, and omits only the derived indexed terms from the bank hash. The digest choice needs its own binding analysis. The 264 prefix pairs contain 235 payload frames with 70,888 bytes in total. Buffering across a challenge on which the next prover message depends would change the protocol.

| Input | Prefix | Bank | Tree | Suffix | Current | Modeled prefix + bank | Modeled total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Transfer | 1,704 | 2,096 | 1,222 | 300 | 5,322 | 1,028 + 56 | 2,606 |
| Withdrawal | 1,704 | 2,096 | 1,214 | 300 | 5,314 | 1,028 + 56 | 2,598 |
| Standard control | 1,704 | 2,096 | 1,622 | 304 | 5,726 | 1,028 + 56 | 3,010 |

These counts matter especially to an outer proof which must prove the hashes. They do not predict a proportional reduction in gas for native KECCAK256.

### Capacity and opening

* A 32 × 144 matrix holds 4,608 base words. Even granting just the proposed 3,900 checkpoint words, the same 578 masks cost 1,156 more at GF128, bringing the total to 5,056 before other witness data and pads. The 43-port test uses 5,031 words for the states and rate inputs alone. A smaller architecture needs a different hiding and commitment layout.
* Using the transfer's actual 42 leaves and 486 siblings, even 216-byte leaves and 32-byte siblings need 24,624 bytes. A GF128 projection of 144 coefficients and the current style of quotient and weights raise that to 28,896 bytes. The 571 sends would raise it to 38,032 before other fields. For 56 leaves and 644 siblings at 48 bytes, the comparable GF256 figures are 50,880 and 69,152. A new tree can change these numbers. Slots, degree, domain, sibling distribution, query schedule and proof framing have to be quoted together.
* A 32 × 384 batch projection represents at most 98,304 bytes of base words before reserving pads. It accommodates 2,457 packed GF320 elements or 1,536 [aligned slots](../../dsig-v2/crates/dsig-slab/src/binext_mul.rs). The suggested 67,000 products exceed 65,536 rows even with a single gate per row. Three GF320 cells per gate would occupy 8,040,000 bytes. Virtual oracles or another reduction could bridge this gap. The proposal needs to exhibit that reduction and price it.
* Substituting the real sibling counts into the suggested two-tree certificate and using the [current hint rule](../../dreggference/scripts/row_quotient.py) gives 114,000 and 129,888 bytes. This leaves the challenge-dependent helper commitment, its authentication, additional claims and framing to specify. A Merkle root for a static wiring list provides sampled entries. The efficient decider in [Holography Accumulation](https://eprint.iacr.org/2026/538) uses homomorphic commitments to matrix polynomials. A replacement must explain how it verifies the matrix evaluation. An ordinary additive log derivative also loses even multiplicities in characteristic two, so the wiring argument needs a compatible permutation or lookup check.

### Vault effects and recipient delivery

I preauthorized exact ordered lists in a local harness to isolate effects on the real Lean vault. These are synthetic private transfers with zero public outflow. Each row carries seven ABI words plus deterministic high-entropy delivery bytes bound by a memo digest. There is no batch proof, certificate admission, KEM, or reserve transfer in these costs. A frame can require the entire group to be fresh or allow independent stale rows to be skipped. Each successful frame publishes one root.

| Transfers | Bytes of delivery each | Calldata across calls | Gas |
|---:|---:|---:|---:|
| 1 | 1,280 | 1,668 | 275,341 |
| 2 | 1,280 | 3,172 | 388,701 |
| 4 | 1,280 | 6,180 | 615,543 |
| 8 | 1,280 | 12,196 | 1,004,031 |
| 16 | 1,280 | 24,228 | 1,783,888 |
| 32 | 1,280 | 48,292 | 3,290,478 |
| 64 | 1,280 | 96,584 | 6,416,760 |
| 64 | 3,840 | 260,424 | 10,418,550 |

At 64, two 32-row frames cost 3,290,478 and 3,126,282 gas. With a conflicting final row, the atomic frame reverted without changing the root, cursor or first burn. Independent mode applied exactly the first 31 rows, left the other nullifier fresh and refused a full replay. A real adapter must authenticate group membership, ordering, scope, delivery and selected rows. Mutually dependent legs must be bound and executed together. Change may use the sender's recovery key. A distinct relay needs a delivery or invoice agreement of its own. A sender's private PRF alone gives the relay no recovery credential.

Publication, long-term retrieval and decryption are three different requirements. A memo hash cannot reconstruct a lost opening. A root alone cannot reconstruct the append stream. Keep public burns, commitment order and permissionless exit. Test a cold wallet with only its retained secret and the promised public data source.

### Other experiments

The sparse arithmetic identity for chi holds over all 32,768 five-digit Boolean input triples. My four-digit implementation matched ordinary Keccak for 312 rounds including an empty-message known answer. The four tables have 1,296, 1,024, 625 and 256 entries for column parity and rotate, theta and split rotation, chi, and iota. The schedule uses 279,552 lookups, or 112 requests per eight-bit slice. Requests are not necessarily columns. No one has supplied the claimed 115-column constraint, lookup and masking layout here.

At 4,096 rows × 115 columns × four bytes and blowup 16, the unmasked LDE alone occupies 28.75 MiB, or 57.5 MiB at twice the degree domain. With the earlier SEAL-style query screen and 22 grind bits this gives 54.67 bits at 17 queries. Matching 105.67 query bits in that screen takes 44 queries. A log blowup of ten restores 17 queries at the cost of 3,680 MiB for the same masked LDE. These are materialization and query models. Streaming could change memory use.

The Fp61 alternative stays outside the proposed payment architecture. The measured 3,136,076 gas is an n16 Johnson128 hiding **opening**. It does not include payment constraints or a tree transition. Its proposed rolling queue cannot authenticate the first 16 items at a tip of 17. A local FIFO experiment with immutable completed chunks and permissionless partial sealing processed 16, 1 and 15 in sequence despite later arrivals. Even a working queue still needs to bind the actual deposit asset and amount, prove the ordered append and old and new roots, and make an independent exit available. I would not make a separate hash or queue a prerequisite for the binary route.

## The next experiment I would fund

Make the repeated word constraints regular enough that the verifier can evaluate their public weights as cheaply as the new port map. Start with the 32 repeated path steps. Factor the depth, quaternary position, lane and bit axes. Check every resulting polynomial against literal enumeration and the actual word compiler. Then regenerate the complete relation, with its new descriptors, for a separate test pool. Charge each transaction through the recipient's withdrawal, including delivery and recovery, before quoting a price. Changing the arithmetic profile again can wait for that result.

## Reproduce the controls

From the repository root with warm Lean artifacts, Foundry, Rust and Python. The final command accepts any matching browser export directories from the [joined run](joined-row.md). Omitting the arguments runs the fixture-independent checks.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
python3 -B dreggference/scripts/row_binary.py
python3 -B dreggference/scripts/row_binary.py --uniform
python3 -B dreggference/scripts/row_uniform.py
python3 -B dreggference/scripts/row_effects.py
scripts/solana-terminal-costs --usd 56
python3 -B dreggference/scripts/row_proposal.py /tmp/dww-row-{transfer,withdraw,standard}
```

All transaction tests launch fresh loopback Osaka Anvil nodes. The hash control invokes only the standalone Rust host module. No public network, asset transfer or rollout is required.
