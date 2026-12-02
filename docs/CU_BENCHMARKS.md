# Solana SBF compute-unit benchmarks

The 7,776-byte R1 fixture completes in **22 verification transactions and 15,283,114 CU**. The authenticated rank-128 PTQ1 dispute costs **299,821 CU** in one transaction. Both measurements include program account validation and the transaction's compute-budget instructions.

## Before and after

| Operation | Before CU | After CU | Change | Transactions |
|---|---:|---:|---:|---:|
| R1 verification, total | 23,154,369 | 15,283,114 | -34.0% | 34 → 22 |
| R1 verification, largest step | 915,031 | 970,564 | +6.1% | 1 → 1 |
| Winning tile, registered r = 16 | 1,080,651 | 893,363 | -17.3% | 1 → 1 |
| Inadmissible PTQ1 block, r = 128 | 1,137,270 | 299,821 | -73.6% | 1 → 1 |

The complete eager fixture uses **36 transactions**, down from **48**. Both counts include prompt, response, buffer creation, nine appends, settlement and close. The 12 saved transactions all come from verification. The largest measured verifier step has 429,436 CU of headroom under the 1.4M test limit. The rank-128 result covers the authenticated Kronecker rank failure in the shipped fixture. Other minors and full-rank openings take different paths.

## R1 verifier phases

| Phase | Before steps | Before CU per step | After steps | After CU per step | After total CU |
|---|---:|---:|---:|---:|---:|
| InitLane | 2 | 350,054–353,146 | 2 | 276,701–664,335 | 941,036 |
| InitAndJl | 1 | 359,635 | 1 | 329,365 | 329,365 |
| JlBeta | 3 | 371,614–612,297 | 3 | 302,892–522,473 | 1,133,649 |
| JlCombine | 18 | 439,289–915,031 | 9 | 622,594–970,564 | 8,296,743 |
| FinalInit | 1 | 716,379 | 1 | 440,590 | 440,590 |
| FinalUnpack | 1 | 470,885 | 1 | 430,154 | 430,154 |
| FinalCols | 8 | 640,279–892,749 | 5 | 475,953–863,318 | 3,711,577 |

Step zero pays for the canonical TurboSHAKE digest and a 32-byte SHA-256 tag on the frozen upload. A resume authenticates the payload, recorded digest and accepted statement root using the SHA-256 syscall. Older checkpoints without the trailer retain the original digest check. JL combines one block per transaction. Final columns run in groups of 2, 2, 2, 1 and 1 so the inverse CRTs have a separate final step.

The field implementation reduces a 128-bit product using native-word arithmetic. The CRT reuses butterfly code for the two transform sizes, and the sparse multiplier avoids a full transform for short challenges. JL uses tables for signed row pairs and reads sponge output in words. A specialized first Keccak round increased the measured total in a separate trial, so the round permutation remains unchanged. The PTQ1 path hashes the full opening before reading the coefficients needed for a rank check, then stops elimination once a rank decision is available.

## Other instruction costs

| Instruction or workflow | Measured CU | Measurement |
|---|---:|---|
| Initialize protocol | 22,442–29,942 | Across the 16 SDK tests |
| First operator bond | 32,415–47,415 | Token-2022 vault creation and deposit |
| Register model | 8,066 | One model |
| Advance operator epoch | 15,856 | One operator |
| Request unbond | 34,504 | One operator |
| Withdraw unbond | 19,157 | Token-2022 |
| Submit prompt | 43,227 | SPL escrow and committee selection |
| Post response | 25,436 | One responder bond |
| Settle USDC | 35,603 | 70/15/15 and creator royalty |
| Settle DREGG | 42,436 | Auto-compound and treasury exemption |
| Settle eager job | 35,637 | After proof verification |
| Initialize proof buffer | 12,566 | 7,776-byte R1 fixture |
| Append proof chunk | 1,942 | First 960-byte append |
| Complete proof upload | 30,044 | One init and nine appends |
| Close proof and checkpoint | 18,714 | Both temporary accounts |
| Open erasure challenge | 4,133 | Assigned committee member |
| Submit attested receipt | 303,033 | 1,072 bytes, direct strict Ed25519 in LiteSVM |
| Slash after erasure timeout | 25,253 | 50/50 Token-2022 payouts |
| Submit attested receipt via native precompile | 199,788 | Separate loopback validator, 726-byte signed transaction |

The full local job workflow measured 206,338 CU for native receipt verification in a separate run with different accounts. [Localnet workflow measurements](LOCALNET_E2E.md)

The original 688-byte core cost 110,658 CU. The current 1,072-byte receipt adds the prior commitments, three committee keys and three strict signatures. Direct verification and native precompile verification produced byte-identical job accounts in the local comparison.

## Reproduce

Baseline source was `28c1273`. Optimized source was `0cbb81f`. The 50,492-byte, n0 = 900 R2 fixture passed on the host. The R2 lane state exceeds the 256 KiB SBF heap. R1 is the on-chain verifier profile in this table. Both builds used `cargo-build-sbf 4.0.0`, platform-tools v1.53 and Rust 1.89.0. Both program builds emitted zero stack-frame warnings. The optimized program is 540,816 bytes, SHA-256 `3e5d70cb8b6ecc2bfd49da33d9dd0978fd0f3db2d55dbce9c3162d61e2168615`. The eager transactions request a 256 KiB heap and use work budget 2. LiteSVM 0.18.3 executes the compiled SBF with the SPL Token and Token-2022 programs. Fresh signer addresses change the canonical PDA bump search cost across runs.

```sh
cargo-build-sbf --manifest-path crates/dreggference-program/Cargo.toml
cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture --test-threads=1
```

The native precompile measurement used a private loopback Agave 4.0.2 validator initialized with the challenged job, its fully uploaded buffer and the submitter from the direct receipt test. It executed the SDK's batch Ed25519 instruction followed by receipt submission. All other figures in the after column come from the SDK LiteSVM run. See the [independent security review](INDEPENDENT_SECURITY_REVIEW.md) for the meaning of an accepted proof and the remaining settlement assumptions.
