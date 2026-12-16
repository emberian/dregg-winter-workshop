# A fresh buyer on Bonsai 2.5 27B

**Keep the local packed GGUF path available.** A buyer with no authenticated verifier can generate exact private masks while streaming the public weights once. This shifts work out of interactive time. It still costs a full model product on the buyer for every masked row, so the appropriate control uses the same fast scan locally.

## Buyer-only comparison

On persvati, 16 December 2026, cores 0–5, 17 GiB cap, one trial per arm. The [buyer-local harness](epoch27-bootstrap.rs) uses the same [measurement driver](../../scripts/epoch27/driver.rs), checkpoint and five-token fixture as [the epoch experiment](epoch27.md). The two masked-inference roles run in one process. No supplier, TEE, network, settlement or public proof was used. Cleartext reaches the buyer helper over a private pipe. Only the function taking masked q and public W represents delegated work.

The client samples fresh local randomness for each of 256 matrices and nine positions. It expands r and computes rW mod 2³¹−1, retaining only a 32-byte seed and the correction. For every projection it removes that packet from a single-use queue, regenerates r, asks for y = (x+r)W, checks four private Freivalds equations on the masked pair before unmasking, and aborts the process on any error. The actual maximum of 511 times the column L1 norm was bounded by half the modulus across all matrices. The endpoint is the same 10-bit activation / ColMaxNorm7 arithmetic.

The corrections and seeds take 140,451,840 B, the paired probes 96,993,280 B. Together they take 237,445,120 B excluding weights, vector headers, scratch and local model state. Online traffic would be 218,234,880 B for 2,304 rows across the matrices. Every one of 1,280 calls passed the packed-GGUF projection audit in each helper and all three runs produced transcript `71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691`. The masks were depleted. The paid application would additionally need an isolated worker, protected key storage and a rollback-resistant allocation record.

| Arm | Setup in helper | Raw generation | Audit inside generation | Net generation | Process wall including load |
|---|---:|---:|---:|---:|---:|
| Node local packed GGUF | — | 10.926 s | — | 10.926 s | 13.30 s |
| Buyer-local masks | 37.867 s | 15.903 s | 9.269 s | 6.634 s | 56.56 s |
| Same scan locally, clear inputs | 28.101 s | 22.657 s | 14.021 s | 8.636 s | 54.83 s |

The masked helper spent 18.639 s loading and repacking W, 16.209 s deriving private probes and 3.019 s computing the nine corrections per matrix. Its live masked scans took 3.119 s. Fresh enrollment is already slower than simply completing the request. These runs compare the resident dev-profile node against release-helper arithmetic under shared load. The same-scan control spent 14.021 s on identical audit work that took 9.269 s during the buyer-local mask run. The setup for identical weight layout varied from 18.639 to 28.101 s. These differences rule out attributing the lower live latency to masking. For a cold buyer, even the nine corrections alone add work to the same nine scans.

## A smaller BSGS verifier

The paid service pins a [429,183,456-byte 2B checkpoint and 97 projections](../../dreggference/crates/dreggference-node/src/paid_service.rs). It cannot admit these 27B results. In the prototype a new buyer first authenticates a 6,232,818,944-byte GGUF against an independently retained SHA-256 and checks the 256-entry index, ordered projection names and dimensions. A hash learned only from the worker cannot establish model identity. Pin the semantics of scales, rotations, recurrent state and the local head too. The measured 860.18 s public compilation and 145.68 s private verifier setup were distinct stages. A service operator retaining public tables does not automatically save an unaffiliated buyer that work.

The current 3,172,786,688-byte serialized verifier set has exactly these parts at 58 bits per residue.

| Component | Bytes | Scope |
|---|---:|---|
| Output mask A_pub | 1,809,317,888 | Public, authenticate each layer before use |
| ρ | 84,811,776 | Buyer-private |
| U = Wρ | 47,038,464 | Buyer-private |
| Row-zero adjoint c₀ | 1,231,552,512 | Buyer-private |
| Headers and integrity fields | 66,048 | Keep bound to the complete records |

Public model/compiler tables and output masks are distributable. The two key uploads are worker-facing. The key-dependent banks are job-specific. Never give the worker a sketch, a verifier MAC key, seeds, private tags, cached phases or the raw benchmark `layer-i` files. Those files combine multiple scopes. [DRGSKT04](../../dreggference/crates/dreggference-node/src/dsketch.rs) can append and seek BSGS records with a buyer-local MAC, CRS and model bindings. It authenticates prior buyer work. It cannot certify a maliciously prepared sketch merely by wrapping it locally. Require exact plan coverage beyond the optional partial manifest membership check.

A follow-up client can retain private records on enrolled storage, read one authenticated record per matrix, use [the existing transform](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_check.rs) to replace c₀ with 393,216 B of per-key tags across all matrices, and consume A_pub after the first checked result yields the needed phases. Keep only the four remaining live positions after five-row prefill. Their input and phase products occupy 193,986,560 B. Add 145,489,920 B for unpacked ρ and U and the tags above to get **339,869,696 B** of live arithmetic state, versus 6,605,111,296 B of full arrays. These are proposed resident byte counts, excluding temporary buffers, descriptors, OS caches, model state and the local readout. This needs an owning reduced verifier because the current client borrows the entire immutable record. Preserve the session-wide ledger, verify every row before phase use, retire every derived table on rejection and forbid fallback to an unstaged slot. The alternate slot-63 control remains separate. A new key still needs c₀ from protected storage. Test the reduced client against all 1,280 calls plus cross-key, reordered and retired-record negatives.

## Repeat the comparison

Use the build flags of [scripts/epoch27/build](../../scripts/epoch27/build), compiling `docs/notes/epoch27-bootstrap.rs` as a standalone Rust 2021 executable with the same release dark_pouw and bonsai_model libraries. In a private directory generate `index` using the pinned file and driver. For each invocation below on persvati use `SWARM_MEM_MAX=17G RAYON_NUM_THREADS=6 swarm-build taskset -c 0-5 /usr/bin/time -v`. The last two runs additionally set `AUDIT=1`. Compare all three transcript digests, ensure the reader and writer terminate successfully, and require 1,280 audited calls in each helper run.

```sh
"$driver" "$model" france 5
"$driver" "$model" france 5 "$bootstrap"
"$driver" "$model" france 5 "$bootstrap" --local-control
```
