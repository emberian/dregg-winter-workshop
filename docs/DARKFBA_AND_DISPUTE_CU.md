# Dark FBA clearing and PTQ1_0 column disputes

A 256-order batch produced by the three-custodian Ext5 coordinator cleared at tick 31 for 1,045 lots and 26,835 tick-lots of surplus. Opening the frozen book and verifying its clearing took **30,322 CU in one 1,014-byte signed transaction** (`31,091 CU` on the `$DREGG`-bonded `142 B` `opcode 5` path). For Bonsai layer 0, a challenger proved a single-trit error in a signed 4 × 34,816 output matrix for **133,576 CU** using a previously authenticated column.

## SBF measurements

The tests load both compiled ELFs in LiteSVM via `solders==0.29.0`, submit signed legacy transactions, enforce the 1,232-byte packet limit and read the transaction metadata. Builds use `cargo-build-sbf 4.0.0`, platform-tools v1.53, Rust 1.89.0 and the two crate-local lockfiles.

| Operation | CU | Signed bytes | Data already on-chain |
|---|---:|---:|---|
| **Shielded `FBA2` (`Everyday80` `N_c=7`, `N=64`, unbonded `op7`, `0 B` plaintext orders)** | **98,786** | **443** | Frozen `133 B` `FBA2` + `1,832 B` `FBVK` |
| **Shielded `FBA2` (`Everyday80` `N_c=7`, `N=256` & `N=1,024`, unbonded `op7`, `0 B` plaintext)** | **103,605** | **443** | Frozen `133 B` `FBA2` + `1,832 B` `FBVK` |
| **Shielded `FBA2` (`Standard128` `N_c=11`, `N=256`, unbonded `op7`, `0 B` plaintext)** | **103,605** | **443** | Frozen `133 B` `FBA2` + `1,832 B` `FBVK` |
| **Shielded bonded `FBA2` (`Everyday80` `N_c=7`, `N=64..1,024`, `op7` + `OperatorBond` + `Registry`)** | **99,452–104,559** | **543** | Frozen `198 B` bonded `FBA2` + `FBVK` + `DRGFBA02` |
| **Shielded bonded `FBA2` (`Standard128` `N_c=11`, `N=256`, `op7` + `OperatorBond` + `Registry`)** | **104,379** | **543** | Frozen `198 B` bonded `FBA2` + `FBVK` + `DRGFBA02` |
| **Bonded `DRGFBA02` settle (`op40`, `Everyday80` `N_c=7` / `Standard128` `N_c=11`)** | **41,935–53,935 / 69,806** | **764 / 1,028** | Settled `FBA2` + `DRGFBA02` (`938 B`) + `N_c` bonds |
| Legacy Ext5, 256 orders, complete plaintext book inline (`opcode 2`, unbonded `77 B`) | 30,322 | 1,014 | Frozen 77-byte batch account |
| Legacy Ext5, 256 orders, pinned `$DREGG` operator + registry check (`opcode 5`, bonded `142 B`) | 31,091 | 1,142 | Frozen 142-byte bonded batch + `OperatorBond` + `OperatorRegistry` |
| Same batch, explicit fills inline (`opcode 1`) | 24,359 | 755 | Frozen batch and opened book |
| Same batch, explicit fills staged (`opcode 1`) | 24,359 | 242 | Frozen batch, opened book and fills |
| 2,000 orders, 32,767,500 lots, fills staged (`opcode 1`) | 167,429 | 242 | Frozen batch, opened book and fills |
| Honest Bonsai cell | 133,573 | 277 | Signed claim, column cache and cell witness |
| Forged Bonsai cell | 133,576 | 277 | Signed claim, column cache and cell witness |

Each 256-order settlement paid 5,000 lamports in this VM. The figures cover the clearing transaction. Registration, account rent, any prior uploads and production priority fees have separate costs.

## Auction statement

Freeze a batch by signing with its new program-owned account. Its commitment is SHA-256 over the ASCII domain `dreggference/fba/book/v1`, the batch address, the order count as little-endian u16, a secret 32-byte salt and the ordered records. Use a fresh unpredictable salt for a live book. Each three-byte record is the coordinator's packed order in little endian, with quantity in bits 0–15, tick in bits 16–21 and buy in bit 22. Bit 23 is zero. The zero-quantity padding record is three zero bytes.

For a candidate payment tick, the program enforces filled bids' and asks' limits and equal total buy and sell fills. It scans 64 ticks for maximum executable volume and the first tick where cumulative asks cover strictly better bids. A nonempty batch pays that crossing tick. An empty batch uses payment sentinel 64.

At the dual, every strictly profitable order fills to capacity and every strictly unprofitable order fills zero. Marginal lots fill in frozen slot order on each side. With balance, these conditions make the realized surplus equal to the dual upper bound `Σ quantity × max(0, limit − dual)` for buys plus `Σ quantity × max(0, dual − limit)` for sells. This proves surplus optimality under the single-good box constraints. Clearing also checks the batch's maximum executable volume.

The SHA-256 commitment seals the book until the opening is published. This settlement format discloses the orders, dual and allocation. The party freezing the book must authenticate the admission list. The native commitment and certificate use the coordinator's Solana wire format. The separate private Poseidon2 admission-log proof has its own verifier.

| Opcode | Accounts | Bytes after opcode, in order |
|---|---|---|
| 0, freeze | Writable signing batch | Count u16, book digest [32] |
| 1, clear | Writable batch, read-only witness | Book offset u32, payment tick u8, dual u8, optionally N fills as u16 |
| 2, open and clear | Writable batch | Payment tick u8, dual u8, marginal sell lots u32, marginal buy lots u32, salt [32], N packed orders |
| 3, close | Writable signing batch, writable rent recipient, writable close ticket | Empty |
| 4, request close | Writable signing batch, writable signing 44-byte ticket | Empty |
| 5, bonded open and clear | Writable `142 B` bonded batch (`require_bonded = 1`), signing operator, read-only `OperatorBond` (`DRGOPBD3`), read-only `OperatorRegistry` (`DRGREG02`), pinned executable `dreggference-program` (`batch[78..110]`) | Same payload as opcode 2 (`42 + 3*n` bytes) |
| 6, freeze bonded (CPI) | Writable signing `142 B` batch, read-only signing `FbaBatchRecord` (`DRGFBA01`) owned by `bond_program` | Count u16, book digest [32], bond_program [32] |
| 7, settle shielded `LegoGroth16` (`FBA2`) | Unbonded (`133 B`): writable `FBA2` batch, read-only `FBVK` (`1,832 B`). Bonded (`198 B`): adds signing operator, `OperatorBond`, `OperatorRegistry`, pinned `bond_program` | `price` u8, `dual` u8, `volume` u32, `b_at_dual` u32, `a_at_dual` u32, compressed BLS12-381 `LegoGroth16` proof (`A` 48 B, `B` 96 B, `C` 48 B) — `207 B` total, `0 B` plaintext orders |
| 8, freeze shielded (`FBA2`) | Unbonded (`133 B`): writable signing batch, read-only `FBVK`. Bonded (`198 B`, CPI): adds signing `ShieldedFbaBatchRecord` (`DRGFBA02`) | `num_orders` u16, `c_book` compressed BLS12-381 `G1` [48], `admission_root` [32] (+ `bond_program` [32] for bonded CPI) |
| 9, init shielded VK (`FBVK`) | Writable signing `1,832 B` `FBVK` account | `offset` u16, `finalize` u8, chunk bytes (2 txs; `finalize=1` validates all 3 `G2` and 7 `G1` VK points on-chain via `sol_curve_validate_point`) |

### Post-Committee Shielded Dark FBA (`FBA2` + `DRGFBA02`)

The shielded path replaces both 2-of-3 honest-majority custody and plaintext on-chain order opening with a Pedersen-folded `O(K = 64)` `co-LegoGroth16` proof produced by a dishonest-majority `N_c`-of-`N_c` SPDZ committee (`Everyday80` default: `N_c = 7`, `1`-of-`7` privacy; `Standard128` reference: `N_c = 11`, `1`-of-`11` privacy):

- **Zero resting-order leakage on Solana (`0 B` plaintext orders):** Traders commit `C_i = q_i * G_{side,t} + r_i * H` in BLS12-381 `G1` (`48 B`, information-theoretically hiding) with a client-side `GK-Admit` `1`-of-`128` + `16`-bit strictly positive range proof (`q_i in [1, 65535]`). Public aggregation computes a single `48 B` `C_book = sum C_i` independent of `N`. Unfilled resting orders (`buy && tick < dual*`, `sell && tick > dual*`) never open on-chain and roll directly into `epoch + 1`.
- **Single-transaction Agave 4.3.2 BLS12-381 verification (`~99k–105k CU`, `443 B` unbonded / `543 B` bonded):** Opcode 7 derives `batch_tag` via `sol_sha256`, decompresses & subgroup-validates `(C_book, A, B, C)` via `sol_curve_decompress`, evaluates the 6-public-input MSM `(batch_tag, price*, dual*, volume*, B[dual*], A[dual*])` via `sol_curve_group_op`, and verifies the 4-pairing `LegoGroth16` check `e(A, B) * e(IC_pub, -gamma) * e(C_book, -eta) * e(C, -delta) == e(alpha, beta)` via `sol_curve_pairing_map` (against `e(alpha, beta)` precomputed in `FBVK`) with `0 B` heap.
- **Bonded `N_c`-committee hooks & Ferreira identifiable abort (`dreggference-program` `op = 38..42`, `DRGFBA02` `938 B`):** `FREEZE_SHIELDED_FBA_BATCH` (`op = 38`) draws `N_c` active `$DREGG`-bonded operators from `OperatorRegistry` (`7` for `Everyday80`, `11` for `Standard128`), `CONSENT_SHIELDED_FBA_BATCH` (`op = 39`) locks all `N_c` bonds, `SETTLE_SHIELDED_FBA_BATCH` (`op = 40`) unlocks all `N_c` bonds and pays `85% / N_c` + `15%` treasury in 1 tx (`764 B` for `N_c=7`, `1,028 B` for `N_c=11`), and on timeout `POST_SHIELDED_ABORT_COMMIT` (`op = 41`) + `SLASH_SHIELDED_FBA_ABORT` (`op = 42`) slash only silent non-broadcasters `50%` while returning `100%` of every honest committing custodian's `$DREGG` bond intact.
- **Reproduce:** `cargo test -p dreggference-sdk --test shielded_fba_e2e -- --nocapture` and `uv run --no-project --python 3.12 --with solders==0.29.0 python -B crates/dreggference-darkfba/tests/test_sbf.py`.

All integers are little endian. Opcode 1 accepts 1–2,000 orders. Without inline fills it reads them immediately after the book in the witness account. Opcode 2 fits a complete 256-order book. It expands the two marginal totals into fills before running the same verifier. Settlement fixes the result in the batch account. To reclaim it, the batch signer records the digest and slot in a separate 44-byte program-owned ticket with opcode 4. Opcode 3 closes the unchanged batch and ticket together after 1,500 slots. Signing a superseded ticket can recover its rent separately. Bytes 38–44 contain the settled flag, payment tick, dual and volume u32. Bytes 45–76 contain SHA-256 of `dreggference/fba/fills/v1`, batch address, book digest, bytes 39–44 and the ordered u16 fills.

## Column dispute statement

The requester freezes the model root, dimensions, ciphertext-row commitment and claimant in a program-owned job. The claimant then signs the entire output root. Anyone can select a coordinate after that signature. A mismatch records a terminal slash verdict for the claimant. Checking an honest cell leaves other coordinates challengeable. This program supplies the durable verdict. The payment program consumes it once after checking the court owner, source job, registered model, both roots, and attested responder. A challenger can also open the already-attested claim via the payment job PDA. Challenges depend on availability of the committed data and openings.

The original `Ptq1WeightTree` hashes a whole 128 × 128 tile in each leaf. For a 5,120-entry column, **1,120 bytes of PTQ1_0 weights plus 40 signed scale bytes** suffice for the dot product. Authenticating them against the original root requires more data. The verifier reads 40 full tiles, checks each TurboSHAKE256 leaf and path at the calculated index, and retains only that column's slice. A cache can serve multiple tokens and jobs with the same root, width and column.

For the measured 34,816-column model, each opening contains 3,712 tile bytes and 14 sibling hashes, totaling 4,160 bytes. The 40 imports consumed **13,463,420 CU** (336,582–336,588 per transaction, including the compute-budget instruction). The fixture uploaded 166,400 bytes through ordinary loader-buffer transactions. A completely cold honest job, including creation, 900-byte uploads, cache authentication, signed claim and judgment, took **265 transactions, 14,112,295 CU and 1,360,000 lamports in transaction fees**. Of those, 187 transactions staged the tiles and 32 staged the cell witness. Buffer rent is separate.

| Opcode | Accounts | Bytes after opcode, in order |
|---|---|---|
| 0, initialize job | Writable signing 198-byte case | Registered PTQ1 root [32], N u32, M u32, input root [32], claimant address [32], source job address [32] |
| 1, commit output | Writable job, signing claimant | Output root [32] |
| 2, initialize column | Writable signing 1,205-byte cache | Model root [32], N u32, j u32 |
| 3, import next tile | Writable cache, read-only witness | Opening offset u32 |
| 4, judge cell | Writable job, read-only complete cache, read-only witness | Witness offset u32, t u32 |
| 5, close | Writable signing case or cache, writable rent recipient, source payment job for a bound case | Empty |
| 6, initialize attested claim | Writable signing case, signing payment job PDA | Model root [32], N u32, M u32, input root [32], claimant [32], output root [32] |

All integers are little endian. For opcode 3, the witness at the offset contains all 128 packed blocks followed by all 128 scales, then bottom-up siblings. The leaf index is `group × (N / 128) + floor(j / 128)`. Domain bytes, the `P` prefix, group and tile coordinates, node order and tree padding match the original tree.

For opcode 4 the witness contains the 25,600-byte signed i40 row, claimed residue u64, input-row siblings, then output-cell siblings. Input leaves are SHA-256 of `dreggference/Bc-i40/v1 || t:u32 || row`. Output leaves are SHA-256 of `dreggference/Yq5/v1 || t:u32 || j:u32 || residue:u64` in row-major order. Each tree pads to a power of two with 32-byte zero leaves. Nodes hash `dreggference/matrix-node/v1 || left || right`. The program computes the expected depths from M and N. It sign-extends the ciphertext, decodes the packed trits, applies the signed group scales and reduces once modulo **771,400,770,593**. Honest claims encode canonical nonnegative residues.

Job byte 140 progresses from 0 (awaiting claim) to 1 (challengeable) to 2 (slashed). Byte 141 is the latest verdict, 2 for an honest opening or 3 for a slash. Bytes 142–165 record t, j, claimed residue and actual residue as u32, u32, u64 and u64. Bytes 166–197 bind the source payment job.

## Reproduce

From the repository root, with Python 3.12 and `uv` installed, run

```sh
cargo-build-sbf --manifest-path crates/dreggference-col-dispute/Cargo.toml --sbf-out-dir target/deploy
cargo-build-sbf --manifest-path crates/dreggference-darkfba/Cargo.toml --sbf-out-dir target/deploy
uv run --no-project --python 3.12 --with solders==0.29.0 python -B crates/dreggference-col-dispute/tests/test_sbf.py
uv run --no-project --python 3.12 --with solders==0.29.0 python -B crates/dreggference-darkfba/tests/test_sbf.py
```

The auction fixture is the coordinator's `bench_dark_fba_ext5 --emit 256 03a107bff3ce10be1d70dd18e74bc09967e4d6309ba50d5f1ddc8664125531b8` output. All three paths submit its instruction bytes verbatim and compare every byte of the resulting account. The seed used to sign for that public test address is the sequence 0 through 31. The fixture SHA-256 is `1f10a36721208be93af33f57a8d2a9dc0c725c3705bac8f5a7636dbbf977ef06`.

The Bonsai generator independently reconstructs all 10,880 tile leaves and multiplies the four encrypted rows by the complete gate/up matrix. It checks the registered root and all 64 published settlement cells before extracting the test openings. To regenerate, run `tests/make_fixture.py` in the column crate with NumPy and PyCryptodome, passing `layer0_real.safetensors` and the published JSON. The tested coordinates are (0, 30,592) and (1, 30,592). At the first coordinate, the published centered result −59,279,103,650 corresponds to residue 712,121,666,943. [Published Bonsai proof vector](https://github.com/emberian/hfhss/blob/9734d4080cf0e62f119615a3bac7613f5b6cd88e/docs/vectors/real_bonsai27b_proof.json)
