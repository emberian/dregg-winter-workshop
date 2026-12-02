# MEV-Immune Sealed-Bid Frequent Batch Auctions (`Dark FBA` / `dreggference-darkfba`) on Solana

> **At a Glance (Exact Privacy & Settlement Model):**
> Orders stay **sealed across three custodians in `Ext5` (`304`-bit SPDZ MAC) MPC before clearing** — eliminating pre-trade front-running and sandwiching. At settlement, the **anonymized `3 B` order tape (zero trader pubkeys)** is published on-chain so **1 single Solana tx (`~31k CU`)** checks Farkas primal-dual optimality across `256` orders (up to `2,000` staged). Permanent hiding of unfilled orders after settlement requires wrapping the Farkas check in a ZK proof.

This guide documents the architecture, binary wire format (`FBA1`), off-chain 3-custodian MPC clearing (`dsig-dark-coord`), on-chain Solana SBF Farkas optimality verifier (`crates/dreggference-darkfba`), and honest threat model of `dreggference` Dark Frequent Batch Auctions (`Dark FBA`).

---

## 1. Why Dark FBA on Solana?

Continuous transparent order books (CLOBs) on high-throughput chains expose every resting limit order and crossing market order to latency races, sandwich attacks, and adverse-selection sniping. Existing dishonest-majority MPC dark pools on Solana trade away market structure to survive high communication complexity: they typically restrict matching to **one buy order against one sell order** at a fixed midpoint, with **no partial fills**, **no multi-level book crossing**, and **no compact on-chain proof of global surplus optimality**.

`dreggference-darkfba` + `dsig-dark-coord` solves both problems simultaneously by splitting **sealed batch clearing** (3-custodian honest-majority actively-secure `Ext5` `304`-bit SPDZ MPC off-chain) from **unconditional public optimality verification** (a `27 KiB`, `#![no_std]`, zero-allocator `pinocchio 0.12.0` Solana SBF program on-chain, linked directly to `dreggference-program`'s active `$DREGG` `OperatorRegistry` via two-tier `142 B` bonded `FBA1`, PDA-signed `opcode 6` CPI, `opcode 5`, and committee-consented `op 28..30`):

| Settlement Mode | Orders (`N`) | On-Chain Payload / Signed Tx | Measured SBF CU | Staging Account Required? |
| --- | ---: | ---: | ---: | :---: |
| **Single-Packet Settle (`opcode 2`, unbonded `77 B`)** | **256** | `811 B` ix data / **`1,014 B` signed tx** (`<= 1,232 B` MTU) | **`30,322 CU`** (`2.2%` of 1.4M cap) | **No** (1 tx total!) |
| **Bonded `$DREGG` Operator Settle (`opcode 5`, bonded `142 B`)** | **256** | `811 B` ix data + pinned `bond_program` + active operator/bond/registry | **`31,091 CU`** (`0 B` heap) | **No** (1 tx total!) |
| **Inline-Fill Witness Settle (`opcode 1`, unbonded `77 B`)** | **256** | `519 B` ix data / **`755 B` signed tx** | **`24,359 CU`** | Yes (`800 B` witness buffer) |
| **Staged-Fill Witness Settle (`opcode 1`, unbonded `77 B`)** | **256** | `7 B` ix data / **`242 B` signed tx** | **`24,359 CU`** | Yes (`1,312 B` witness buffer) |
| **Large Batch Staged Settle (`opcode 1`, unbonded `77 B`)** | **2,000** | `7 B` ix data / **`242 B` signed tx** | **`167,429 CU`** (`12.0%` of 1.4M cap) | Yes (`10,032 B` witness buffer) |

> [!WARNING]
> **Post-Clear Book Revelation (Read Before Integrating):**
> Sealed confidentiality holds **only until batch freeze / settlement**. To verify `book_root` and exact Farkas surplus optimality on Solana SBF in `24,359–31,091 CU` without a heavy ZK proof, opcodes `1`, `2`, and `5` **reveal the entire anonymized plaintext order book — including every unfilled resting limit order's side, tick, and lot quantity — on-chain at settlement time**. The `3 B` order rows contain **zero** trader public keys or wallet addresses, so order-to-identity linkage stays off-chain, but any observer reading the settlement transaction sees the full post-clear order histogram (filled and unfilled). Venues requiring permanent secrecy of unfilled resting orders after clearing must wrap clearing in a zero-knowledge proof instead of direct `FBA1` book opening.

Key properties verified natively in Solana SBF (`crates/dreggference-darkfba/src/lib.rs`) and formally proved in Lean 4 (`lean/Dreggference/DarkFbaFarkas.lean`):
- **Full multi-level partial fills** across a 64-tick discrete price grid (`tick in 0..=63`, `qty in 0..=65,535`).
- **1-byte Farkas LP dual certificate**: A single canonical dual tick `dual in 0..=63` compresses all `2N` non-negative LP box multipliers `(lambda_i, mu_i)` and proves global surplus optimality with **zero duality gap** (`RealizedSurplus(f) == DualUpperBound(d*)`), rejecting any MEV underfill (`Custom(5)`).
- **Exact volume & quote conservation**: Buy filled volume equals sell filled volume (`Custom(3)`), every positive fill respects its limit price against uniform payment tick `price` (`Custom(4)`), and marginal fills at `tick == dual` follow strict frozen admission-slot priority (`Custom(6)`).

---

## 2. Exact `FBA1` Binary Wire Specification

Every offset and constant below is taken directly from `crates/dreggference-darkfba/src/lib.rs` and matches `dsig-v2/crates/dsig-dark-coord/src/dark_fba.rs` byte-for-byte.

### 2.1 Constants & Domain Separators

| Constant | Value | Meaning |
| --- | --- | --- |
| `MAGIC` | `b"FBA1"` (`0x46 42 41 31`) | 4-byte account discriminator |
| `STATE_SIZE` | `77` B (unbonded) / `142` B (bonded) | Two-tier batch state length (`142 B` appends `require_bonded: u8` + `bond_program: [u8; 32]` + `source_record: [u8; 32]`) |
| `MAX_ORDERS` | `2000` | Maximum orders per batch (`1 <= n <= 2000`; `opcode 2` caps at `n <= 256`) |
| `EMPTY` | `64` (`0x40`) | Sentinel payment tick emitted when cleared volume is `0` |
| `BOOK_DOMAIN` | `b"dreggference/fba/book/v1"` | `SHA-256` domain tag for frozen order-book commitment |
| `FILL_DOMAIN` | `b"dreggference/fba/fills/v1"` | `SHA-256` domain tag for settled fills commitment |

### 2.2 Batch State Account Layout (`77 B`, owned by `dreggference-darkfba`)

| Byte Range | Size | Field | Type | Description |
| --- | ---: | --- | --- | --- |
| `0..4` | 4 | `magic` | `[u8; 4]` | `b"FBA1"` after `opcode 0` (`[0; 4]` prior to init) |
| `4..6` | 2 | `n` | `u16 LE` | Frozen order count (`1 <= n <= 2000`) |
| `6..38` | 32 | `book_root` | `[u8; 32]` | `SHA256(BOOK_DOMAIN \|\| batch_address \|\| n_le \|\| salt[32] \|\| packed_orders[3*n])` |
| `38` | 1 | `settled` | `u8` | `0` = frozen/open; `1` = settled (write-once; prevents double settlement) |
| `39` | 1 | `price` | `u8` | Uniform payment tick `p*` (`0..=63`), or `64` (`EMPTY`) when `volume == 0` |
| `40` | 1 | `dual` | `u8` | Canonical Farkas LP dual tick `d*` (`0..=63`) |
| `41..45` | 4 | `volume` | `u32 LE` | Cleared base volume `V* = sum_{buy} f_i = sum_{sell} f_i` |
| `45..77` | 32 | `fill_root` | `[u8; 32]` | `SHA256(FILL_DOMAIN \|\| batch_address \|\| book_root \|\| price \|\| dual \|\| volume_le \|\| packed_fills[2*n])` |

### 2.3 Packed Order (`3 B`) and Fill (`2 B`) Encoding

Each order occupies exactly **3 little-endian bytes**, corresponding to bitfield `qty_u16 | (tick_u6 << 16) | (buy_u1 << 22)`:

```text
Byte 0..2 : quantity : u16 LE   (0..=65535)
Byte 2    : flags    : u8       = (tick & 0x3F) | ((buy as u8) << 6)
            bits 0..=5 : tick   (0..=63)
            bit  6     : side   (0 = sell / ask, 1 = buy / bid)
            bit  7     : must be 0 (side > 1 rejected with InvalidInstructionData)
```

- **Canonical zero-padding rule**: If `quantity == 0`, `flags` **must** equal `0` (`sell, tick = 0`). Non-canonical zero-quantity padding is rejected (`InvalidInstructionData`).
- **Book witness payload (`32 + 3 * n` bytes)**: `salt[32] || order_0[3] || ... || order_{n-1}[3]`.
- **Fill encoding (`2 * n` bytes)**: `fill_0: u16 LE || ... || fill_{n-1}: u16 LE`, with `0 <= fill_i <= quantity_i`.

### 2.4 Instruction Opcodes (0–5)

Freeze and settlement instructions require account `0` (`batch`) to be **writable**, **owned by `dreggference-darkfba`**, and exactly **`77 B`**.

#### Opcode `0` — Freeze Batch Book Commitment (`35 B`)
- **Accounts**:
  0. `batch` (`writable`, `signer`) — freshly allocated zeroed `77 B` account owned by `dreggference-darkfba`.
- **Instruction Data (`35 B`)**:
  ```text
  [0u8] || n: u16 LE || book_root: [u8; 32]
  ```
- **Checks**: `state[0..4] == [0; 4]`, `1 <= n <= 2000`, `batch.is_signer()`. Writes `b"FBA1"`, `n`, and `book_root`.

#### Opcode `1` — Witness-Buffer Settle (`7 B` staged fills OR `7 + 2*n B` inline fills; `1 <= n <= 2000`)
- **Accounts**:
  0. `batch` (`writable`)
  1. `witness` (`readonly`) — any Solana account holding the opened book at `offset` (e.g., a `BPFLoaderUpgradeab1e11111111111111111111111` buffer where `offset = 37`).
- **Instruction Data**:
  - **Staged fills (`7 B`)**: `[1u8] || offset: u32 LE || price: u8 || dual: u8`
    - Reads `book = witness[offset .. offset + 32 + 3*n]` and `fills = witness[book_end .. book_end + 2*n]`.
  - **Inline fills (`7 + 2*n B`)**: `[1u8] || offset: u32 LE || price: u8 || dual: u8 || fills[2*n]`
    - Reads `book = witness[offset .. offset + 32 + 3*n]` and `fills` directly from instruction data.
- **Checks**: `state[0..4] == b"FBA1"`, `state[38] == 0`, `SHA256(BOOK_DOMAIN || ...)` matches `book_root`, and full Farkas verification passes.

#### Opcode `2` — Single-Packet Book Reveal + Settle (`43 + 3*n B`, `1 <= n <= 256`)
- **Accounts**:
  0. `batch` (`writable`) — **zero witness staging account required!**
- **Instruction Data (`43 + 3*n B`; `811 B` at `N = 256`, `1,014 B` signed Solana tx)**:
  ```text
  [2u8, price: u8, dual: u8]
    || ask_marginal_lots: u32 LE
    || buy_marginal_lots: u32 LE
    || salt: [u8; 32]
    || packed_orders: [u8; 3 * n]
  ```
- **How 2 `u32` Totals Reconstruct All 256 Fills**:
  Because complementary slackness uniquely determines every non-marginal fill (`tick != dual` -> `qty` if strictly in-the-money, `0` if strictly out-of-the-money) and marginal orders at `tick == dual` fill greedily in earliest frozen slot order, `ask_marginal_lots` and `buy_marginal_lots` reconstruct the entire `512 B` `fills` vector on-chain in one pass. If `remaining != [0, 0]` after scanning all orders, the program rejects with `Custom(3)` (`BALANCE`). Otherwise it hands the reconstructed `fills` directly into `settle(...)` and verifies `book_root`, `price`, `dual`, balance, limit rationality, slackness, and computes `fill_root`.

#### Opcode `5` — `$DREGG`-Bonded Single-Packet Reveal + Settle (`43 + 3*n B`, `1 <= n <= 256`, `31,091 CU`)
- **Accounts**:
  0. `batch` (`writable`) — **`142 B`** bonded `FBA1` account (`state[77] == 1`) owned by `dreggference-darkfba`
  1. `operator` (`signer`) — active `$DREGG`-bonded custodian submitting settlement
  2. `operator_bond` (`readonly`) — `OperatorBond` PDA (`["operator", operator]`, `DRGOPBD3`, `active == 1`, owned by pinned `bond_program`)
  3. `registry` (`readonly`) — `OperatorRegistry` PDA (`["registry"]`, `DRGREG02`, containing `operator`, owned by pinned `bond_program`)
  4. `bond_program` (`readonly`, `executable`) — MUST match `batch[78..110]` (`dreggference-program`)
- **Instruction Data**: Same `42 + 3*n` byte payload as `opcode 2` preceded by tag byte `[5u8]`.
- **Checks**: Strictly requires `batch.len() == 142 && batch[77] == 1` and `bond_program.address() == &batch[78..110]` (blocking fake executable `bond_program` impersonation!); opcodes `1` and `2` strictly reject bonded `142 B` batches. Verifies exact SHA-256 PDA derivations of `operator_bond` and `registry` (`0 B` heap), `operator.is_signer()`, `bond[137] == 1`, and active membership in `OperatorRegistry` (otherwise returns `Custom(7)` `UNAUTHORIZED_OPERATOR`), then runs the identical single-packet Farkas optimality verifier.

#### Opcode `6` — Freeze Bonded Batch (`35 B`, PDA-signed CPI from `dreggference-program`)
- **Accounts**:
  0. `batch` (`writable`, `signer`) — zeroed **`142 B`** account owned by `dreggference-darkfba`
  1. `source_record` (`readonly`, `signer`) — `FbaBatchRecord` (`DRGFBA01`) PDA owned by `bond_program` (`dreggference-program`)
- **Checks**: Writes `FBA1`, `n`, `book_root`, `require_bonded = 1` (`[77]`), `bond_program = source_record.owner()` (`[78..110]`), and `source_record.address()` (`[110..142]`). Paired with `dreggference-program` `FREEZE_BONDED_FBA_BATCH` (`op 28`, `75,693 CU`, requiring **3-of-3 Ed25519 committee consent** + `clearing_fee > 0`), `SETTLE_BONDED_FBA_BATCH` (`op 29`, `24,011 CU`), and `SLASH_BONDED_FBA_TIMEOUT` (`op 30`, `97,314 CU`). Tags `3` and `4` require passing `source_record` for `142 B` bonded batches and strictly reject closing while `source_record` is live and `Frozen` (`status == 0`).

### 2.5 Exact On-Chain Verification & Custom Error Codes

| Error | Code | Exact Rejection Condition |
| --- | --- | --- |
| `InvalidInstructionData` | Built-in | Malformed byte length, `side > 1`, non-canonical zero order (`qty == 0 && flags != 0`), `fill > qty`, `n == 0`, `n > MAX_ORDERS`, or `n > 256` on `opcode 2` |
| `InvalidAccountData` | Built-in | Account size `!= 77`, missing `FBA1` magic, or batch already settled (`state[38] != 0`) |
| `Custom(1)` | `1` | `SHA256("dreggference/fba/book/v1" \|\| batch_address \|\| n_le \|\| book) != book_root` |
| `Custom(2)` (`PRICE`) | `2` | `price > 64`, `dual >= 64`, `price != (best_volume == 0 ? 64 : dual)`, `dual != first_cross`, or `best_volume != filled_sell` |
| `Custom(3)` (`BALANCE`) | `3` | `filled_sell != filled_buy` or unconsumed `marginal_lots` on `opcode 2` |
| `Custom(4)` (`LIMIT`) | `4` | Positive fill violates limit price (`price == 64`, `buy && tick < price`, or `!buy && tick > price`) |
| `Custom(5)` (`SLACK`) | `5` | **MEV / complementary slackness breach**: strictly in-the-money order (`(tick > dual) == buy`) not 100% filled, or strictly out-of-the-money order filled `> 0` |
| `Custom(6)` | `6` | Marginal slot-priority breach at `tick == dual`: filling a later slot on the same side after an earlier marginal slot had `fill < quantity` |
| `Custom(7)` (`UNAUTHORIZED_OPERATOR`) | `7` | `opcode 5` signer is not an active `$DREGG`-bonded operator in `dreggference-program`'s `OperatorBond` (`DRGOPBD3`) and `OperatorRegistry` (`DRGREG02`) |

---

#### Opcode 4 — Request closure

Send the single byte `04` with writable signing batch and ticket accounts owned by the auction program. The ticket must be 44 bytes with zero magic. The program writes `FBC1`, a SHA-256 digest of the domain `dreggference/fba/close/v1`, batch address and all 77 state bytes, followed by the request slot as a little-endian u64.

#### Opcode 3 — Close and reclaim rent

Send the single byte `03` with the writable signing batch, a distinct writable recipient and its writable ticket. The batch state must still match the ticket digest, and at least 1,500 slots must have elapsed. Both account balances go to the recipient. A signing zero-magic 77-byte batch or a signing 44-byte ticket can be closed directly with only the recipient.

## 3. Clearing at the dual tick

For a uniform-price auction maximizing total trade surplus:

$$\max_{0 \le f_i \le Q_i} \sum_{i \in \text{Buy}} t_i f_i - \sum_{i \in \text{Sell}} t_i f_i \quad \text{subject to} \quad \sum_{i \in \text{Buy}} f_i = \sum_{i \in \text{Sell}} f_i$$

Every feasible `dual` tick $d \in \{0, \dots, 63\}$ defines non-negative LP box multipliers:
- $\lambda_i(d) = \max(0, t_i - d)$ for buys, $\max(0, d - t_i)$ for sells (multiplier on $f_i \le Q_i$)
- $\mu_i(d) = \max(0, d - t_i)$ for buys, $\max(0, t_i - d)$ for sells (multiplier on $-f_i \le 0$)

By Weak LP Duality, for **every** balanced feasible allocation $f'$, $\text{Surplus}(f') \le \sum_i \lambda_i(d) Q_i$. Strong duality holds with **zero gap** whenever complementary slackness holds at $d^*$:
- Every strictly in-the-money order ($\lambda_i(d^*) > 0$) has $f_i = Q_i$ (zero underfill!).
- Every strictly out-of-the-money order ($\mu_i(d^*) > 0$) has $f_i = 0$.
- Only marginal orders ($t_i = d^*$) may partially fill.

With one lot offered at tick 5 and two lots bid at tick 55, volume is one at every tick from 5 through 55. The bid receives one lot, so it is marginal. The first tick where cumulative supply covers strictly higher bids is 55. The verifier therefore requires payment and dual both equal to 55. Empty batches use payment sentinel 64.

---

## 4. Step-by-Step Lifecycle

### 4.1 Traders: Submitting Sealed Limit Orders

1. Encode your limit order into the discrete grid (`tick in 0..=63`, `quantity in 1..=65535`, `buy in {false, true}`).
2. Submit your sealed order to the three custodians using `dsig_dark_coord::dark_fba::ingest_sealed_order` (which secret-shares the order quantity, side, tick, and 128-cell one-hot histogram across the 3 custodians under their replicated `304`-bit `Ext5` SPDZ MAC key `alpha = alpha_0 + alpha_1 + alpha_2`).
3. Keep your local blinding handle (`OwnerKey`) if using private fill reveals prior to public settlement; once the batch window closes, the committee freezes `book_root` on-chain with `opcode 0` before revealing clearing outputs.

### 4.2 Custodians: 3-Party `Ext5` (`304`-bit SPDZ MAC) Clearing & Export

The 3 custodians execute `clear_ext5_fba(&custodians, batch_address, salt)` inside `dsig-dark-coord`:
- Every multiplication runs over replicated shares authenticated by `304`-bit `B61Ext5 = F_{p61}[X] / (X^5 - X - 5)` SPDZ MACs with batched Beaver-triple sacrifice checks.
- Any single deviating custodian (`c in {0, 1, 2}`) causes immediate abort (`DarkFbaError::TamperedCustodian { custodian, phase }`) before any clearing certificate is produced.
- On success, the engine emits a self-verifying `DarkFbaClearingCert` (`DFB1` archive format, `148 + 5*N B`), verifies the LRAT/Farkas UNSAT optimality lock (`cert.verify_farkas_unsat()`), and exports byte-exact Solana instructions:

```bash
# Reproduce all 12 compiled-SBF Dark FBA LiteSVM tests in this repo
cargo-build-sbf --manifest-path crates/dreggference-darkfba/Cargo.toml --sbf-out-dir target/deploy
uv run --no-project --python 3.12 --with solders==0.29.0 python -B crates/dreggference-darkfba/tests/test_sbf.py

# Upstream 3-custodian Ext5 MPC coordinator lives in sibling repo `emberian/dsig-v2` (`crates/dsig-dark-coord`).
```

Emitted fields match `crates/dreggference-darkfba/tests/fixtures/ext5_256.txt` (`price = 31`, `dual = 31`, `volume = 1045`, `surplus = 26835`):
- `init_ix` (`35 B`): `opcode 0`
- `settle_single_pkt_ix` (`811 B`): `opcode 2` (complete signed tx = `1,014 B`, `30,322 CU`)
- `settle_inline_ix` (`519 B`): `opcode 1` with inline fills (`755 B` signed tx, `24,359 CU`)
- `settle_staged_ix` (`7 B`): `opcode 1` with staged fills in witness buffer (`242 B` signed tx, `24,359 CU`)
- `expected_state` (`77 B` unbonded / `142 B` bonded): exact post-settlement `FBA1` account bytes

### 4.3 Solana Integrators & Market Makers: Freezing, Settling & Composing

1. **Allocate & Freeze (`opcode 0`)**:
   - Create a `77 B` rent-exempt account `batch` (either a fresh keypair or a program-derived account whose parent CPI signs for it) owned by `dreggference-darkfba`.
   - Call `opcode 0` with `[0u8] || (n as u16).to_le_bytes() || book_root` and `batch` as writable signer.
2. **Settle (`opcode 2` for `N <= 256`, or `opcode 1` for `N <= 2000`)**:
   - **Fast 1-tx path (`N <= 256`)**: Send `cert.encode_settle_ix_single_packet()?` with `[AccountMeta::new(batch, false)]`. No staging account or extra rent needed.
   - **Large batch path (`257 <= N <= 2000`)**: Upload `book_bytes || fills_bytes` into a `BPFLoaderUpgradeab1e` buffer account (payload starts at byte `37`) and send `cert.encode_settle_ix_staged(37)` with `[AccountMeta::new(batch, false), AccountMeta::new_readonly(witness_buf, false)]`.
3. **Verify & Settle Downstream Escrows**:
   - Any market maker, trader, or downstream token-escrow contract reads the `77 B` `FBA1` batch account: confirm `state[0..4] == b"FBA1"`, `state[38] == 1` (`settled`), uniform clearing tick `price = state[39]`, `volume = u32::from_le_bytes(state[41..45])`, and verify your local `(orders, fills)` opening against `fill_root = state[45..77]`.
   - Any attempt by a compromised relayer or matcher to underfill a strictly in-the-money bid/ask, shift the clearing price, violate a limit, or jump the marginal slot queue deterministically aborts on-chain (`Custom(2)..Custom(6)`).

---

## 5. Honest Threat Model & Limitations

We state exact boundaries without magical thinking:

| Property | Assumption / Guarantee | Boundary / Limitation |
| --- | --- | --- |
| **Pre-Clearing Confidentiality** | **Honest-majority 2-of-3** (`<= 1` corrupt custodian learns zero information about uncrossed order prices, sides, or sizes during the sealed window). | If **2 of 3** custodians collude *before* batch clearing, they can reconstruct sealed orders. Mitigate via operational, jurisdictional, and economic `$DREGG` bond separation across custodians. |
| **Off-Chain Clearing Integrity** | **1-of-3 active security** via `304`-bit `Ext5` SPDZ MACs + Beaver-triple sacrifice (`< 2^-304` forgery probability per check; aborts and identifies single cheater). | Does not guarantee liveness if a corrupt custodian aborts (the batch falls back to timeout / committee rotation). |
| **On-Chain Optimality & Anti-MEV** | **0-of-3 (unconditional public verification)**: Once `book_root` is frozen on-chain (`opcode 0`), **even 3-of-3 colluding custodians cannot settle** a suboptimal price, unbalanced fill, limit violation, or MEV underfill. | Relies on `book_root` being committed before clearing outputs are disclosed and on all traders verifying their order's inclusion in the frozen batch. |
| **Post-Settlement Book Visibility** | `3 B` order rows carry **no trader pubkeys** (only `qty`, `tick`, `side`). | Settlement reveals the anonymized `3 B/order` book (`salt || packed_orders`) on-chain to verify `book_root` in `24,359–31,091 CU` without a ZK proof. If full post-settlement order-histogram secrecy is required, pair with a `Ring71 + OuterLab` or ZK wrapper proof. |
| **Price Grid & Marginal Tie-Break** | `64` discrete ticks (`0..=63`), `16`-bit lot quantities (`0..=65,535`), up to `2,000` orders per batch (`256` single-tx). | At `tick == dual`, marginal partial fills use **deterministic frozen admission-slot priority** (enforced by `Custom(6)`), NOT fractional pro-rata splitting — this avoids rounding dust and lets two `u32` marginal totals encode all 256 fills inside one `1,014 B` packet. Slot ordering should therefore be randomized or committed fairly before opening so early-slot placement cannot be gamed. |
| **Token Escrow Custody & Shared `$DREGG` Security** | `dreggference-darkfba` is a pure `25 KiB` settlement & optimality oracle (`0 B` heap), and `dreggference-program` provides `op 28..30` bonded committee locking, 85/15 clearing-fee payout, and 50/50 timeout slashing. | Trade-asset token escrow & post-settlement order fill transfers remain in the calling venue / escrow contract reading the finalized `FBA1` `fill_root`. |
