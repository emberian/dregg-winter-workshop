# Bound programs and agent receipts

## Choose what goes on the tape

A local keeper can prove a complete RV64 run with a hiding proof. The recursive ledger path described below uses a transparent program proof plus a separate client proof. Put public state transitions in the program and private data in the client predicate. Never put a password, blinding factor or other secret in the transparent program’s input, log or advice.

For a local RV64 proof, `RvCfgVerifyingKey::prove_bound` takes a prefix of public input bytes and the exact total length. `verify_bound` takes those same two values from the receiver. The rest of stdin can stay private. Pin the program, room and profile independently of the prover. A guest can loop and branch within the configured limits. An execution that needs more rows than the room fails.

## Run a Rust agent brain

Use a build worker with the repository’s toolchain and generated artifacts. From the repository root, run

```sh
export RUSTC="$(scripts/riscv-rustc)"
target=riscv64im-succinct-zkvm-elf
(cd rvlift/guests && cargo +succinct build --locked --release --target "$target" --target-dir target --bin agent_budget)
(cd rvlift/lean && lake build rv-cfg-key rv-cfg-wit)
elf="$PWD/rvlift/guests/target/$target/release/agent_budget"
bin="$PWD/rvlift/lean/.lake/build/bin"
dir="$(mktemp -d)"
"$bin/rv-cfg-key" "$elf" "$dir"
cargo run --locked -p panzk-zkvm --example agent_rv64 -- "$elf" "$dir" "$bin/rv-cfg-wit"
```

The [guest](../../rvlift/guests/src/bin/agent_budget.rs) advances a counter and asks to pay between 1 and 16 units of asset 7. Its [keeper](../../panzk/crates/panzk-zkvm/examples/agent_rv64.rs) pins the RVCFGK01 key, Mosaic verification data, memory and per-region capacities and output length. Rebuilding a different ELF requires registering the matching key and measuring its trace again.

Use `Brain::rv64` to construct the brain. Write the two byte slices from `Brain::parts` to the node’s `mind.slbc` and `mind.slrn` files in order. The first holds the guest key and the second holds the SSQBRV01 policy and Mosaic data. Pin `brain.digest()` in `Mind::Vk`. Keep the ELF on the keeper’s machine.

For each episode, generate the prompt with `Agent::rv64_prompt`, run `rv-cfg-wit ELF KEYDIR PROMPT_FILE WITNESS_DIR` and pass the prompt and `witness.bin` to `Brain::prove_rv64`. Submit the hex of `Shown::to_bytes()` in the crank’s `shown_hex`. An automatic crank without a thought cannot invoke your ELF. Every receiver reconstructs the full prompt and checks the proof and zero padding. The ordinary [spend checks](../../panzk/lean/PanZk/Zkvm/SovereignSpend.lean) still decide which proposed acts can spend each asset.

### Check a spending theorem at registration

If you require a closed `.zolean` theorem about the brain and its spending policy, use [SpendPolicy](../../panzk/crates/panzk-ledger/src/solana_squared/agent/brain/caps.rs). Pin the environment root and constant identifiers from a Lean interface you have reviewed. The interface decides the meaning of the statement. There is no default environment for this policy. A certificate cannot supply these pins.

The predicate takes four arguments. The first two are the 400-bit brain and terms digests. The third is the 64-bit epoch length. Encode bytes in order, each byte least significant bit first, preserving high zeros. The fourth is a list of triples of 64-bit strings for asset, reserve and epoch cap. Start with asset zero and then follow `Terms::asset_caps` exactly. Mark `Bits.nil`, `Bits.b0`, `Bits.b1`, `Caps.nil` and `Caps.cons` as constructors.

[SovereignSpendPolicy.lean](../../panzk/lean/PanZk/Zkvm/SovereignSpendPolicy.lean) defines the constructor list and the payment relation. The theorem `pays_word` equates its decision to the linked `spend64` check. The example former `BudgetFits` covers the first payment to asset 7 on a 100-slot epoch. With 26 units available and a reserve of 10, all draws fit exactly when the cap is at least 16. This schedule theorem holds uniformly in the two digests. To certify what a particular guest can propose, specialize `Covers` to a reviewed relation for that brain and its terms.

Use `policy.goal(&brain, &terms)` for the expected reflection. Pass the certificate to `policy.admit(&brain, &terms, &certificate)` and use the returned mind with those terms. The check requires a closed reflected zkLean proof and rejects duplicate assets. It is optional for the deployer. The node continues to execute the Lean spending decision on every proposed payment.

## Compile a persistent RV64 vault

The [vault guest](../../rvlift/guests/src/bin/ssq_kv_vault.rs) uses `kv_contract::<1>` and [timelock rules](../../rvlift/guests/src/timelock.rs). Compile and emit its account program for one accessed slot and asset 77.

```sh
export RUSTC="$(scripts/riscv-rustc)"
target=riscv64im-succinct-zkvm-elf
(cd rvlift/guests && RUSTFLAGS="-C target-feature=+c" cargo +succinct build --locked --release --target "$target" --target-dir target/c --bin ssq_kv_vault)
(cd rvlift/lean && lake build rv-cfg-key rv-cfg-wit)
(cd panzk/lean && lake build panzk-verifier-emit)
dir="$(mktemp -d)"
rvlift/lean/.lake/build/bin/rv-cfg-key "rvlift/guests/target/c/$target/release/ssq_kv_vault" "$dir"
panzk/lean/.lake/build/bin/panzk-verifier-emit --rvcfg-kv-leg "$dir/cfg.key" "$dir/cfg.mosvk" 1 77 "$dir/vault.semstate"
```

The [KV book](../../panzk/lean/PanZk/Zkvm/SolanaSquaredKvLeg.lean) checks a strictly ordered list of 32-bit slot indices. Each slot has four 64-bit words. For each change, the old leaf must open at the current root. The same 32 siblings yield the next root with the new leaf. Keep the updated storage snapshot provisional until closing settles its final root. The account's public state is that root.

Use the dedicated KV book as the guest of the joined account. Use `Route::Manifest` with empty surrounding lists. The KV book binds the caller immediately before each contract in the ledger transaction and checks the corresponding intent. Include the signed caller legs in that order. Use the signed bundle's transaction digest as the public transaction word group. Place the private authorization witness only in the predicate below.

### Prove two signed vault deposits

To try the [KV example](../../panzk/crates/panzk-zkvm/examples/ssq_cpi_smoke/kv.rs), keep the key directory from the commands above. The example wants absolute paths and a fresh directory for the traces. It emits the book again from the two key files.

```sh
cp "rvlift/guests/target/c/$target/release/ssq_kv_vault" "$dir/vault.elf"
emitter="$PWD/panzk/lean/.lake/build/bin/panzk-verifier-emit"
runner="$PWD/rvlift/lean/.lake/build/bin/rv-cfg-wit"
SSQ_CPI_CLOSE=1 cargo run --locked --profile test -p panzk-zkvm --example ssq_cpi_smoke -- "$emitter" "$dir" "$runner"
```

The two owners deposit 31 and 32 units of asset 77 in distinct accounts. Each writes a position at index 3, locked until slot 7, and leaves the unrelated position at index 4 intact. The guest enforces those transitions. The separate private low-byte comparison is a test fixture with no authentication value. The example uses fixed test keys and transparent proof seeds.

1. Import `step::span::recursive::mosaic::kv`. Build one ordered `kv::Bundle` and prepare the two transitions against the same batch. Confirm the intended state roots and movements before authorizing either effect. Generate the public traces with `Guest::record` and the RV64 proofs with `Program::prove`.
2. Set the join's arguments to `Program::terms()` and use the registered asset and guest descriptor. Supply a `Route::Manifest` effect for each program. Use the bundle's transaction digest in both effects. Keep the private policy witness with its owner.
3. After checking the deployed keys, each owner signs the counterleg from `Bundle::signing_request`. Use `cpi::append_vaults` to check the signatures, both proofs and their transmitted bytes against the exact ledger claims. A partial manifest, bad signature or failed node admission rolls back the batch. Use the returned discharges for closing. Never sign two messages at the same one-time nonce.

The opening is part of registration. For this vault, copy `fold::FOLD_OPENING` and set `opening.shape.final_vars = 8`. Use that opening to derive the joined descriptor and pass it to `Contract::prove_with_opening` for every call. With seven final variables, the first proof fit on the wire but needed 3,882 tree permutations. The node allows 3,840. Eight final variables bring this guest to 3,762. A different program or room can change those numbers. Check `LastWireProof::permutations()?.trees()` against `fold::root_room().activations[3]` before registration.

## Register a joined account

Use the [CPI library](../../panzk/crates/panzk-ledger/src/solana_squared/step/closing/cpi.rs) when private authorization and a public state transition must agree. The book calls two verifiers. Registration must pin the exact intended child programs. A proof submitted by a user is never a source of deployment keys.

1. Register a state program with four arguments and 17 outputs. For persistent KV, use a program that authenticates every read and update against the previous root and binds the caller. A generic port program does not establish those facts. Use the program’s `LastWireProof::files` for the chosen room and `panzk-verifier-emit --descriptor DIR` to derive its descriptor.
2. Build a Common128 word predicate with 25 public words, as in the table, and 32 context bytes. Run `cargo run --locked -p panzk-zkvm --example record_hiding -- DIR POLICY.slbc 32`, then `panzk-verifier-emit --hiding DIR`. Keep this descriptor and the matching circuit together.
3. Run `panzk-verifier-emit --cpi-join FILE BEFORE AFTER` where the counts specify how many accounts precede and follow the adjacent pair. Both counts default to zero when omitted together. Load the emitted book and set the contract’s guest descriptor, guest arguments, predicate descriptor, circuit, asset, route and surrounding keys. The registration terms bind the two child names, the guest arguments, asset, route and peer keys.
4. Use an execution of that book to size its proof room. The default `Contract::prove` uses `fold::FOLD_OPENING` for the joined proof. For a custom opening, use `Contract::prove_with_opening` as in the vault above. Derive the descriptor from that room and opening, then pin `contract.key(&shape).bound_vk()` in the account. This is closing lane 18 with key kind 23. Check that its encoded proof fits the target node’s admission limits.

| Public words, zero based | Meaning |
| --- | --- |
| 0–3, 4–7 | State roots before and after |
| 8–10 | Result, signed lamport delta and signed token delta |
| 11–14 | Transaction digest |
| 15–16 | Nonce and slot |
| 17–20, 21–24 | Account and ledger instance |

The hiding emitter checks for a single explicit wiring segment covering the full domain. The small example reserves 128 witness words to meet that check. The starting circuit with 26 words passed native verification but could not be registered. Include the padding when generating the circuit and the client witness.

The context is the four registration terms words in little-endian order. Use `Contract::authorize` on the client. Send the resulting proof bytes with the public effect. Keep the witness local. The receiver runs `Contract::execute` or `Contract::prove` with the guest proof and client proof. Only the joined proof belongs in `ProvenLeg::node_bytes`.

For a payment, both accounts must enforce complementary routes. Use `pair_salt(seed, caller_moves)` for the ledger transaction and the original seed for the two contract executions. The callee computes the same salt from the opposite gains. The peer key alone gives no assurance about its program. For three or more joined legs, only token transfers are allowed. Every participant must agree on the same ordered key list, and the step book permits one active token asset. Use `Route::Manifest` only for a program that enforces the complete transaction itself, including any signed counterlegs.

Both peer addresses must be known before registration. A new account address from `home_of` depends on its verification key, so two fresh accounts cannot simply name each other in their keys. The example assigns addresses at genesis. On an existing ledger, the holders can use `Batch::change_key` on existing eligible accounts once both addresses are fixed. Check both registered keys before sending money.

The `append` helper takes an ordered transaction of program legs. It checks admission and executes the step book before accepting the pending batch. Pass all returned discharges to closing in order. Publish the ledger only after closing succeeds. This joins ledger effects atomically and provides no synchronous guest return stack.

### Try the join locally

Use generated files from the same revision as the sources. On a fresh remote worker, run `scripts/emit-all` once. If only the closing book changed, refresh `panzk/solana-squared-closing`, `panzk/recorded-fold` and `panzk/verifier-fold` in that order before running the example. Old descriptors can pass individual account checks and still fail when closing the batch.

The [two-account example](../../panzk/crates/panzk-zkvm/examples/ssq_cpi_smoke.rs) uses a synthetic state program and a test circuit that compares the low bytes of a private word and a signed delta. Anyone can choose a satisfying word. These fixtures illustrate the data flow and must never guard funds. The seeds for transparent proofs are fixed for testing.

```sh
(cd panzk/lean && lake build panzk-verifier-emit)
emitter="$PWD/panzk/lean/.lake/build/bin/panzk-verifier-emit"
SSQ_CPI_CLOSE=1 cargo run --locked --profile test -p panzk-zkvm --example ssq_cpi_smoke -- "$emitter" "$(mktemp -d)"
```

The two public state proofs and client proofs are made locally. The receiver checks each joined proof as a node block. The example orders both claims in one transaction, then checks that reordering and replay leave the ledger unchanged. With `SSQ_CPI_CLOSE` set, the last step proves a child of the fold with no remaining claims. That step needs the emitted batch and verifier artifacts.

The node limits each proof to 8,323,080 bytes. Use `ProvenLeg::node_bytes` to select the format. The decoder restores the exact block before verification and bounds the expanded length against the verifier room.

* `SSQPRG01` carries the literal block.
* When the literal block is too large, `SSQPRG02` omits the zero fourth word of each three-word register.
* When that still exceeds the limit, `SSQPRG03` keeps the same register encoding and the first 32 literal words. It groups the intervening words in sets of up to eight. Each group starts with the bitwise OR of its words as a little-endian 64-bit mask. Each set bit, from low to high, has one nonzero byte giving that bit in the group’s words. The first word uses bit zero. Bits for absent words in the last group must be zero. The encoded proof can still be too large, in which case admission fails.
* The programs of a bounty contract and of an agile verifier’s account use `SSQSTR01`. It holds the place of the shape in the account’s key as a little-endian 64-bit number, then the four proof streams. The reader takes every length and offset from the verifier it has installed for that shape and computes the rest of the block. A shape it has not installed is refused.

The library can submit a batch directly for recursive closing. The HTTP `AcrossInstances` handler separately requires the payment salt for an individual program transition. A routed pair uses a different salt. Its two hex-encoded proofs together can also exceed the 16 MiB HTTP limit. This example uses the batch API.

## Pay for a witnessed service call

Use an ordinary HTTPS service with a pqtlsn notary. The service only speaks TLS. A TLS client knows the server traffic secret after the session, so a proof that a record opens cannot establish its source on its own.

1. Register `agent::call::Call::new` with a `Notary`, trusted request layout blocks and a JSON path. Pin the ordered SHA3-256 digests of the ML-DSA-87 keys, threshold, TLS group, pqtlsn template digest and server ID. Derive the ID with `pqtlsn_wire::digest::server_id` from the DNS name and the SHA-256 of the expected certificate SPKI. A key change needs a new offer. Mark credentials private in both the template and the layout.
2. Set the pqtlsn session context to `call::context` for the agent, offer number, call digest and keeper. Use the authenticated engine with a shared handshake, relayed release, and TLS 1.3 ChaCha20-Poly1305. This wire supports one to four seats and a strict majority threshold, up to unanimity.
3. Keep the original receipt with both traffic secrets on the keeper’s machine. Run `Call::prove_receipt` there with the expected context, receipt bytes, DER trust anchors, layout blocks, private salts and fresh random entropy. The keeper checks the X.509 chain. The relying party trusts the pinned server identity and the quorum’s handshake checks. The book does not run an X.509 path builder.
4. Submit only the resulting proof receipt with `Call::with`. The receiver reconstructs the signed statement and JSON disclosure for this call. One Standard128 hiding proof covers the quorum signatures, both signed record trees and secret commitments, record authentication, request layout and JSON path. The statement, ciphertext chain digests, revealed value, size class and remaining fuel are public.

This receipt authenticates an answer to the agent receiver. It does not itself authorize a transfer through closing lane 18. A proof-settled agent must also prove the state change and payment in its registered account program. A raw pqtlsn receipt or a previous `SSQWIT01` receipt cannot fulfil a new offer. Offers using the earlier call digest must expire.
