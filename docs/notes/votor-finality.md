# Solana finality for an interchain verifier

**A Votor certificate establishes a finalized (slot, BlockId) relative to the correct epoch signer set and cluster.** A separate proof opens the bank hash inside that block. Neither step proves a successful transfer or the contents of an account.

On 2026-12-15 the [Foundation upgrade page](https://solana.com/upgrades/alpenglow) lists Alpenglow live. Public mainnet RPC returned Agave 4.5.0, Alpenglow genesis slot 459652999 (`getAgGenesisCert`) and 642 ranks totaling 414128337662396951 lamports for slot 481986501, epoch 1115 (`getVatActiveSetRankMap`, context slot 481986563). These observations identify the target, without authenticating it. The Tower Ed25519/rooted-stake model in Breadstuffs `LightClientSolana.lean` and `bridge/src/solana_trustless.rs` describes a different era. The warning near line 286 of the Lean model describes this change.

## Reproduce the certificate and footer check

Follow the [offline Rust instructions](../../consensus/research/votor/src/bin/replay_vectors/README.md). Run `replay-vectors archive PATH.crate` with the downloaded `solana-thin-0.2.0.crate` and the sibling verifier. The [driver](../../consensus/research/votor/src/bin/replay_vectors/archive.rs) checks the archive digest and uses only [Apache-2.0](https://github.com/dannycake/solana-thin/blob/53975680c0e6d9fc0f77b49a97b0fdf0d607182c/LICENSE) [public fixture data](https://github.com/dannycake/solana-thin/tree/53975680c0e6d9fc0f77b49a97b0fdf0d607182c/crates/solana-thin/tests/vectors). The [research binary](../../consensus/research/votor/src/main.rs) calls Agave's native certificate verifier, checks its serialized messages and pins each test table. It assumes proof of possession at registration. The fixture hashes make the check reproducible. **The historical tables themselves remain trusted inputs.**

- All 13 synthetic Agave v4.4.1 verdicts matched v4.5.0, including exact 80% and 60% boundaries, a missing quorum in either round, and mismatched slot, block, cluster or signer.
- Nine archived mainnet fast certificates verified across epochs 1095–1097. Each failed with its block ID replaced by zero. Slow-path coverage is synthetic.
- For slot 473100911 the driver passes the resulting ID to [footer extraction](../../consensus/src/footer.rs) against shreds from the same archive. This uses the narrow valid-block profile in that module. It does not replay the bank.

```text
BlockId   3edf18b21d8b10d336483fd39b8150434fb8b4e1a3b16e1530eb1fb85951f0f1
bank hash 5a4ca2b36876faa97b904e3700da49a625feff293d056051f94a5a2849416620
last tick c83dac56273f596b4a26ac98af04ed375d835f169615f77e7b308ae3b977815b
```

## Direct finality

Target [Agave v4.5.0](https://github.com/anza-xyz/agave/releases/tag/v4.5.0) (`889c59a6`). The message, certificate and fraction sources also match [master 2fc91b69](https://github.com/anza-xyz/agave/tree/2fc91b69f3dc850f1e52ee789b01f8ba16be9ca0/votor-messages/src). [SIMD-0326](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0326-alpenglow.md) summarizes the two paths. The implementation defines the actual [signed bytes](https://github.com/anza-xyz/agave/blob/v4.5.0/votor-messages/src/wire.rs#L424-L558) and [certificate-to-vote mapping](https://github.com/anza-xyz/agave/blob/v4.5.0/votor-messages/src/unverified_vote_message.rs#L39-L75). For slot S, 32-byte ID B and trusted shred version V, concatenate

```text
N = 01 || LE64(S) || B || LE16(V)   (43 bytes)
F = 02 || LE64(S)      || LE16(V)   (11 bytes)
```

| Path | Independently verified aggregates for the same S, V and epoch |
| --- | --- |
| Fast | FinalizeFast over N with 5 × signed ≥ 4 × total |
| Slow | Notarize over N **and** Finalize over F, each with 5 × signed ≥ 3 × total |

Finalize alone signs no ID. Overlap between rounds is fine. Each aggregate counts a rank once. Never pool the two weights. Skip, fallback, reward and migration certificates are separate. [Footer validation](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/validated_block_finalization.rs#L87-L170) treats an absent `notar_aggregate` as fast and uses `final_aggregate` for N. With both present, final is F and notar is N.

[Agave verification](https://github.com/anza-xyz/agave/blob/v4.5.0/bls-cert-verify/src/cert_verify.rs#L74-L171) uses a [Base2 bitmap](https://docs.rs/solana-signer-store/0.1.0/src/solana_signer_store/lib.rs.html) of `00 || LE16(n) || ceil(n/8) bytes`, LSB first, n ≤ rank count. Ignore bits after n. Aggregate the selected G1 keys once each, without weighting their points. Check the G2 signature over the exact payload using [Solana BLS 4.0.2](https://docs.rs/solana-bls-signatures/4.0.2/src/solana_bls_signatures/hash.rs.html) and DST `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_`. The [footer](https://github.com/anza-xyz/agave/blob/v4.5.0/entry/src/block_component.rs#L299-L377) stores a compressed 96-byte signature and a u16-length-prefixed bitmap per aggregate. Live wire and footer encodings differ.

## Signer set and epoch changes

[Bank::verify_certificate](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/bank.rs#L6008-L6035) selects the **certified slot's epoch**. At an [epoch boundary](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/bank.rs#L1936-L1950) Agave freezes stakes for the leader-schedule epoch, normally one ahead on mainnet. The [VAT filter](https://github.com/anza-xyz/agave/blob/v4.5.0/vote/src/vote_account.rs#L212-L257) requires stake, a BLS key and sufficient available balance. At the 2000 cap it removes all weights at or below the first excluded stake. The [rank map](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/epoch_stakes.rs#L58-L137) excludes zero or undecodable rows and all candidates sharing a BLS key or node identity. Order by descending stake then ascending compressed 48-byte BLS key. Sum the retained stakes for the nonzero denominator. [Vote registration](https://github.com/anza-xyz/agave/blob/v4.5.0/programs/vote/src/vote_state/mod.rs#L1021-L1059) checks possession bound to the vote account.

Fetch the complete [rank map](https://solana.com/developers/docs/rpc/http/getvatactivesetrankmap) without an identity filter, or export a bank snapshot. Either is witness material. The signatures cover neither weights nor a successor set. Bind genesis/network, shred version, epoch schedule, epoch and the full ranked key/weight vector to trusted state. Require validated execution from an authenticated checkpoint, a proof of that transition, or an explicitly trusted fresh pin for each new epoch. Stop when it is missing. A 16-bit shred version alone cannot identify a chain. Finality also relies on BLS and hash security, authenticated key registration, protocol-valid voting and Votor's fault model including less than 20% Byzantine stake.

## Where to obtain certificates

Use Votor traffic, [Geyser footer notifications](https://github.com/anza-xyz/agave/blob/v4.5.0/geyser-plugin-manager/src/entry_notifier.rs#L27-L88), or [ledger shreds](https://github.com/anza-xyz/agave/blob/v4.5.0/ledger/src/blockstore.rs#L6379-L6424). A later footer's optional `block_final_cert` identifies the block it certifies. Its carrier's bank hash belongs to the carrier. Standard `getBlock` omits the shreds and certificate. For an indirectly finalized block, authenticate every parent link from a certified descendant.

[BlockId construction](https://github.com/anza-xyz/agave/blob/v4.5.0/ledger/src/blockstore.rs#L2091-L2135) folds ordered FEC roots and a final SHA-256 leaf of `LE64(parent_slot) || parent_id || LE32(fec_count)` using [Agave's tree](https://github.com/anza-xyz/agave/blob/v4.5.0/ledger/src/shred/merkle_tree.rs#L109-L116) with 20-byte child prefixes. Open the target's own V1 footer through that tree. Agave [checks its bank hash on freeze](https://github.com/anza-xyz/agave/blob/v4.5.0/ledger/src/blockstore_processor.rs#L2521-L2535). A bridge still needs authenticated execution or state evidence for its specific outbox item, plus destination replay protection. The replay here authorizes no value release.
