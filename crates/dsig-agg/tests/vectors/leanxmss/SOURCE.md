# leanXMSS test vectors

The `verify` cases of EthLib's `tests/cryptography/xmss/` (github.com/ethereum/EthLib) at the
commit in `COMMIT`, as vendored by leanEthereum/leanVM
(`crates/lean_xmss/tests/lean_xmss/ethlib`, leanVM commit 17cb5cc6). `SHA256SUMS` holds EthLib's
checksum lines for those cases; `../../leanxmss_vectors.rs` checks them before running any case.
Format: `verify/format.md`. The key generation and signing cases are not vendored: this crate
implements leanXMSS verification only.

`aggregate/signers5.bin` is five signers of the reference implementation (`lean_xmss` at the
leanVM commit above), each `public key (32) | message (32) | signature (2404)`: the first five
signers of leanVM's aggregation benchmark (keys 0 to 4, one message), written by
`bench/eth-h2h` (`eth-h2h signers`), which checks each with the reference verifier.
