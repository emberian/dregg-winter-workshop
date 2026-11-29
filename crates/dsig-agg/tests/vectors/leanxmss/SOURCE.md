# leanXMSS test vectors

The `verify` cases of EthLib's `tests/cryptography/xmss/` (github.com/ethereum/EthLib) at the
commit in `COMMIT`, as vendored by leanEthereum/leanVM
(`crates/lean_xmss/tests/lean_xmss/ethlib`, leanVM commit 17cb5cc6). `SHA256SUMS` holds EthLib's
checksum lines for those cases; `../../leanxmss_vectors.rs` checks them before running any case.
Format: `verify/format.md`. The key generation and signing cases are not vendored: this crate
implements leanXMSS verification only.
