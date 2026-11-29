# evm

What the aggregate verifier's primitive operations cost in EVM bytecode, measured with a local
EVM (`forge test -vv`, Foundry). These are the unit costs of the gas model in
`notes/ethereum-pq-aggregation.md`; this is not a verifier contract.

- `src/BinField.sol`: GF(2^64), GF(2^320) (dsig's challenge field) and GF(2^128) (the reference
  aggregator's field, the one the proposed MULFIELD opcode multiplies) without a carryless
  multiplication opcode.
- `src/KeccakP12.sol`: Keccak-p[1600, 12] and dsig's TurboSHAKE256 Merkle node, which the
  KECCAK256 opcode cannot compute.
- `test/Vectors.sol`: known answers from the Rust the verifier uses, written by
  `eth-h2h evm-vectors` (`bench/eth-h2h`). The GF(2^128) cases are the MULFIELD draft's own.
