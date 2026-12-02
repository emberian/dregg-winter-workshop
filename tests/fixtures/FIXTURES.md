# Cryptographic Test Fixtures

Every binary fixture in this directory was generated directly from the reference prover repositories (`dsig-v2` and `hfhss`) and cross-verified bit-for-bit against the pure `#![no_std]` verifiers in `dreggference-wire`.

## Generator Commits

- **`dsig-v2`**: `be012a9` (`outer_lab.rs` @ `6f918e3`, `ring71.rs` 144-slot CRT, `TurboSHAKE256` + `Transcript`)
- **`hfhss`**: `4e64eb5` (`dark-pcg-custody/src/verifiable_unlearn.rs` @ `55e916c`, `dark-pouw/src/{pouw.rs, proof_freivalds.rs, weight_binding.rs}`)

## Fixture Inventory

| File | Size (B) | Source Prover | Description | SHA-256 |
| --- | ---: | --- | --- | --- |
| `ring71_outer_lab_r1.bin` | 7,776 | `dsig-v2::outer_lab::prove_outer_lab` | `OuterLabStatement` + real 1-round `Ring71 + OuterLab` proof (`n0 = 16`, `raw = 7,037 B`, `delta_0 <= 1.0045`) | `a4836519f6a29d1c97669a786495412d667d82b56fff28e4f6fd678b08ddd97b` |
| `ring71_outer_lab_r2.bin` | 50,492 | `dsig-v2::outer_lab::prove_outer_lab` | `OuterLabStatement` + real 2-round `Ring71 + OuterLab` proof (`n0 = 900`, `raw = 49,659 B`, outer-committed `t`, `delta_0 <= 1.0045`) | `10a9f8060e578630bb26eac989a38e47d39b58aeb5a6f867577b7622edbd8743` |
| `erasure_receipt_688b.bin` | 688 | `hfhss::dark_pcg_custody::verifiable_unlearn` | Real 3-custodian `ErasureReceipt` (`realm = 42`, `target = 7`; `592 B` core + `96 B` per-custodian transcript tags per `55e916c`) | `e6bd379dd23edcac242fb5ee78a42339beb744234c11fcccd1b70d9b29c8045a` |
| `winning_tile_r16.bin` | 1,443 | `hfhss::dark_pouw::proof_freivalds` | `32 B` registered weight Merkle root + real `r = 16` `WinningTileProof` + `WeightOpening` (`block_admissible` passes in 1 SBF tx) | `04807f3e4b97cb4933c8d67f22f14d23866a9eba0c0802016f8641109e58da51` |
| `winning_tile_r32.bin` | 2,920 | `hfhss::dark_pouw::proof_freivalds` | `32 B` registered weight Merkle root + real `r = 32` `WinningTileProof` + `WeightOpening` (`block_admissible` passes) | `8e076c2ddf3ec5b942ceb33666b81917ec5701f8f3b9b623f5f08af22fc7e2c2` |
| `winning_tile_ptq1_r128.bin` | 8,741 | `hfhss::dark_pouw::weight_binding` | `32 B` `PTQ1_0` weight Merkle root + real `r = 128` `WinningTileProof` + `Ptq1WeightOpening` (admissible ternary weights) | `72a13fb2f21f3cb20697e41fd5e40767292b9691e744e9e78ca069b3fa609f41` |
| `inadmissible_ptq1_stacked_h_r128.bin` | 3,927 | `hfhss::dark_pouw::weight_binding` | `32 B` `PTQ1_0` weight Merkle root + Merkle-valid opening of Walsh-Hadamard `H_128` block (Kronecker unfolding rank `1 < 12`, objective fraud proof) | `9c02285227c090149c020c3530d18cd6d5e772e544373ccb0e26db25e2d6cc7e` |
