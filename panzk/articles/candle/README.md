# CakeML Candle metatheory as OpenTheory articles (vendored, unmodified)

These are OpenTheory version-6 proof articles exported from CakeML's Candle
higher-order logic metatheory (`candle/set-theory`, `candle/standard/semantics`,
and `candle/overloading/semantics`), compressed with `xz` byte-for-byte from the
`opentheory info --article` output.

## Provenance

- HOL4: <https://github.com/emberian/HOL>, branch `otknl-export`, commit
  `d8b1015ba888f948fc10b3f2fe180cfa6ee01d12` (OpenTheory proof-logging kernel).
- CakeML: <https://github.com/emberian/cakeml>, branch `otknl-export`, commit
  `fecb7b364b9dcd6accb78a5c6a8bde3013f958db`.
- OpenTheory 1.4 (`opentheory info --article`) compiled with Poly/ML 5.9.2.
- Every article below replays cleanly through `panzk-art` (zero errors, empty
  residual stack) and links cleanly through `panzk-art --link` (`VLINK verified`,
  including `setModel`'s `defineTypeOp` type definition).

## Manifest

| file | upstream path | lines | uncompressed sha256 | compressed `.xz` sha256 |
|------|---------------|-------|---------------------|-------------------------|
| `setSpec.ot.art.xz` | `candle/set-theory/setSpec.ot.art` | 778197 | `d6d6af30b37281756e23dba5fd68d36513b6d06f0dbcd670a69fe3479534d604` | `b780166e3ba5678ec302792b45e6a05f24c2afbc4d7416449200d0ce47466509` |
| `setModel.ot.art.xz` | `candle/set-theory/setModel.ot.art` | 436129 | `8d2aab5b7d5300aef708da4cafd0132c5d6aec8404f68113272f79fd63f1a229` | `4ce0eb616216ebd7e19ee0af548ec524deeff4ded1462eedca7f3dbda8d5b8fa` |
| `standard_holSoundness.ot.art.xz` | `candle/standard/semantics/holSoundness.ot.art` | 997652 | `7086efeb3232b4436445dda1cc60f5d6c65935c35a0f8212ff7f727b426615c6` | `589d080fb86db61467e04c8fa73c5a6bf9cf638d1510c63c8e28e4d4d4d1c9e9` |
| `standard_holExtension.ot.art.xz` | `candle/standard/semantics/holExtension.ot.art` | 1559645 | `3caf8c2c51f6332f29d78e2653a58321c450f06231e3ef0fad067f2d14126353` | `e1253b0a6b7f9578d3be65a15e45086b8ef06d7fe5a47cfb8316e665cfd63be3` |
| `standard_holConsistency.ot.art.xz` | `candle/standard/semantics/holConsistency.ot.art` | 468951 | `d91176b58acc8cddf53b31c9d9eb62001e90293e847ac6abbae7a704577f0de6` | `3dfeb1b0bcdc6fadb6fd9f721a8236e20b5c06ad34eaf3a36441b0af5b756c1c` |
| `overloading_holSoundness.ot.art.xz` | `candle/overloading/semantics/holSoundness.ot.art` | 1076560 | `18e7a3fb60fbe4ec66c111e32937984835fedd59e8f62cc02a568223c8b6d18d` | `31cac256e7ea815961641ceb96f7f8d3693afb7a6ac85bed1336ca9c36c8775f` |
| `overloading_holModelConservativity.ot.art.xz` | `candle/overloading/semantics/holModelConservativity.ot.art` | 7035518 | `5a81acf83003c4b310d59c48bfba7ce76f292b0c58804fcb8d72e8e72dc3ef15` | `4f2e66ebacf3d51a67194897a91df98b277b1c773a883999d168c060a9512337` |
| `overloading_holConsistency.ot.art.xz` | `candle/overloading/semantics/holConsistency.ot.art` | 318271 | `e2ee50f5fde86b13b70561be40c8dd0ed9242dfeaf9753b18c338c830493fc91` | `6d869e50a6ae6ef6304e66e099f1abb203fb71e805f3fc15d583d5e097c8018f` |

## Licence

CakeML and Candle are distributed under the BSD 3-clause licence (`LICENSE` at
the root of the CakeML repository); HOL4 under the BSD 3-clause licence
(`COPYRIGHT` at the root of the HOL4 repository).
