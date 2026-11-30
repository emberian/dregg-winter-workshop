# HOL4 core-theory proof articles (vendored, unmodified)

These are OpenTheory version-6 articles of HOL4 core theories, copied byte-for-byte from a HOL4
build tree.

- Source: HOL4 (<https://github.com/HOL-Theorem-Prover/HOL>), git commit
  `2faefbd579453cb5d41f840debaa106d431bcd63` (no local changes to tracked files).
- Build: `bin/build --otknl --seq <core sequence>`, i.e. the OpenTheory proof-logging kernel
  (`src/opentheory/postbool/loggingHolKernel.sml`, `Logging.sml`), which records every primitive
  inference of a theory script and writes `<thy>.art`; Holmake's `*.art --> *.ot.art` step
  (`opentheory info --article`) then yields the `<thy>.ot.art` files vendored here.
- Naming in the articles: HOL4 constant `c` of theory `thy` is `HOL4.thy.c`, type operators
  likewise, except `min$=` is `=`, `min$fun` is `->` and `min$bool` is `bool`. Each article's
  `axiom` commands are the theorems it imports from its ancestor theories. Some constants are
  introduced without a logged definition, as directed by the `<thy>.otd` files in the HOL4 tree
  (`delconst`/`deltype` directives); they appear as undefined constants of the article.
- Licence: HOL4 is distributed under the BSD 3-clause licence; see the `COPYRIGHT` file at the
  root of the HOL4 repository ("Copyright 1985--2023 by the HOL4 CONTRIBUTORS"). That notice
  applies to these files.

`bool_defs.ot.art` and `prove_base_assums.ot.art` come from a later tree: the fork
<https://github.com/emberian/HOL>, branch `otknl-export`, commit
`511964e367bd8dd3fc85980f46279a71891a4ae9`, which fixes the logging kernel and lets Holmake
build every article. It is the root of the exported closure: its open axioms are HOL's base
(the definitions of `T`, `!`, `/\`, `==>`, `?`, `\/` taken as axioms, together with `SELECT_AX`,
`BOOL_CASES_AX`, extensionality and the facts about `F` and `~`).

| file | path in the HOL4 tree | lines | sha256 |
|------|-----------------------|-------|--------|
| `num.ot.art` | `src/num/theories/num.ot.art` | 5272 | `73e72716a6e42fd58a9dec76179f53f9ffebe17ae10846b7ec7970f9f3b6749f` |
| `marker.ot.art` | `src/marker/marker.ot.art` | 7758 | `c9828c27101d587fcc6e6c9c9c648aa762f3129945c19e07b3d57a2a9dafe4c0` |
| `one.ot.art` | `src/coretypes/one.ot.art` | 11707 | `e341a55c96fd3118d3736c47ca299d83d49b8a25de7dabbbc81a3d20652673d0` |
| `combin.ot.art` | `src/combin/combin.ot.art` | 35307 | `62097e7475a5d302ce4b1501e4a7d541115dd53979e259c736665cbc547c3ea9` |
| `sum.ot.art` | `src/coretypes/sum.ot.art` | 148163 | `f621c0fa0b011052ee6bcb489afec5212c094e4484440daa4ab381c205e08fbb` |
| `option.ot.art` | `src/coretypes/option.ot.art` | 245652 | `dc77128faed4aeaa95115a341b9846ff518ab80b1ca3c9a51a34bdcbab2009f2` |
| `pair.ot.art` | `src/coretypes/pair.ot.art` | 341084 | `5059b13d7624fa1f252a05ecbef41b36783b74b290ead3de3b00462f614cdf9b` |
| `bool_defs.ot.art` | `src/boss/bool_defs.ot.art` | 6575 | `c0c4b064c9a2e4e32e3512902e357c2eb1d3f1a1ae64070d709977daf899bbf0` |
| `prove_base_assums.ot.art` | `src/boss/prove_base_assums.ot.art` | 86255 | `1497c76990c2c03b743bd27e5f6fe83e0c737e4245ca409b649f072e5245d9e6` |
