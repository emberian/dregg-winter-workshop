# The root of HOL4's exported theories (vendored, unmodified)

Two OpenTheory version-6 articles, copied byte-for-byte from a HOL4
build tree. The theories above them, from `num` to `option` and on, are in [`../pancake`](../pancake).

- Source: the fork <https://github.com/emberian/HOL>, branch `otknl-export`, commit
  `511964e367bd8dd3fc85980f46279a71891a4ae9`, which fixes the logging kernel and lets Holmake
  build every article.
- Build: `bin/build --otknl`, i.e. the OpenTheory proof-logging kernel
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

Their open axioms are HOL's base
(the definitions of `T`, `!`, `/\`, `==>`, `?`, `\/` taken as axioms, together with `SELECT_AX`,
`BOOL_CASES_AX`, extensionality and the facts about `F` and `~`).

| file | path in the HOL4 tree | lines | sha256 |
|------|-----------------------|-------|--------|
| `bool_defs.ot.art` | `src/boss/bool_defs.ot.art` | 6575 | `c0c4b064c9a2e4e32e3512902e357c2eb1d3f1a1ae64070d709977daf899bbf0` |
| `prove_base_assums.ot.art` | `src/boss/prove_base_assums.ot.art` | 86255 | `1497c76990c2c03b743bd27e5f6fe83e0c737e4245ca409b649f072e5245d9e6` |
