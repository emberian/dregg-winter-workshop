# CakeML Pancake semantics as OpenTheory articles (vendored, unmodified)

These are the OpenTheory version-6 articles of CakeML's Pancake theories `panLang`, `panSem`,
`crepLang`, `crepSem` and `pan_to_crep`, and of every theory they rest on: 99 articles, from
HOL4's core library and two HOL4 examples up through CakeML's `misc`, `ast`, `asm`,
`wordLang` and the Pancake directories. Each `<thy>.ot.art.xz` is the xz-compressed
`<thy>.ot.art` of a build tree, byte for byte.

## Provenance

- HOL4: <https://github.com/emberian/HOL>, branch `otknl-export`, commit
  `d8b1015ba888f948fc10b3f2fe180cfa6ee01d12` (upstream `2faefbd57` plus the logging-kernel
  fixes listed on that branch). Built with `bin/build --otknl -k`. Later commits on the
  branch change only Holmake's handling of command-line targets, two example Holmakefiles
  and the README, not the logging kernel or any theory.
- CakeML: <https://github.com/emberian/cakeml>, branch `otknl-export`, commit
  `675dc6a70f0c9d76f8a005482b03c7692b8f4d68` (upstream `ac654a0a3` plus a README section).
  Theories built with that HOL's `Holmake`; the article of each theory of the closure with
  `Holmake <thy>.ot.art` in its directory.
- OpenTheory 1.4 (release 20230321), <https://github.com/gilith/opentheory> at `7a51b62`,
  compiled with Poly/ML 5.9.2, turned each logged `<thy>.art` into `<thy>.ot.art`
  (`opentheory info --article`).
- `collect.py` (this directory) chose and copied the files: it reads every `<thy>Theory.dat`
  of the three trees for the theory's parents, takes the ancestor closure of the five root
  theories in parents-first order, and checks every parent edge against the parent's
  `.dat` (a theory's `.dat` records the SHA-1 of each parent's `.dat`), so all 99 come from
  one consistent build.

## Files

- `ORDER`: the articles, parents first; the order to link them in.
- `MANIFEST.tsv`: per theory, the tree (`src` or `examples` of HOL4, or `cakeml`), the
  article's path in it, its line count, the sha256 of the uncompressed article, and the
  theory id (SHA-1 of its `.dat`).
- `MISSING`: theories of the closure with no article. `min` is HOL4's primitive theory.
  `bool` is not logged by the logging-kernel build: the logging kernel itself uses
  `boolTheory` to turn derived rules into primitive inferences, so `boolScript` cannot run
  under it. The theorems of `bool` that the other articles use appear in them as axioms.
- `check.sh PANZK_ART`: decompresses every article, refuses one whose sha256 differs from
  the manifest, then replays and links them in order with `panzk-art --link`.

## Naming

HOL4 constant `c` of theory `thy` is `HOL4.thy.c`, type operators likewise, except `min$=`
is `=`, `min$fun` is `->` and `min$bool` is `bool`. Some constants are introduced without
a logged definition, as the `<thy>.otd` files of the HOL4 tree direct; they are undefined
constants of their article, and their defining equations are axioms of the articles that
use them.

## Licence

HOL4 is distributed under the BSD 3-clause licence (`COPYRIGHT` at the root of the HOL4
repository, "Copyright 1985--2023 by the HOL4 CONTRIBUTORS"); CakeML under the BSD 3-clause
licence (`LICENSE` at the root of the CakeML repository). Those notices apply to the
articles derived from each.
