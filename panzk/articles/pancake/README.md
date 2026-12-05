# CakeML Pancake semantics as OpenTheory articles

These are the OpenTheory version-6 articles of CakeML's Pancake theories `panLang`, `panSem`,
`crepLang`, `crepSem` and `pan_to_crep`, and of every theory they rest on: **101 articles** in
total — 2 self-contained kernel-verified OpenTheory v6 prelude articles (`min.ot.art.xz`,
`bool.ot.art.xz`) followed by 99 unmodified upstream articles from HOL4's core library and two
HOL4 examples up through CakeML's `misc`, `ast`, `asm`, `wordLang` and the Pancake directories.
Each of the 99 upstream `<thy>.ot.art.xz` files is the xz-compressed `<thy>.ot.art` of a build
tree, byte for byte.

## Provenance

- **Prelude (`min.ot.art.xz`, `bool.ot.art.xz`)**: generated deterministically by `gen_prelude.py`
  (this directory) using only OpenTheory version-6 primitive inferences (`refl`, `sym`, `trans`,
  `betaConv`, `appThm`, `absThm`, `eqMp`, `deductAntisym`, `assume`, `proveHyp`, `subst`,
  `defineConst`, `defineTypeOp`).
  - `min` is HOL4's primitive theory (primitive types `bool`, `->`, `ind`; primitive constants
    `=`, `HOL4.min.==>`, `HOL4.min.@`; no HOL4 `.sml` script). `min.ot.art.xz` exports primitive
    reflexivity with **0 open axioms**.
  - `bool` (`boolScript.sml`) cannot be logged by HOL4's logging kernel because `loggingHolKernel`
    uses `boolTheory` internally. `bool.ot.art.xz` defines all 16 non-base `HOL4.bool.*` constants
    (`IN`, `LET`, `literal_case`, `COND`, `ONE_ONE`, `ONTO`, `TYPE_DEFINITION`, `?!`, `DATATYPE`,
    `ARB`, `RES_FORALL`, `RES_EXISTS`, `RES_EXISTS_UNIQUE`, `RES_SELECT`, `RES_ABSTRACT`,
    `the_value`) via `defineConst`, defines `HOL4.bool.itself` via `defineTypeOp`, and proves 156
    `HOL4.bool` theorems strictly from the 13 base axioms of `PanZk.HolMeta.BoolDefs.axioms`.
  - Verified unconditionally by `panzk-art --link` (`BASE`, exit 0 — `LinkFastSem.linkFastSem_bool`
    applies with 0 residual axioms, including across `min` + `bool` + `marker` + `normalForms` +
    `sat`!).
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
- `collect.py` (this directory) chose and copied the 99 upstream files: it reads every
  `<thy>Theory.dat` of the three trees for the theory's parents, takes the ancestor closure of
  the five root theories in parents-first order, and checks every parent edge against the parent's
  `.dat` (a theory's `.dat` records the SHA-1 of each parent's `.dat`), so all 99 come from
  one consistent build.

## Files

- `ORDER`: all 101 articles, parents first (`min`, `bool`, then the 99 upstream articles); the
  order to link them in.
- `MANIFEST.tsv`: per theory, the tree (`prelude`, `src` or `examples` of HOL4, or `cakeml`),
  the article's path, its line count, the sha256 of the uncompressed article, and the theory id.
- `MISSING`: empty (0 missing theories — `min` and `bool` are closed by the OpenTheory v6
  prelude articles above).
- `check.sh PANZK_ART [--prelude-only]`: checks that `MISSING` is empty, decompresses every
  article and checks its sha256 against `MANIFEST.tsv`, verifies that `min` + `bool` + `marker` +
  `normalForms` + `sat` links unconditionally (`BASE`, exit 0), verifies the exact `panSem.ot.art`
  export `[139]` port check (`--check-port`), and replays + semantically links all 101 articles
  in order with `panzk-art --link --check-port`.
  Linking the full 101-article closure reduces `LINK` open axioms by **95.4%** (`4,667 → 214`),
  `VLINK` open axioms by **95.9%** (`270,967 → 11,107`, `definitions=3462` with `3332` `cdefs` and
  `130` `tdefs`), and `RESIDUAL` non-`bool_defs` open axioms by **94.3%** (`180,297 → 10,193`,
  `stdBaseDischarged=914`, `distinctResidual=148` upstream `.otd` axioms — discharging every logical
  `HOL4.bool` theorem and defining all 16 `HOL4.bool.*` constants + `HOL4.bool.itself`; `panLang`
  and `pan_common` link with `open=0`, and `panSem` has only 3 open `.otd` size equations
  `prog_size`/`shape_size`/`exp_size`).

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
