#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# The checks of this project that are runs of panzk-art, after `lake build panzk-art`. scripts/hbox_verdict.sh runs this file
# after it has built the project.
#
# PanZk.HolMeta.PanSemArticleBridge.linked_article_pan_evaluate_port has the checker's verdicts on the vendored articles as
# hypotheses. This asks the compiled checker for those that take seconds: the 101 files are those of the manifest, `min` to `sat` link over HOL's
# thirteen axioms and nothing else, and export 139 of panSem is the equation of `evaluate`. That all 101 link is the other hypothesis; it
# takes half an hour on a loaded machine and is for whoever changes the checker or an article: `articles/pancake/check.sh .lake/build/bin/panzk-art`.
set -u
cd "$(dirname "$0")/.."
art=$PWD/.lake/build/bin/panzk-art
red=0
for t in tests/refused_link_exits_nonzero.sh tests/base_name_definitions_link.sh; do
  sh "$t" "$art" || { echo "red: $t"; red=1; }
done
sh ../articles/pancake/check.sh "$art" --prelude-only || { echo "red: articles/pancake/check.sh"; red=1; }
exit $red
