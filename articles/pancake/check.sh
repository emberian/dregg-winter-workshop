#!/bin/sh
# Decompress the vendored articles, check each against its sha256 in MANIFEST.tsv,
# verify the `min` + `bool` OpenTheory v6 prelude links unconditionally (`BASE`, exit 0),
# then replay, port-check (`panSem.ot.art` export [139]), and link all 101 articles in ORDER.
#
# usage:
#   articles/pancake/check.sh PANZK_ART_BINARY [--prelude-only]
#
# Exit status:
#   0: all checked, port-checked, and linked with every open axiom in bool_defs
#   1: sha256 mismatch, checker/port-check failure, prelude non-BASE failure, or link refusal
#   3: all 101 articles checked, port-checked, and VLINK verified, with non-bool_defs axioms
#      remaining open (reported explicitly under RESIDUAL via linkFastSem_residual_sound)
set -eu
art=${1:?usage: check.sh PANZK_ART_BINARY [--prelude-only]}
mode=${2:-full}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

if [ -s "$here/MISSING" ]; then
  echo "articles/pancake/MISSING is non-empty:" >&2
  cat "$here/MISSING" >&2
  exit 1
fi

files=""
while read -r f; do
  [ -n "$f" ] || continue
  base=${f%.xz}
  thy=${base%.ot.art}
  xz -dc "$here/$f" > "$tmp/$base"
  want=$(awk -F '\t' -v t="$thy" '$1 == t { print $5 }' "$here/MANIFEST.tsv")
  got=$( (sha256sum "$tmp/$base" 2>/dev/null || shasum -a 256 "$tmp/$base") | cut -d' ' -f1)
  if [ -z "$want" ] || [ "$want" != "$got" ]; then
    echo "sha256 mismatch for $base: manifest '$want', file $got" >&2
    exit 1
  fi
  files="$files $tmp/$base"
done < "$here/ORDER"

# 1. Verify the `min` + `bool` prelude + `marker` + `normalForms` + `sat` closure links
# unconditionally with BASE (`linkFastSem_bool`, exit 0 — zero non-BoolDefs axioms!).
"$art" --link "$tmp/min.ot.art" "$tmp/bool.ot.art" "$tmp/marker.ot.art" \
  "$tmp/normalForms.ot.art" "$tmp/sat.ot.art"

if [ "$mode" = "--prelude-only" ]; then
  "$art" --check-port "$tmp/panSem.ot.art"
  exit 0
fi

# 2. Replay, port-check (`panSem.ot.art` export [139]), and semantically link all 101 articles.
# shellcheck disable=SC2086
set +e
"$art" --link --check-port $files
status=$?
exit $status
