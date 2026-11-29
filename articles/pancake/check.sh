#!/bin/sh
# Decompress the vendored articles, check each against its sha256 in MANIFEST.tsv,
# then replay and link them with panzk-art in ORDER.
# usage: articles/pancake/check.sh PANZK_ART_BINARY
# Exit status is panzk-art's (0: all checked and linked with no open axiom,
# 1: a checker or link failure, 3: all checked and linked, some axioms open),
# or 1 if an article does not match its manifest entry.
set -eu
art=${1:?usage: check.sh PANZK_ART_BINARY}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
files=""
while read -r f; do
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
# shellcheck disable=SC2086
set +e
"$art" --link $files
status=$?
exit $status
