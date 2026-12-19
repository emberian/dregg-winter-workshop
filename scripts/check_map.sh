#!/usr/bin/env bash
# Checks docs/map/map.html against the tree: every repository path in a `paths: [...]`
# array of the page's data must be tracked by git, and every commit hash named anywhere
# in the data must be a commit. The block between /* EXTERNAL BEGIN */ and
# /* EXTERNAL END */ (forks, relatives, report files outside the repository) is skipped.
# Every `src:` and `ext:` id the data uses must be defined in that block. Lowercase tokens of
# 7 to 40 hex characters with a digit and a letter are read as commits: write names such as
# Ed25519 with their capital.
#
#   scripts/check_map.sh [page]        exit 0 when everything resolves, 1 otherwise
set -euo pipefail

root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
page=${1:-$root/docs/map/map.html}
[ -f "$page" ] || { echo "check_map: no page at $page" >&2; exit 1; }

all=$(awk '/\/\* DATA BEGIN \*\//{f=1; next} /\/\* DATA END \*\//{f=0} f' "$page")
[ -n "$all" ] || { echo "check_map: no DATA BEGIN / DATA END block in $page" >&2; exit 1; }
ext=$(printf '%s\n' "$all" | awk '/\/\* EXTERNAL BEGIN \*\//{f=1; next} /\/\* EXTERNAL END \*\//{f=0} f')
[ -n "$ext" ] || { echo "check_map: no EXTERNAL block in the data" >&2; exit 1; }
data=$(printf '%s\n' "$all" | awk '/\/\* EXTERNAL BEGIN \*\//{s=1; next} /\/\* EXTERNAL END \*\//{s=0; next} !s')

bad=0

# Strings inside every `key: [ ... ]` array on one line, one per output line.
array_items() {
  printf '%s\n' "$data" | grep -oE "$1: *\\[[^]]*\\]" | grep -oE '"[^"]*"' | sed 's/^"//; s/"$//' || true
}

paths=$(array_items paths | sort -u)
npaths=0
while IFS= read -r p; do
  [ -n "$p" ] || continue
  npaths=$((npaths + 1))
  case "$p" in
    /*|~*|http*|..*) echo "check_map: path outside the repository in a paths array: $p" >&2; bad=1; continue ;;
  esac
  if [ -z "$(git -C "$root" ls-files -- "$p" | head -n 1)" ]; then
    echo "check_map: not in the tree: $p" >&2; bad=1
  fi
done <<< "$paths"

# Every token of 7 to 40 lowercase hex characters with at least one digit and one letter.
hashes=$(printf '%s\n' "$data" \
  | awk '{ n = split($0, t, /[^0-9A-Za-z_]+/); for (i = 1; i <= n; i++) print t[i] }' \
  | grep -xE '[0-9a-f]{7,40}' | grep '[a-f]' | grep '[0-9]' | sort -u || true)
nhashes=0
while IFS= read -r h; do
  [ -n "$h" ] || continue
  nhashes=$((nhashes + 1))
  if ! git -C "$root" cat-file -e "$h^{commit}" 2>/dev/null; then
    echo "check_map: not a commit: $h" >&2; bad=1
  fi
done <<< "$hashes"

# Every hash in a commits array is at least 7 characters (shorter ones escape the scan above).
while IFS= read -r h; do
  [ -n "$h" ] || continue
  [ ${#h} -ge 7 ] || { echo "check_map: commit too short to check: $h" >&2; bad=1; }
done <<< "$(array_items commits)"

# Ids used by src: and ext: are defined in the EXTERNAL block.
defined=$(printf '%s\n' "$ext" | grep -oE 'id: *"[^"]*"' | sed 's/.*"\(.*\)"/\1/' | sort -u)
used_src=$(printf '%s\n' "$data" | grep -oE 'src: *"[^"]*"' | sed 's/.*"\(.*\)"/\1/' || true)
used_ext=$(array_items ext)
while IFS= read -r id; do
  [ -n "$id" ] || continue
  if ! printf '%s\n' "$defined" | grep -qxF "$id"; then
    echo "check_map: id used but not defined in the EXTERNAL block: $id" >&2; bad=1
  fi
done <<< "$(printf '%s\n%s\n' "$used_src" "$used_ext" | sort -u)"

if [ "$bad" -ne 0 ]; then
  echo "check_map: FAILED ($npaths paths, $nhashes commits checked)" >&2
  exit 1
fi
echo "check_map: ok ($npaths paths in the tree, $nhashes commits, external ids defined)"
