#!/usr/bin/env bash
# One line per Lean file under ROOT: line count, path, first line of its header comment.
#   scripts/lean_tree_map.sh [ROOT] > map.txt      (ROOT defaults to the repository)
# Read a directory's lines before deciding the tree lacks something. A header is its author's
# description, not a checked fact: open the file for what a theorem says.
set -euo pipefail
root="${1:-$(git -C "$(dirname "$0")" rev-parse --show-toplevel)}"
cd "$root"
find . -name '*.lean' -not -path '*/.lake/*' -not -path '*/node_modules/*' -not -path '*/target/*' | sort |
while IFS= read -r f; do
  [ -f "$f" ] || continue
  title=$(awk '/^\/-[!-]?/{p=1} p && !/^\/-[!-]?[ ]*$/ && !/^[ ]*$/ && !/^-\/$/ {gsub(/^\/-[!-]?[ ]*/,""); gsub(/^#+ */,""); print; exit}' "$f" | cut -c1-150)
  printf '%6d  %s  | %s\n' "$(wc -l < "$f")" "${f#./}" "$title"
done
