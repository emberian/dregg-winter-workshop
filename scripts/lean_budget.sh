#!/usr/bin/env bash
# Per-module memory and time of Lean builds, and the modules over budget by name and owner.
#
#   scripts/lean_budget.sh env <project-dir> <cache-dir>
#       Prints `export LEAN_SYSROOT=... LAKE_OVERRIDE_LEAN=1` for the project's toolchain. Under
#       that environment Lake runs a `lean` that is the toolchain's own binary wrapped in
#       /usr/bin/time: with LEAN_BUDGET_LOG set, every module Lake compiles appends one line
#       (cwd, source, wall s, peak KiB, exit code) to that file. Lake's traces are unchanged, so
#       nothing rebuilds because of the wrapper. The wrapped sysroot (symlinks to the toolchain
#       plus the wrapper) is made once per toolchain under <cache-dir>. With LEAN_MODULE_THREADS
#       set, each module's lean runs with that many threads while Lake itself keeps
#       LEAN_NUM_THREADS, the size of its own pool and so the number of modules built at once.
#   scripts/lean_budget.sh report <log> <tree-root> [--mb 2048] [--mb-mathlib 4608] [--s 60]
#       Prints each module over its limits, worst first: peak MiB, wall s, repo-relative path, the
#       module's memory limit, owner (scripts/integrator-owners.tsv, longest prefix) and, in a git
#       checkout, the last commit that touched it. Exit 0 when none is over, 3 otherwise.
#
# The budget is ember's (2026-12-17): every module checks in under a minute, and under 2 GB of
# peak memory, or under 4.5 GB (2 GB + 2.5 GB) when its imports reach Mathlib: importing Mathlib
# alone peaks near 2.4 GB. A module's imports reach Mathlib when its Lake project depends on it:
# the project's lake-manifest.json lists a package named mathlib (dsig-v2/lean-real,
# hfhss/lean-real and dsig-v2/lean-proximity tonight).
# Wall time under a parallel `lake build` includes waiting for cores; peak memory does not.
set -euo pipefail
cmd=${1:-}; shift || true
case $cmd in
env)
  proj=$1 cache=$2
  tc=$(tr -d '[:space:]' < "$proj/lean-toolchain")
  name=$(printf '%s' "$tc" | sed 's#/#--#g; s#:#---#g')
  real=${ELAN_HOME:-$HOME/.elan}/toolchains/$name
  [ -x "$real/bin/lean" ] || { echo "lean_budget: no toolchain $real" >&2; exit 2; }
  sys=$cache/$name
  if [ ! -x "$sys/bin/lean" ] || [ "$(readlink "$sys/lib")" != "$real/lib" ] || ! grep -q LEAN_MODULE_THREADS "$sys/bin/lean"; then
    tmp=$(mktemp -d "$cache.XXXXXX" 2>/dev/null || { mkdir -p "$cache"; mktemp -d "$cache/.tmp.XXXXXX"; })
    mkdir -p "$tmp/bin"
    for d in "$real"/*; do [ "$(basename "$d")" = bin ] || ln -s "$d" "$tmp/$(basename "$d")"; done
    for b in "$real"/bin/*; do [ "$(basename "$b")" = lean ] || ln -s "$b" "$tmp/bin/$(basename "$b")"; done
    cat > "$tmp/bin/lean" <<EOF
#!/bin/sh
real='$real/bin/lean'
[ -n "\${LEAN_MODULE_THREADS:-}" ] && export LEAN_NUM_THREADS="\$LEAN_MODULE_THREADS"
[ -n "\${LEAN_BUDGET_LOG:-}" ] || exec "\$real" "\$@"
src=; for a in "\$@"; do case \$a in *.lean) src=\$a ;; esac; done
[ -n "\$src" ] || exec "\$real" "\$@"
t=\$(mktemp)
/usr/bin/time -o "\$t" -f '%e	%M' "\$real" "\$@"; rc=\$?
printf '%s\t%s\t%s\t%s\n' "\$PWD" "\$src" "\$(tail -1 "\$t")" "\$rc" >> "\$LEAN_BUDGET_LOG"
rm -f "\$t"; exit \$rc
EOF
    chmod +x "$tmp/bin/lean"
    mkdir -p "$cache"; rm -rf "$sys"; mv "$tmp" "$sys"
  fi
  echo "export LEAN_SYSROOT='$sys' LAKE_OVERRIDE_LEAN=1"
  ;;
report)
  log=$1 root=${2%/}; shift 2
  mb=2048 mbm=4608 s=60
  while [ $# -gt 0 ]; do case $1 in --mb) mb=$2; shift 2 ;; --mb-mathlib) mbm=$2; shift 2 ;; --s) s=$2; shift 2 ;; *) shift ;; esac; done
  repo=$(cd "$(dirname "$0")/.." && pwd)
  owners=$repo/scripts/integrator-owners.tsv
  # Lake projects whose manifest lists mathlib (repo-relative directories, space separated).
  mathlib=$(cd "$repo" && for m in $(git ls-files '*lake-manifest.json' 2>/dev/null); do
      grep -q '"name": *"mathlib"' "$m" && printf '%s ' "$(dirname "$m")"; done || true)
  over=$(awk -F'\t' -v mb="$mb" -v mbm="$mbm" -v s="$s" -v root="$root/" -v ml="$mathlib" '
    BEGIN { n = split(ml, a, " "); for (i = 1; i <= n; i++) isml[a[i]] = 1 }
    { src=$2; if (substr(src,1,1) != "/") src=$1 "/" src; if (index(src, root) == 1) src = substr(src, length(root) + 1)
      proj=$1; if (index(proj, root) == 1) proj = substr(proj, length(root) + 1)
      lim = (proj in isml) ? mbm : mb
      m=int($4/1024); if (m > lim || $3+0 > s) printf "%d\t%.0f\t%s\t%s\t%d\n", m, $3, src, $5, lim }' "$log" |
    sort -t'	' -k1,1nr -k2,2nr | awk -F'\t' '!seen[$3]++')
  [ -n "$over" ] || exit 0
  printf '%s\n' "$over" | while IFS=$'\t' read -r m w f rc lim; do
    lane=$(grep -v '^#' "$owners" 2>/dev/null | awk -F'\t' -v f="$f" 'index(f,$1)==1 && length($1)>n {n=length($1); l=$2} END{print l}' || true)
    last=$(git -C "$repo" log -1 --format='%h %ad %s' --date=format:%m-%d -- "$f" 2>/dev/null | cut -c1-70 || true)
    printf '%6d MiB %5ss  %s  limit %d MiB  owner %s  rc %s  last %s\n' "$m" "$w" "$f" "$lim" "${lane:--}" "$rc" "${last:--}"
  done
  exit 3
  ;;
*) sed -n '2,23p' "$0" >&2; exit 2 ;;
esac
