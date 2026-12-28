#!/bin/bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# On a pool box: does PARENT with the binary diff on stdin compile? `rust_compile_look.sh PARENT [SECONDS] < diff`
# Prints NEW <error> for what the parent does not have, then one line END red|green|none. It keeps a built tree of main,
# so an answer costs an incremental cargo check; with WARM=1 and no diff it only brings that tree to PARENT, tests of the large crates included. A generated file that is not there yet is stood in
# by an empty one, and what the compiler says of its reader is no finding.
set -u
export PATH=/root/.elan/bin:/root/.cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin HOME=/root
POOL=/srv/ws/dww; DIR=$POOL/compile-look; parent=$1; limit=${2:-75}
case $parent in *[!0-9a-f]*|'') echo 'END none bad parent'; exit 2;; esac
if [ "${3:-}" != inside ]; then
  mkdir -p "$DIR"; patch=$(mktemp "$DIR/patch.XXXXXX"); trap 'rm -f "$patch"' EXIT; cat > "$patch"
  tree=$DIR/1; exec 9> "$DIR/1.lock"
  flock -w 2 9 || { echo 'END none busy'; exit 0; }
  if [ ! -d "$tree" ]; then
    [ "$(df --output=avail -BG "$POOL" | tail -1 | tr -dc 0-9)" -ge 60 ] || { echo 'END none low disk'; exit 0; }
    btrfs subvolume snapshot "$(readlink -f $POOL/current)" "$tree" > /dev/null || { echo 'END none no tree'; exit 0; }
  fi
  mkdir -p /w/dww
  systemd-run --system --scope --quiet --collect --slice=lblookc.slice -p MemoryMax=40G -p MemorySwapMax=0 -p CPUQuota=1600% -p CPUWeight=400 \
    -p RuntimeMaxSec=$((limit + 20)) unshare -m --propagation private bash -c 'mount --bind "$1" /w/dww && cd /w/dww && exec bash "$2" "$3" "$4" inside < "$5"' \
    look "$tree" "$(readlink -f "$0")" "$parent" "$limit" "$patch" 9>&-
  [ $? -lt 128 ] || echo 'END none out of time or memory'
  exit 0
fi
# The parallel front end of rustc, which only these throw-away checks use.
export RUSTC_BOOTSTRAP=1 CARGO_INCREMENTAL=1 CARGO_PROFILE_DEV_DEBUG=0 RUSTC_WRAPPER= CARGO_TERM_COLOR=never CARGO_NET_RETRY=1
end() { echo "END $* ${SECONDS} s"; exit 0; }
git config --global --get-all safe.directory | grep -qxF '*' || git config --global --add safe.directory '*'
cat > .lb-look.patch
at() { git checkout -q -f "$1" 2>/dev/null || { timeout 20 git fetch -q origin main && git checkout -q -f "$1"; }; }
at "$parent" || end none no parent
# Files that an earlier question added.
drop_added() { xargs -0r git ls-files -z --others -- < .lb-look.added | xargs -0r rm -f --; }
touch .lb-look.added; drop_added
: > .lb-look.added
if [ -s .lb-look.patch ]; then
  git apply --numstat -z .lb-look.patch | sed -z 's/^[^\t]*\t[^\t]*\t//' > .lb-look.added
  drop_added # what a question that was cut off left at these paths
  git apply --whitespace=nowarn .lb-look.patch || end none the diff does not apply
fi
# First the libraries and programs of the workspace, then in the time that is left the tests of the crates that the diff touches: two of the first three
# breaks after this look began were in tests (2026-12-27).
what=(--workspace)
check() { timeout $((limit - SECONDS > 1 ? limit - SECONDS : 1)) cargo check --config 'target.x86_64-unknown-linux-gnu.rustflags=["-Zthreads=8"]' --locked "${what[@]}" --keep-going -j 12 --message-format short 2>&1; }
errors() { # Findings of a full run into $1, without places; 1 when it did not finish.
  local o rc f x p n i
  : > .lb-look.readers
  for i in 1 2 3 4 5 6 7 8; do
    o=$(check); rc=$?; [ $rc != 124 ] || return 1
    f=$(grep -oE "couldn't read .[^\`]+\`" <<< "$o" | sed "s/^couldn't read .//; s/.$//" | grep -v '\.rs$' | sort -u); n=0
    for x in $f; do p=$(realpath -m "$x"); case $p in /w/dww/*) [ -e "$p" ] || { mkdir -p "${p%/*}"; : > "$p"; n=1; }
      grep -F "$x" <<< "$o" | cut -d: -f1 >> .lb-look.readers;; esac; done
    [ $n = 1 ] || break
  done
  grep -E '^[^ :]+\.rs:[0-9]+:[0-9]+: error' <<< "$o" | grep -vFf <(sort -u .lb-look.readers | sed 's/$/:/;/^:$/d') | sort -u > "$1"
  [ $rc = 0 ] || [ -s "$1" ] || { grep -E '^error' <<< "$o" | head -3; return 1; }
}
errors .lb-look.new || end none did not finish
if [ ! -s .lb-look.new ]; then
  crates=$(tr '\0' '\n' < .lb-look.added | grep '\.rs$' | while read -r f; do d=${f%/*}; while [ ! -f "$d/Cargo.toml" ] && [[ $d == */* ]]; do d=${d%/*}; done
    grep -qF "\"$d\"," <(sed '/^exclude/,$d' Cargo.toml) && sed -n 's/^name *= *"\(.*\)"/\1/p' "$d/Cargo.toml" | head -1; done | sort -u)
  [ -z "${WARM:-}" ] || crates="panzk-ledger solana-squared-runtime solana-squared-node panzk-zkvm"
  at=$SECONDS
  # One crate at a time: cargo joins the features of what it is asked for together, and another set is another build.
  for c in $crates; do what=(-p "$c" --tests); errors .lb-look.new || end green "without the tests of $c, which did not finish (the rest took $at s);"; [ ! -s .lb-look.new ] || break; done
  [ -s .lb-look.new ] || end green "${crates:+with the tests of $(echo $crates) (the rest took $at s);}"
fi
# Something does not compile. What the parent has already is not this change's.
git apply -R --whitespace=nowarn .lb-look.patch 2>/dev/null; at "$parent" && errors .lb-look.old || end none did not finish on the parent
bare() { sed -E 's/^([^:]+):[0-9]+:[0-9]+:/\1:/' "$1"; }
found=$(paste -d'\t' <(bare .lb-look.new) .lb-look.new | awk -F'\t' '!new{old[$0]++;next} old[$1]-- > 0 {next} {print "NEW " $2}' <(bare .lb-look.old) new=1 -)
[ -n "$found" ] || end green but for what the parent has
printf '%s\n' "$found" | head -20; end red
