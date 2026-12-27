#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# A clean-machine build of the programs and circuits that a `--vault checks` network runs, by the steps of docs/guide/localnet.md.
#   scripts/clean-build.sh <commit> <empty directory>       THREADS=8 by default. The results are in <directory>/out.
# It goes on after a step that failed, names it, and ends with 1. Linux on x86-64, with a C compiler, Python 3.11, Git, rsync, curl and GNU coreutils and findutils.
set -uo pipefail
C=${1:?a commit}; mkdir -p "${2:?an empty directory}"; W=$(cd "$2" && pwd) || exit 2; BAD=0; SELF=$(cd "$(dirname "$0")" && pwd)/$(basename "$0"); T=${THREADS:-8}
if [ -z "${CLEAN_INNER:-}" ] && [ -n "$(ls -A "$W")" ]; then echo "$W is not empty" >&2; exit 2; fi
mkdir -p "$W/home" "$W/tmp" "$W/out" && cd "$W" || exit 2
say(){ echo "$(date -u +%FT%TZ) $*" | tee -a "$W/out/steps.log"; }
step(){ local n=$1 rc; shift; say "begin $n"; "$@" >"$W/out/$n.log" 2>&1; rc=$?; if [ $rc = 0 ]; then say "ok $n"; else BAD=1; say "FAILED $n ($rc)"; tail -n 30 "$W/out/$n.log" >>"$W/out/steps.log"; return 1; fi; }
if [ -z "${CLEAN_INNER:-}" ]; then
  exec env -i CLEAN_INNER=1 THREADS="$T" HOME="$W/home" TMPDIR="$W/tmp" PATH=/usr/local/sbin:/usr/sbin:/sbin:/usr/bin:/bin LANG=C.UTF-8 TERM=dumb bash "$SELF" "$C" "$W"
fi
{ uname -srm; . /etc/os-release; echo "$PRETTY_NAME"; gcc --version | head -1; clang --version 2>/dev/null | head -1; python3 --version; git --version; nproc; free -g | sed -n 2p; } >out/machine.txt 2>&1
say "commit $C"
step rustup bash -o pipefail -c 'curl -sSf https://sh.rustup.rs | sh -s -- -y' || exit 1
step elan bash -o pipefail -c 'curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y' || exit 1
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH" CARGO_BUILD_JOBS=$T RAYON_NUM_THREADS=$T LEAN_NUM_THREADS=$T
step clone git clone https://github.com/emberian/dregg-winter-workshop repo || exit 1
cd repo || exit 1; step checkout git checkout --detach "$C" || exit 1
step sbf-tool cargo install --locked cargo-build-sbf --version 4.0.0
step sbf-vault bash -c 'cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked'
step sbf-notes bash -c 'cd dsig-v2/crates/dsig-solana-sbf && cargo build-sbf --arch v3 -- --locked'
digest_sbf(){ sha256sum dsig-v2/crates/{solana-squared-sbf,dsig-solana-sbf}/target/deploy/*.so >"$W/out/sbf.sha256"; }
step digest-sbf digest_sbf
# trampoline.so, the third program of such a network, is one of what these jobs write.
step emit scripts/emit-all -j 2 --run solana-squared-node
digest_artifacts(){
  local p
  scripts/emit-all --outputs --run solana-squared-node >"$W/out/outputs.txt" || return 1
  while read -r p; do if [ -d "$p" ]; then find "$p" -type f || return 1; else echo "$p"; fi; done <"$W/out/outputs.txt" >"$W/out/files.all" || return 1
  sort -u "$W/out/files.all" >"$W/out/files.txt" || return 1
  [ -s "$W/out/files.txt" ] && xargs -d '\n' sha256sum <"$W/out/files.txt" >"$W/out/artifacts.sha256"
}
step digest-artifacts digest_artifacts
step node env SSQ_COMMIT="$C" cargo build --release --locked -p solana-squared-node
digest_node(){ sha256sum target/release/solana-squared >"$W/out/node.sha256"; }
step digest-node digest_node
git status --porcelain | head -50 >"$W/out/dirty.txt"
du -sh "$W/repo" "$W/home" >"$W/out/size.txt"
if [ $BAD = 0 ]; then say done; else say "done, with failures"; exit 1; fi
