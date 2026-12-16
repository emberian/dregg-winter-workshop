#!/usr/bin/env bash
# Read a receiver-chosen checkout. Build the client and schedule adapter in a fresh directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
fork=$(cd "${1:?usage: build.sh FORK NEW_OUTPUT}" && pwd)
out=${2:?supply a fresh private output directory}
mkdir "$out"
cd "$out"
export SWARM_MEM_MAX=${SWARM_MEM_MAX:-3G}
runner=()
if command -v swarm-build >/dev/null; then runner=(swarm-build); fi
# The module exposes advance and its own standalone Run10 main. Drop only the latter.
sed '/^def main :/d' "$fork/client/CertifiedBank.lean" > CertifiedLib.lean
cp "$here/Schedule.lean" .
flags=(-I "$fork/rt" -I "$fork/lib" -I "$fork/client")
"${runner[@]}" "$fork/bootstrap/leanc" "${flags[@]}" -I . -o schedule Schedule.lean
"${runner[@]}" "$fork/bootstrap/leanc" --whole "${flags[@]}" -o checked "$fork/client/Main.lean"
