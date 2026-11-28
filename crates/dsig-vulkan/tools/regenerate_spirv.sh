#!/bin/sh
# Recompile every shaders/*.comp to shaders/*.spv (checked in; the crate embeds them with
# include_bytes! and builds without glslang). Requires glslangValidator and spirv-val on PATH.
# Usage: tools/regenerate_spirv.sh [--check]   (--check: compile to a temp dir and compare)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-write}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for src in "$root"/shaders/*.comp; do
    name=$(basename "$src" .comp)
    glslangValidator -V --target-env vulkan1.2 -I"$root/shaders" "$src" -o "$tmp/$name.spv" >/dev/null
    spirv-val --target-env vulkan1.2 "$tmp/$name.spv"
    if [ "$mode" = "--check" ]; then
        if ! cmp -s "$tmp/$name.spv" "$root/shaders/$name.spv"; then
            echo "stale: shaders/$name.spv" >&2
            status=1
        fi
    else
        cp "$tmp/$name.spv" "$root/shaders/$name.spv"
    fi
done
if [ "$mode" != "--check" ]; then
    glslangValidator --version | head -n 1 > "$root/shaders/GLSLANG_VERSION"
fi
exit $status
