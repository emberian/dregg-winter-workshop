#!/bin/sh
# Recompile shaders/fhe/*.comp to shaders/fhe/*.spv (checked in; the crate embeds them with include_bytes!
# and builds without glslang). Requires glslangValidator and spirv-val on PATH, at the version recorded in
# shaders/fhe/GLSLANG_VERSION.
# Usage: tools/regenerate_spirv.sh [--check]   (--check: compile to a temp dir and compare)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
dir="$root/shaders/fhe"
mode=${1:-write}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
if [ "$mode" = "--check" ] && [ "$(glslangValidator --version | head -n 1)" != "$(cat "$dir/GLSLANG_VERSION")" ]; then
    echo "glslang version differs from shaders/fhe/GLSLANG_VERSION" >&2
    exit 2
fi
for src in "$dir"/*.comp; do
    name=$(basename "$src" .comp)
    glslangValidator -V --target-env vulkan1.2 -I"$dir" "$src" -o "$tmp/$name.spv" >/dev/null
    spirv-val --target-env vulkan1.2 "$tmp/$name.spv"
    if [ "$mode" = "--check" ]; then
        if ! cmp -s "$tmp/$name.spv" "$dir/$name.spv"; then
            echo "stale: shaders/fhe/$name.spv" >&2
            status=1
        fi
    else
        cp "$tmp/$name.spv" "$dir/$name.spv"
    fi
done
if [ "$mode" != "--check" ]; then
    glslangValidator --version | head -n 1 > "$dir/GLSLANG_VERSION"
fi
exit $status
