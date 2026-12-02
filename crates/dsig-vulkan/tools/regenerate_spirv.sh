#!/bin/sh
# Recompile the shader sources and Merkle variants to shaders/*.spv (checked in; the crate embeds them with
# include_bytes! and builds without glslang). Requires glslangValidator and spirv-val on PATH.
# Usage: tools/regenerate_spirv.sh [--check]   (--check: compile to a temp dir and compare)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-write}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
compile() {
    output=$1
    shift
    glslangValidator -V --target-env vulkan1.2 -I"$root/shaders" "$@" "$src" -o "$tmp/$output.spv" >/dev/null
    spirv-val --target-env vulkan1.2 "$tmp/$output.spv"
    if [ "$mode" = "--check" ]; then
        if ! cmp -s "$tmp/$output.spv" "$root/shaders/$output.spv"; then
            echo "stale: shaders/$output.spv" >&2
            status=1
        fi
    else
        cp "$tmp/$output.spv" "$root/shaders/$output.spv"
    fi
}
for src in "$root"/shaders/*.comp; do
    name=$(basename "$src" .comp)
    compile "$name"
    case "$name" in
        merkle_leaf|merkle_node) compile "salted_$name" -DTREE_SALTED=1 ;;
    esac
done
if [ "$mode" != "--check" ]; then
    glslangValidator --version | head -n 1 > "$root/shaders/GLSLANG_VERSION"
fi
exit $status
