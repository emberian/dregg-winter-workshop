#!/bin/sh
# Recompile the shader sources and Merkle variants to shaders/*.spv (the crate embeds them with
# include_bytes! and builds without glslang). Requires glslangValidator and spirv-val on PATH.
# The bytes depend on the glslang release: shaders/GLSLANG_VERSION names the one that wrote them
# (glslang 14.3.0 reproduces them exactly; 16.x writes different, equally valid modules).
# Usage: tools/regenerate_spirv.sh [--check] [--out DIR]
#   --check     compile to a temp dir and compare with shaders/*.spv
#   --out DIR   write the .spv files to DIR instead of shaders/ (scripts/emit-all)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
mode=write
out=$root/shaders
while [ $# -gt 0 ]; do
    case $1 in
        --check) mode=--check ;;
        --out) out=$2; shift ;;
        *) echo "usage: tools/regenerate_spirv.sh [--check] [--out DIR]" >&2; exit 2 ;;
    esac
    shift
done
installed=$(glslangValidator --version | head -n 1)
if [ "$installed" != "$(cat "$root/shaders/GLSLANG_VERSION")" ]; then
    echo "note: $installed, shaders/GLSLANG_VERSION is $(cat "$root/shaders/GLSLANG_VERSION")" >&2
fi
mkdir -p "$out"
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
        cp "$tmp/$output.spv" "$out/$output.spv"
    fi
}
for src in "$root"/shaders/*.comp; do
    name=$(basename "$src" .comp)
    case "$name" in
        # The sidecar's prime-field kernels: one module per field (shaders/include/montfp.glsl).
        sidecar_node|sidecar_xof) ;;
        sidecar_*)
            compile "${name}_fp25519" -DFIELD_FP25519=1
            compile "${name}_bls381" -DFIELD_BLS381=1
            continue
            ;;
    esac
    compile "$name"
    case "$name" in
        merkle_leaf|merkle_node) compile "salted_$name" -DTREE_SALTED=1 ;;
    esac
    # A kernel written for both challenge fields (it includes include/bx_width.glsl): GF(2^320)
    # above, GF(2^192) here.
    if grep -q '^#include "include/bx_width.glsl"' "$src"; then
        compile "${name}_192" -DBX_LIMBS=3
    fi
done
if [ "$mode" != "--check" ] && [ "$out" = "$root/shaders" ]; then
    echo "$installed" > "$root/shaders/GLSLANG_VERSION"
fi
exit $status
