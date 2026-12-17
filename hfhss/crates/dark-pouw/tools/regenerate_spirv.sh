#!/bin/sh
# Recompile shaders/fhe/*.comp to shaders/fhe/*.spv as SPIR-V 1.5 for Vulkan 1.2 (the crate embeds them
# with include_bytes! and builds without glslang). Requires glslangValidator and spirv-val on PATH, at the
# version recorded in shaders/fhe/GLSLANG_VERSION.
# Usage: tools/regenerate_spirv.sh [--check | --out DIR]
#   --check     compile to a temp dir and compare with shaders/fhe/*.spv
#   --out DIR   write the .spv files to DIR (scripts/emit-all); shaders/fhe is not touched
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
dir="$root/shaders/fhe"
mode=${1:-write}
out=$dir
if [ "$mode" = "--out" ]; then
    out=${2:?usage: tools/regenerate_spirv.sh --out DIR}
    mkdir -p "$out"
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
if [ "$mode" != "write" ] && [ "$(glslangValidator --version | head -n 1)" != "$(cat "$dir/GLSLANG_VERSION")" ]; then
    echo "glslang version differs from shaders/fhe/GLSLANG_VERSION" >&2
    exit 2
fi
for src in "$dir"/*.comp; do
    name=$(basename "$src" .comp)
    glslangValidator -V --target-env vulkan1.2 -I"$dir" "$src" -o "$tmp/$name.spv" >/dev/null
    spirv-val --target-env vulkan1.2 "$tmp/$name.spv"
    # Header word 1 is the SPIR-V version, little-endian 0x00MMmm00. Vulkan 1.2 accepts at most 1.5, and
    # GpuFhe::new loads these modules on Vulkan 1.2 devices.
    version=$(od -An -tx1 -j4 -N4 "$tmp/$name.spv" | tr -d ' \n')
    if [ "$version" != "00050100" ]; then
        echo "shaders/fhe/$name.spv: SPIR-V version bytes $version, expected 00050100 (1.5)" >&2
        exit 3
    fi
    if [ "$mode" = "--check" ]; then
        if ! cmp -s "$tmp/$name.spv" "$dir/$name.spv"; then
            echo "stale: shaders/fhe/$name.spv" >&2
            status=1
        fi
    else
        cp "$tmp/$name.spv" "$out/$name.spv"
    fi
done
if [ "$mode" = "write" ]; then
    glslangValidator --version | head -n 1 > "$dir/GLSLANG_VERSION"
fi
exit $status
