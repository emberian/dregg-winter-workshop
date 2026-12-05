#!/bin/sh
# Rebuild the checked-in SPIR-V next to its source with the compiler named in ../fhe/GLSLANG_VERSION.
set -eu
cd "$(dirname "$0")"
want=$(cat ../fhe/GLSLANG_VERSION)
have=$(glslangValidator --version | head -1)
[ "$want" = "$have" ] || { echo "glslang mismatch: want '$want', have '$have'" >&2; exit 1; }
for n in 256:8 2048:11 4096:12; do
  N=${n%%:*}; L=${n##*:}
  for k in aux_col aux_dft aux_out; do
    glslangValidator -V --target-env vulkan1.3 -I../fhe -DN=$N -DLOGN=$L $k.comp -o ${k}_n$N.spv
  done
done
glslangValidator -V --target-env vulkan1.3 -I../fhe -DUSE_DOT scan.comp -o scan_dot.spv
glslangValidator -V --target-env vulkan1.3 -I../fhe scan.comp -o scan_mad.spv
