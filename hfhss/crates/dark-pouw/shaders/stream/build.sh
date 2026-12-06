#!/bin/sh
# Rebuild the checked-in SPIR-V of the block kernels next to their source. scan_dot.spv / scan_mad.spv are kept as built
# by glslangValidator 11:16.6.0 (-V --target-env vulkan1.3 -I. [-DUSE_DOT] scan.comp); glslc emits other words for them.
set -eu
cd "$(dirname "$0")"
for spec in 256:8:256 2048:11:256 4096:12:512; do
  N=${spec%%:*}; rest=${spec#*:}; L=${rest%%:*}; W=${rest##*:}
  for k in q_mask q_rows; do
    glslc -fshader-stage=compute --target-env=vulkan1.2 -O -I. -DN=$N -DLOGN=$L -DWGS=$W $k.comp -o ${k}_n$N.spv
  done
done
glslc -fshader-stage=compute --target-env=vulkan1.2 -O -I. q_transpose.comp -o q_transpose.spv
