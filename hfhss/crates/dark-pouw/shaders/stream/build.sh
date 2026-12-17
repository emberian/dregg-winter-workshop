#!/bin/sh
# Rebuild the SPIR-V of the block kernels from the sources next to this script, into OUT_DIR (default:
# this directory). q_mask, q_rows and q_transpose are built by glslc; scan_dot.spv / scan_mad.spv by
# glslangValidator 11:16.6.0 (glslc emits other words for them).
# Usage: shaders/stream/build.sh [OUT_DIR]
set -eu
cd "$(dirname "$0")"
out=${1:-.}
mkdir -p "$out"
for spec in 256:8:256 2048:11:256 4096:12:512; do
  N=${spec%%:*}; rest=${spec#*:}; L=${rest%%:*}; W=${rest##*:}
  for k in q_mask q_rows; do
    glslc -fshader-stage=compute --target-env=vulkan1.2 -O -I. -DN=$N -DLOGN=$L -DWGS=$W $k.comp -o "$out/${k}_n$N.spv"
  done
done
glslc -fshader-stage=compute --target-env=vulkan1.2 -O -I. q_transpose.comp -o "$out/q_transpose.spv"
glslangValidator -V --target-env vulkan1.3 -I. -DUSE_DOT scan.comp -o "$out/scan_dot.spv" >/dev/null
glslangValidator -V --target-env vulkan1.3 -I. scan.comp -o "$out/scan_mad.spv" >/dev/null
