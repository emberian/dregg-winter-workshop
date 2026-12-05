#!/usr/bin/env bash
# Mutation check for the lazy-MAC guard in p61_systolic_pe.v and p61_systolic_tile_4x4.v.
#
# Builds rtl/tb_p61_pe.cpp and rtl/tb_p61_tile.cpp against two variants of the PE in a fresh temporary directory:
#   real    the PE as committed                        -> both PE and 4x4 tile cosimulations must pass
#   nosat   `ovf == 127` pre-fold (guard_sat) disabled -> both PE and 4x4 tile cosimulations must fail
# Exit status 0 iff `real` passes on both and `nosat` fails on both.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
vr="$(verilator --getenv VERILATOR_ROOT)"

sat_line="wire        guard_sat = \&base_acc\[67:61\];"

variant() {
  local name=$1 dir="$work/$1"
  mkdir -p "$dir"
  cp "$here/p61_wire_reducer.v" "$here/p61_systolic_tile_4x4.v" "$here/tb_p61_pe.cpp" "$here/tb_p61_tile.cpp" "$dir/"
  case $name in
    real)  cp "$here/p61_systolic_pe.v" "$dir/" ;;
    nosat) sed "s/$sat_line/wire        guard_sat = 1'b0;/" "$here/p61_systolic_pe.v" > "$dir/p61_systolic_pe.v" ;;
  esac
  if [ "$name" != real ] && cmp -s "$here/p61_systolic_pe.v" "$dir/p61_systolic_pe.v"; then
    echo "$name: mutation did not apply" >&2
    exit 2
  fi
  (
    cd "$dir"
    verilator -Wall -Wno-fatal --cc --top-module p61_wire_reducer --prefix Vp61_wire_reducer p61_wire_reducer.v >/dev/null
    verilator -Wall -Wno-fatal --cc --top-module p61_systolic_pe --prefix Vp61_systolic_pe p61_wire_reducer.v p61_systolic_pe.v >/dev/null
    verilator -Wall -Wno-fatal --cc --top-module p61_systolic_tile_4x4 --prefix Vp61_systolic_tile_4x4 p61_wire_reducer.v p61_systolic_pe.v p61_systolic_tile_4x4.v >/dev/null
    make -s -C obj_dir -f Vp61_wire_reducer.mk >/dev/null
    make -s -C obj_dir -f Vp61_systolic_pe.mk >/dev/null
    make -s -C obj_dir -f Vp61_systolic_tile_4x4.mk >/dev/null
    echo 'double sc_time_stamp() { return 0; }' > stub.cpp
    c++ -std=c++17 -O2 -Iobj_dir -I"$vr/include" -I"$vr/include/vltstd" tb_p61_pe.cpp stub.cpp \
      obj_dir/Vp61_wire_reducer__ALL.a obj_dir/Vp61_systolic_pe__ALL.a obj_dir/libverilated.a -o tb_pe
    c++ -std=c++17 -O2 -Iobj_dir -I"$vr/include" -I"$vr/include/vltstd" tb_p61_tile.cpp stub.cpp \
      obj_dir/Vp61_systolic_tile_4x4__ALL.a obj_dir/libverilated.a -o tb_tile
  )
  local pe_rc=0 tile_rc=0
  if "$dir/tb_pe" > "$dir/pe.log" 2>&1; then pe_rc=0; else pe_rc=$?; fi
  if "$dir/tb_tile" > "$dir/tile.log" 2>&1; then tile_rc=0; else tile_rc=$?; fi
  echo "$name/pe:   exit=$pe_rc $(tail -n 1 "$dir/pe.log")"
  echo "$name/tile: exit=$tile_rc $(tail -n 1 "$dir/tile.log")"
  if [ "$name" = real ]; then
    [ "$pe_rc" -eq 0 ] && [ "$tile_rc" -eq 0 ]
  else
    [ "$pe_rc" -ne 0 ] && [ "$tile_rc" -ne 0 ]
  fi
}

variant real
if ! variant nosat; then
  echo "MUTANT SURVIVES: PE or 4x4 tile cosim passed without the ovf == 127 pre-fold" >&2
  exit 1
fi
echo "guard mutants: the pre-fold mutant is caught by both PE and 4x4 tile cosimulations"
