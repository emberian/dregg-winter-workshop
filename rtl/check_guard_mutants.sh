#!/usr/bin/env bash
# Mutation check for the lazy-MAC guard in p61_systolic_pe.v.
#
# Builds rtl/tb_p61_pe.cpp against three variants of the PE in a fresh temporary directory:
#   real    the PE as committed                        -> the cosimulation must pass
#   nosat   `ovf == 127` pre-fold (guard_sat) disabled  -> the cosimulation must fail
#   nocnt   7-bit MAC counter fold (cnt_fold) disabled  -> reported; the pre-fold alone keeps the
#                                                          68-bit accumulator wrap-free, so this passes
# Exit status 0 iff `real` passes and `nosat` fails.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
vr="$(verilator --getenv VERILATOR_ROOT)"

cnt_line="wire        cnt_fold  = !chain_s2_q \&\& !clr_s2_q \&\& (mac_guard_cnt_q == 7'd127);"
sat_line="wire        guard_sat = \&base_acc\[67:61\];"

variant() {
  local name=$1 dir="$work/$1"
  mkdir -p "$dir"
  cp "$here/p61_wire_reducer.v" "$here/tb_p61_pe.cpp" "$dir/"
  case $name in
    real)  cp "$here/p61_systolic_pe.v" "$dir/" ;;
    nosat) sed "s/$sat_line/wire        guard_sat = 1'b0;/" "$here/p61_systolic_pe.v" > "$dir/p61_systolic_pe.v" ;;
    nocnt) sed "s/$cnt_line/wire        cnt_fold  = 1'b0;/" "$here/p61_systolic_pe.v" > "$dir/p61_systolic_pe.v" ;;
  esac
  if [ "$name" != real ] && cmp -s "$here/p61_systolic_pe.v" "$dir/p61_systolic_pe.v"; then
    echo "$name: mutation did not apply" >&2
    exit 2
  fi
  (
    cd "$dir"
    verilator -Wno-fatal --cc --top-module p61_wire_reducer --prefix Vp61_wire_reducer p61_wire_reducer.v >/dev/null
    verilator -Wno-fatal --cc --top-module p61_systolic_pe --prefix Vp61_systolic_pe p61_wire_reducer.v p61_systolic_pe.v >/dev/null
    make -s -C obj_dir -f Vp61_wire_reducer.mk >/dev/null
    make -s -C obj_dir -f Vp61_systolic_pe.mk >/dev/null
    echo 'double sc_time_stamp() { return 0; }' > stub.cpp
    c++ -std=c++17 -O2 -Iobj_dir -I"$vr/include" -I"$vr/include/vltstd" tb_p61_pe.cpp stub.cpp \
      obj_dir/Vp61_wire_reducer__ALL.a obj_dir/Vp61_systolic_pe__ALL.a obj_dir/libverilated.a -o tb
  )
  if "$dir/tb" > "$dir/run.log" 2>&1; then rc=0; else rc=$?; fi
  echo "$name: exit=$rc $(tail -n 1 "$dir/run.log")"
  return $rc
}

variant real
if variant nosat; then echo "MUTANT SURVIVES: cosim passes without the ovf == 127 pre-fold" >&2; exit 1; fi
variant nocnt || true
echo "guard mutants: the pre-fold mutant is caught"
