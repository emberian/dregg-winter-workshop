#!/bin/sh
# panzk-art --link must exit nonzero when the verified link check refuses,
# even when the name-based linker finds no open axiom.
#
# define_c_at_bool_to_bool.art defines c := \x. x : bool -> bool and exports
# its definition; use_c_at_bool.art uses c, undefined there, at bool and
# exports |- c = c. Neither records an axiom, so the name-based linker leaves
# nothing open; the verified check refuses the pair because bool is not an
# instance of bool -> bool. Before b94a112 the exit status followed the
# name-based linker's open count, so this pair exited 0.
#
# Usage: tests/refused_link_exits_nonzero.sh [PANZK_ART]   (from lean/)
art=${1:-.lake/build/bin/panzk-art}
dir=$(dirname "$0")/link
fail=0

"$art" --link "$dir/define_c_at_bool_to_bool.art" > /dev/null 2>&1
st=$?
if [ $st -ne 0 ]; then
  echo "FAIL: the definition alone should link (exit 0), got $st"; fail=1
fi

out=$("$art" --link "$dir/define_c_at_bool_to_bool.art" "$dir/use_c_at_bool.art" 2>&1)
st=$?
if [ $st -eq 0 ]; then
  echo "FAIL: a refused link exited 0"; fail=1
fi
case "$out" in
  *"VLINK rejected: a defined constant occurs in an export at a type that is not an instance"*) ;;
  *) echo "FAIL: the refusal does not name the instance check:"; echo "$out"; fail=1 ;;
esac
case "$out" in
  *"LINK total open axioms: 0"*) ;;
  *) echo "FAIL: the name-based linker should leave nothing open"; fail=1 ;;
esac

[ $fail -eq 0 ] && echo "ok: refused link exits $st"
exit $fail
