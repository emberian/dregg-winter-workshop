#!/bin/sh
# The shared-store link check forgets a constant's provenance, and a
# forgotten constant with a base constant's name must be at an instance of
# the base constant's type.
#
# define_base_T_at_bool.art defines HOL4.bool.T at bool. Its forgotten form
# is the base T at bool, so the link must be verified. Before this check,
# every defined constant with a base name was refused, so this link was
# refused.
# define_base_T_at_bool_to_bool.art defines HOL4.bool.T at bool -> bool,
# which is not an instance of bool, so the link must be refused, naming
# that reason. linkValidate itself would accept it: the fast check is not
# complete for constants defined under a base name at a type the base
# constant cannot have.
#
# Usage: tests/base_name_definitions_link.sh [PANZK_ART]   (from lean/)
art=${1:-.lake/build/bin/panzk-art}
dir=$(dirname "$0")/link
fail=0

out=$("$art" --link "$dir/define_base_T_at_bool.art" 2>&1)
case "$out" in
  *"VLINK verified"*) ;;
  *) echo "FAIL: T defined at bool should link:"; echo "$out"; fail=1 ;;
esac

out=$("$art" --link "$dir/define_base_T_at_bool_to_bool.art" 2>&1)
st=$?
case "$out" in
  *"VLINK rejected: a defined constant has the name of a base constant, at a type that is not an instance"*) ;;
  *) echo "FAIL: T defined at bool -> bool should be refused for its type:"; echo "$out"; fail=1 ;;
esac
[ $st -ne 0 ] || { echo "FAIL: the refusal exited 0"; fail=1; }

[ $fail -eq 0 ] && echo "ok: base-named definitions link by their type"
exit $fail
