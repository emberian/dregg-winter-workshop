import PanZk.HolMeta.BaseTerms

/-!
The open axioms of `articles/hol4/bool_defs.ot.art`, the root of the HOL4
export: the definitions of `T`, `==>`, `!`, `/\`, `?` and `\/`, taken there
as axioms, function extensionality, the facts about `F` and `~`, symmetry of
equality, `(T = t) = t`, `SELECT_AX` and `BOOL_CASES_AX`.

The definitions below are the output of
`panzk-art --link --lean-axioms articles/hol4/bool_defs.ot.art`, not edited.
Nothing trusts that: `BoolDefsTrue.linked_bool` applies only when
`baseOpenB`, a computation, finds each open axiom among these terms, and
`BoolDefsTrue` proves each of them true in the base.
-/

namespace PanZk.HolMeta.BoolDefs

open PanZk.OpenTheory PanZk.HolMeta.BaseTerms

def ax0 : Term :=
  (cn ⟨["HOL4", "bool", "T"]⟩ bo)

def ax1 : Term :=
  (ap (ap (cn ⟨["="]⟩ (ar (ar bo (ar bo bo)) (ar (ar bo (ar bo bo)) bo))) (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (ar (ar bo (ar bo bo)) bo)) (lm bo (lm bo (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["HOL4", "bool", "/\\"]⟩ (ar bo (ar bo bo))) (bv 1 bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) (bv 1 bo) bo) (ar bo bo)) (ar bo (ar bo bo))) bo)

def ax2 : Term :=
  (ap (ap (cn ⟨["="]⟩ (ar (ar (ar (tv "A") bo) bo) (ar (ar (ar (tv "A") bo) bo) bo))) (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (ar (ar (ar (tv "A") bo) bo) bo)) (lm (ar (tv "A") bo) (ap (ap (cn ⟨["="]⟩ (ar (ar (tv "A") bo) (ar (ar (tv "A") bo) bo))) (bv 0 (ar (tv "A") bo)) (ar (ar (tv "A") bo) bo)) (lm (tv "A") (cn ⟨["HOL4", "bool", "T"]⟩ bo) (ar (tv "A") bo)) bo) (ar (ar (tv "A") bo) bo)) bo)

def ax3 : Term :=
  (ap (ap (cn ⟨["="]⟩ (ar (ar bo (ar bo bo)) (ar (ar bo (ar bo bo)) bo))) (cn ⟨["HOL4", "bool", "/\\"]⟩ (ar bo (ar bo bo))) (ar (ar bo (ar bo bo)) bo)) (lm bo (lm bo (ap (ap (cn ⟨["="]⟩ (ar (ar (ar bo (ar bo bo)) bo) (ar (ar (ar bo (ar bo bo)) bo) bo))) (lm (ar bo (ar bo bo)) (ap (ap (bv 0 (ar bo (ar bo bo))) (bv 2 bo) (ar bo bo)) (bv 1 bo) bo) (ar (ar bo (ar bo bo)) bo)) (ar (ar (ar bo (ar bo bo)) bo) bo)) (lm (ar bo (ar bo bo)) (ap (ap (bv 0 (ar bo (ar bo bo))) (cn ⟨["HOL4", "bool", "T"]⟩ bo) (ar bo bo)) (cn ⟨["HOL4", "bool", "T"]⟩ bo) bo) (ar (ar bo (ar bo bo)) bo)) bo) (ar bo bo)) (ar bo (ar bo bo))) bo)

def ax4 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (ar (tv "A") (tv "B")) bo) bo)) (lm (ar (tv "A") (tv "B")) (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (ar (tv "A") (tv "B")) bo) bo)) (lm (ar (tv "A") (tv "B")) (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["="]⟩ (ar (ar (tv "A") (tv "B")) (ar (ar (tv "A") (tv "B")) bo))) (bv 1 (ar (tv "A") (tv "B"))) (ar (ar (tv "A") (tv "B")) bo)) (bv 0 (ar (tv "A") (tv "B"))) bo) (ar bo bo)) (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (ap (cn ⟨["="]⟩ (ar (tv "B") (ar (tv "B") bo))) (ap (bv 2 (ar (tv "A") (tv "B"))) (bv 0 (tv "A")) (tv "B")) (ar (tv "B") bo)) (ap (bv 1 (ar (tv "A") (tv "B"))) (bv 0 (tv "A")) (tv "B")) bo) (ar (tv "A") bo)) bo) bo) (ar (ar (tv "A") (tv "B")) bo)) bo) (ar (ar (tv "A") (tv "B")) bo)) bo)

def ax5 : Term :=
  (ap (ap (cn ⟨["="]⟩ (ar (ar (ar (tv "A") bo) bo) (ar (ar (ar (tv "A") bo) bo) bo))) (cn ⟨["HOL4", "bool", "?"]⟩ (ar (ar (tv "A") bo) bo)) (ar (ar (ar (tv "A") bo) bo) bo)) (lm (ar (tv "A") bo) (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar bo bo) bo)) (lm bo (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (ap (bv 2 (ar (tv "A") bo)) (bv 0 (tv "A")) bo) (ar bo bo)) (bv 1 bo) bo) (ar (tv "A") bo)) bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) bo) (ar (ar (tv "A") bo) bo)) bo)

def ax6 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar bo bo) bo)) (lm bo (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (cn ⟨["HOL4", "bool", "F"]⟩ bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) (ap (cn ⟨["HOL4", "bool", "~"]⟩ (ar bo bo)) (bv 0 bo) bo) bo) (ar bo bo)) bo)

def ax7 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (ar (tv "A") bo) bo) bo)) (lm (ar (tv "A") bo) (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (ap (cn ⟨["HOL4", "bool", "~"]⟩ (ar bo bo)) (ap (cn ⟨["HOL4", "bool", "?"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (bv 1 (ar (tv "A") bo)) (bv 0 (tv "A")) bo) (ar (tv "A") bo)) bo) bo) (ar bo bo)) (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (cn ⟨["HOL4", "bool", "~"]⟩ (ar bo bo)) (ap (bv 1 (ar (tv "A") bo)) (bv 0 (tv "A")) bo) bo) (ar (tv "A") bo)) bo) bo) (ar (ar (tv "A") bo) bo)) bo)

def ax8 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["="]⟩ (ar (tv "A") (ar (tv "A") bo))) (bv 1 (tv "A")) (ar (tv "A") bo)) (bv 0 (tv "A")) bo) (ar bo bo)) (ap (ap (cn ⟨["="]⟩ (ar (tv "A") (ar (tv "A") bo))) (bv 0 (tv "A")) (ar (tv "A") bo)) (bv 1 (tv "A")) bo) bo) (ar (tv "A") bo)) bo) (ar (tv "A") bo)) bo)

def ax9 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar bo bo) bo)) (lm bo (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (cn ⟨["HOL4", "bool", "T"]⟩ bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) bo)

def ax10 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (ar (tv "A") bo) bo) bo)) (lm (ar (tv "A") bo) (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (tv "A") bo) bo)) (lm (tv "A") (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (ap (bv 1 (ar (tv "A") bo)) (bv 0 (tv "A")) bo) (ar bo bo)) (ap (bv 1 (ar (tv "A") bo)) (ap (cn ⟨["HOL4", "min", "@"]⟩ (ar (ar (tv "A") bo) (tv "A"))) (bv 1 (ar (tv "A") bo)) (tv "A")) bo) bo) (ar (tv "A") bo)) bo) (ar (ar (tv "A") bo) bo)) bo)

def ax11 : Term :=
  (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar bo bo) bo)) (lm bo (ap (ap (cn ⟨["HOL4", "bool", "\\/"]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (bv 0 bo) (ar bo bo)) (cn ⟨["HOL4", "bool", "T"]⟩ bo) bo) (ar bo bo)) (ap (ap (cn ⟨["="]⟩ (ar bo (ar bo bo))) (bv 0 bo) (ar bo bo)) (cn ⟨["HOL4", "bool", "F"]⟩ bo) bo) bo) (ar bo bo)) bo)

def ax12 : Term :=
  (ap (ap (cn ⟨["="]⟩ (ar (ar bo (ar bo bo)) (ar (ar bo (ar bo bo)) bo))) (cn ⟨["HOL4", "bool", "\\/"]⟩ (ar bo (ar bo bo))) (ar (ar bo (ar bo bo)) bo)) (lm bo (lm bo (ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar bo bo) bo)) (lm bo (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (bv 2 bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (ap (ap (cn ⟨["HOL4", "min", "==>"]⟩ (ar bo (ar bo bo))) (bv 1 bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo)) (bv 0 bo) bo) bo) (ar bo bo)) bo) (ar bo bo)) (ar bo (ar bo bo))) bo)

def axioms : List Term :=
  [ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12]

end PanZk.HolMeta.BoolDefs
