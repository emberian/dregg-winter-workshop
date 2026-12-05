import PanZk.HolMeta.LinkCheck

/-!
Short constructors for erased, provenance-free terms, the form in which
`panzk-art --lean-axioms` writes an article's open axioms.
-/

namespace PanZk.HolMeta.BaseTerms

open PanZk.OpenTheory

def bo : HolType := boolAt 0
def ar (a b : HolType) : HolType := arrowAt 0 a b
def tv (v : String) : HolType := .mk 0 (.var v)
def cn (n : OTName) (ty : HolType) : Term := .mk 0 (.const n .undef ty)
def fv (n : OTName) (ty : HolType) : Term := .mk 0 (.fvar n ty)
def bv (i : Nat) (ty : HolType) : Term := .mk 0 (.bvar i ty)
def ap (f a : Term) (ty : HolType) : Term := .mk 0 (.app f a ty)
def lm (b : HolType) (x : Term) (ty : HolType) : Term := .mk 0 (.abs b x ty)

end PanZk.HolMeta.BaseTerms
