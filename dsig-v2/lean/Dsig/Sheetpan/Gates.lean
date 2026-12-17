import Dsig.Sheetpan.Gen
import Dsig.BinField.GF2_64

/-!
# `Dsig.Sheetpan.Gates`: rows over the slots of `main`, as `standard_bs.rs` `Gates` writes them

The verifier pieces of the unified prefix (`standard_fft.rs`,
`standard_bs.rs`, `standard_claims.rs`) write their rows through `Gates`:
every row is active on lane 0 only, and every term is a whole slot `i` of
`main`, read at lane `i / 512`, slot `i % 512`. A form is a sum of slots and
a constant (`SL`); `gate a b c dst` is `Gates::assign` (`dst = a * b + c`,
and the loader writes `dst`), `check a b c` is `a * b + c = 0`, and `prod`
is `Gates::product`. A slot is an `Ex`: a parameter word (`P i`) for a cell
the recorder chose, or a literal for a scratch slot the piece fixes.

`Dsig.Sheetpan.GatesSound` states what each of them means.
-/

namespace Dsig.Sheetpan.Gates

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.BinField

set_option autoImplicit false

/-- Parameter word `i`. -/
def P (i : Nat) : Ex := .param (.lit i)

/-- Slot `i` of `main`; a literal slot is split here rather than at registration. -/
def atT : Ex → TTerm
  | .lit n => { slot := .lit (n % 512), lane := .fixed (.lit (n / 512)) }
  | i => { slot := i % 512, lane := .fixed (i / 512) }

/-- A form: the sum of the named slots and a constant. -/
abbrev SL := List Ex × Limbs

def toT (s : SL) : TLin := { terms := s.1.map atT, const := s.2, sort := true }

def sl (ts : List Ex) : SL := (ts, {})
def cst (c : Limbs) : SL := ([], c)

/-- `BinExt::from_gf64`. -/
def gfL (x : GF2_64) : Limbs := { c0 := x.val.toUInt64 }
/-- `BinExt::ONE`. -/
def one : Limbs := { c0 := 1 }

/-- Limb-wise sum of two constants. -/
def Limbs.xor (a b : Limbs) : Limbs :=
  { c0 := a.c0 ^^^ b.c0, c1 := a.c1 ^^^ b.c1, c2 := a.c2 ^^^ b.c2, c3 := a.c3 ^^^ b.c3,
    c4 := a.c4 ^^^ b.c4 }

/-- `Gates::assign`: slot `dst` is `a * b + c`. -/
def gate (a b c : SL) (dst : Nat) : TRow :=
  { start := 0, count := 1, a := toT a, b := toT b, c := toT (c.1 ++ [.lit dst], c.2),
    dst := some (.lit c.1.length) }

/-- `a * b + c = 0`. -/
def check (a b c : SL) : TRow := { start := 0, count := 1, a := toT a, b := toT b, c := toT c }

/-- `Gates::product` of `acc :: fs`: the rows from slot `n` on and the product. -/
def prod (acc : SL) : List SL → Nat → List TRow × SL
  | [], _ => ([], acc)
  | f :: fs, n => let t := prod (sl [.lit n]) fs (n + 1); (gate acc f (sl []) n :: t.1, t.2)

/-- `Gates::eq` of the pairs `(x_j, y_j)`: the factors `1 + x_j + y_j`. -/
def eqFactors (xs ys : List Ex) : List SL := (xs.zip ys).map fun (x, y) => ([x, y], one)

/-- `Gates::eq` from slot `n`. -/
def eqRows (xs ys : List Ex) (n : Nat) : List TRow × SL :=
  prod ((eqFactors xs ys).headD (sl [])) (eqFactors xs ys).tail n

/-- `Gates::product` of whole slots from slot `n`. -/
def prodRows (xs : List Ex) (n : Nat) : List TRow × SL :=
  prod (sl [xs.headD 0]) (xs.tail.map fun x => sl [x]) n

/-- Horner steps `acc := gamma * acc + x` from slot `n`, for `x` in order. -/
def horner (g : Ex) : List Ex → SL → Nat → List TRow × SL
  | [], acc, _ => ([], acc)
  | x :: xs, acc, n => let t := horner g xs (sl [.lit n]) (n + 1); (gate (sl [g]) acc (sl [x]) n :: t.1, t.2)

/-- A list as a template list, split in halves so that its nesting is
    logarithmic in its length (`lean_piece.rs` decodes at most 64 levels). -/
def ofList {α : Type} (xs : List α) : Many α :=
  match xs with
  | [] => .nil
  | [x] => .one x
  | x :: y :: rest =>
    .app (ofList ((x :: y :: rest).take ((rest.length + 2) / 2)))
      (ofList ((x :: y :: rest).drop ((rest.length + 2) / 2)))
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- The nesting depth of a template list, not counting its items. -/
def manyDepth {α : Type} : Many α → Nat
  | .nil => 1
  | .one _ => 1
  | .app a b => 1 + Nat.max (manyDepth a) (manyDepth b)
  | .range _ a => 1 + manyDepth a
  | .when _ a => 1 + manyDepth a
  | .bind _ a => 1 + manyDepth a
  | .iter _ _ _ a b => 1 + Nat.max (manyDepth a) (manyDepth b)

/-- `1` if `a = b`, else `0`. -/
def eqE (a b : Ex) : Ex := .ite (.lt a b) 0 (.ite (.lt b a) 0 1)

end Dsig.Sheetpan.Gates
