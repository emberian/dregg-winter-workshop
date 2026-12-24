-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCSort
import Dsig.Verifier.WhirCFold

/-! # The statement's words as numbers, and where the compiled WHIR verifier keeps its coins

The definitions the kernels of the correspondence share.

* `wd words i`: statement word `i` as a number; `nV`, `mV`, `od0`, `nR`, `fV`, `fD`, `grN`: the
  schedule's counts; `kN`, `dN`, `tN`, `sN`: a round's `fold_vars`, `log_domain`, `queries`,
  `ood_next`; `maskN`, `grindsN`: `1` in the round with a mask claim, `1` when the schedule grinds.
* `coinsN`, `offN`, `cbN`, `wbN`: `coinsOf`, `offOf`, `cbOf`, `wbOf` as sums of numbers.
* `fiberVal`: the value the verifier computes for an opened fiber, on lists.
* `RootFrame`: `rootCheck`, when it ends live, only pushed words and digests onto a live token.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

/-- Statement word `i`, as a number (zero past the words). -/
def wd (words : List UInt64) (i : Nat) : Nat := (words.getD i 0).toNat

/-- The coordinates of a claim's point. -/
def nV (words : List UInt64) : Nat := wd words 0
/-- The variables of the committed polynomial. -/
def mV (words : List UInt64) : Nat := wd words 2
/-- The out-of-domain points of the committed word. -/
def od0 (words : List UInt64) : Nat := wd words 3
/-- The rounds. -/
def nR (words : List UInt64) : Nat := wd words 4
/-- The final polynomial's variables. -/
def fV (words : List UInt64) : Nat := wd words 5
/-- The final polynomial's coefficients. -/
def fD (words : List UInt64) : Nat := wd words 6
/-- The grinding bits. -/
def grN (words : List UInt64) : Nat := wd words 7
/-- Round `i`'s folded variables, the logarithm of its domain, its queries, the out-of-domain
points of the next word. -/
def kN (words : List UInt64) (i : Nat) : Nat := wd words (9 + 4 * i)
def dN (words : List UInt64) (i : Nat) : Nat := wd words (10 + 4 * i)
def tN (words : List UInt64) (i : Nat) : Nat := wd words (11 + 4 * i)
def sN (words : List UInt64) (i : Nat) : Nat := wd words (12 + 4 * i)

/-- `1` in the round that sends a mask claim (round `0` in zero-knowledge mode), else `0`. -/
def maskN (words : List UInt64) (i : Nat) : Nat := if words.getD 1 0 = 1 ∧ i = 0 then 1 else 0

/-- `1` when the schedule grinds, else `0`. -/
def grindsN (words : List UInt64) : Nat := if words.getD 7 0 = 0 then 0 else 1

/-- The elements round `i`'s part of the transcript draws (`coinsOf`). -/
def coinsN (words : List UInt64) (i : Nat) : Nat :=
  kN words i + maskN words i + (if i + 1 < nR words then sN words i + 1 else 0)

/-- The folded variables of the rounds before round `i` (`offOf`). -/
def offN (words : List UInt64) (i : Nat) : Nat := ((List.range i).map (kN words)).sum

/-- Where round `i`'s drawn elements start, the opening's coins from `c0` (`cbOf`). -/
def cbN (words : List UInt64) (c0 i : Nat) : Nat :=
  c0 + od0 words + 1 + ((List.range i).map (coinsN words)).sum

/-- Where round `i`'s drawn words start, the opening's from `w0` (`wbOf`). -/
def wbN (words : List UInt64) (w0 i : Nat) : Nat :=
  w0 + ((List.range i).map fun j => grindsN words + tN words j).sum

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]

/-- **The value of an opened fiber** (`fold_opened`), on lists: the fold of the fiber's values
`leaf` by the round's challenges `rs`, with `xi`, `zi` the inverses of the fiber's first point and
of its generator; plus `β` times the leaf's mask value when the round has a mask claim
(`mk = some (β, mask value)`). -/
def fiberVal (rs : List F) (xi zi : F) (leaf : List F) (mk : Option (F × F)) : F :=
  match mk with
  | none => (foldLeaf rs xi zi leaf).headD zero
  | some (b, mv) => add ((foldLeaf rs xi zi leaf).headD zero) (mul b mv)

variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- **`rootCheck`, when it ends live, only pushed words and digests onto a live token.** -/
def RootFrame : Prop :=
  ∀ (r h lb m : UInt64) (t : Tok F Dg S), (rootCheck (H := V W words claims pf) r h lb m t).err = 0 →
    ∃ ys zs, PushedWD t (rootCheck (H := V W words claims pf) r h lb m t) ys zs

end model

end Dsig.Verifier.WhirCModel
