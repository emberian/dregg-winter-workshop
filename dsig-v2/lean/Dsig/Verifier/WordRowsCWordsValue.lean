import Dsig.Verifier.WordRowsCWords

/-! # One value of the word writer, read back

`dsig-slab`'s `word_rows_lean::words` writes a `WordSystem` as the statement words
`Dsig.Verifier.WordRowsC` reads; its test `words_of_a_small_system_are_the_literal` asserts that,
for the system below, it writes exactly `lit`. Here `decode` reads `lit` back as that system
written out in `WordRowsSpec` terms, `WordsOk` holds of it, and the compiled `wordsOk` accepts it.

This is a check of one value: it ties the Rust writer to Lean's reading at one system, two flat
rows and a block of two instances with an affine and an index reference (written index first), over the shifts
`Id`, `Sll 3`, `Srl 4` and `Rotr64 7` (packed `0`, `769`, `1026`, `1797`). Nothing here says the
writer is right for every system; that needs the writer generated from Lean. -/

namespace Dsig.Verifier.WordRowsCWordsValue

open Dsig.Verifier.WordRowsSpec Dsig.Verifier.WordRowsCWords

/-- The words `word_rows_lean::words` writes for the test's system (no lanes: word `7` is `0`;
no linear rows: word `8` is `0`). -/
def lit : List UInt64 :=
  [4, 4, 2, 1, 9, 13, 38, 0, 0,
   0, 769, 1026, 1797,
   2, 17, 23, 30,
   5, 0, 0, 0, 255, 0,
   0, 1, 2, 2, 3, 3, 4,
   1, 0, 2, 1, 0, 3, 3, 0,
   2, 9, 2, 43, 49,
   1, 0, 0, 0, 1, 2,
   1, 53, 56, 59,
   0, 0, 1,
   0, 1, 2,
   0, 1, 0, 0, 0, 2]

/-- Word `i` of `lit`, zero past it (`Arena::word`). -/
def w (i : UInt64) : UInt64 := lit.getD i.toNat 0

/-- The test's system as `WordRowsSpec` writes it: each side its constant and its terms, a term
a word (in the block's template, a code) and a packed shift. The writer numbers the block's
`.index` reference first, so the test's code `1` is code `0` here and its code `0` is code `1`. -/
def sys : WordSys where
  wordCount := 4
  flat := [⟨⟨5, [(1, 0)]⟩, ⟨0, [(2, 769)]⟩, ⟨0, []⟩⟩, ⟨⟨0, [(0, 1797)]⟩, ⟨255, []⟩, ⟨0, [(3, 0)]⟩⟩]
  blocks := [⟨2, 9, [.index, .affine 1 2], [⟨⟨0, [(1, 1026)]⟩, ⟨0, [(0, 0)]⟩, ⟨1, []⟩⟩]⟩]

#guard decode w = sys
#guard decide (WordsOk w)

/-- The words alone, as an instance of `WordRowsC.Ops` whose only member the check reads is
`word`. -/
def Lit : Type := Unit

instance : WordRowsC.Ops Lit Unit where
  mul _ _ := ()
  add _ _ := ()
  zero := ()
  one := ()
  coord _ := ()
  eq _ _ _ := ()
  word := w
  push t _ := t
  get _ _ := ()
  len _ := 0
  isZero _ := true
  addEqMul _ _ _ _ _ := ()
  strideSum t _ _ _ _ _ _ _ := t

#guard WordRowsC.wordsOk Lit
#guard WordRowsC.rowVarsOf Lit == 2
#guard WordRowsC.wordVarsOf Lit == 2
#guard WordRowsC.lanesOf Lit == 0
#guard WordRowsC.linOf Lit == 0
#guard WordRowsC.recvOk Lit

/-- The same system with the affine reference numbered first (its refs and its template's groups
swapped), as the Rust test writes it by hand. -/
def affineFirst : List UInt64 :=
  (lit.take 43) ++ [0, 1, 2, 1, 0, 0] ++ ((lit.drop 49).take 10) ++ [0, 0, 2, 0, 1, 0]

/-- Those words, as `Lit` is `lit`. -/
def AffineFirst : Type := Unit

instance : WordRowsC.Ops AffineFirst Unit where
  mul _ _ := ()
  add _ _ := ()
  zero := ()
  one := ()
  coord _ := ()
  eq _ _ _ := ()
  word i := affineFirst.getD i.toNat 0
  push t _ := t
  get _ _ := ()
  len _ := 0
  isZero _ := true
  addEqMul _ _ _ _ _ := ()
  strideSum t _ _ _ _ _ _ _ := t

#guard affineFirst.length == lit.length
#guard !WordRowsC.wordsOk AffineFirst
#guard !decide (WordsOk fun i => affineFirst.getD i.toNat 0)

end Dsig.Verifier.WordRowsCWordsValue
