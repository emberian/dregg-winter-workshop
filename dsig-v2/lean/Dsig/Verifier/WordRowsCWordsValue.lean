import Dsig.Verifier.WordRowsCWords

/-! # One value of the word writer, read back

`dsig-slab`'s `word_rows_lean::words` writes a `WordSystem` as the statement words
`Dsig.Verifier.WordRowsC` reads; its test `words_of_a_small_system_are_the_literal` asserts that,
for the system below, it writes exactly `lit`. Here `decode` reads `lit` back as that system
written out in `WordRowsSpec` terms, `WordsOk` holds of it, and the compiled `wordsOk` accepts it.

This is a check of one value: it ties the Rust writer to Lean's reading at one system, two flat
rows and a block of two instances with an affine and an index reference, over the shifts
`Id`, `Sll 3`, `Srl 4` and `Rotr64 7` (packed `0`, `769`, `1026`, `1797`). Nothing here says the
writer is right for every system; that needs the writer generated from Lean. -/

namespace Dsig.Verifier.WordRowsCWordsValue

open Dsig.Verifier.WordRowsSpec Dsig.Verifier.WordRowsCWords

/-- The words `word_rows_lean::words` writes for the test's system (no lanes: word `7` is `0`). -/
def lit : List UInt64 :=
  [4, 4, 2, 1, 8, 12, 37, 0,
   0, 769, 1026, 1797,
   2, 16, 22, 29,
   5, 0, 0, 0, 255, 0,
   0, 1, 2, 2, 3, 3, 4,
   1, 0, 2, 1, 0, 3, 3, 0,
   2, 9, 2, 42, 48,
   0, 1, 2, 1, 0, 0,
   1, 52, 55, 58,
   0, 0, 1,
   0, 1, 2,
   0, 0, 2, 0, 1, 0]

/-- Word `i` of `lit`, zero past it (`Arena::word`). -/
def w (i : UInt64) : UInt64 := lit.getD i.toNat 0

/-- The test's system as `WordRowsSpec` writes it: each side its constant and its terms, a term
a word (in the block's template, a code) and a packed shift. -/
def sys : WordSys where
  wordCount := 4
  flat := [⟨⟨5, [(1, 0)]⟩, ⟨0, [(2, 769)]⟩, ⟨0, []⟩⟩, ⟨⟨0, [(0, 1797)]⟩, ⟨255, []⟩, ⟨0, [(3, 0)]⟩⟩]
  blocks := [⟨2, 9, [.affine 1 2, .index], [⟨⟨0, [(0, 1026)]⟩, ⟨0, [(1, 0)]⟩, ⟨1, []⟩⟩]⟩]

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

end Dsig.Verifier.WordRowsCWordsValue
