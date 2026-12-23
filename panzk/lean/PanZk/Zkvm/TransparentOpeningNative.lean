-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningPlan

/-!
# Where the words of a native opening's trees are

The native wire's trees in the canopy-path encoding (`dsig_binfield::pcs::verify_canopy_paths`, `merkle.rs`): a digest is `F.words + 1` words;
a leaf's sponge absorbs its fiber's symbols (words in the first tree, values in the later ones) and then one address word `tree << 56 | index`,
under the domain byte `0x1A`; a node's absorbs its left digest, its right digest and the three words `tree`, `level`, `index`, under `0x1B`.
Each tree has a canopy, its `2^c` nodes at depth `c` below the root, hashed to the root once (`2^c - 1` nodes); each query has, tree by tree,
its leaf and the nodes from it up to the canopy.

`sponges` is that schedule in the order the steps read it: the canopies' nodes tree by tree, from the canopy up; then each query's leaf and path
of each tree. Stream 3 has of each sponge its message's words and then the 17 words of its last state, the digest first
(`LastProofSteps.spongeAt`), and `layout` names the places in it. A word that a step needs alone, a symbol of the first tree or a leaf's
address, is read from a stream of such words, each followed by zero words (`aliases` lists the words of stream 3 they are). `ties` and `consts`
are what the canopies' blocks hold: the digests below, the root the transcript absorbed, their addresses.

A digest's first value is its first `F.words` words, and one word is left. The top of a query's way up a tree is compared with the canopy's
digests in the first value, tree by tree, and the words left of all trees are compared together: the same stream has values of those words,
a word a tree, for each digest of the canopies and for each query's tops, and `picks` is the choice among them by the place's top bits.

The canopy's depth is one number, `Shape.canopy`: the wire's `min(height, ceil(log2 queries))` when every tree is at least that high.
-/

namespace PanZk.Zkvm.TransparentOpeningNative

open PanZk.Zkvm.TransparentOpeningQueries (At)
open PanZk.Zkvm.TransparentOpeningPlan PanZk.Zkvm.TransparentOpeningWhole
open Dsig.BinField

set_option autoImplicit false

/-- Where a native opening's words are, its trees' apart: the grinding word in the drawn stream and each step's coins; the word of the exports
stream each given value starts at, the values numbered as `bitAt` and `highAt` number them; the word of the absorbed stream each tree's root
starts at; the stream of single words. -/
structure Places where
  drawn : Nat
  coin : Nat → Nat
  given : Nat → Nat
  root : Nat → Nat
  alias : Nat

section

variable (F : ChallengeField) (sh : Shape)

/-- The words of a fiber of stage `s`. -/
def symWords (s : Nat) : Nat := if s = 0 then 2 ^ sh.folds.getD 0 0 else F.words * 2 ^ sh.folds.getD s 0

/-- The words a node's sponge absorbs: two digests and three address words. -/
def nodeWords : Nat := 2 * (F.words + 1) + 3

/-- The words of stream 3 a node's sponge has: its message and its last state. -/
def nodeSize : Nat := nodeWords F + 17

def leafSize (s : Nat) : Nat := symWords F sh s + 1 + 17

/-- The nodes on a query's way up tree `s`. -/
def pathLen (s : Nat) : Nat := sh.height s - sh.canopy

def stageSize (s : Nat) : Nat := leafSize F sh s + nodeSize F * pathLen sh s

/-- The word of stream 3 at which node `i` of depth `d` of tree `s`'s canopy begins: depth 1 is the level above the canopy's digests, depth
`canopy` the root. -/
def canopyOff (s d i : Nat) : Nat := nodeSize F * (s * (2 ^ sh.canopy - 1) + (2 ^ sh.canopy - 2 ^ (sh.canopy - d + 1)) + i)

def treesBase : Nat := nodeSize F * (sh.folds.length * (2 ^ sh.canopy - 1))

def querySize : Nat := ((List.range sh.folds.length).map (stageSize F sh)).sum

/-- The word of stream 3 at which the leaf of query `q` in tree `s` begins. -/
def leafOff (q s : Nat) : Nat := treesBase F sh + q * querySize F sh + ((List.range s).map (stageSize F sh)).sum

def nodeOff (q s l : Nat) : Nat := leafOff F sh q s + leafSize F sh s + nodeSize F * l

/-- A message's blocks: of 17 words, and a last one of fewer. -/
def blocksOf (n : Nat) : List Nat := List.replicate (n / 17) 17 ++ [n % 17]

/-- A node's sponge: one block, under the domain byte `0x1B`. -/
def nodeSponge : List Nat × Nat := ([nodeWords F], 0x1B)

/-- A leaf's sponge in tree `s`: the fiber's symbols and the address word, under the domain byte `0x1A`. -/
def leafSponge (s : Nat) : List Nat × Nat := (blocksOf (symWords F sh s + 1), 0x1A)

/-- The sponges of a query in tree `s`: its leaf's, then those of the nodes on its way up. -/
def stageSponges (s : Nat) : List (List Nat × Nat) := leafSponge F sh s :: List.replicate (pathLen sh s) (nodeSponge F)

/-- **The trees' sponges**, in the order of stream 3: each with its blocks' words and its domain byte. -/
def sponges : List (List Nat × Nat) :=
  List.replicate (sh.folds.length * (2 ^ sh.canopy - 1)) (nodeSponge F) ++
    (List.range sh.queries).flatMap fun _ => (List.range sh.folds.length).flatMap (stageSponges F sh)

/-- The word of stream 3 at which digest `n` of tree `s`'s canopy begins: a half of a block of the canopy's first level. -/
def canopyDig (s n : Nat) : Nat := canopyOff F sh s 1 (n / 2) + (F.words + 1) * (n % 2)

/-- The word of stream 3 at which the digest at the top of query `q`'s way up tree `s` begins: the last node's, or the leaf's in a tree no
higher than its canopy. -/
def topOff (q s : Nat) : Nat :=
  if pathLen sh s = 0 then leafOff F sh q s + symWords F sh s + 1 else nodeOff F sh q s (pathLen sh s - 1) + nodeWords F

/-- The values that hold the last words of the trees' digests, a word a tree: one for every `F.words` trees, and none without a canopy. -/
def packCount : Nat := if sh.canopy = 0 then 0 else (sh.folds.length + F.words - 1) / F.words

/-- A word of stream 3 alone in a value. -/
def alone (w : Nat) : List (Option Nat) := some w :: List.replicate (F.words - 1) none

/-- The last words of the digests that begin at `at_ s`, of the trees `F.words j` on, a word a tree, as one value. -/
def packWords (at_ : Nat → Nat) (j : Nat) : List (Option Nat) :=
  (List.range F.words).map fun e => if F.words * j + e < sh.folds.length then some (at_ (F.words * j + e) + F.words) else none

/-- The values of single words a query needs: the symbols of its first fiber, each tree's leaf's address, and the last words of the digests
at the tops of its ways up. -/
def aliasCount : Nat := 2 ^ sh.folds.getD 0 0 + sh.folds.length + packCount F sh

/-- The values the canopies' digests need: the last words of digest `n` of every tree, for each `n`. -/
def aliasBase : Nat := packCount F sh * 2 ^ sh.canopy

/-- The values of words of stream 3 that query `q` needs. -/
def queryAliases (q : Nat) : List (List (Option Nat)) :=
  ((List.range (2 ^ sh.folds.getD 0 0)).map fun u => alone F (leafOff F sh q 0 + u)) ++
    ((List.range sh.folds.length).map fun s => alone F (leafOff F sh q s + symWords F sh s)) ++
    (List.range (packCount F sh)).map (packWords F sh (topOff F sh q))

/-- **The values of the stream of single words**, each `F.words` words of stream 3 or zero words: the canopies' digests' last words, then
each query's. -/
def aliasVals : List (List (Option Nat)) :=
  ((List.range (packCount F sh)).flatMap fun j => (List.range (2 ^ sh.canopy)).map fun n => packWords F sh (fun s => canopyDig F sh s n) j) ++
    (List.range sh.queries).flatMap (queryAliases F sh)

/-- **The words of the stream of single words**, in its order: a word of stream 3, or the zero word. -/
def aliases : List (Option Nat) := (aliasVals F sh).flatten

/-- The drawn words that are taken apart: the grinding word, the queries' words, and those that fill the last value. -/
def drawnWords : Nat := F.words * ((sh.queries + F.words) / F.words)

/-- The number of the given value that is bit `p` of drawn word `i`, for a position below the place's bits. -/
def bitAt (i p : Nat) : Nat := sh.placeBits * i + p

/-- The number of the given value that holds position `p` of the words of drawn value `j`, for a position from the place's bits on: its word
`l` is bit `p` of word `l` of the value. -/
def highAt (j p : Nat) : Nat := sh.placeBits * drawnWords F sh + (64 - sh.placeBits) * j + (p - sh.placeBits)

/-- The given values. -/
def givenCount : Nat := sh.placeBits * drawnWords F sh + (64 - sh.placeBits) * ((sh.queries + F.words) / F.words)

variable {F}

/-- **Where the words of a native opening's queries are.** -/
def layout (P : Places) : Layout F where
  drawn := P.drawn
  coin := P.coin
  bit i p := (2, P.given (bitAt sh i p))
  high j p := (2, P.given (highAt F sh j p))
  sym q s u := if s = 0 then (P.alias, F.words * (aliasBase F sh + q * aliasCount F sh + u)) else (3, leafOff F sh q s + F.words * u)
  leaf q s v := (3, leafOff F sh q s + symWords F sh s + 1 + v)
  leafAddr q s :=
    [((P.alias, F.words * (aliasBase F sh + q * aliasCount F sh + (2 ^ sh.folds.getD 0 0 + s))), F.base (s * 2 ^ 56), F.base 1)]
  left q s l v := (3, nodeOff F sh q s l + v)
  right q s l v := (3, nodeOff F sh q s l + (F.words + 1) + v)
  dig q s l v := (3, nodeOff F sh q s l + nodeWords F + v)
  nodeAddr q s l := [((3, nodeOff F sh q s l + 2 * (F.words + 1)), F.ofLimbs [s, l + 1, 0], F.limb 2 1)]
  top s n v := if sh.canopy = 0 then (0, P.root s + v) else (3, canopyDig F sh s n + v)
  topVals := if sh.canopy = 0 then sh.dig else 1

/-- **The choices the trees share**: in each query, the value of the last words of the digests at the tops of its ways up is the one the
place's top bits choose among the values of the last words of the canopies' digests. With a stage's own choice of its digest's first value
(`TransparentOpeningQueries.CanopyOk`), each top is a digest of its tree's canopy, the same number in every tree. -/
def picks (P : Places) : List (List At × List At × At) :=
  (List.range sh.queries).flatMap fun q => (List.range (packCount F sh)).map fun j =>
    ((List.range sh.canopy).map fun i => (2, P.given (bitAt sh (q + 1) (sh.placeBits - sh.canopy + i))),
      (List.range (2 ^ sh.canopy)).map fun n => (P.alias, F.words * (j * 2 ^ sh.canopy + n)),
      (P.alias, F.words * (aliasBase F sh + q * aliasCount F sh + (2 ^ sh.folds.getD 0 0 + sh.folds.length + j))))

/-- **What the canopies' blocks hold**: each half of a block above the first depth is the digest of the node below it, and each root is the root
the transcript absorbed. -/
def ties (P : Places) : List (At × At) :=
  (List.range sh.folds.length).flatMap fun s =>
    ((List.range (sh.canopy - 1)).flatMap fun d' => (List.range (2 ^ (sh.canopy - (d' + 2)))).flatMap fun i =>
      (List.range sh.dig).flatMap fun v =>
        [((3, canopyOff F sh s (d' + 2) i + v), (3, canopyOff F sh s (d' + 1) (2 * i) + nodeWords F + v)),
         ((3, canopyOff F sh s (d' + 2) i + (F.words + 1) + v), (3, canopyOff F sh s (d' + 1) (2 * i + 1) + nodeWords F + v))]) ++
    if sh.canopy = 0 then [] else (List.range sh.dig).map fun v => ((3, canopyOff F sh s sh.canopy 0 + nodeWords F + v), (0, P.root s + v))

/-- **The addresses of the canopies' blocks**: tree, level and index. -/
def consts : List (At × F.E) :=
  (List.range sh.folds.length).flatMap fun s => (List.range sh.canopy).flatMap fun d' => (List.range (2 ^ (sh.canopy - (d' + 1)))).map fun i =>
    ((3, canopyOff F sh s (d' + 1) i + 2 * (F.words + 1)), F.ofLimbs [s, sh.height s - sh.canopy + d' + 1, i])

/-- **The data of a native opening**: `TransparentOpeningPlan.rest` at the native layout, with the canopies' equalities and addresses. -/
def rest (P : Places) (tc : List (List F.E)) (colS colAt : Nat) : Rest F :=
  { TransparentOpeningPlan.rest sh (layout sh P) tc colS colAt with
    ties := ties (F := F) sh P, consts := consts sh, picks := picks (F := F) sh P }

end

end PanZk.Zkvm.TransparentOpeningNative
