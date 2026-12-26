-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabDsl
import PanZk.Zkvm.Word256Mul

/-!
# A witness for a word circuit, from its input words

An emitter knows a circuit's input words (its public words) and must hand the prover every word.
`solve` computes them: an AND row with one unknown word determines it when the row defines it
(the word occurs once, unshifted, in `c` and nowhere else: `w = (a & b) ⊕ (c without it)`) or
is its carry row (`SlabDsl.carryRow`: the carries of `A + B + cin`); a multiplication row whose
operands are known determines its low and high words; and a division hint (`DivHint`: the
quotient and remainder words of `Word256Mul.divModW`, which no row determines) gives `A / B` and
`A mod B` once its dividend and divisor are known. It works through a worklist: each row is looked
at again only when one of its words becomes known.

`solve` is not trusted. `checkB` decides that a witness satisfies the circuit and `checkB_sat`
says so: the emitter writes a witness only when `checkB` accepts it.
-/

namespace Dreggference.Evm.SlabSolve
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
set_option autoImplicit false

/-- The quotient `q` and remainder `r` limbs (each one word) of the limbs `as` by `bs`, little
endian: `q = A / B`, `r = A mod B`, both zero when `B = 0` (`Word256Mul.divModW`). -/
structure DivHint where
  as : List SlabLin
  bs : List SlabLin
  q : List SlabLin
  r : List SlabLin
  deriving Inhabited

/-! ## Deciding satisfaction -/

/-- The witness satisfies every row of `c` and carries the public words `pub`. -/
def checkB (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  c.blocks.isEmpty && c.shoutReads.isEmpty && pub.length == c.pubIoWords.length &&
    (c.pubIoWords.zip pub).all (fun p => w p.1 == p.2) &&
    c.andRows.all (fun r => (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w == 0#64) &&
    c.mulRows.all (fun r => (r.lhs.eval w).toNat * (r.rhs.eval w).toNat ==
      (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat)

/-- **What `checkB` decides.** A witness `checkB` accepts satisfies the circuit with public
words `pub`. -/
theorem checkB_sat (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : checkB c pub w = true) : c.Sat pub w := by
  simp only [checkB, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb, hs⟩, hl⟩, hp⟩, ha⟩, hm⟩ := h
  refine ⟨hl, fun k hk hkw => ?_, fun r hr => ?_, fun r hr => ?_, fun rd hrd => ?_⟩
  · have hmem : (c.pubIoWords[k], pub[k]) ∈ c.pubIoWords.zip pub := by
      have hz : k < (c.pubIoWords.zip pub).length := by simp; omega
      have he : (c.pubIoWords.zip pub)[k] = (c.pubIoWords[k], pub[k]) := List.getElem_zip
      rw [← he]
      exact List.getElem_mem hz
    exact hp _ hmem
  · simp only [SlabCircuit.allAndRows, hb, List.flatMap_nil, List.nil_append] at hr
    have := ha r hr
    simpa [SlabAndRow.Sat] using this
  · have := hm r hr
    simpa [SlabMul64Row.Sat] using this
  · simp [SlabCircuit.allShoutReads, hb, hs] at hrd

/-- The first row a witness does not satisfy, for a message. -/
def firstFailure (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) : String := Id.run do
  if pub.length != c.pubIoWords.length then
    return s!"{pub.length} public words for {c.pubIoWords.length}"
  let mut k := 0
  for (i, v) in c.pubIoWords.zip pub do
    if w i != v then return s!"public word {k} (word {i})"
    k := k + 1
  k := 0
  for r in c.andRows do
    if (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w != 0#64 then return s!"AND row {k}: {repr r}"
    k := k + 1
  k := 0
  for r in c.mulRows do
    if (r.lhs.eval w).toNat * (r.rhs.eval w).toNat != (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat then
      return s!"multiplication row {k}: {repr r}"
    k := k + 1
  return "none"

/-! ## Solving -/

/-- A partial witness. -/
structure Part where
  val : Array (BitVec 64)
  known : Array Bool

def Part.get (p : Part) (i : Nat) : BitVec 64 := p.val.getD i 0#64
def Part.has (p : Part) (i : Nat) : Bool := p.known.getD i false
def Part.set (p : Part) (i : Nat) (v : BitVec 64) : Part :=
  { val := p.val.set! i v, known := p.known.set! i true }

def linWords (l : SlabLin) : List Nat := l.terms.map (·.1)

/-- The one word a linear form is, if it is one word unshifted. -/
def single (l : SlabLin) : Option Nat :=
  match l with
  | ⟨c, [(i, .id)]⟩ => if c == 0#64 then some i else none
  | _ => none

/-- The value a row with the one unknown word `u` gives it, if it determines it. -/
def rowGives (p : Part) (u : Nat) (r : SlabAndRow) : Option (BitVec 64) :=
  let w := p.get
  let cTerms := r.c.terms.filter fun t => t.1 == u
  if !(linWords r.a).contains u && !(linWords r.b).contains u && cTerms == [(u, .id)] then
    -- `w u = (a & b) ⊕ (c without u)`
    some ((r.a.eval w &&& r.b.eval w) ^^^ (⟨r.c.constWord, r.c.terms.filter fun t => !(t.1 == u)⟩ :
      SlabLin).eval w)
  else
    -- a carry row `carryRow A B cin u`: `c` is `u`, `u << 1`, then the carry in
    match r.c.terms with
    | (u1, .id) :: (u2, .sll 1) :: rest =>
      if u1 == u && u2 == u then
        let cin : SlabLin := ⟨r.c.constWord, rest⟩
        let cut := fun (l : SlabLin) =>
          (⟨l.constWord ^^^ cin.constWord, l.terms.take (l.terms.length - 1 - cin.terms.length)⟩ : SlabLin)
        let A := (cut r.a).eval w
        let B := (cut r.b).eval w
        let c0 := (cin.eval w).getLsbD 0
        let S := A.toNat + B.toNat + (if c0 then 1 else 0)
        -- carry out of bit `i` is bit `i + 1` of `S ⊕ A ⊕ B`
        some (BitVec.ofNat 64 ((S ^^^ A.toNat ^^^ B.toNat) >>> 1))
      else none
    | _ => none

/-- Little-endian limbs as a natural. -/
def limbsVal (p : Part) : List SlabLin → Nat
  | [] => 0
  | l :: ls => (l.eval p.get).toNat + 2 ^ 64 * limbsVal p ls

/-- Set the single words of `ls` to the limbs of `n`. -/
def setLimbs (p : Part) : List SlabLin → Nat → Part × List Nat
  | [], _ => (p, [])
  | l :: ls, n =>
    match single l with
    | some i =>
      let (p', new) := setLimbs (if p.has i then p else p.set i (BitVec.ofNat 64 n)) ls (n / 2 ^ 64)
      (p', if p.has i then new else i :: new)
    | none => setLimbs p ls (n / 2 ^ 64)

inductive Con where
  | and (r : SlabAndRow)
  | mul (r : SlabMul64Row)
  | div (h : DivHint)
  deriving Inhabited

def Con.words : Con → List Nat
  | .and r => linWords r.a ++ linWords r.b ++ linWords r.c
  | .mul r => linWords r.lhs ++ linWords r.rhs ++ linWords r.lo ++ linWords r.hi
  | .div h => (h.as ++ h.bs ++ h.q ++ h.r).flatMap linWords

/-- What one constraint determines now: the words it sets. -/
def Con.step (p : Part) : Con → Part × List Nat
  | .and r =>
    match (linWords r.a ++ linWords r.b ++ linWords r.c).filter (!p.has ·) with
    | u :: rest =>
      if rest.all (· == u) then
        match rowGives p u r with
        | some v => (p.set u v, [u])
        | none => (p, [])
      else (p, [])
    | [] => (p, [])
  | .mul r =>
    if (linWords r.lhs ++ linWords r.rhs).all p.has then
      let prod := (r.lhs.eval p.get).toNat * (r.rhs.eval p.get).toNat
      let (p1, n1) := match single r.lo with
        | some i => if p.has i then (p, []) else (p.set i (BitVec.ofNat 64 prod), [i])
        | none => (p, [])
      let (p2, n2) := match single r.hi with
        | some i => if p1.has i then (p1, []) else (p1.set i (BitVec.ofNat 64 (prod / 2 ^ 64)), [i])
        | none => (p1, [])
      (p2, n1 ++ n2)
    else (p, [])
  | .div h =>
    if ((h.as ++ h.bs).flatMap linWords).all p.has then
      let A := limbsVal p h.as
      let B := limbsVal p h.bs
      let (p1, n1) := setLimbs p h.q (A / B)
      let (p2, n2) := setLimbs p1 h.r (if B = 0 then 0 else A % B)
      (p2, n1 ++ n2)
    else (p, [])

/-- The dependencies of one template, shared by every instance. The watcher array
has one entry per witness word, including words with no consumers. -/
structure Prepared where
  cons : Array Con
  watch : Array (Array Nat)

def prepare (c : SlabCircuit) (hints : List DivHint) : Prepared := Id.run do
  let n := c.numWords
  let cons : Array Con :=
    (c.andRows.map Con.and ++ c.mulRows.map Con.mul ++ hints.map Con.div).toArray
  let mut watch : Array (Array Nat) := Array.replicate n #[]
  for k in [0:cons.size] do
    for i in (cons[k]!).words.eraseDups do
      if i < n then watch := watch.modify i (·.push k)
  return ⟨cons, watch⟩

/-- All assignments and the queue belong to this instance. -/
def Prepared.solve (plan : Prepared) (inputs : List (Nat × BitVec 64)) :
    Except String (Array (BitVec 64)) := Id.run do
  let ⟨cons, watch⟩ := plan
  let n := watch.size
  let mut p : Part := ⟨Array.replicate n 0#64, Array.replicate n false⟩
  for (i, v) in inputs do
    if i < n then p := p.set i v
  let mut queue : Array Nat := Array.range cons.size
  let mut qi := 0
  let mut fuel := 64 * (cons.size + n) + 64
  while qi < queue.size && fuel > 0 do
    fuel := fuel - 1
    let k := queue[qi]!
    qi := qi + 1
    let (p', new) := (cons[k]!).step p
    p := p'
    for i in new do
      for k' in watch.getD i #[] do
        queue := queue.push k'
  match (List.range n).find? (!p.has ·) with
  | some i =>
    let missing := ((List.range n).filter (!p.has ·)).length
    return .error s!"no row determines word {i} ({missing} of {n} words unknown)"
  | none => return .ok p.val

/-- Solve a single circuit from its inputs. An error names a word nothing determines. -/
def solve (c : SlabCircuit) (hints : List DivHint) (inputs : List (Nat × BitVec 64)) :
    Except String (Array (BitVec 64)) :=
  (prepare c hints).solve inputs

/-! ## A check on a small circuit -/

/-- `A / B` and `A mod B` of two-limb words through `divModW`, then `A * B` through `mulW`. -/
private def demo : SlabM (List SlabLin × List SlabLin × List SlabLin) := do
  let a ← allocPubVec 2
  let b ← allocPubVec 2
  let as := a.words.map WWord.lin
  let bs := b.words.map WWord.lin
  let qr ← PanZk.Zkvm.Word256.divModW as bs
  let p ← PanZk.Zkvm.Word256.mulW as bs
  return (qr.1, qr.2, p)

private def demoCheck (A B : Nat) : Bool :=
  let r := demo.run SlabSt.empty
  let c := r.2.toCircuit
  let (q, rm, _) := r.1
  let pub := [BitVec.ofNat 64 A, BitVec.ofNat 64 (A / 2 ^ 64), BitVec.ofNat 64 B,
    BitVec.ofNat 64 (B / 2 ^ 64)]
  let hint : DivHint :=
    { as := [SlabLin.word 0, SlabLin.word 1], bs := [SlabLin.word 2, SlabLin.word 3], q, r := rm }
  match solve c [hint] ((List.range 4).zip pub) with
  | .ok w => checkB c pub (fun i => w.getD i 0#64)
  | .error _ => false

#guard demoCheck (2 ^ 100 + 12345) (2 ^ 70 + 3)
#guard demoCheck 999 0
#guard demoCheck (2 ^ 128 - 1) (2 ^ 64 - 1)

end Dreggference.Evm.SlabSolve
