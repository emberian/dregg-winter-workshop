-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentEmit

/-! # A bound hiding slab as verifier steps

The values in a run of `dsig_slab::hidden::Recorder` are affine forms in
committed pads. A zero check contributes one equation on the bank. Neither the
pads nor the unmasked evaluations are inputs to this program. The only hidden
product in WordRows is A times B. Its wire and the two product checks have
their own slots after the sent values. The batch has its own two pads per
round after the runs. -/

namespace PanZk.Zkvm.TransparentHiding

open Dsig.BinField
open PanZk.Zkvm.TransparentVm
open TransparentMults (Parse nat many eqTable)
open TransparentWiring (Wiring)
open TransparentClosing (TSeg Piece Cover)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

abbrev M := VM bin192

/-- A padded public part and sparse coefficients, allowing repeated slots. -/
structure H where
  c : V
  terms : List (Nat × V) := []

def H.plus (x y : H) : M H := do
  return ⟨← add x.c y.c, x.terms ++ y.terms⟩

def H.times (x : H) (r : V) : M H := do
  return ⟨← mul x.c r, ← x.terms.mapM fun (s, a) => do return (s, ← mul a r)⟩

def padded (base : Nat) (c : V) : M H := do return ⟨c, [(base, ← const 1)]⟩

def takeH (base : Nat) : M H := do padded base (← recv1)

/-- Degree three, at the four nodes 0,1,2,3. The message omits the value
at one. Its pad is the pad of the value at zero plus that of the claim. -/
def cubic (claim : H) (base : Nat) : M (V × H) := do
  let msg ← recv 3
  let r ← challenge
  let ds ← (List.range 4).mapM fun j => lin (node j) [(r, 1)]
  let ws ← (List.range 4).mapM fun i => do
    let others := (ds.zipIdx.filter fun (_, j) => j != i).map Prod.fst
    scale ((cachedWeights bin192 3).getD i 0) (← TransparentLinks.prod others)
  let a ← claim.times (ws.getD 1 0)
  let m0 ← add (ws.getD 0 0) (ws.getD 1 0)
  let coeffs := [m0, ws.getD 2 0, ws.getD 3 0]
  return (r, ← a.plus ⟨← TransparentClosing.dot msg coeffs, coeffs.zipIdx.map fun (v,i) => (base+i,v)⟩)

/-- The message is (c₀,c₂). The coefficient of the previous claim is r
and that of c₂ is r+r². Each message has two fresh slots. -/
def quads (start : H) (base n : Nat) : M (List V × H) := do
  let mut claim := start
  let mut point := []
  for i in List.range n do
    let a ← takeH (base + 2*i)
    let b ← takeH (base + 2*i + 1)
    let r ← challenge
    claim ← (← a.plus (← claim.times r)).plus (← b.times (← add r (← mul r r)))
    point := point ++ [r]
  return (point, claim)

/-- Rows at their actual indices after the product/linear split and the
placement of uniform blocks. The same shift and constant programs serve a
SemVM region and an SLBC. Use arrays for the two large eq tables. -/
structure Rows where
  vars : Nat
  terms : List TransparentRows.Term
  constants : List TransparentRows.Const
  count : Nat

def readRows (words : Nat) : Parse Rows := do
  let vars ← nat
  let count ← nat
  guard (vars ≤ 40 && count ≤ 2^vars)
  let mut ts := []
  let mut cs := []
  for _ in List.range count do
    let row ← nat
    guard (row < 2^vars)
    for side in List.range 3 do
      for _ in List.range (← nat) do
        let w ← nat
        let op ← nat
        guard (w < words && Dsig.Sheetpan.opOk op)
        ts := (w, op, side, row) :: ts
    for side in List.range 3 do
      let c ← nat
      guard (c < 2^64)
      if c != 0 then cs := (side, c, row) :: cs
  return ⟨vars, ts.reverse, cs.reverse, count⟩

/-- The same grouping and weight specification as for transparent rows. -/
def groups (ts : List TransparentRows.Term) := TransparentRows.byShift ts

def rowTerms (rows : Rows) (r rho : List V) (words : Array V) (γ γ2 : V) : M (V × V) := do
  let sides := TransparentWords.sideWeight γ γ2
  let eqJ := (← eqTable (r.take 6)).toArray
  let eqI := (← eqTable (r.drop 6)).toArray
  let cs ← TransparentRows.constants (eqJ.getD · 0) (eqI.getD · 0) sides (TransparentRows.bySide rows.constants)
  let gs := groups rows.terms
  let shifts ← TransparentWords.shiftForms (gs.map Prod.fst) (r.take 6) (rho.take 6)
  let wt ← TransparentRows.weight (eqI.getD · 0) (words.getD · 0) (fun op => (shifts.lookup op).getD 0) sides gs
  return (cs, wt)

abbrev Claim := List V × H

/-- The word system binds segment zero. The digest of the entire circuit
has already been absorbed. The linear system takes its own τ and γ³. -/
def wordRun (prod linear : Rows) (n : Nat) : M (Claim × List H × Nat) := do
  absorbConst 0
  absorbConst 0
  let outer := prod.vars + 6
  let τ ← challenges outer
  let mut r := []
  let mut claim : H := ⟨← const 0, []⟩
  for i in List.range outer do
    let (x, next) ← cubic claim (3*i)
    r := r ++ [x]
    claim := next
  let j := 3*outer
  let a ← takeH j
  let b ← takeH (j+1)
  let c ← takeH (j+2)
  let u ← challenges (if linear.count == 0 then 0 else linear.vars + 6)
  let γ ← challenge
  let γ2 ← mul γ γ
  let abc ← (← a.plus (← b.times γ)).plus (← c.times γ2)
  let (rho, inner) ← quads abc (j+3) n
  let v ← takeH (j+3+2*n)
  let sends := j+4+2*n
  let ab ← takeH sends
  let cross ← takeH (sends+2)
  let e ← challenge
  let z ← recv1
  let eq ← eqEval τ r
  let outerQ ← claim.plus (← (← ab.plus c).times eq)
  let words := (← eqTable (rho.drop 6)).toArray
  let (k, w) ← rowTerms prod r rho words γ γ2
  let (k, w) ← if linear.count == 0 then pure (k,w) else do
    let γ3 ← mul γ γ2
    let (l,t) ← rowTerms linear u rho words γ γ2
    pure (← add k (← mul γ3 l), ← add w (← mul γ3 t))
  -- The constant offset is part of the initial claim. Each inner
  -- quadratic round transports it with the coefficient r.
  let corr ← rho.foldlM mul k
  let innerQ ← (← inner.plus ⟨corr, []⟩).plus (← v.times w)
  let opens ← (← a.times e).plus (← padded (sends+1) z)
  let ties ← (← (← b.times z).plus (← ab.times e)).plus cross
  return ((rho, v), [outerQ, innerQ, opens, ties], sends+3)

/-- Every supplied bit is Boolean and its word is the one in the binding.
Read triples ending at or before the last public word, including pinned
words to the left for an array shorter than three. -/
def wordBits (index width : Nat) : M (List V) := do
  (List.range width).mapM fun i => do
    let b ← value (.input 2 (4 * (index + i)))
    assertEq b (← mul b b)
    return b

def checkPacked (off : Nat) (parts : List (List V)) (fixed : bin192.E) : M Unit := do
  let x ← value (.input 0 off)
  let ts := parts.zipIdx.flatMap fun (bits, l) => bits.zipIdx.map fun (b,i) => (b, bin192.limb l (2^i))
  assertZero (← lin fixed ((x,1) :: ts))

def publicBits (start n : Nat) (header : List Nat) : M (List (List V)) := do
  let bits ← (List.range n).mapM fun i => wordBits (64*i) 64
  for k in List.range ((n+2)/3) do
    let p := min (3*k) (n-3)
    let pad := 3 - min 3 n
    let off := start + p - pad
    let fixed := (List.range pad).foldl (fun v i => v + bin192.limb i (header.getD (off+i) 0)) 0
    checkPacked off (List.replicate pad [] ++ (bits.drop p).take 3) fixed
  return bits

/-- Indices in the statement of the singleton fixed words, then of each
fixed slice. `wire_instance` collects maximal ascending runs in this order. -/
def places (runs : List Nat) : List Nat × List (List Nat) := Id.run do
  let mut i := 0
  let mut single := []
  let mut slices := []
  for n in runs do
    if n = 1 then single := i :: single
    else slices := (List.range' i n) :: slices
    i := i+n
  return (single.reverse, slices.reverse)

/-- The absorbed word of each public value in the explicit wiring header.
There are no other lists in the bound one-segment fragment. -/
def wireTies (runs : List Nat) (start header : Nat) : List (Nat × Nat) := Id.run do
  let (one, slices) := places runs
  let first := header+1+9
  let mut ties := one.zipIdx.map fun (k,i) => (start+k, first+2*i+1)
  let mut off := first + 2*one.length
  for slice in slices do
    ties := ties ++ slice.zipIdx.map fun (k,i) => (start+k, off+3+i)
    off := off+3+slice.length
  return ties

/-- Explicit wiring, with every public word (including contiguous slices)
tied to the binding. The shape fixes the addresses, lengths and strides. -/
def wireRun (W : Wiring) (runs : List Nat) (bits : List (List V)) (base start : Nat) :
    M (List Claim × List H × Nat × List (Nat × Nat)) := do
  absorbConst 1
  let pos := (← get).cur.apos
  let ties := wireTies runs start pos
  let (one, slices) := places runs
  let mut qs := []
  let ch ← if W.legacyFlat then TransparentWiring.weights W else do
    TransparentWiring.absorbHeader W.compactBytes fun i => ties.any fun p => p.2 == pos+1+i
    let (placed, mu) := W.place
    let r ← challenges mu
    let eq6 ← eqTable (r.take 6)
    let blocks ← placed.mapM fun b => do
      let hi ← TransparentLinks.prod (← TransparentLinks.eqIndexFactors (r.drop b.vars) (b.base >>> b.vars))
      let ek ← eqTable ((r.drop b.bVars).take (b.vars-b.bVars))
      return (b,hi,ek)
    let parts ← blocks.mapM fun (b,hi,ek) => do
      let js := match b.kind with
        | .fixedWords => one
        | .slice i => slices.getD i []
        | _ => []
      let vs ← js.mapM fun j => TransparentClosing.dot eq6 (bits.getD j [])
      mul hi (← TransparentClosing.dot (ek.take js.length) vs)
    qs := [⟨← sum parts, []⟩]
    pure { r, blocks : TransparentWiring.Challenges }
  let mut claims := []
  let shares ← (List.range W.blocks.length).mapM fun i => takeH (base+i)
  let mut off := base + shares.length
  if !shares.isEmpty then
    let target ← shares.foldlM H.plus (qs.headD ⟨← const 0, []⟩)
    qs := [target]
  for ((idx, n), share) in W.blocks.zip shares do
    let (rho, claim) ← quads share off n
    let v ← takeH (off+2*n)
    let full ← TransparentLinks.lift W.bitVars { vars := n, sel := idx >>> n } rho
    let w ← TransparentWiring.weightAt W ch full
    qs := qs ++ [← claim.plus (← v.times w)]
    claims := claims ++ [(full,v)]
    off := off + 2*n + 1
  return (claims, qs, max (base+1) off, ties)

/-- The reserved placement, as the compiled claim batch reads it. Each
piece carries its own axes. -/
def readTiling : Parse (Nat × Nat × List TSeg) := do
  guard ((← nat) == 1)
  let n ← nat
  let nc ← nat
  let ns ← nat
  let np ← nat
  let na ← nat
  let ss ← many ns do pure (← nat, ← nat, ← nat, ← nat)
  let ps ← many np do pure (← nat, ← nat, ← nat)
  let axes ← many na do
    let v ← nat
    let tag ← nat
    let x ← nat
    let i ← nat
    guard (v ≤ 63 && tag ≤ 1 && (tag == 1 || x ≤ v))
    pure (v, if tag == 0 then Cover.block x (i <<< x) else Cover.repeat x)
  let segs ← ss.mapM fun (offset, vars, first, count) => do
    guard (first+count ≤ np && vars ≤ n)
    let parts ← ((ps.drop first).take count).zipIdx.mapM fun ((sel, at_, len), k) => do
      guard (at_+len ≤ na)
      let (widths,covers) := ((axes.drop at_).take len).unzip
      let t := 6 + (covers.map Cover.free).sum
      guard (t ≤ nc && sel < 2^(nc-t))
      pure (widths, { part := k, vars := t, sel, covers : Piece })
    pure { vars, sel := offset >>> vars, parts := parts.map Prod.fst, pieces := parts.map Prod.snd : TSeg }
  let c : TransparentClosing.Closing := ⟨n, nc, some segs, [(0,0),(0,0)]⟩
  guard c.ok
  return (n,nc,segs)

/-- One hidden claim batch and its residual bank equation. Only the public
parts are reabsorbed. The final value is sent in the clear. -/
def batch (claims : List Claim) (base n : Nat) (tiling : List TSeg) : M (List V × V × H) := do
  absorbConst (BitVec.ofNat 64 claims.length)
  for (_,v) in claims do assertEq (← recv1) v.c
  let γ ← challenge
  let mut initial : H := ⟨← const 0, []⟩
  for (_,v) in claims.reverse do initial ← (← initial.times γ).plus v
  let (r, q) ← quads initial base n
  let v ← recv1
  let selectors ← TransparentClosing.pieceSelectorsSteps tiling r
  let mut w ← const 0
  for (z,_) in claims.reverse do
    let t ← TransparentClosing.tilingWeightSteps (some tiling) selectors (z.map .val) r
    w ← add (← mul w γ) (← t.toV)
  return (r,v,← q.plus ⟨← mul w v, []⟩)

/-- Fold in verifier order after the last batch message. Equal slots in
different queries are summed by the word claim's linear evaluation. -/
def foldBank (queries : List H) : M H := do
  let lambda ← challenge
  let mut acc : H := ⟨← const 0, []⟩
  for q in queries.reverse do acc ← (← acc.times lambda).plus q
  align
  return acc

end PanZk.Zkvm.TransparentHiding
