-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Round
import SolanaLift.LastProof.Transcript
import SolanaLift.LastProof.Canon
import SolanaLift.LastProof.Opening
import Dsig.LastProof.Multiproof
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.Steps` — what each step of the main program does, and the main program as its steps one after another

`mainG` writes the main program as a list of `Step`s, and its code is their `Step.code` one after another. Here each step has what it
asks of the memory before it (`Step.Pre`) and what it then makes of it (`Step.Post`), over the bytes outside the stack; a step that is a
function of its own (`Step.part`) does what its steps do in order.

**The contracts.** `StepOk E fs st`: every run of the step's code that goes on, from a memory where the step's `Pre` holds, ends in one
where its `Post` holds. Where the step calls a function of the program, this is that function's contract. `steps_exec` is the
composition: a run of the steps' code that goes on, in a program where every step is `StepOk`, takes the memory through the steps
(`Steps.Does`).

A step's `Post` says what it computes in `E = F_p[X]/(X^6 - 31)` (`eltAt`, `Canon`), of the transcript (`digestAt`), or of the bytes, and
which bytes it may change; the stack is the functions' and no step's result.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## The memory -/

abbrev Bytes := UInt64 → UInt8

/-- An address of the program, as a word. -/
abbrev adr (n : Nat) : UInt64 := UInt64.ofNat n

/-- The stack: the functions' frames. -/
def InStack (z : UInt64) : Prop := 0x200000000 ≤ z.toNat ∧ z.toNat < 0x300000000

/-- `z` is one of the `n` bytes from `a` on. -/
def Within (a n : Nat) (z : UInt64) : Prop := (z - adr a).toNat < n

/-- Outside the stack and outside `out`, `M'` is `M`. -/
def Keeps (M M' : Bytes) (out : UInt64 → Prop) : Prop := ∀ z, ¬ InStack z → ¬ out z → M' z = M z

/-- An element's 24 bytes at `a` lie in the heap or after it, and before the end of the addresses. -/
def Ok24 (a : Nat) : Prop := 0x300000000 ≤ a ∧ a + 24 ≤ 2 ^ 64

/-- Two elements' bytes do not meet. -/
def SepN (a b : Nat) : Prop := a + 24 ≤ b ∨ b + 24 ≤ a

/-- The element at `a`. -/
def elt (M : Bytes) (a : Nat) : Ext := eltAt M (adr a)
def canonAt (M : Bytes) (a : Nat) : Prop := Canon M (adr a)

/-- The 32-bit word at `o` of the bytes `l`. -/
def w32 (l : List UInt8) (o : Nat) : Nat := (List.range 4).foldr (fun b acc => acc * 256 + (l.getD (o + b) 0).toNat) 0

def sha (l : List UInt8) : List UInt8 := Dsig.Sha256.sha256 l

/-- The digest after `n` steps. -/
def shaN : Nat → List UInt8 → List UInt8
  | 0, d => d
  | n + 1, d => shaN n (sha d)

/-- The `n` digests from `a` on. -/
def chunks (M : Bytes) (a n : Nat) : List (List UInt8) := (List.range n).map fun j => bytesAt M (adr (a + 32 * j)) 32

/-- What the machine is in, besides its memory: the check's fault is not readable, and the frames of calls fit in the stack. -/
def Ctx (k : Nat) (s : St) : Prop :=
  ¬ s.mem.reads rejectAt 8 ∧ 0x200000000 ≤ (s.reg fp).toNat ∧ (s.reg fp).toNat + 4096 * k ≤ 0x300000000

/-! ## What the functions compute -/

/-- `shiftF`'s fold: coordinate `i` takes the pair to `(f0 S + f1 U, f1 D)` where bit `i` of the amount is clear, to `(f0 U, f1 S + f0 D)` where
it is set. -/
def shiftFold (S U D : Nat → Ext) (amount : Nat) : Nat → Ext × Ext → Ext × Ext
  | 0, f => f
  | i + 1, f =>
    let g := shiftFold S U D amount i f
    if (amount >>> i) % 2 = 0 then (CommRingOps.add (CommRingOps.mul g.1 (S i)) (CommRingOps.mul g.2 (U i)), CommRingOps.mul g.2 (D i))
    else (CommRingOps.mul g.1 (U i), CommRingOps.add (CommRingOps.mul g.2 (S i)) (CommRingOps.mul g.1 (D i)))

/-- `eqPowersF`'s value for the word `y`: `Π_{i < rem} (P_i + y^(2^i) Q_i)`, then for each of `nb` blocks of eight coefficients `C j`, their
polynomial at `Y^(8^j)`, `Y = y^(2^rem)`; every power of the word reduced modulo `p`. -/
def eqPowVal (y : Nat) (P Q : Nat → Ext) (C : Nat → Nat → Ext) (rem nb : Nat) : Ext :=
  let ys : Nat → Nat := fun i => y ^ (2 ^ i) % prime
  let first := (List.range rem).foldl (fun acc i => CommRingOps.mul acc (CommRingOps.add (P i) (CommRingOps.mul (natToRing (ys i)) (Q i))))
    CommRingOps.one
  (List.range nb).foldl (fun acc j =>
    CommRingOps.mul acc (sumTo (fun m => CommRingOps.mul (C j m) (natToRing ((ys rem) ^ (8 ^ j * m) % prime))) 8)) first

/-- Product of the selected words at address zero. `rootPowerF_spec`
identifies the modular power when the root table has been loaded. -/
def rootPowN (M : Bytes) (D x : Nat) : Nat :=
  (List.range D).foldl (fun acc j => if x.testBit j then acc * (get64 M (adr (8 * (D - j)))).toNat % prime else acc) 1

/-! ## The rows of a round (`queriesF`) -/

section Queries
variable (p : Plan) (i at_ : Nat) (M : Bytes)

/-- The place drawn by draw `q`: bits of the digest after `q / 8 + 1` steps. -/
def placeOf (q : Nat) : Nat := w32 (shaN (q / 8 + 1) (digestAt M)) (4 * (q % 8)) % 2 ^ (p.rounds[i]!).D

/-- The draw row `q` answers. -/
def numOf (q : Nat) : Nat := (M (adr (at_ + q))).toNat

/-- What orders the rows: a row's place and the number of its draw. -/
def keyOf (q : Nat) : Nat := placeOf p i M (numOf at_ M q) * 256 + numOf at_ M q + 1

/-- Where row `q` starts. -/
def rowAt (q : Nat) : Nat := at_ + (p.rounds[i]!).t + q * (p.rowBytes i + p.pathBytes i)

/-- The bytes of row `q`. -/
def rowBytesOf (q : Nat) : List UInt8 := bytesAt M (adr (rowAt p i at_ q)) (p.rowBytes i)

/-- Symbol `b` of row `q`: a word of `F_p` in the first round, an element in the others. -/
def symOf (q b : Nat) : Ext :=
  if i = 0 then natToRing (w32 (rowBytesOf p i at_ M q) (4 * b)) else elt M (rowAt p i at_ q + 24 * b)

end Queries

/-- The node of two nodes. -/
def node2 (x y : List UInt8) : List UInt8 := sha (x ++ y)

/-- The tree's leaves and rows: the prover's tree (`fixed = false`) or the circuit's (`fixed = true`) in the first round. -/
def leafOf (p : Plan) (i at_ : Nat) (M : Bytes) (fixed : Bool) (twoTrees : Bool) (q : Nat) : List UInt8 :=
  let row := rowBytesOf p i at_ M q
  if !twoTrees then sha row
  else if fixed then sha ((row.drop 108).take 20 ++ (row.drop 236).take 20)
  else sha (row.take 108 ++ (row.drop 128).take 108)

/-- The rows as `Dsig.LastProof.Multiproof.opened` reads them: each row's place, its leaf, and the siblings it climbs by alone. -/
def rowsOf (p : Plan) (i at_ : Nat) (M : Bytes) (fixed twoTrees : Bool) : List (Nat × List UInt8 × List (List UInt8)) :=
  let r := p.rounds[i]!
  (List.range r.t).map fun q =>
    (placeOf p i M (numOf at_ M q), leafOf p i at_ M fixed twoTrees q,
      if fixed then chunks M (rowAt p i at_ q + p.rowBytes i + 32 * Plan.own r) p.ownFixed
      else chunks M (rowAt p i at_ q + p.rowBytes i) (Plan.own r))

/-- Regions of `(start, bytes)` that do not meet. -/
def Apart (rs : List (Nat × Nat)) : Prop := rs.Pairwise fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

/-- Numeric limits of the instructions that consume the rows. The base
dot product takes groups of four words. The two first-round trees split
a 64-word row. The last Horner loop starts with its leading coefficient. -/
structure QueryShape (p : Plan) (i : Nat) (second : Option Second) : Prop where
  width : (p.rounds[i]!).k ≤ 26
  depth : (p.rounds[i]!).cap + (p.rounds[i]!).m ≤ (p.rounds[i]!).D
  fixed : ∀ f, second = some f → i = 0 ∧ p.fixed.cap + p.fixed.m ≤ (p.rounds[i]!).D
  first : i = 0 → (p.rounds[i]!).k = 6
  last : i + 1 = p.rounds.length → 2 ≤ 2 ^ p.fin ∧ 2 ^ p.fin < 2 ^ 31

/-- What `queriesF` asks: its rooms in the heap, apart; the table of `eq(α, ·)` and in the last round the last table canonical; the rows,
the commitment and the siblings read together in the input; the roots of the read-only data words of `F_p`. -/
def QueriesPre (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) (M : Bytes) : Prop :=
  let r := p.rounds[i]!
  let mine : List (Nat × Nat) := [(w.values, 24 * r.t), (w.points, 8 * r.t), (w.drawn, 8 * r.t), (w.nodes, 40 * (r.t + 1))] ++
    match second with | some f => [(f.nodes, 40 * (r.t + 1))] | none => []
  1 ≤ r.t ∧ r.t < 255 ∧ 1 ≤ r.D ∧ r.D ≤ 27 ∧ Apart mine ∧ (∀ x ∈ mine, heap + 128 ≤ x.1 ∧ x.1 + x.2 ≤ input) ∧
  (∀ b, b < 2 ^ r.k → Ok24 (w.table + 24 * b) ∧ heap + 128 ≤ w.table + 24 * b ∧
    canonAt M (w.table + 24 * b) ∧ ∀ x ∈ mine, SepN (w.table + 24 * b) x.1 ∧
    (w.table + 24 * b + 24 ≤ x.1 ∨ x.1 + x.2 ≤ w.table + 24 * b)) ∧
  (i + 1 = p.rounds.length → ∀ j, j < 2 ^ p.fin → Ok24 (final + 24 * j) ∧ heap + 128 ≤ final + 24 * j ∧
    canonAt M (final + 24 * j) ∧
    ∀ x ∈ mine, final + 24 * j + 24 ≤ x.1 ∨ x.1 + x.2 ≤ final + 24 * j) ∧
  input ≤ at_ ∧ input ≤ cap ∧ input ≤ (get64 M (adr pool)).toNat ∧ at_ + 2 ^ 40 ≤ 2 ^ 63 ∧ cap + 2 ^ 40 ≤ 2 ^ 63 ∧
    (get64 M (adr pool)).toNat + 2 ^ 40 ≤ 2 ^ 63 ∧
  (∀ j, j ≤ 27 → (get64 M (adr (8 * j))).toNat < prime) ∧
  (match second with | some f => f.cap + 32 * 2 ^ p.fixed.cap ≤ 0x200000000 | none => True) ∧
  QueryShape p i second

/-- **What `queriesF` does.** The rows answer the draws, each draw once and in the order of their places; the transcript stepped once for
every eight draws; the rows' leaves, by their own siblings and those read together from the pool, are the commitment's nodes
(`Multiproof.opened`), in the first round in both trees; each row's combination by the table is at `values`, its point at `points`; in the
last round each combination is the last table at the point; the pool is past the siblings read. -/
def QueriesPost (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) (M M' : Bytes) : Prop :=
  let r := p.rounds[i]!
  let P0 := (get64 M (adr pool)).toNat
  let places := (List.range r.t).map (placeOf p i M)
  (∀ q, q < r.t → numOf at_ M q < r.t) ∧
  (∀ q, q + 1 < r.t → keyOf p i at_ M q < keyOf p i at_ M (q + 1)) ∧
  digestAt M' = shaN ((r.t + 7) / 8) (digestAt M) ∧
  (∃ used : Nat, Dsig.LastProof.Multiproof.opened node2 (chunks M cap (2 ^ r.cap)) (Plan.own r) r.m places
      (rowsOf p i at_ M false second.isSome) (chunks M P0 used) = some [] ∧
    match second with
    | none => (get64 M' (adr pool)).toNat = P0 + 32 * used
    | some f => ∃ used' : Nat, Dsig.LastProof.Multiproof.opened node2 (chunks M f.cap (2 ^ p.fixed.cap)) p.ownFixed p.fixed.m places
        (rowsOf p i at_ M true true) (chunks M (P0 + 32 * used) used') = some [] ∧
      (get64 M' (adr pool)).toNat = P0 + 32 * (used + used')) ∧
  (∀ q, q < r.t → canonAt M' (w.values + 24 * q) ∧
    elt M' (w.values + 24 * q) = sumTo (fun b => CommRingOps.mul (symOf p i at_ M q b) (elt M (w.table + 24 * b))) (2 ^ r.k) ∧
    (i = 0 → ∀ b, b < 2 ^ r.k → w32 (rowBytesOf p i at_ M q) (4 * b) < prime) ∧
    (i ≠ 0 → ∀ b, b < 2 ^ r.k → canonAt M (rowAt p i at_ q + 24 * b)) ∧
    (get64 M' (adr (w.points + 8 * q))).toNat = rootPowN M r.D (placeOf p i M (numOf at_ M q)) ∧
    (i + 1 = p.rounds.length → elt M' (w.values + 24 * q) =
      sumTo (fun j => CommRingOps.mul (elt M (final + 24 * j)) (ringPow (natToRing (rootPowN M r.D (placeOf p i M (numOf at_ M q)))) j))
        (2 ^ p.fin))) ∧
  Keeps M M' fun z => Within heap 32 z ∨ Within slices 32 z ∨ Within pool 8 z ∨ Within w.values (24 * r.t) z ∨
    Within w.points (8 * r.t) z ∨ Within w.drawn (8 * r.t) z ∨ Within w.nodes (40 * (r.t + 1)) z ∨
    ∃ f, second = some f ∧ Within f.nodes (40 * (r.t + 1)) z

/-! ## The steps -/

/-- What the steps are read in: the plan, and where the products of three that `eqPowersF` reads end (`mainG`'s second result). -/
structure Env where
  p : Plan
  ends : Nat

def Step.isPart : Step → Bool
  | .part .. => true
  | _ => false

/-- What a step asks of the memory before it. -/
def Step.Pre (E : Env) : Step → Bytes → Prop
  | .op o d a b, M => Ok24 d ∧ Ok24 a ∧ Ok24 b ∧ canonAt M a ∧ canonAt M b ∧ (o = .mulAdd → canonAt M d) ∧ (a = d ∨ SepN a d) ∧
      ((o = .add ∨ o = .sub) ∧ b = d ∨ SepN b d)
  | .round _ deg claim cs z, M => 2 ≤ deg ∧ 24 * deg < 2 ^ 31 ∧ Ok24 claim ∧ Ok24 z ∧ canonAt M claim ∧ canonAt M z ∧ z ≠ claim ∧ SepN z claim ∧
      ∀ j, j < deg → Ok24 (cs + 24 * j) ∧ canonAt M (cs + 24 * j) ∧ SepN (cs + 24 * j) claim ∧ (cs + 24 * j = z ∨ SepN (cs + 24 * j) z)
  | .word d a powers, M => Ok24 d ∧ a + 8 ≤ 2 ^ 64 ∧ 0x300000000 ≤ a ∧ ∀ j, j < 64 → Ok24 (powers + 24 * j) ∧ canonAt M (powers + 24 * j)
  | .number d v, _ => Ok24 d ∧ v < prime
  | .copy d a, _ => Ok24 d ∧ Ok24 a ∧ (a = d ∨ SepN a d)
  | .same a b, _ => Ok24 a ∧ Ok24 b
  | .take a len, _ => 0x300000000 ≤ a ∧ a + len ≤ 2 ^ 64 ∧ len < 2 ^ 32 ∧ (a + len ≤ slices ∨ slices + 32 ≤ a)
  | .canon a count, _ => 1 ≤ count ∧ count < 2 ^ 32 ∧ 0x300000000 ≤ a ∧ a + 24 * count ≤ 2 ^ 64
  | .challenge d, _ => Ok24 d ∧ heap + 40 ≤ d
  | .next, _ => True
  | .eqTable t x count, M | .monomials t x count, M => 1 ≤ count ∧ count < 32 ∧ 0x300000000 ≤ t ∧ t + 24 * 2 ^ count ≤ 2 ^ 64 ∧
      (t + 24 * 2 ^ count ≤ x ∨ x + 24 * count ≤ t) ∧ ∀ j, j < count → Ok24 (x + 24 * j) ∧ canonAt M (x + 24 * j)
  | .dot d a b count, M => 1 ≤ count ∧ count < 2 ^ 31 ∧ Ok24 d ∧ ∀ j, j < count → Ok24 (a + 24 * j) ∧ Ok24 (b + 24 * j) ∧
      canonAt M (a + 24 * j) ∧ canonAt M (b + 24 * j) ∧ SepN d (a + 24 * j) ∧ SepN d (b + 24 * j)
  | .shift _ d t amount count, M => 1 ≤ count ∧ count < 64 ∧ amount < 2 ^ 31 ∧ Ok24 d ∧ Ok24 (d + 24) ∧ canonAt M d ∧ canonAt M (d + 24) ∧
      ∀ j, j < 3 * count → Ok24 (t + 24 * j) ∧ canonAt M (t + 24 * j) ∧ SepN d (t + 24 * j) ∧ SepN (d + 24) (t + 24 * j)
  | .eqPowers d at_ rem xb cubes, M => (get64 M (adr at_)).toNat < prime ∧ 0x300000000 ≤ at_ ∧ at_ + 8 ≤ 2 ^ 64 ∧ rem < 2 ^ 31 ∧ Ok24 d ∧
      cubes + 192 ≤ E.ends ∧ (E.ends - cubes) % 192 = 0 ∧ E.ends < 2 ^ 63 ∧
      (∀ j, j < 2 * rem → Ok24 (xb + 24 * j) ∧ canonAt M (xb + 24 * j) ∧ SepN d (xb + 24 * j)) ∧
      ∀ j, j < 8 * ((E.ends - cubes) / 192) → Ok24 (cubes + 24 * j) ∧ canonAt M (cubes + 24 * j) ∧ SepN d (cubes + 24 * j)
  | .setPool v, _ => v < 2 ^ 64
  | .name ws, _ => ws.length ≤ 4
  | .grind g, _ => g < 64
  | .queries _ i cap at_ final w second, M => QueriesPre E.p i cap at_ final w second M
  | .part .., _ => True
  | .poolEnd, _ => True
  | .mark, _ => True

/-- What a step makes of the memory. -/
def Step.Post (E : Env) : Step → Bytes → Bytes → Prop
  | .op o d a b, M, M' => canonAt M' d ∧ elt M' d = o.val (elt M d) (elt M a) (elt M b) ∧ Keeps M M' (Within d 24)
  | .round _ deg claim cs z, M, M' => canonAt M' claim ∧
      elt M' claim = roundVal (elt M claim) (fun j => elt M (cs + 24 * j)) (elt M z) deg ∧ Keeps M M' (Within claim 24)
  | .word d a powers, M, M' => canonAt M' d ∧
      elt M' d = sumTo (fun j => if (get64 M (adr a)).toNat.testBit j then elt M (powers + 24 * j) else CommRingOps.zero) 64 ∧
      Keeps M M' (Within d 24)
  | .number d v, M, M' => canonAt M' d ∧ elt M' d = natToRing v ∧ Keeps M M' (Within d 24)
  | .copy d a, M, M' => (∀ j, j < 24 → M' (adr d + UInt64.ofNat j) = M (adr a + UInt64.ofNat j)) ∧ Keeps M M' (Within d 24)
  | .same a b, M, M' => M' = M ∧ bytesAt M (adr a) 24 = bytesAt M (adr b) 24
  | .take a len, M, M' => digestAt M' = sha (digestAt M ++ bytesAt M (adr a) len) ∧
      Keeps M M' fun z => Within heap 32 z ∨ Within slices 32 z
  | .canon a count, M, M' => M' = M ∧ ∀ j, j < count → canonAt M (a + 24 * j)
  | .challenge d, M, M' => canonAt M' d ∧ elt M' d = coinAt M ∧ Keeps M M' (Within d 24)
  | .next, M, M' => digestAt M' = sha (digestAt M) ∧ Keeps M M' fun z => Within heap 32 z ∨ Within slices 32 z
  | .eqTable t x count, M, M' => (∀ j, j < 2 ^ count → canonAt M' (t + 24 * j) ∧
        elt M' (t + 24 * j) = eqTab ((List.range count).map fun i => elt M (x + 24 * i)) j) ∧
      Keeps M M' (Within t (24 * 2 ^ count))
  | .monomials t x count, M, M' => (∀ j, j < 2 ^ count → canonAt M' (t + 24 * j) ∧
        elt M' (t + 24 * j) = Opening.mono ((List.range count).map fun i => elt M (x + 24 * i)) j) ∧
      Keeps M M' (Within t (24 * 2 ^ count))
  | .dot d a b count, M, M' => canonAt M' d ∧
      elt M' d = sumTo (fun j => CommRingOps.mul (elt M (a + 24 * j)) (elt M (b + 24 * j))) count ∧ Keeps M M' (Within d 24)
  | .shift _ d t amount count, M, M' => canonAt M' d ∧ canonAt M' (d + 24) ∧
      (elt M' d, elt M' (d + 24)) = shiftFold (fun j => elt M (t + 72 * j)) (fun j => elt M (t + 72 * j + 24))
        (fun j => elt M (t + 72 * j + 48)) amount count (elt M d, elt M (d + 24)) ∧ Keeps M M' (Within d 48)
  | .eqPowers d at_ rem xb cubes, M, M' => canonAt M' d ∧
      elt M' d = eqPowVal (get64 M (adr at_)).toNat (fun j => elt M (xb + 48 * j)) (fun j => elt M (xb + 48 * j + 24))
        (fun j m => elt M (cubes + 192 * j + 24 * m)) rem ((E.ends - cubes) / 192) ∧ Keeps M M' (Within d 24)
  | .setPool v, M, M' => get64 M' (adr pool) = adr v ∧ Keeps M M' (Within pool 8)
  | .name ws, M, M' => (∀ j, j < ws.length → get64 M' (adr (state + 8 * j)) = ws[j]!) ∧ Keeps M M' (Within state (8 * ws.length))
  | .grind g, M, M' => M' = M ∧ get64 M (adr state) &&& adr (2 ^ g - 1) = 0
  | .queries _ i cap at_ final w second, M, M' => QueriesPost E.p i cap at_ final w second M M'
  | .part .., _, _ => True
  | .poolEnd, M, M' => M' = M ∧ get64 M (adr pool) = get64 M (adr accountData - 8) + adr accountData
  | .mark, M, M' => M' = M

/-- Where a step calls a function that is not one of the program's fixed ones, that function is what the step means. -/
def Step.Placed (E : Env) (fs : List Code) : Step → Prop
  | .round f deg .. => fs[f]? = some (roundF deg)
  | .shift f .. => fs[f]? = some shiftF
  | .queries f i cap at_ final w second => fs[f]? = some (queriesF E.p i cap at_ final w second)
  | .part f body => fs[f]? = some (.all (body.map Step.code))
  | _ => True

/-- **The contract of a step**: a run of its code that goes on, from a memory where its `Pre` holds, ends where its `Post` holds. -/
def StepOk (E : Env) (fs : List Code) (st : Step) : Prop :=
  st.Placed E fs → ∀ D s n t, Exec fs D st.code s n t → Ctx 64 s → st.Pre E s.mem.byte → st.Post E s.mem.byte t.mem.byte

/-- A step taken in order: its `Post` where its `Pre` held. -/
def Step.Holds (E : Env) (st : Step) (M M' : Bytes) : Prop := st.Pre E M → st.Post E M M'

/-- The steps, one after another. -/
def Chain (R : Step → Bytes → Bytes → Prop) : List Step → Bytes → Bytes → Prop
  | [], M, M' => M' = M
  | st :: rest, M, M' => ∃ M1, R st M M1 ∧ Chain R rest M1 M'

/-- What a step does: a function of its own does its steps in order. -/
def Step.Does (E : Env) : Step → Bytes → Bytes → Prop
  | .part _ body => Chain (Step.Holds E) body
  | st => Step.Holds E st

abbrev Steps.Does (E : Env) : List Step → Bytes → Bytes → Prop := Chain (Step.Does E)

/-! ## What every run keeps -/

theorem leaving_mem (s : St) (v : Option Int32) : (s.leaving v).mem = s.mem := by cases v <;> rfl
theorem leaving_fp (s : St) (v : Option Int32) : (s.leaving v).reg fp = s.reg fp := by
  cases v
  · rfl
  · simp [St.leaving, St.set, Regs.set, fp, r0]

theorem runs_rd {fs : List Code} {d : Nat} {c : Code} {s : St} {n : Nat} {o : Out} (r : Runs fs d c s n o) : o.st.mem.rd = s.mem.rd := by
  induction r with
  | ops h => simp only [Out.st]; rw [h.det]; exact run_rd _ _
  | seq _ _ ih1 ih2 => rw [ih2]; exact ih1
  | seqRet _ ih => exact ih
  | skip | pass => rfl
  | enter _ _ ih => exact ih
  | done _ _ ih => exact ih
  | again _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | loopRet _ ih => exact ih
  | call _ _ ih => exact ih
  | sys h =>
    cases h <;> rfl
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | rightRet _ _ ih => exact ih
  | ret => exact congrArg Mem.rd (leaving_mem _ _)
  | out _ => exact congrArg Mem.rd (leaving_mem _ _)

/-- The code writes no frame pointer of its own: its instructions do not, and it returns nowhere. -/
def _root_.SolanaLift.Asm.Code.keepsFp : Code → Bool
  | .ops is => is.all fun i => i.dst != some fp
  | .seq a b => a.keepsFp && b.keepsFp
  | .unless _ b => b.keepsFp
  | .loop b _ => b.keepsFp
  | .call _ => true
  | .ite _ a b => a.keepsFp && b.keepsFp
  | .ret _ | .guard _ _ => false

theorem exec_fp {fs : List Code} {d : Nat} {c : Code} {s : St} {n : Nat} {o : Out} (r : Runs fs d c s n o) :
    c.keepsFp = true → o.st.reg fp = s.reg fp := by
  induction r with
  | ops h =>
    intro hk
    simp only [Out.st]
    rw [h.det]
    exact run_reg fp _ _ hk
  | seq _ _ ih1 ih2 => intro hk; simp only [Code.keepsFp, Bool.and_eq_true] at hk; rw [ih2 hk.2]; exact ih1 hk.1
  | seqRet _ ih => intro hk; simp only [Code.keepsFp, Bool.and_eq_true] at hk; exact ih hk.1
  | skip | pass => intro _; rfl
  | enter _ _ ih => intro hk; exact ih hk
  | done _ _ ih => intro hk; exact ih hk
  | again _ _ _ ih1 ih2 => intro hk; rw [ih2 hk]; exact ih1 hk
  | loopRet _ ih => intro hk; exact ih hk
  | call _ _ _ => intro _; exact leave_hi _ _ _ (by decide)
  | sys h =>
    intro _
    cases h <;> simp [Out.st, St.set, Regs.set, St.put, fp, r0]
  | left _ _ ih => intro hk; simp only [Code.keepsFp, Bool.and_eq_true] at hk; exact ih hk.1
  | right _ _ ih => intro hk; simp only [Code.keepsFp, Bool.and_eq_true] at hk; exact ih hk.2
  | rightRet _ _ ih => intro hk; simp only [Code.keepsFp, Bool.and_eq_true] at hk; exact ih hk.2
  | ret => intro hk; cases hk
  | out => intro hk; cases hk

theorem require_keepsFp (c : Cond) : (require c).keepsFp = true := rfl

theorem name_keepsFp : ∀ l : List (UInt64 × Nat),
    (l.flatMap fun (v, i) => [const r0 v, st64 r1 (i16 (8 * i)) r0]).all (fun i => i.dst != some fp) = true
  | [] => rfl
  | (v, i) :: l => by rw [List.flatMap_cons, List.all_append, name_keepsFp l]; rfl

theorem step_keepsFp : ∀ st : Step, st.code.keepsFp = true := by
  intro st
  cases st with
  | name ws =>
    show ((const r1 (.ofNat state)) :: (ws.zipIdx.flatMap fun (v, i) => [const r0 v, st64 r1 (i16 (8 * i)) r0])).all
      (fun i => i.dst != some fp) = true
    rw [List.all_cons, name_keepsFp]
    rfl
  | _ => rfl

theorem step_straight : ∀ st : Step, st.code.straight = true := by
  intro st
  cases st <;> rfl

theorem all_straight : ∀ cs : List Code, (∀ c ∈ cs, c.straight = true) → (Code.all cs).straight = true
  | [], _ => rfl
  | [c], h => h c (by simp)
  | c :: c' :: cs, h => by
    simp only [Code.all, Code.straight, Bool.and_eq_true]
    exact ⟨h c (by simp), all_straight (c' :: cs) fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-! ## The composition -/

/-- Pieces one after another, each of which takes `R` and keeps the machine's context. -/
theorem chain_all {fs : List Code} {D : Nat} (R : Step → Bytes → Bytes → Prop) (k : Nat)
    (one : ∀ st, ∀ s n t, Exec fs D st.code s n t → Ctx k s → R st s.mem.byte t.mem.byte ∧ Ctx k t) :
    ∀ (steps : List Step) (s : St) (n : Nat) (t : St), Exec fs D (.all (steps.map Step.code)) s n t → Ctx k s →
      Chain R steps s.mem.byte t.mem.byte ∧ Ctx k t
  | [], s, n, t, h, c => by
    obtain ⟨-, rfl⟩ := exec_ops h (fun _ e => by cases e)
    exact ⟨rfl, c⟩
  | [st], s, n, t, h, c => by
    obtain ⟨hr, ct⟩ := one st s n t h c
    exact ⟨⟨t.mem.byte, hr, rfl⟩, ct⟩
  | st :: st' :: rest, s, n, t, h, c => by
    obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
    obtain ⟨hr, cu⟩ := one st s n1 u h1 c
    obtain ⟨hc, ct⟩ := chain_all R k one (st' :: rest) u n2 t h2 cu
    exact ⟨⟨u.mem.byte, hr, hc⟩, ct⟩

/-- A step's run keeps the machine's context. -/
theorem ctx_step {fs : List Code} {D : Nat} {k : Nat} (st : Step) {s : St} {n : Nat} {t : St} (h : Exec fs D st.code s n t) (c : Ctx k s) :
    Ctx k t := by
  have e1 := runs_rd h
  have e2 := exec_fp h (step_keepsFp st)
  simp only [Out.st] at e1 e2
  refine ⟨?_, ?_, ?_⟩
  · intro hr; apply c.1; intro i hi; have := hr i hi; unfold Mem.reads at *; rw [e1] at this; exact this
  · rw [e2]; exact c.2.1
  · rw [e2]; exact c.2.2

theorem does_holds (E : Env) : ∀ st : Step, st.isPart = false → Step.Does E st = Step.Holds E st := by
  intro st h
  cases st with
  | part => simp [Step.isPart] at h
  | _ => rfl

/-- `Chain` of a relation that holds of the members of a list. -/
theorem chain_mem {R R' : Step → Bytes → Bytes → Prop} (l0 : List Step) (h : ∀ st ∈ l0, ∀ M M', R st M M' → R' st M M') :
    ∀ (l : List Step), (∀ x ∈ l, x ∈ l0) → ∀ M M', Chain R l M M' → Chain R' l M M'
  | [], _, _, _, e => e
  | x :: l, hl, M, M', ⟨M1, h1, h2⟩ =>
    ⟨M1, h x (hl x (List.mem_cons_self ..)) M M1 h1, chain_mem l0 h l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) M1 M' h2⟩

theorem ctx_down {s : St} (c : Ctx 65 s) : Ctx 64 s := ⟨c.1, c.2.1, by have := c.2.2; omega⟩

theorem toNat_4096 : (4096 : UInt64).toNat = 4096 := rfl

theorem fp_enter {s : St} (h : (s.reg fp).toNat + 4096 < 2 ^ 64) : (s.enter.reg fp).toNat = (s.reg fp).toNat + 4096 := by
  rw [enter_fp, UInt64.toNat_add, toNat_4096]
  exact Nat.mod_eq_of_lt h

theorem ctx_t1 {s : St} (c : Ctx 65 s) : ¬ s.enter.mem.reads rejectAt 8 := c.1
theorem ctx_t2 {s : St} (c : Ctx 65 s) : (s.reg fp).toNat + 4096 < 2 ^ 64 := by have := c.2.2; omega
theorem ctx_t3 {s : St} (c : Ctx 65 s) : 0x200000000 ≤ (s.reg fp).toNat + 4096 := by have := c.2.1; omega
theorem ctx_t4 {s : St} (c : Ctx 65 s) : (s.reg fp).toNat + 4096 + 4096 * 64 ≤ 0x300000000 := by
  have h : 4096 + 4096 * 64 = 4096 * 65 := by decide
  rw [Nat.add_assoc, h]
  exact c.2.2

theorem ctx_enter {s : St} (c : Ctx 65 s) : Ctx 64 s.enter := by
  have e := fp_enter (ctx_t2 c)
  unfold Ctx
  rw [e]
  exact ⟨ctx_t1 c, ctx_t3 c, ctx_t4 c⟩

/-- The flat steps of a function of its own. -/
theorem flat_exec {E : Env} {fs : List Code} (K : ∀ st, st.isPart = false → StepOk E fs st) (body : List Step)
    (hb : ∀ b ∈ body, b.isPart = false ∧ b.Placed E fs) {D : Nat} (u : St) (m : Nat) (v : St)
    (hx : Exec fs D (.all (body.map Step.code)) u m v) (cu : Ctx 64 u) : Chain (Step.Holds E) body u.mem.byte v.mem.byte :=
  chain_mem (R := fun st M M' => st ∈ body → Step.Holds E st M M') body (fun st hm M M' h => h hm) body (fun _ h => h) _ _
    (chain_all (fs := fs) (D := D) (fun st M M' => st ∈ body → Step.Holds E st M M') 64
      (fun st u m v hx cu => ⟨fun hm => K st (hb st hm).1 (hb st hm).2 D u m v hx cu, ctx_step st hx cu⟩) body u m v hx cu).1

/-- A function of its own, called. -/
theorem part_exec {E : Env} {fs : List Code} (K : ∀ st, st.isPart = false → StepOk E fs st) (f : Nat) (body : List Step)
    (hpl : fs[f]? = some (.all (body.map Step.code))) (hb : ∀ b ∈ body, b.isPart = false ∧ b.Placed E fs) {D : Nat} (u : St) (m : Nat)
    (v : St) (hx : Exec fs D (.call f) u m v) (cu : Ctx 65 u) : Chain (Step.Holds E) body u.mem.byte v.mem.byte := by
  obtain ⟨d', b, m', o, -, hf, hr, -, rfl⟩ := exec_call hx
  rw [hpl] at hf
  cases hf
  have hs : (Code.all (body.map Step.code)).straight = true := all_straight _ fun c hc => by
    simp only [List.mem_map] at hc
    obtain ⟨x, -, rfl⟩ := hc
    exact step_straight x
  obtain ⟨v', rfl⟩ := hr.straight hs
  have := flat_exec K body hb u.enter m' v' hr (ctx_enter cu)
  rw [leave_mem]
  exact this

/-- **The steps one after another.** Where every step that is no function of its own keeps its contract, and the program has the functions
the steps call, a run of the steps' code that goes on takes the memory through the steps. The functions of their own are of steps of the
other kinds. -/
theorem steps_exec {E : Env} {fs : List Code} (K : ∀ st, st.isPart = false → StepOk E fs st) (steps : List Step)
    (hp : ∀ st ∈ steps, st.Placed E fs ∧ ∀ f body, st = .part f body → ∀ b ∈ body, b.isPart = false ∧ b.Placed E fs)
    {D : Nat} (s : St) (n : Nat) (t : St) (h : Exec fs D (.all (steps.map Step.code)) s n t) (c : Ctx 65 s) :
    Steps.Does E steps s.mem.byte t.mem.byte := by
  have one : ∀ st, ∀ u m v, Exec fs D st.code u m v → Ctx 65 u → (st ∈ steps → Step.Does E st u.mem.byte v.mem.byte) ∧ Ctx 65 v := by
    intro st u m v hx cu
    refine ⟨fun hm => ?_, ctx_step st hx cu⟩
    obtain ⟨hpl, hbody⟩ := hp st hm
    cases hst : st.isPart with
    | false => rw [does_holds E st hst]; exact K st hst hpl D u m v hx (ctx_down cu)
    | true =>
      cases st with
      | part f body => exact part_exec K f body hpl (hbody f body rfl) u m v hx cu
      | _ => simp [Step.isPart] at hst
  exact chain_mem (R := fun st M M' => st ∈ steps → Step.Does E st M M') steps (fun st hm M M' h => h hm) steps (fun _ h => h) _ _
    (chain_all (fs := fs) (D := D) (fun st M M' => st ∈ steps → Step.Does E st M M') 65 one steps s n t h c).1

/-! ## The contracts proved here -/

theorem toNat_adr {a : Nat} (h : a < 2 ^ 64) : (adr a).toNat = a := by
  simp only [adr]; exact Nat.mod_eq_of_lt h

theorem adr_add (x k : Nat) : adr x + UInt64.ofNat k = adr (x + k) := (UInt64.ofNat_add x k).symm

theorem foldl_congr' {α β : Type} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ x, f x b = g x b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h b (List.mem_cons_self ..) a]
    exact foldl_congr' f g l _ (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- The round reads coefficients below its degree alone. -/
theorem roundVal_congr (claim z : Ext) {d : Nat} (hd : 2 ≤ d) {c c' : Nat → Ext} (h : ∀ j, j < d → c j = c' j) :
    roundVal claim c z d = roundVal claim c' z d := by
  have h1 : (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (c (i + 1)))
      (CommRingOps.sub (CommRingOps.sub claim (c 0)) (c 0)) =
      (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (c' (i + 1)))
      (CommRingOps.sub (CommRingOps.sub claim (c' 0)) (c' 0)) := by
    rw [h 0 (by omega)]
    exact foldl_congr' _ _ _ _ fun i hi x => by rw [List.mem_range] at hi; rw [h (i + 1) (by omega)]
  have h2 : (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (c (i + 1))) z)
      (CommRingOps.mul (c (d - 1)) z) =
      (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (c' (i + 1))) z)
      (CommRingOps.mul (c' (d - 1)) z) := by
    rw [h (d - 1) (by omega)]
    exact foldl_congr' _ _ _ _ fun i hi x => by
      rw [List.mem_reverse, List.mem_range] at hi; rw [h (i + 1) (by omega)]
  simp only [roundVal, h1, h2]
  rw [h 0 (by omega)]

theorem sep_of {a b : Nat} (ha : Ok24 a) (hb : Ok24 b) (h : SepN a b) : Sep (adr a) (adr b) := by
  unfold Ok24 at ha hb
  have e1 := toNat_adr (a := a) (by omega)
  have e2 := toNat_adr (a := b) (by omega)
  unfold Sep SepN at *
  rw [e1, e2]
  omega

theorem within_iff (d n : Nat) (z : UInt64) (hn : n < 2 ^ 64) : Within d n z ↔ z - adr d < adr n := by
  unfold Within
  rw [UInt64.lt_iff_toNat_lt, toNat_adr hn]

/-- A field call of three constant addresses. -/
theorem stepOk_op (E : Env) {fs : List Code} (F : HasField fs) (o : FOp) (d a b : Nat) : StepOk E fs (.op o d a b) := by
  intro _ D s n t h _ pre
  obtain ⟨hd, ha, hb, ca, cb, cd, sa, sb⟩ := pre
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun _ e => by cases e)
  have m : (run [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b)] s).mem = s.mem := by asm []
  have e1 : (run [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b)] s).reg 1 = adr d := by asm []
  have e2 : (run [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b)] s).reg 2 = adr a := by asm []
  have e3 : (run [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b)] s).reg 3 = adr b := by asm []
  have := call_op F o h2 (by rw [e2, m]; exact ca) (by rw [e3, m]; exact cb) (fun h => by rw [e1, m]; exact cd h)
    (by
      rw [e2, e1]
      rcases sa with e | sp
      · exact .inl (congrArg adr e)
      · exact .inr (sep_of ha hd sp))
    (by
      rw [e3, e1]
      rcases sb with ⟨ho, e⟩ | sp
      · exact .inl ⟨ho, congrArg adr e⟩
      · exact .inr (sep_of hb hd sp))
  rw [e1, e2, e3, m] at this
  obtain ⟨c', v', k', -⟩ := this
  refine ⟨c', v', fun z _ hz => k' z ?_⟩
  rwa [within_iff d 24 z (by decide)] at hz

/-- The mark of a program for measuring changes no memory. -/
theorem stepOk_mark (E : Env) (fs : List Code) : StepOk E fs .mark := by
  intro _ D s n t h _ _
  obtain ⟨m, hs⟩ := exec_sys h
  cases hs
  rfl

#assert_std_axioms SolanaLift.LastProof.steps_exec SolanaLift.LastProof.stepOk_op SolanaLift.LastProof.stepOk_mark

end SolanaLift.LastProof
