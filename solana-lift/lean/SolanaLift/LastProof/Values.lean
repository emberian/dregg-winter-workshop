-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps

/-!
# `SolanaLift.LastProof.Values` — the steps over values, and what the memory says of them

`Steps.Does` says what the steps make of the memory's bytes. What the check is about is values: elements of
`E = F_p[X]/(X^6 - 31)` at addresses, the transcript's digest, the place of the pool, and the bytes of the read-only data and the
input, which no step writes. `runV` runs the steps over those (`VSt`): each step needs what it reads to be known (`VSt.ok`), writes
what it computes, forgets what it overwrites, and adds what its checks found to `VSt.facts`.

`sim` (`SolanaLift.LastProof.Sim`) is the bridge: where the memory represents the values (`Rep`), a run of the steps on the memory represents the
run of the values, and the facts hold. So whatever is proved of `runV` over `mainG`'s steps is a fact of every run of the program.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

instance (a b : Nat) : Decidable (SepN a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- A memory whose transcript is the digest `d`, and nothing else. -/
def memOfDigest (d : List UInt8) : Bytes := fun z => if (z - adr heap).toNat < 32 then d.getD (z - adr heap).toNat 0 else 0

/-- The challenge a digest gives (`coinAt` is a function of the digest: `coinAt_of_digest`). -/
def coinOf (d : List UInt8) : Ext := coinAt (memOfDigest d)

/-- The bytes of words, the lowest first. -/
def wordsBytes (ws : List UInt64) : List UInt8 := ws.flatMap fun w => (List.range 8).map fun j => (w >>> (8 * j).toUInt64).toUInt8

/-- `n` bytes at `a` in the heap's rooms: past the transcript, the slices and the pool, and before the input. -/
def Room (a n : Nat) : Prop := heap + 128 ≤ a ∧ a + n ≤ input

/-- What the steps know. -/
structure VSt where
  /-- Elements at addresses, each canonical there. -/
  elts : Nat → Option Ext
  /-- 64-bit words at addresses of the heap: the points the queries leave. -/
  wds : Nat → Option Nat
  /-- The transcript's digest. -/
  dig : List UInt8
  /-- Where the next sibling read together is. -/
  pool : Nat
  /-- Every step found known what it reads, where its code needs it. -/
  ok : Prop
  /-- What the checks found. -/
  facts : Prop

namespace VSt

def val (σ : VSt) (a : Nat) : Ext := (σ.elts a).getD CommRingOps.zero
def has (σ : VSt) (a : Nat) : Prop := (σ.elts a).isSome = true

def need (σ : VSt) (p : Prop) : VSt := { σ with ok := σ.ok ∧ p }
def fact (σ : VSt) (p : Prop) : VSt := { σ with facts := σ.facts ∧ p }

/-- The element `v` at `d`; what met its bytes is forgotten. -/
def put (σ : VSt) (d : Nat) (v : Ext) : VSt :=
  { σ with elts := fun x => if x = d then some v else if SepN x d then σ.elts x else none,
           wds := fun x => if x + 8 ≤ d ∨ d + 24 ≤ x then σ.wds x else none }

/-- The `n` elements `f j` at `t + 24 j`; what met their bytes is forgotten. -/
def putMany (σ : VSt) (t n : Nat) (f : Nat → Ext) : VSt :=
  { σ with elts := fun x => if t ≤ x ∧ x < t + 24 * n ∧ (x - t) % 24 = 0 then some (f ((x - t) / 24))
             else if x + 24 ≤ t ∨ t + 24 * n ≤ x then σ.elts x else none,
           wds := fun x => if x + 8 ≤ t ∨ t + 24 * n ≤ x then σ.wds x else none }

/-- The `n` bytes at `a` are forgotten. -/
def clear (σ : VSt) (a n : Nat) : VSt :=
  { σ with elts := fun x => if x + 24 ≤ a ∨ a + n ≤ x then σ.elts x else none,
           wds := fun x => if x + 8 ≤ a ∨ a + n ≤ x then σ.wds x else none }

/-- The `n` words `f j` at `t + 8 j`. -/
def putWords (σ : VSt) (t n : Nat) (f : Nat → Nat) : VSt :=
  { σ.clear t (8 * n) with wds := fun x => if t ≤ x ∧ x < t + 8 * n ∧ (x - t) % 8 = 0 then some (f ((x - t) / 8))
      else if x + 8 ≤ t ∨ t + 8 * n ≤ x then σ.wds x else none }

/-- The `count` elements of the input at `a` are known, as they are there. -/
def known (σ : VSt) (I : Bytes) (a count : Nat) : VSt :=
  { σ with elts := fun x => if a ≤ x ∧ x < a + 24 * count ∧ (x - a) % 24 = 0 then some (elt I x) else σ.elts x }

end VSt

/-- What the memory says of the values: the elements and the words are there, the transcript and the pool are, and outside the heap and
the stack the memory is the read-only data and the input `I`. -/
structure Rep (I M : Bytes) (σ : VSt) : Prop where
  elts : ∀ a v, σ.elts a = some v → canonAt M a ∧ elt M a = v ∧ Ok24 a ∧ heap + 128 ≤ a
  wds : ∀ a w, σ.wds a = some w → (get64 M (adr a)).toNat = w ∧ heap + 128 ≤ a ∧ a + 8 ≤ input
  dig : digestAt M = σ.dig
  pool : (get64 M (adr pool)).toNat = σ.pool
  fixed : ∀ z : UInt64, (z.toNat < 0x200000000 ∨ input ≤ z.toNat) → M z = I z

/-- The memory the queries read, seen from the values: the transcript and the pool as they are known, and the read-only data and the
input. -/
def viewMem (I : Bytes) (σ : VSt) : Bytes := fun z =>
  if (z - adr heap).toNat < 32 then σ.dig.getD (z - adr heap).toNat 0
  else if (z - adr pool).toNat < 8 then (adr σ.pool >>> (8 * (z - adr pool))).toUInt8
  else I z

/-- What the queries need known: `QueriesPre` with the values for the memory, and the plan's bounds that keep the rows, the commitment and
the siblings they read inside the input or the read-only data. -/
def QueriesNeed (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) (I : Bytes) (σ : VSt) : Prop :=
  let r := p.rounds[i]!
  let mine : List (Nat × Nat) := [(w.values, 24 * r.t), (w.points, 8 * r.t), (w.drawn, 8 * r.t), (w.nodes, 40 * (r.t + 1))] ++
    match second with | some f => [(f.nodes, 40 * (r.t + 1))] | none => []
  1 ≤ r.t ∧ r.t < 255 ∧ 1 ≤ r.D ∧ r.D ≤ 27 ∧ Apart mine ∧ (∀ x ∈ mine, heap + 128 ≤ x.1 ∧ x.1 + x.2 ≤ input) ∧
  (∀ b, b < 2 ^ r.k → σ.has (w.table + 24 * b) ∧ ∀ x ∈ mine, SepN (w.table + 24 * b) x.1 ∧
    (w.table + 24 * b + 24 ≤ x.1 ∨ x.1 + x.2 ≤ w.table + 24 * b)) ∧
  (i + 1 = p.rounds.length → ∀ j, j < 2 ^ p.fin → σ.has (final + 24 * j) ∧
    ∀ x ∈ mine, final + 24 * j + 24 ≤ x.1 ∨ x.1 + x.2 ≤ final + 24 * j) ∧
  input ≤ at_ ∧ input ≤ cap ∧ input ≤ σ.pool ∧ at_ + 2 ^ 40 ≤ 2 ^ 63 ∧ cap + 2 ^ 40 ≤ 2 ^ 63 ∧ σ.pool + 2 ^ 40 ≤ 2 ^ 63 ∧
  (∀ j, j ≤ 27 → (get64 I (adr (8 * j))).toNat < prime) ∧
  (match second with | some f => f.cap + 32 * 2 ^ p.fixed.cap ≤ 0x200000000 | none => True) ∧
  r.k ≤ 26 ∧ r.cap + r.m ≤ r.D ∧ (∀ f, second = some f → i = 0 ∧ p.fixed.cap + p.fixed.m ≤ r.D)

/-- The rows' siblings read together from the pool, `u.1` of them for the prover's tree and `u.2` for the circuit's, and the trees accept. -/
def MerkleAt (p : Plan) (i cap at_ : Nat) (second : Option Second) (V : Bytes) (u : Nat × Nat) : Prop :=
  let r := p.rounds[i]!
  let P0 := (get64 V (adr pool)).toNat
  let places := (List.range r.t).map (placeOf p i V)
  Dsig.LastProof.Multiproof.opened node2 (chunks V cap (2 ^ r.cap)) (Plan.own r) r.m places (rowsOf p i at_ V false second.isSome)
      (chunks V P0 u.1) = some [] ∧
    match second with
    | none => u.2 = 0
    | some f => Dsig.LastProof.Multiproof.opened node2 (chunks V f.cap (2 ^ p.fixed.cap)) p.ownFixed p.fixed.m places
        (rowsOf p i at_ V true true) (chunks V (P0 + 32 * u.1) u.2) = some []

/-- How many siblings the trees read, where they accept. -/
noncomputable def usedOf (p : Plan) (i cap at_ : Nat) (second : Option Second) (V : Bytes) : Nat × Nat :=
  open Classical in if h : ∃ u, MerkleAt p i cap at_ second V u then Classical.choose h else (0, 0)

/-- What the queries of round `i` make known. -/
noncomputable def queriesVal (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) (I : Bytes) (σ : VSt) : VSt :=
  let r := p.rounds[i]!
  let V := viewMem I σ
  let value (q : Nat) : Ext := sumTo (fun b => CommRingOps.mul (symOf p i at_ V q b) (σ.val (w.table + 24 * b))) (2 ^ r.k)
  let point (q : Nat) : Nat := rootPowN V r.D (placeOf p i V (numOf at_ V q))
  let used := usedOf p i cap at_ second V
  let σ1 := (σ.need (QueriesNeed p i cap at_ final w second I σ)).fact
    ((∀ q, q < r.t → numOf at_ V q < r.t) ∧ (∀ q, q + 1 < r.t → keyOf p i at_ V q < keyOf p i at_ V (q + 1)) ∧
      MerkleAt p i cap at_ second V used ∧
      (i = 0 → ∀ q, q < r.t → ∀ b, b < 2 ^ r.k → w32 (rowBytesOf p i at_ V q) (4 * b) < prime) ∧
      (i + 1 = p.rounds.length → ∀ q, q < r.t → value q =
        sumTo (fun j => CommRingOps.mul (σ.val (final + 24 * j)) (ringPow (natToRing (point q)) j)) (2 ^ p.fin)))
  let σ2 := { σ1 with dig := shaN ((r.t + 7) / 8) σ.dig, pool := σ.pool + 32 * (used.1 + used.2) }
  let σ3 := (((σ2.clear w.drawn (8 * r.t)).clear w.nodes (40 * (r.t + 1))).clear
    (match second with | some f => f.nodes | none => 0) (match second with | some _ => 40 * (r.t + 1) | none => 0))
  (σ3.putMany w.values r.t value).putWords w.points r.t point

/-- One step over the values, but for a function of its own. -/
noncomputable def Step.val1 (E : Env) (I : Bytes) : Step → VSt → VSt
  | .op o d a b, σ => (σ.need (Room d 24 ∧ σ.has a ∧ σ.has b ∧ (o = .mulAdd → σ.has d) ∧ (a = d ∨ SepN a d) ∧
      ((o = .add ∨ o = .sub) ∧ b = d ∨ SepN b d))).put d (o.val (σ.val d) (σ.val a) (σ.val b))
  | .round _ deg claim cs z, σ => (σ.need (2 ≤ deg ∧ 24 * deg < 2 ^ 31 ∧ Room claim 24 ∧ σ.has claim ∧ σ.has z ∧ z ≠ claim ∧ SepN z claim ∧
      ∀ j, j < deg → σ.has (cs + 24 * j) ∧ SepN (cs + 24 * j) claim ∧ (cs + 24 * j = z ∨ SepN (cs + 24 * j) z))).put claim
      (roundVal (σ.val claim) (fun j => σ.val (cs + 24 * j)) (σ.val z) deg)
  | .word d a powers, σ => (σ.need (Room d 24 ∧ input ≤ a ∧ a + 8 ≤ 2 ^ 64 ∧ ∀ j, j < 64 → σ.has (powers + 24 * j))).put d
      (sumTo (fun j => if (get64 I (adr a)).toNat.testBit j then σ.val (powers + 24 * j) else CommRingOps.zero) 64)
  | .number d v, σ => (σ.need (Room d 24 ∧ v < prime)).put d (natToRing v)
  | .copy d a, σ => (σ.need (Room d 24 ∧ σ.has a ∧ (a = d ∨ SepN a d))).put d (σ.val a)
  | .same a b, σ => (σ.need (σ.has a ∧ σ.has b)).fact (σ.val a = σ.val b)
  | .take a len, σ => { σ.need (input ≤ a ∧ a + len ≤ 2 ^ 64 ∧ len < 2 ^ 32) with dig := sha (σ.dig ++ bytesAt I (adr a) len) }
  | .canon a count, σ => (σ.need (input ≤ a ∧ 1 ≤ count ∧ count < 2 ^ 32 ∧ a + 24 * count ≤ 2 ^ 64)).known I a count
  | .challenge d, σ => (σ.need (Room d 24)).put d (coinOf σ.dig)
  | .next, σ => { σ with dig := sha σ.dig }
  | .eqTable t x count, σ => (σ.need (Room t (24 * 2 ^ count) ∧ 1 ≤ count ∧ count < 32 ∧ (t + 24 * 2 ^ count ≤ x ∨ x + 24 * count ≤ t) ∧
      ∀ j, j < count → σ.has (x + 24 * j))).putMany t (2 ^ count) (eqTab ((List.range count).map fun j => σ.val (x + 24 * j)))
  | .monomials t x count, σ => (σ.need (Room t (24 * 2 ^ count) ∧ 1 ≤ count ∧ count < 32 ∧ (t + 24 * 2 ^ count ≤ x ∨ x + 24 * count ≤ t) ∧
      ∀ j, j < count → σ.has (x + 24 * j))).putMany t (2 ^ count) (Opening.mono ((List.range count).map fun j => σ.val (x + 24 * j)))
  | .dot d a b count, σ => (σ.need (Room d 24 ∧ 1 ≤ count ∧ count < 2 ^ 31 ∧ ∀ j, j < count → σ.has (a + 24 * j) ∧ σ.has (b + 24 * j) ∧
      SepN d (a + 24 * j) ∧ SepN d (b + 24 * j))).put d (sumTo (fun j => CommRingOps.mul (σ.val (a + 24 * j)) (σ.val (b + 24 * j))) count)
  | .shift _ d t amount count, σ =>
    let r := shiftFold (fun j => σ.val (t + 72 * j)) (fun j => σ.val (t + 72 * j + 24)) (fun j => σ.val (t + 72 * j + 48)) amount count
      (σ.val d, σ.val (d + 24))
    ((σ.need (Room d 48 ∧ 1 ≤ count ∧ count < 64 ∧ amount < 2 ^ 31 ∧ σ.has d ∧ σ.has (d + 24) ∧ ∀ j, j < 3 * count → σ.has (t + 24 * j) ∧
      SepN d (t + 24 * j) ∧ SepN (d + 24) (t + 24 * j))).put d r.1).put (d + 24) r.2
  | .eqPowers d at_ rem xb cubes, σ =>
    (σ.need (Room d 24 ∧ (σ.wds at_).isSome ∧ (σ.wds at_).getD 0 < prime ∧ rem < 2 ^ 31 ∧ cubes + 192 ≤ E.ends ∧
      (E.ends - cubes) % 192 = 0 ∧ E.ends < 2 ^ 63 ∧ (∀ j, j < 2 * rem → σ.has (xb + 24 * j) ∧ SepN d (xb + 24 * j)) ∧
      ∀ j, j < 8 * ((E.ends - cubes) / 192) → σ.has (cubes + 24 * j) ∧ SepN d (cubes + 24 * j))).put d
      (eqPowVal ((σ.wds at_).getD 0) (fun j => σ.val (xb + 48 * j)) (fun j => σ.val (xb + 48 * j + 24))
        (fun j m => σ.val (cubes + 192 * j + 24 * m)) rem ((E.ends - cubes) / 192))
  | .setPool v, σ => { σ.need (v < 2 ^ 64) with pool := v }
  | .name ws, σ => { σ.need (ws.length = 4) with dig := wordsBytes ws }
  | .grind g, σ => (σ.need (g < 64)).fact (get64 (memOfDigest σ.dig) (adr state) &&& adr (2 ^ g - 1) = 0)
  | .queries _ i cap at_ final w second, σ => queriesVal E.p i cap at_ final w second I σ
  | .part .., σ => σ.need False
  | .poolEnd, σ => σ.fact (adr σ.pool = get64 I (adr accountData - 8) + adr accountData)
  | .mark, σ => σ

/-- One step over the values: a function of its own is its steps. -/
noncomputable def Step.val (E : Env) (I : Bytes) : Step → VSt → VSt
  | .part _ body, σ => body.foldl (fun σ st => Step.val1 E I st σ) σ
  | st, σ => Step.val1 E I st σ

/-- The steps over the values. -/
noncomputable def runV (E : Env) (I : Bytes) (steps : List Step) (σ : VSt) : VSt := steps.foldl (fun σ st => Step.val E I st σ) σ

/-- **What `sim` says**: where the memory represents the values and what was found holds, a run of the steps on the memory represents
the run of the values, and what they found holds, wherever every step found known what it reads. -/
def Simulates (E : Env) (I : Bytes) : Prop :=
  ∀ (steps : List Step) (M M' : Bytes) (σ : VSt), Steps.Does E steps M M' → Rep I M σ → σ.facts → (runV E I steps σ).ok →
    Rep I M' (runV E I steps σ) ∧ (runV E I steps σ).facts

/-- What a step found known is what was known before it, and more. -/
theorem val1_ok (E : Env) (I : Bytes) (st : Step) (σ : VSt) (h : (Step.val1 E I st σ).ok) : σ.ok := by
  cases st with
  | next => exact h
  | poolEnd => exact h
  | mark => exact h
  | _ => exact h.1

theorem foldl1_ok (E : Env) (I : Bytes) : ∀ (l : List Step) (σ : VSt), (l.foldl (fun σ st => Step.val1 E I st σ) σ).ok → σ.ok
  | [], _, h => h
  | st :: l, σ, h => val1_ok E I st σ (foldl1_ok E I l _ h)

theorem val_ok (E : Env) (I : Bytes) (st : Step) (σ : VSt) (h : (Step.val E I st σ).ok) : σ.ok := by
  cases st with
  | part f body => exact foldl1_ok E I body σ h
  | _ => exact val1_ok E I _ σ h

end SolanaLift.LastProof
