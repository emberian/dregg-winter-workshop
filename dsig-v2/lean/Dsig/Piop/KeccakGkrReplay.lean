-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.KeccakGkrVerify
import Dsig.BinField.ChallengeField
import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Piop.KeccakGkrReplay`: the Lean verifier of the Keccak GKR on proofs that `dsig-keccak-gkr` made

`KeccakGkrSound` counts challenges and takes a prover as a function of them. Here a proof's bytes (`GkrProof::to_bytes`) are such
a prover (`Msgs.prover`: message by message, whatever the challenges were), and the challenges are those that the transcript of
`verify_in` draws (`Msgs.coins`). `Msgs.verdict` is `KeccakGkrVerify.verifyT` of the two, which `verifyT_eq` says is the
`verifyGkr` of the soundness theorem.

`dsig-gkr-verdicts` (`KeccakGkrVerdicts.lean`) writes the verdicts, and `crates/dsig-keccak-gkr/tests/lean_verdicts.rs` asks the Rust
verifier for its own on the same bytes.
-/

namespace Dsig.Piop.KeccakGkrReplay

set_option autoImplicit false

open Dsig.Piop CommRingOps
open Dsig.BinField
open Dsig.Piop.KeccakGkrVerify
open Dsig.Crypto.BinaryGkrDovetail (keccakRCgkr)
open Dsig.Spine.BinPcsVerify (Transcript lbl)
open Dsig.Spine.BinPcsVerify.Transcript

/-- A layer's messages. -/
structure Layer (E : Type) where
  product : List E
  packs : Array (E × E)
  positions : Array (E × E × E)
  values : E × E × E

/-- A proof of `2^log` instances in the packed mode, of a variant without a checkpoint. -/
structure Msgs (E : Type) where
  tag : Nat
  log : Nat
  top : E
  layers : Array (Layer E)
  bottom : Array (E × E)
  below : E

section

variable {F : ChallengeField}

/-- The variables of a pack (`Shape::new`), and those of the packs. -/
def Msgs.p {E : Type} (m : Msgs E) : Nat := min m.log 4
def Msgs.Y {E : Type} (m : Msgs E) : Nat := m.log - m.p

/-- The round constants of the variants `TurboShake12` (tag 1) and `Keccak24` (tag 2), from the last round. -/
def rcsOf : Nat → Option (List UInt64)
  | 1 => some (keccakRCgkr.take 12)
  | 2 => some keccakRCgkr
  | _ => none

/-! ## The bytes -/

abbrev Dec (α : Type) := StateT (List Nat) Option α

def word : Dec Nat := fun s => match s with
  | [] => none
  | w :: s => some (w, s)

def many {α : Type} (n : Nat) (d : Dec α) : Dec (List α) := (List.range n).mapM fun _ => d

def elem : Dec F.E := do
  let ws ← many F.m.low.length word
  if h : (ws.map GF2_64.ofNat).length = F.m.low.length then pure ⟨ws.map GF2_64.ofNat, h⟩ else failure

def pair : Dec (F.E × F.E) := do pure (← elem, ← elem)
def triple : Dec (F.E × F.E × F.E) := do pure (← elem, ← elem, ← elem)

/-- `GkrProof::decode` of the words of a proof. -/
def msgs : Dec (Msgs F.E) := do
  let tag ← word
  let log ← word
  let some rcs := rcsOf tag | failure
  let p := min log 4
  let top ← elem
  let layers ← many rcs.length do
    let product ← many 47 elem
    let packs ← many (log - p) pair
    let positions ← many 11 triple
    pure ⟨product, packs.toArray, positions.toArray, ← triple⟩
  let bottom ← many (11 + p) pair
  let below ← elem
  pure { tag, log, top, layers := layers.toArray, bottom := bottom.toArray, below }

def decode (ws : List Nat) : Option (Msgs F.E) :=
  match msgs ws with
  | some (m, []) => some m
  | _ => none

/-! ## The transcript -/

def absorbE (t : Transcript) (a : F.E) : Transcript := t.absorbWords (a.1.map (·.val))

/-- `n` drawn words. -/
def drawWords (t : Transcript) : Nat → List GF2_64 × Transcript
  | 0 => ([], t)
  | n + 1 => let r := t.drawWord; let s := drawWords r.2 n; (GF2_64.ofNat r.1 :: s.1, s.2)

def drawE (t : Transcript) : F.E × Transcript :=
  let r := drawWords t F.m.low.length
  (red F.m (Pol.mk r.1), r.2)

/-- `a^(2^n)`. -/
def square (a : F.E) : Nat → F.E
  | 0 => a
  | n + 1 => square (mul a a) n

/-- `power::generates`: `s` is in no proper subfield. The primes of `64 deg m` are two and `deg m`. -/
def generates (s : F.E) : Bool := square s (F.bits / 2) != s && square s (F.bits / F.m.low.length) != s

/-- `draw_generator`, giving up after eight draws from subfields. -/
def drawGenerator : Nat → Transcript → F.E × Transcript
  | 0, t => drawE t
  | n + 1, t => let r := drawE t; if generates r.1 then r else drawGenerator n r.2

/-- The coins of `verify_in` on this proof: the challenges in the order drawn. -/
def Msgs.coins (m : Msgs F.E) (statement : List UInt8) (t : Transcript) : List F.E := Id.run do
  let mut t := ((t.absorbWord m.tag).absorbWord m.log).absorbBytes statement
  let mut q : Array F.E := #[]
  for _ in [0:11 + m.log] do
    let r := drawE t
    q := q.push r.1
    t := r.2
  t := absorbE t m.top
  for l in m.layers do
    let r := drawGenerator 8 (l.product.foldl absorbE t)
    q := q.push r.1
    t := r.2
    for (a, b) in l.packs do
      let r := drawE (absorbE (absorbE t a) b)
      q := q.push r.1
      t := r.2
    for (a, b, c) in l.positions do
      let r := drawE (absorbE (absorbE (absorbE t a) b) c)
      q := q.push r.1
      t := r.2
    let (a, b, c) := l.values
    let r := drawE (absorbE (absorbE (absorbE t a) b) c)
    q := q.push r.1
    t := r.2
  for (a, b) in m.bottom do
    let r := drawE (absorbE (absorbE t a) b)
    q := q.push r.1
    t := r.2
  return q.toList

/-! ## The prover that sends the proof -/

/-- The proof as a strategy: which message is asked for is how many challenges came before it. -/
def Msgs.prover (m : Msgs F.E) : KeccakGkrRound.Prover F.E :=
  let z : F.E := zero
  let z2 := (z, z)
  let z3 := (z, z, z)
  -- The layer, and the place in it: 0 before the product polynomial, 1 before the first round.
  let at_ (pre : List F.E) : Layer F.E × Nat :=
    let n := pre.length - (11 + m.log)
    (m.layers.getD (n / (m.Y + 13)) ⟨[], #[], #[], z3⟩, n % (m.Y + 13))
  { top := fun _ => m.top
    product := fun pre => (at_ pre).1.product
    pack := fun pre => (at_ pre).1.packs.getD ((at_ pre).2 - 1) z2
    pos := fun pre => (at_ pre).1.positions.getD ((at_ pre).2 - 1 - m.Y) z3
    vals := fun pre => (at_ pre).1.values
    inp := fun pre => m.bottom.getD (pre.length - (11 + m.log) - m.layers.size * (m.Y + 13)) z2
    below := fun _ => m.below }

/-- **The verdict**: `none`, or the two claims that the caller is left with, the outputs' at the first point and the inputs'. -/
def Msgs.verdict (m : Msgs F.E) (statement : List UInt8) (t : Transcript) : Option (List F.E × F.E × List F.E × F.E) := do
  let rcs ← rcsOf m.tag
  verifyT m.p m.Y rcs m.prover (m.coins statement t)

/-- The words of the claims. -/
def words (r : List F.E × F.E × List F.E × F.E) : List Nat :=
  (r.1 ++ [r.2.1] ++ r.2.2.1 ++ [r.2.2.2]).flatMap fun a => a.1.map (·.val)

/-- The verdict on the words of a proof. -/
def run (F : ChallengeField) (context statement : List UInt8) (proof : List Nat) : Option (List Nat) := do
  let m ← decode (F := F) proof
  words <$> m.verdict statement (Transcript.new context)

end

end Dsig.Piop.KeccakGkrReplay
