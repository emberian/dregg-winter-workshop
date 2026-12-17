-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Solana.Bank
import Dreggference.Finality.LightJson
import PanZk.Passkey.Sha256

/-!
Ordinary Agave bank replay. Only the raw 2048-byte BLAKE3 XOF comes
from bank-replay xof, invoked on each exact encoded image. The runtime
never reads an asserted child vector, bank intermediate or hash verdict.
The caller authenticates the target, enforces the no-hard-fork profile,
and supplies the actual canonical encoded images. The reduction assumes
the native XOF agrees with the lattice on these images.
-/
namespace Dreggference.Finality.DeltaReplay

open SignedDifference
open Solana
open Solana.Bank (Bytes)
open Lean (Json)
open PanZk.Passkey (beBytes sha256)
open Dreggference.Tactics (leBytes)

set_option autoImplicit false

/-- A complete raw XOF, or the opened parent lattice in the same format. -/
structure Raw where
  bytes : ByteArray
  size : bytes.size = 2048

def word (raw : Raw) (i : Coord) : Fin 65536 :=
  let lo := raw.bytes[2*i.val]'(by have := raw.size; omega)
  let hi := raw.bytes[2*i.val+1]'(by have := raw.size; omega)
  ⟨lo.toNat + 256*hi.toNat, by
    have := lo.toNat_lt
    have := hi.toNat_lt
    omega⟩

/-- A compact materialization. A row is hashed once even when all
1024 coordinates are demanded by the bank digest. -/
structure Prepared where
  post : List Raw
  pre : List Raw

def add (i : Coord) (a : Int) (b : Raw) := a + (word b i).val
def sub (i : Coord) (a : Int) (b : Raw) := a - (word b i).val

def fold (parent : Bank.Vector) (rows : Prepared) (i : Coord) : Int :=
  (rows.pre.foldl (sub i) (rows.post.foldl (add i) (parent i))) % 65536

/-- Exact association through the original ordered input lists. -/
def Materialized (L : Lattice) (d : Delta) (rows : Prepared) : Prop :=
  rows.post.map word = d.post.map L ∧ rows.pre.map word = d.pre.map L

private theorem added (rows : List Raw) (i : Coord) (v : Int) :
    rows.foldl (add i) v =
    v + ((rows.map word).map fun w => (w i).val : List Int).sum := by
  induction rows generalizing v with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add]
    omega

private theorem subtracted (rows : List Raw) (i : Coord) (v : Int) :
    rows.foldl (sub i) v =
    v - ((rows.map word).map fun w => (w i).val : List Int).sum := by
  induction rows generalizing v with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, sub]
    omega

theorem refines_advance (parent : Bank.Vector) {L : Lattice} {d : Delta} {rows : Prepared}
    (ok : Materialized L d rows) : fold parent rows = advance parent d L := by
  funext i
  unfold fold
  rw [subtracted, added, ok.1, ok.2]
  simp only [List.map_map, Function.comp_def, advance, net, sum]
  rw [Int.add_sub_assoc]
  rfl

def serialize (x : Bank.Vector) : Bytes :=
  (List.finRange 1024).flatMap fun i => leBytes (x i).toNat 2

def outer (digest : Nat) (x : Bank.Vector) : Nat :=
  Bank.be (sha256 (beBytes 32 digest ++ serialize x))

def inner (parent : Nat) (signatures : UInt64) (last : Nat) : Nat :=
  Bank.be (sha256 (beBytes 32 parent ++ leBytes signatures.toNat 8 ++ beBytes 32 last))

def hashes (projection : Bank.ProjectionHashes) (L : Lattice) : Bank.Hashes :=
  ⟨projection, outer, inner, L⟩

def replay (t : Bank.Header) (e : Bank.Edge) (rows : Prepared) : Nat :=
  let parent := outer e.parentInner e.start
  outer (inner parent e.signatures t.last) (fold e.start rows)

theorem refines_digest (projection : Bank.ProjectionHashes) (t : Bank.Header) (e : Bank.Edge)
    {L : Lattice} {rows : Prepared} (ok : Materialized L e.changes rows) :
    replay t e rows = Bank.digest (hashes projection L) t e := by
  unfold replay
  rw [refines_advance _ ok]
  simp only [Bank.digest, Bank.inner, Bank.child, Bank.parent, hashes]

/-- A matching replay and genuine bank give exactly the original changes
or one of the explicit local cryptographic obligations of Bank.bind. -/
theorem binds_changes (projection : Bank.ProjectionHashes) (t : Bank.Header)
    (w d : Bank.Edge) {L : Lattice} {rows : Prepared}
    (ok : Materialized L w.changes rows)
    (shapeW : Bank.shape w.changes) (shapeD : Bank.shape d.changes)
    (accepted : replay t w rows = t.bank)
    (genuine : Bank.digest (hashes projection L) t d = t.bank) :
    w.changes = d.changes ∨ Bank.HashFailure (hashes projection L) t w d ∨
      Bank.RelationFound L w.changes d.changes (Bank.size w.changes) (Bank.size d.changes) := by
  apply Bank.bind _ _ _ _ shapeW shapeD
  rw [← refines_digest _ _ _ ok, accepted, genuine]

/-- The machine result fits exactly in one little-endian u16 per
coordinate. There is no extra reduction at the encoding boundary. -/
theorem fold_u16 (parent : Bank.Vector) (rows : Prepared) (i : Coord) :
    (fold parent rows i).toNat < 256 ^ 2 ∧
    (Dreggference.Tactics.decodeLeBytes (leBytes (fold parent rows i).toNat 2) : Int) =
      fold parent rows i := by
  have bound : 0 ≤ fold parent rows i ∧ fold parent rows i < 65536 := by
    unfold fold; omega
  have small : (fold parent rows i).toNat < 256 ^ 2 := by omega
  rw [Dreggference.Tactics.decodeLeBytes_leBytes 2 _ small]
  omega

private def xof (binary : System.FilePath) (image : Image) : IO Raw := do
  let answer ← IO.Process.binOutput { cmd := binary.toString, args := #["xof"] }
    (some (ByteArray.mk image.toArray))
  unless answer.exitCode == 0 do throw (IO.userError "bank XOF rejected")
  if h : answer.stdout.size = 2048 then return ⟨answer.stdout,h⟩
  else throw (IO.userError "bank XOF length")

private def hex (j : Json) (name : String) (n : Nat) : IO Bytes := do
  let s ← IO.ofExcept (j.getObjValAs? String name)
  unless s.length == 2*n do throw (IO.userError s!"bad {name} length")
  IO.ofExcept (LightJson.hexPairs s.toList)

/-- t.bank and t.last must be authenticated before trusting the result.
The two ordered maps below bind all XOF calls to the same pre/postimages
used by the caller's deployment and settlement checks. -/
def verify (binary : System.FilePath) (t : Bank.Header) (j : Json)
    (d : Delta) : IO Unit := do
  let parentBytes ← hex j "parent_raw" 2048
  let parentInner ← hex j "parent_inner" 32
  let signatures ← IO.ofExcept (j.getObjValAs? Nat "signatures")
  unless signatures < 2^64 && t.last < 2^256 do throw (IO.userError "bank input width")
  let raw := ByteArray.mk parentBytes.toArray
  if hr : raw.size = 2048 then
    let e : Bank.Edge := ⟨Bank.be parentInner, word ⟨raw,hr⟩, signatures.toUInt64, d⟩
    unless serialize e.start == parentBytes && beBytes 32 e.parentInner == parentInner do
      throw (IO.userError "bank parent encoding")
    let rows : Prepared := ⟨← d.post.mapM (xof binary), ← d.pre.mapM (xof binary)⟩
    unless replay t e rows == t.bank do throw (IO.userError "bank SHA-256 mismatch")
    IO.println s!"slot {t.slot} bank matched: {rows.post.length} post, {rows.pre.length} pre, {signatures} signatures"
  else throw (IO.userError "parent vector length")

/-- Native primitive contract: each 2048-byte response belongs to the
corresponding encoded input, in order. No equality or injectivity of
digests of unrelated inputs is needed. -/
def fromXof (f : Image → Raw) (d : Delta) : Prepared :=
  ⟨d.post.map f, d.pre.map f⟩

def lattice (f : Image → Raw) : Lattice := fun x => word (f x)

theorem responses_exact (f : Image → Raw) (d : Delta) :
    Materialized (lattice f) d (fromXof f d) := by
  simp [Materialized,fromXof,List.map_map,lattice,Function.comp_def]

/-- End-to-end connection to BankReplay: given the primitive responses,
the separate shape, replay and projection checks yield the claimed
197-byte record against the real delta, or a local SHA binding failure
or the explicit bounded relation. No authority to settle is implied. -/
theorem project_sound (projection : Bank.ProjectionHashes)
    {p : Bank.Policy} {r : Bank.Request} {t : Bank.Header}
    {w d : Bank.Edge} {b : Bank.Bytes} {f : Image → Raw} {rows : Prepared}
    (native : rows = fromXof f w.changes)
    (shapeW : Bank.shape w.changes)
    (matched : replay t w rows = t.bank)
    (found : Bank.project projection p r t w.changes = some b)
    (shapeD : Bank.shape d.changes)
    (frozen : Bank.digest (hashes projection (lattice f)) t d = t.bank) :
    Bank.Observed (hashes projection (lattice f)) p r t d.changes b ∨
    Bank.HashFailure (hashes projection (lattice f)) t w d ∨
    Bank.RelationFound (lattice f) w.changes d.changes
      (Bank.size w.changes) (Bank.size d.changes) := by
  subst rows
  have eq := (refines_digest projection t w (responses_exact f w.changes)).symm.trans matched
  apply Bank.sound (w := w) _ shapeD frozen
  rw [Bank.check_project _ _ _ _ _ shapeW eq]
  exact found

end Dreggference.Finality.DeltaReplay
