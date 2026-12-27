import Dsig.Curves.HashCircuit
import Dsig.Spine.UniformZkByteVerify

/-!
# The byte verifier's fragment and the two curve receivers

The two circuits use the same modular reduction. Even one hashed
signature needs 64-bit products. The current executable ZKU1 verifier
rejects these slabs before decoding the proof. A conditional statement
from positive acceptance of either such slab would have an impossible
premise. The curve receivers also require the sum rows of the full
CurveCircuit.
-/

namespace Dsig.Spine.UniformZkCurves

set_option autoImplicit false

open Dsig.Curves Dsig.Curves.Ed25519 Dsig.Spine.UniformZkByteVerify
open Dsig.Emit.Duplex (Permutation)
open Dsig.ConcreteSecurity.BinPcsPlan (Destination)
open Dsig.Compiler.SlabCircuit
open Circuits (m64Rows)

private theorem products_append (p q : Piece) :
    m64Rows (p ++ q).muls = m64Rows p.muls ++ m64Rows q.muls := by
  change List.filterMap _ (p.muls ++ q.muls) = _
  rw [List.filterMap_append]
  rfl

private theorem modL_products (h q k : List Nat) (base : Nat) :
    m64Rows (ModL.modL h q k base).muls ≠ [] := by
  intro e
  simp only [ModL.modL, products_append, List.append_eq_nil_iff] at e
  have nonempty : (m64Rows (ModL.products q base).muls).isEmpty = false := rfl
  have empty : m64Rows (ModL.products q base).muls = [] := by exact e.1.1.1.1.1.1.1.1.1.1.1.1
  rw [empty] at nonempty
  cases nonempty

private theorem hash_products (L : HashLayout) (n : Nat) :
    m64Rows (L.piece n).muls ≠ [] := by
  intro e
  simp only [HashLayout.piece, products_append, List.append_eq_nil_iff] at e
  exact modL_products _ _ _ _ e.1.2

theorem ed25519_products (n : Nat) : (ed25519Circuit n).slab.mulRows ≠ [] := by
  intro e
  simp only [ed25519Circuit, Circuits.ofPiece, products_append, List.append_eq_nil_iff] at e
  exact hash_products _ _ e.1.1.1

theorem hashCircuit_products (n : Nat) (ns : List Nat) :
    (HashCircuit.hashCircuit (n :: ns)).slab.mulRows ≠ [] := by
  intro e
  simp only [HashCircuit.hashCircuit, Circuits.ofPiece, HashCircuit.piece, HashCircuit.lays,
    HashCircuit.layouts, List.foldr_cons, products_append, List.append_eq_nil_iff] at e
  exact hash_products _ _ e.1

theorem unsupported [Permutation] (c : SlabCircuit) (hm : c.mulRows ≠ [])
    (pubIo : Array UInt64) (dest : Destination) (proof : ByteArray) :
    verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proof = .error .unsupportedCircuit := by
  have h : circuitSupportedBool c = false := by
    simp [circuitSupportedBool, List.isEmpty_eq_false_iff.mpr hm]
  rw [verifyUniformSlabZkWith, prepareUniformSlabZk, h]; rfl

theorem ed25519_rejected [Permutation] (n : Nat) (pubIo : Array UInt64)
    (dest : Destination) (proof : ByteArray) :
    verifyUniformSlabZkBytes (ed25519Circuit n).slab pubIo dest proof = false := by
  rw [verifyUniformSlabZkBytes, unsupported _ (ed25519_products n)]; rfl

theorem hashCircuit_rejected [Permutation] (n : Nat) (ns : List Nat) (pubIo : Array UInt64)
    (dest : Destination) (proof : ByteArray) :
    verifyUniformSlabZkBytes (HashCircuit.hashCircuit (n :: ns)).slab pubIo dest proof = false := by
  rw [verifyUniformSlabZkBytes, unsupported _ (hashCircuit_products n ns)]; rfl

#assert_std_axioms ed25519_products hashCircuit_products ed25519_rejected hashCircuit_rejected
end Dsig.Spine.UniformZkCurves
