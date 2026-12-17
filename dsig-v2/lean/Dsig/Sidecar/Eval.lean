import Dsig.Sidecar.QuadCircuit

/-!
# `Dsig.Sidecar.Eval` — evaluating a circuit on an input array, and witness bytes

The witness generators (`Ed25519Witness`, `Secp256k1Witness`) fill an input array and check it
with `checksVanish`, which evaluates the circuit layer by layer on arrays: every zero check of
every height vanishes. `encodeWitness` is the file format the prover reads: `inSize` field
elements, each `feBytes q` little-endian bytes (the element width of the `QCR1` header).
-/

namespace Dsig.Sidecar

set_option autoImplicit false

variable {q : Nat} [NeZero q]

def sumArr (V : Array (Fin q)) (ts : List (Term q)) : Fin q :=
  ts.foldl (fun acc t => acc + t.coeff * V.getD t.left 0 * V.getD t.right 0) 0

/-- Every zero check of `c` vanishes on `input`, evaluated height by height. -/
def checksVanish (c : QCircuit q) (input : Array (Fin q)) : Bool :=
  (c.layers.foldl (fun (acc : Bool × Array (Fin q)) l =>
    (acc.1 && l.checks.all (fun chk => sumArr acc.2 chk == 0),
      (l.wires.map (sumArr acc.2)).toArray)) (true, input)).1

/-- An input vector as bytes: each element in `feBytes q` little-endian bytes. -/
def encodeWitness (a : Array (Fin q)) : ByteArray :=
  a.foldl (fun b x => putLE b (feBytes q) x.val) ByteArray.empty

end Dsig.Sidecar
