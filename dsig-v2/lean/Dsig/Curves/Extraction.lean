import Dsig.Curves.HashCircuit
import Dsig.Curves.Spec
import Dsig.Spine.SlabRowExtraction
import Dsig.Verifier.SlbcCheckCSound
import Dsig.Tactics.StdAxioms

/-! # Full-trace receivers for the emitted curve circuits

`SlbcCheckCSound.check_encode_iff_sat4` proves the compiled witness
checker on the encoder's bytes. Use the circuit and public statement
determined by the input bytes. The sender cannot choose the number of
digest blocks or omit the strict-point rows.

These receivers need the witness. The restricted ZKU1 byte verifier
rejects both nonempty circuit families (`Dsig.Spine.UniformZkCurves`).
-/

namespace Dsig.Curves

open Dsig.Spine.UniformZkVerifySound
open Dsig.Compiler.SlabSum

open Dsig.Compiler.SlabCircuit.Slbc
open Dsig.Verifier.SlbcCheckC Dsig.Verifier.SlbcCheckCSound

set_option autoImplicit false
set_option exponentiation.threshold 512

local instance (r : SumRow) : Decidable (SumFits r) := by
  unfold SumFits RunFits
  infer_instance

/-- Run the witness checker on the emitted SLBC. Bound the counts and
indices before narrowing them. The two circuit families have no arenas. -/
def checkEncoded (c : Circuits.CurveCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  let bs := toL (Circuits.encodeCurveCircuit c)
  decide (c.slab.FitsU32 ∧ c.slab.shoutTables = [] ∧ (∀ r ∈ c.sums, SumFits r) ∧
    c.sums.length < 2 ^ 32 ∧ bs.length < 2 ^ 64 - 1 ∧ pubIo.length < 2 ^ 32) &&
    check (M ⟨bs, w, pubIo⟩) (UInt64.ofNat bs.length) (UInt64.ofNat pubIo.length)

theorem curve_of_encoded {c : Circuits.CurveCircuit} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : checkEncoded c pubIo w = true) : c.Sat pubIo w := by
  simp only [checkEncoded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨fit, noTables, sums, ns, len, np⟩, ok⟩ := h
  exact (check_encode_iff_sat4 c.slab c.sums pubIo w fit (by simp [noTables]) sums ns len np).mp ok

#assert_std_axioms curve_of_encoded

/-- The slab experiment covers products but has no sum-check for the extra
SLBC v4 sum rows. Replay those against the very same trace. -/
def checkSums (c : Circuits.CurveCircuit) (w : Nat → BitVec 64) : Bool :=
  c.sums.all fun r => decide (prodsVal w r.prods % order 320 = linsVal w r.lins % order 320)

theorem curve_of_row_counts {c : Circuits.CurveCircuit} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} {p : RowProvers}
    (rows : rowCounts c.slab pubIo w p = true) (sums : checkSums c w = true) :
    c.Sat pubIo w := by
  refine ⟨sat_of_row_counts rows, ?_⟩
  intro r hr
  unfold SumRow.Sat
  exact of_decide_eq_true (List.all_eq_true.mp sums r hr)

#assert_std_axioms curve_of_row_counts

-- The v4 sum row is the only constraint here. Its high product limb matters.
#guard checkEncoded (Circuits.benchWide 1) [] (fun i => if i = 0 ∨ i = 2 ∨ i = 4 then 1 else 0)
#guard !checkEncoded (Circuits.benchWide 1) [] (fun i => if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 7 then 1 else 0)

namespace Ed25519

def checkTrace (msg key sig : List UInt8) (w : Nat → BitVec 64) : Bool :=
  let n := (hashedBytes msg key sig).length / 128
  decide (key.length = 32) && decide (sig.length = 64) &&
    checkEncoded (ed25519Circuit n) (statement msg key sig) w

theorem accepts_of_checked_trace {msg key sig : List UInt8} {w : Nat → BitVec 64}
    (h : checkTrace msg key sig w = true) : Accepts msg key sig := by
  simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, w, curve_of_encoded h.2⟩

theorem strict_of_checked_trace {msg key sig : List UInt8} {w : Nat → BitVec 64}
    (h : checkTrace msg key sig w = true) : Spec.VerifyStrict msg key sig :=
  Spec.accepts_verifyStrict (accepts_of_checked_trace h)

theorem accepts_of_row_counts {msg key sig : List UInt8} {w : Nat → BitVec 64} {p : RowProvers}
    (keyLen : key.length = 32) (sigLen : sig.length = 64)
    (rows : rowCounts (ed25519Circuit ((hashedBytes msg key sig).length / 128)).slab
      (statement msg key sig) w p = true)
    (sums : checkSums (ed25519Circuit ((hashedBytes msg key sig).length / 128)) w = true) :
    Accepts msg key sig :=
  ⟨keyLen, sigLen, w, curve_of_row_counts rows sums⟩

#assert_std_axioms accepts_of_checked_trace strict_of_checked_trace accepts_of_row_counts

end Ed25519

namespace HashCircuit

def checkTrace (sigs : List Signed) (w : Nat → BitVec 64) : Bool :=
  let ns := counts sigs
  sigs.all (fun s => decide (s.2.1.length = 32 ∧ s.2.2.length = 32)) &&
    checkEncoded (hashCircuit ns) (statement sigs) w

theorem accepts_of_checked_trace {sigs : List Signed} {w : Nat → BitVec 64}
    (h : checkTrace sigs w = true) : Accepts sigs := by
  simp only [checkTrace, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, w, curve_of_encoded h.2⟩

/-- The per-signature sections refer to this very witness. -/
theorem sections_of_checked_trace {sigs : List Signed} {w : Nat → BitVec 64}
    (h : checkTrace sigs w = true) :
    ∀ j (hj : j < sigs.length), SectionBytes w (layoutOf (counts sigs) j) sigs[j] := by
  simp only [checkTrace, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact sat_bytes h.1 (curve_of_encoded h.2)

theorem accepts_of_row_counts {sigs : List Signed} {w : Nat → BitVec 64} {p : RowProvers}
    (lengths : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 32)
    (rows : rowCounts (hashCircuit (counts sigs)).slab (statement sigs) w p = true)
    (sums : checkSums (hashCircuit (counts sigs)) w = true) :
    Accepts sigs :=
  ⟨lengths, w, curve_of_row_counts rows sums⟩

#assert_std_axioms accepts_of_checked_trace sections_of_checked_trace accepts_of_row_counts

end HashCircuit

end Dsig.Curves
