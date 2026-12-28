-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsa44Book.Sound

/-!
# Checking refusals against the bytes of an ML-DSA-44 signature

The hint encoding and the infinity norm can each establish invalidity
without running the polynomial verifier. For a challenge mismatch, the
arena's decoded signature must agree with the bytes on every coefficient
actually used by verification. Failure to build advice proves nothing.
-/
namespace PanZk.Zkvm.MlDsa44Book

open Dsig.Emit.MlDsa (readBits shake256 shakePad tab ntt zModQ)
open Dsig.Emit.MlDsa.ByteBridge (sumRange_congr)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.MlDsaBook
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The last 84 bytes contain 80 positions and four cumulative row ends.
Every used row is strictly increasing and all unused bytes are zero. -/
def hints44 (raw : List UInt8) : Option (Nat → Nat → Bool) := do
  let y := (raw.drop (ctildeBytes44 + lCols44 * 576)).toArray
  let mut rows : Array (Array UInt8) := #[]
  let mut start := 0
  for i in List.range kRows44 do
    let stop := (y.getD (omega44 + i) 0).toNat
    if stop < start ∨ omega44 < stop then return ← none
    let row := y.extract start stop
    if !(List.range (row.size - 1)).all (fun j => row.getD j 0 < row.getD (j + 1) 0) then return ← none
    rows := rows.push row
    start := stop
  if !(y.extract start omega44).all (· == 0) then return ← none
  return fun i j => ((rows.getD i #[]).map UInt8.toNat).contains j

def z44 (raw : List UInt8) (i j : Nat) : Int :=
  (gamma1_44 : Int) - (readBits raw.toArray (8 * ctildeBytes44 + 18 * (256 * i + j)) 18 : Nat)

def decode44 (raw : List UInt8) : Option DecSig44 :=
  if raw.length = sigBytes44 then
    (hints44 raw).map fun h => ⟨raw.take ctildeBytes44, z44 raw, h⟩
  else none

def ValidBytes44 (pk message raw : List UInt8) : Prop :=
  ∃ σ, decode44 raw = some σ ∧ mldsa44Decoded pk message σ

theorem malformed_hints {pk message raw : List UInt8} (bad : hints44 raw = none) :
    ¬ ValidBytes44 pk message raw := by
  rintro ⟨σ, dec, _⟩
  simp [decode44, bad] at dec

theorem bad_z {pk message raw : List UInt8} {i j : Nat} (hi : i < lCols44) (hj : j < 256)
    (bad : ¬ (-((gamma1_44 - beta44 : Nat) : Int) < z44 raw i j ∧ z44 raw i j < ((gamma1_44 - beta44 : Nat) : Int))) :
    ¬ ValidBytes44 pk message raw := by
  rintro ⟨σ, dec, _, a, _, accepted⟩
  have hz : σ.z = z44 raw := by
    cases h : hints44 raw with
    | none => simp [decode44, h] at dec
    | some hints =>
      by_cases ok : raw.length = sigBytes44
      · simp [decode44, h, ok] at dec
        subst σ
        rfl
      · simp [decode44, ok] at dec
  unfold verifyDecoded44 at accepted
  split at accepted
  · exact Bool.false_ne_true accepted
  simp only [Bool.and_eq_true] at accepted
  have norm := accepted.1.1
  rw [hz] at norm
  exact bad (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp norm i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)))

/-- The functions are defined on Nat, but the arena contains only four
polynomials of 256 coefficients. No equality outside that domain is needed. -/
structure SameInput44 (a b : DecSig44) : Prop where
  challenge : a.ctilde = b.ctilde
  z : ∀ i, i < lCols44 → ∀ j, j < 256 → a.z i j = b.z i j
  hint : ∀ r, r < kRows44 → ∀ j, j < 256 → a.h r j = b.h r j

theorem SameInput44.valid {pk message : List UInt8} {a b : DecSig44}
    (same : SameInput44 a b) (ok : mldsa44Decoded pk message a) :
    mldsa44Decoded pk message b := by
  obtain ⟨size, matrix, expand, v⟩ := ok
  refine ⟨size, matrix, expand, ?_⟩
  unfold verifyDecoded44 at v ⊢
  rw [same.challenge] at v
  split at v
  · exact (Bool.false_ne_true v).elim
  rename_i c ball
  have zhat :
      ((Array.range lCols44).map fun i => ntt (tab fun j => zModQ (a.z i j))) =
      ((Array.range lCols44).map fun i => ntt (tab fun j => zModQ (b.z i j))) := by
    apply Array.map_congr_left
    intro i hi
    apply congrArg ntt
    apply Array.map_congr_left
    intro j hj
    exact congrArg zModQ (same.z i (Array.mem_range.mp hi) j (Array.mem_range.mp hj))
  have rows : w1Of44 matrix (pkT1_44 pk) c a.z a.h = w1Of44 matrix (pkT1_44 pk) c b.z b.h := by
    unfold w1Of44
    apply Array.map_congr_left
    intro r hr
    dsimp only [wApprox44]
    rw [zhat]
    apply Array.map_congr_left
    intro j hj
    rw [same.hint r (Array.mem_range.mp hr) j (Array.mem_range.mp hj)]
  have weight : hintWeight44 a.h = hintWeight44 b.h := by
    apply sumRange_congr
    intro r hr
    apply sumRange_congr
    intro j hj
    rw [same.hint r hr j hj]
  simp only [Bool.and_eq_true] at v ⊢
  rw [rows, weight] at v
  refine ⟨⟨?_, v.1.2⟩, v.2⟩
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  rw [← same.z i (List.mem_range.mp hi) j (List.mem_range.mp hj)]
  exact List.all_eq_true.mp (List.all_eq_true.mp v.1.1 i hi) j hj

theorem SameInput44.symm {a b : DecSig44} (h : SameInput44 a b) : SameInput44 b a :=
  ⟨h.challenge.symm, fun i hi j hj => (h.z i hi j hj).symm, fun r hr j hj => (h.hint r hr j hj).symm⟩

/-- Once the upload bytes and padded message are bound, the comparison
gives both outcomes. The other case cannot be chosen for a good input. -/
theorem valid_bytes_iff {mem : Heap} {b roots ret : Word} {cs : List Word} {raw : List UInt8} {σ : DecSig44}
    (decoded : decode44 raw = some σ) (bound : SameInput44 σ (signatureAt44 mem b))
    (ran : sig44Result false mem b roots cs ret) (table : RootsOk mem roots) (mPrime : List UInt8)
    (size : (64 + mPrime.length) / 136 + 1 = (cs.getD 0 0#64).toNat)
    (pad : ∀ i, i < 136 * (cs.getD 0 0#64).toNat →
      (shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++ mPrime)).getD i 0 =
        wordByte (wd mem (b + PanZk.Zkvm.SolanaSquared.Book.w64 aMu44) (i / 8)) (i % 8))
    : ValidBytes44 (arrBytes mem b 1312) mPrime raw ↔ computed44 mem b = σ.ctilde := by
  have iff' : mldsa44Decoded (arrBytes mem b 1312) mPrime (signatureAt44 mem b) ↔
      computed44 mem b = (signatureAt44 mem b).ctilde := (ran table).2.2 mPrime size pad
  rw [bound.challenge, ← iff']
  constructor
  · rintro ⟨other, dec, ok⟩
    have eq := Option.some.inj (decoded.symm.trans dec)
    subst other
    exact bound.valid ok
  · exact fun ok => ⟨σ, decoded, bound.symm.valid ok⟩

theorem bad_challenge {mem : Heap} {b roots ret : Word} {cs : List Word} {raw : List UInt8} {σ : DecSig44}
    (decoded : decode44 raw = some σ) (bound : SameInput44 σ (signatureAt44 mem b))
    (ran : sig44Result false mem b roots cs ret) (table : RootsOk mem roots) (mPrime : List UInt8)
    (size : (64 + mPrime.length) / 136 + 1 = (cs.getD 0 0#64).toNat)
    (pad : ∀ i, i < 136 * (cs.getD 0 0#64).toNat →
      (shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++ mPrime)).getD i 0 =
        wordByte (wd mem (b + PanZk.Zkvm.SolanaSquared.Book.w64 aMu44) (i / 8)) (i % 8))
    (bad : computed44 mem b ≠ σ.ctilde) :
    ¬ ValidBytes44 (arrBytes mem b 1312) mPrime raw := by
  exact mt (valid_bytes_iff decoded bound ran table mPrime size pad).mp bad

#assert_std_axioms malformed_hints bad_z SameInput44.valid valid_bytes_iff bad_challenge
end PanZk.Zkvm.MlDsa44Book
