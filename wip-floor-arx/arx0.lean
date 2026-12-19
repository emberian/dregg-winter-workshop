
/-! ## Calls: families -/

section famBytesSec
open Dsig.Compiler.SlabCall
def pairBytes (p : Nat × Nat) : List UInt8 := u32Bytes p.1 ++ u32Bytes p.2

def famBytes (f : Family) : List UInt8 := u32Bytes f.count ++ (f.ins ++ f.outs).flatMap pairBytes

end famBytesSec

theorem flatMap_pair_len (ps : List (Nat × Nat)) : (ps.flatMap pairBytes).length = 8 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pairBytes]; omega

section model10a
open Dsig.Compiler.SlabCall
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_pair (ps : List (Nat × Nat)) (hp : ∀ p ∈ ps, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (q : UInt64) (l : List UInt8)
    (h : At m q (ps.flatMap pairBytes ++ l)) (j : Nat) (hj : j < ps.length) (r : Nat) (hr : r < 2 ^ 32) :
    (portW (M m) q (UInt64.ofNat r) (UInt64.ofNat j)).toBitVec = m.w (portWord r ps[j]) := by
  have hl := at_len m h
  rw [List.length_append, flatMap_pair_len] at hl
  have hsplit : ps.flatMap pairBytes ++ l
      = (ps.take j).flatMap pairBytes ++ (pairBytes ps[j] ++ ((ps.drop (j + 1)).flatMap pairBytes ++ l)) := by
    have e : ps = ps.take j ++ ps[j] :: ps.drop (j + 1) := by
      have e' := List.take_append_drop j ps
      rw [List.drop_eq_getElem_cons (by omega)] at e'
      exact e'.symm
    have e2 : ps.flatMap pairBytes = (ps.take j ++ ps[j] :: ps.drop (j + 1)).flatMap pairBytes :=
      congrArg (List.flatMap pairBytes) e
    rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
  rw [hsplit] at h
  have hjn : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h8 : (8 * UInt64.ofNat j).toNat = 8 * j := by rw [UInt64.toNat_mul, hjn]; simp; omega
  have hq1 : (q + 8 * UInt64.ofNat j).toNat = q.toNat + 8 * j := by rw [UInt64.toNat_add, h8]; omega
  have hq2 : (q + 8 * UInt64.ofNat j + 4).toNat = q.toNat + 8 * j + 4 := by rw [UInt64.toNat_add, hq1]; simp; omega
  have htl : ((ps.take j).flatMap pairBytes).length = 8 * j := by rw [flatMap_pair_len]; simp; omega
  have h1 := (at_split m h).2 (q + 8 * UInt64.ofNat j) (by rw [hq1, htl])
  unfold pairBytes at h1
  simp only [List.append_assoc] at h1
  obtain ⟨hp1, hp2⟩ := hp _ (List.getElem_mem hj)
  have e1 := at_u32 m hb hp1 h1
  have e2 := at_u32 m hb hp2 ((at_split m (l1 := u32Bytes ps[j].1) h1).2 (q + 8 * UInt64.ofNat j + 4)
    (by rw [hq2, hq1]; simp))
  unfold portW
  rw [e1, e2]
  show (UInt64.ofBitVec (m.w (UInt64.ofNat ps[j].1 + UInt64.ofNat r * UInt64.ofNat ps[j].2).toNat)).toBitVec = _
  have hrp := prod_le r ps[j].2 hr hp2
  rw [UInt64.toBitVec_ofBitVec]
  congr 1
  unfold portWord
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

end model10a
