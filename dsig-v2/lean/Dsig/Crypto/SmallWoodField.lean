import Dsig.BinField.GF2
import Dsig.Tactics.StdAxioms

/-! The binary field used in dreggference/scripts/exit_smallwood.py.
Check the modulus in the kernel, without evaluating all 65536 elements. -/
namespace Dsig.Crypto.SmallWood.Field16
open Dsig.Piop CommRingOps Dsig.BinField
set_option autoImplicit false

def bits (x : Nat) : List GF2 := (List.range 16).map fun j => GF2.ofBool (x.testBit j)
theorem bits_length (x : Nat) : (bits x).length = 16 := by simp [bits]
def modulus : Modulus GF2 := ⟨bits 0x100b, by rw [bits_length]; decide⟩
abbrev F := K modulus
def word (x : Nat) : F := ⟨bits x, bits_length x⟩

-- Inverses of X^(2^i) - X for i = 1,...,8.
def inverses : List Nat :=
  [0x7803, 0x136d, 0xea83, 0x0265, 0x52ee, 0xb50c, 0x9326, 0xa6df]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cert :
    (List.range 8).all (fun i =>
      mul (word (inverses.getD i 0)) (sub (sqIter (K.X modulus) (i+1)) (K.X modulus))
        == (one : F)) = true := by decide +kernel

theorem irreducible : Irreducible modulus.low := by
  apply irreducible_of_benOr GF2.elems GF2.nodup_elems GF2.mem_elems 1 GF2.length_elems modulus
  intro i hi ht
  have h := cert
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  change 2*i ≤ 16 at ht
  have hh := h (i-1) (by omega)
  refine ⟨word (inverses.getD (i-1) 0), ?_⟩
  rw [Nat.one_mul]
  simpa [Nat.sub_add_cancel hi] using hh

instance : LawfulField F :=
  K.field modulus irreducible GF2.elems GF2.nodup_elems GF2.mem_elems

noncomputable def elems : List F := K.elems modulus GF2.elems
theorem card : elems.length = 65536 := by
  rw [elems, K.length_elems, GF2.length_elems]; rfl
theorem nodup : elems.Nodup := K.nodup_elems _ GF2.nodup_elems
theorem full (x : F) : x ∈ elems := K.mem_elems _ GF2.mem_elems x

#assert_std_axioms irreducible card nodup full
end Dsig.Crypto.SmallWood.Field16
