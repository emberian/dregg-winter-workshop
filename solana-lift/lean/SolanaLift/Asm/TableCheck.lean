-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Tables
import SolanaLift.Asm.Memory

/-!
# The test of the tables' bytes

`tablesCheck ro` computes, from the bytes the emitter is about to write as read-only data, each thing `TablesOk`
says of them: 135,150 steps of the powers, 65,535 logarithms, and the two constants. Where it is `true`, memory that
has those bytes from address 0 on satisfies `TablesOk` (`tablesCheck_sound`), and the memory of trjitt's machine
whose read-only data they are does (`tablesOk_of_check`). `build`, which the emitter runs, writes nothing when it fails.
-/

namespace SolanaLift.Asm.Tower
open Trjitt.Sbpf SolanaLift.Asm Dsig.BinField

set_option autoImplicit false

/-- The two bytes at `a`, as a word. -/
def rd16 (ro : ByteArray) (a : Nat) : UInt64 := (ro.get! a).toUInt64 ||| (ro.get! (a + 1)).toUInt64 <<< 8

/-- What `TablesOk` says, computed on the bytes. -/
def tablesCheck (ro : ByteArray) : Bool :=
  ro.size == 401376 &&
  decide (phi (rd16 ro 131072) = 1) &&
  (List.range 135150).all (fun i =>
    decide (phi (rd16 ro (131072 + 2 * (i + 1))) = phi (rd16 ro (131072 + 2 * i)) * phi (UInt64.ofNat gen))) &&
  rd16 ro 0 == 0 &&
  (List.range 65536).all (fun x => x == 0 ||
    (rd16 ro (2 * x) != 0 &&
      decide (phi (rd16 ro (131072 + 2 * (rd16 ro (2 * x)).toNat)) = phi (UInt64.ofNat x)))) &&
  decide (phi (rd16 ro (131072 + 2 * 4080)) = SolanaLift.Asm.x3) &&
  decide (phi (rd16 ro (131072 + 2 * 225)) = 1 + SolanaLift.Asm.x3 * SolanaLift.Asm.x3)

theorem tablesCheck_sound {ro : ByteArray} (h : tablesCheck ro = true) {b : Bytes}
    (hb : ∀ a : UInt64, a.toNat < 401376 → b a = ro.get! a.toNat) : TablesOk b := by
  simp only [tablesCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, hs⟩, h0⟩, hl⟩, hx3⟩, hx⟩ := h
  have rd : ∀ a : UInt64, a.toNat + 1 < 401376 → get16 b a = rd16 ro a.toNat := fun a ha => by
    have e : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [get16, rd16, hb a (by omega), hb (a + 1) (by omega), e]
  have hp : ∀ i : UInt64, i.toNat ≤ 135150 → pw b i = rd16 ro (131072 + 2 * i.toNat) := fun i hi => by
    have e : (131072 + 2 * i).toNat = 131072 + 2 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    rw [pw, rd _ (by omega), e]
  have hg : ∀ x : UInt64, x.toNat < 65536 → lg b x = rd16 ro (2 * x.toNat) := fun x hx => by
    have e : (2 * x).toNat = 2 * x.toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    rw [lg, rd _ (by omega), e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp 0 (by decide)]; exact h1
  · intro i hi
    have := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at this
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [hp i (by omega), hp (i + 1) (by omega), e]
    exact hs i.toNat this
  · rw [hg 0 (by decide)]; exact h0
  · intro x x0 hx
    have xl := UInt64.lt_iff_toNat_lt.mp hx
    simp only [UInt64.reduceToNat] at xl
    have x0' : ¬ x.toNat = 0 := fun k => x0 (UInt64.toNat_inj.mp k)
    rcases hl x.toNat xl with k | ⟨k1, k2⟩
    · exact absurd k x0'
    · have ll := get16_toNat b (2 * x)
      rw [hp _ (by simp only [lg]; omega), hg x xl]
      rw [UInt64.ofNat_toNat] at k2
      exact ⟨k1, k2⟩
  · rw [hp 4080 (by decide)]; exact hx3
  · rw [hp 225 (by decide)]; exact hx

/-- A byte of the read-only data, in the machine's memory. -/
theorem memOf_ro {g : GuestMem} (F : Flat g) (a : UInt64) (h : a.toNat < g.rodata.data.size) :
    (memOf g).byte a = g.rodata.data.get! a.toNat := by
  have := F.roSize
  simp only [memOf, inStack, inInput, inHeap, inRo]
  ifs

/-- **The tables the emitter wrote are the tables the product needs**: in a machine whose read-only data is bytes
that passed the test. -/
theorem tablesOk_of_check {ro : ByteArray} (h : tablesCheck ro = true) {g : GuestMem} (F : Flat g) (hr : g.rodata.data = ro) :
    TablesOk (memOf g).byte := by
  have hsz : ro.size = 401376 := by
    simp only [tablesCheck, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1
  exact tablesCheck_sound h fun a ha => by rw [memOf_ro F a (by rw [hr, hsz]; exact ha), hr]

/-- The program and its tables, when the tables are what the product needs. -/
def build : Except String Assembled :=
  if tablesCheck tables then assemble functions tables else .error "the tables are not what the product needs"

end SolanaLift.Asm.Tower
