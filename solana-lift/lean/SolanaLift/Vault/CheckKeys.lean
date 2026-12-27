-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HeaderBranch
import SolanaLift.Vault.StakersCertify

/-!
# Which verifier key the full vault found

The scan of a nonempty list of at most sixteen keys returns a match
only for a digest at one of the 32-byte boundaries of that list.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Stakers (Low in_load sum_ld val2)

set_option autoImplicit false

section AmongKeys

variable {S : Runtime} {n d : Nat} {g m m' : GuestMem}

private def amongBody : Stm :=
  let d (i : Nat) : E := .bin .xor (w8 (ixd + at_ yI) (1 + 8 * i)) (w8 check (cw kKey + 8 * i))
  .all [.unless (Kit.ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| put yFound 1, put yI (at_ yI + 32)]

def amongW : List (Nat × Nat) := [(yI, 8), (yFound, 8)]
private theorem amongW_low : Low amongW := by decide

private structure AmongInv (g m : GuestMem) (a D cnt i : Nat) : Prop where
  keeps : Keeps amongW g m
  idx : wd m yI = some (.ofNat (32 * i))
  found : ∃ f, wd m yFound = some f ∧
    (f = 0 ∨ ∃ j, j < i ∧ j < cnt ∧ dgOf g (.ofNat (D + 1 + 32 * j)) = dgOf g (.ofNat (a + cw kKey)))

private theorem among_step {a D cnt i : Nat} (F : Flat g)
    (ha : wd g yCheck = some (.ofNat a)) (hD : wd g dataAt = some (.ofNat D))
    (ra : input ≤ a ∧ a < 2 ^ 41) (rD : input ≤ D ∧ D + 1 + 32 * cnt < 2 ^ 41)
    (hcnt : cnt ≤ 16) (hi : i < cnt)
    (I : AmongInv g m a D cnt i)
    (h : amongBody.eval S statements (n + 1) d m = .ok m') :
    AmongInv g m' a D cnt (i + 1) := by
  have Fm := I.keeps.flat
  obtain ⟨f, hf, hfinv⟩ := I.found
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  have ma : wd m yCheck = some (.ofNat a) := (I.keeps.wd F (by decide) (by decide)).trans ha
  have mD : wd m dataAt = some (.ofNat D) := (I.keeps.wd F (by decide) (by decide)).trans hD
  have hstep1 : Keeps [(yFound, 8)] m m1 ∧ ∃ f1, wd m1 yFound = some f1 ∧
      (f1 = 0 ∨ ∃ j, j < i + 1 ∧ j < cnt ∧ dgOf g (.ofNat (D + 1 + 32 * j)) = dgOf g (.ofNat (a + cw kKey))) := by
    rcases unless_ok h1 with ⟨_, rfl⟩ | ⟨tne, hput⟩
    · exact ⟨.refl Fm, f, hf, hfinv.imp id fun ⟨j, hj, hc, edg⟩ => ⟨j, by omega, hc, edg⟩⟩
    · have hmatch : dgOf g (.ofNat (D + 1 + 32 * i)) = dgOf g (.ofNat (a + cw kKey)) := by
        obtain ⟨x, hxor, h0⟩ := ne_false tne
        cases h0
        obtain ⟨x01, x23, hx01, hx23, heq0⟩ := E.bin_some hxor
        obtain ⟨x0, x1, hx0, hx1, rfl⟩ := E.bin_some hx01
        obtain ⟨x2, x3, hx2, hx3, rfl⟩ := E.bin_some hx23
        obtain ⟨z0, z1, z2, z3⟩ := or_none heq0.symm
        have wordEq : ∀ j, j < 4 →
            ((E.bin .xor (w8 (ixd + at_ yI) (1 + 8 * j)) (w8 check (cw kKey + 8 * j))).val m = some 0) →
            wAt g (.ofNat (D + 1 + 32 * i + 8 * j)) = wAt g (.ofNat (a + cw kKey + 8 * j)) := fun j hj hxj => by
          obtain ⟨u, v, hu, hv, huv⟩ := E.bin_some hxj
          have hu' : g.load .b8 (.ofNat (D + 1 + 32 * i + 8 * j)) = some u := by
            have hld := sum_ld ((at_val m dataAt).trans mD) ((at_val m yI).trans I.idx) (o := 1 + 8 * j) (by omega) .b8
            rw [lit_toNat (by omega)] at hld
            rw [show w8 (ixd + at_ yI) (1 + 8 * j) = .ld .b8 (at_ dataAt + at_ yI) (1 + 8 * j) from rfl,
              hld, show D + 32 * i + (1 + 8 * j) = D + 1 + 32 * i + 8 * j by omega,
              in_load I.keeps F amongW_low (by omega)] at hu
            exact hu
          have hv' : g.load .b8 (.ofNat (a + cw kKey + 8 * j)) = some v := by
            rw [show w8 check (cw kKey + 8 * j) = .ld .b8 (at_ yCheck) (cw kKey + 8 * j) from rfl,
              ld_at ma, ofNat_off _ (by have : cw kKey = 128 := rfl; omega),
              show a + (cw kKey + 8 * j) = a + cw kKey + 8 * j by omega,
              in_load I.keeps F amongW_low (by have : cw kKey = 128 := rfl; omega)] at hv
            exact hv
          have heq : u = v := by
            have hxv : u ^^^ v = 0 := huv.symm
            have h2 := congrArg (· ^^^ v) hxv
            simp only [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.zero_xor] at h2
            exact h2
          rw [wAt_load F hu', wAt_load F hv', heq]
        refine Stakers.dg_same fun j hj => ?_
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact wordEq 0 (by decide) (by rw [hx0, z0])
        · exact wordEq 1 (by decide) (by rw [hx1, z1])
        · exact wordEq 2 (by decide) (by rw [hx2, z2])
        · exact wordEq 3 (by decide) (by rw [hx3, z3])
      obtain ⟨vf, evf, wf, Kf⟩ := put_word (by decide) Fm hput; cases evf
      exact ⟨Kf, 1, wf, .inr ⟨i, Nat.lt_succ_self i, hi, hmatch⟩⟩
  obtain ⟨K1, f1, hf1, hf1inv⟩ := hstep1
  have hi1 : wd m1 yI = some (.ofNat (32 * i)) := (K1.wd Fm (by decide) (by decide)).trans I.idx
  obtain ⟨vi, evi, wi2, K2⟩ := put_word (by decide) K1.flat h2
  obtain rfl : vi = .ofNat (32 * (i + 1)) := by
    have := (val2 (op := .add) (b := 32) ((at_val m1 yI).trans hi1) rfl).symm.trans evi
    rw [← Option.some.inj this]
    show UInt64.ofNat (32 * i) + UInt64.ofNat 32 = _
    rw [ofNat_add, Nat.mul_succ]
  exact ⟨(I.keeps.trans (K1.mono (by simp [amongW]))).trans (K2.mono (by simp [amongW])),
    wi2, f1, (K2.wd K1.flat (by decide) (by decide)).trans hf1, hf1inv⟩

private theorem among_loop {a D cnt : Nat} (F : Flat g)
    (ha : wd g yCheck = some (.ofNat a)) (hD : wd g dataAt = some (.ofNat D))
    (hL : wd g yLeft = some (.ofNat (32 * cnt)))
    (ra : input ≤ a ∧ a < 2 ^ 41) (rD : input ≤ D ∧ D + 1 + 32 * cnt < 2 ^ 41)
    (hcnt : cnt ≤ 16) : ∀ (n d i : Nat) {m m' : GuestMem}, i < cnt →
    AmongInv g m a D cnt i →
    (Stm.loop amongBody (Kit.lt (at_ yI) (at_ yLeft))).eval S statements n d m = .ok m' →
    AmongInv g m' a D cnt cnt
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, m', hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have I' := among_step F ha hD ra rD hcnt hi I h1
    have hmL : wd u yLeft = some (.ofNat (32 * cnt)) := (I'.keeps.wd F (by decide) (by decide)).trans hL
    split at h2
    · cases h2
    · rename_i t
      obtain ⟨x, y, a1, a2, lt⟩ := lt_held t
      rw [at_val, I'.idx] at a1; rw [at_val, hmL] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at lt
      exact among_loop F ha hD hL ra rD hcnt n d (i + 1) (by omega) I' h2
    · rename_i t
      cases h2
      obtain ⟨x, y, a1, a2, le⟩ := lt_false t
      rw [at_val, I'.idx] at a1; rw [at_val, hmL] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at le
      obtain rfl : i + 1 = cnt := by omega
      exact I'

/-- Soundness of `Settle.amongKeys`: if `yFound = 1` afterwards, `cw kKey` equals one of the
`cnt` 32-byte keys starting at `D + 1`. -/
theorem amongKeys_ok {a D cnt : Nat} (F : Flat g)
    (ha : wd g yCheck = some (.ofNat a)) (hD : wd g dataAt = some (.ofNat D))
    (hL : wd g yLeft = some (.ofNat (32 * cnt)))
    (ra : input ≤ a ∧ a < 2 ^ 41) (rD : input ≤ D ∧ D + 1 + 32 * cnt < 2 ^ 41)
    (hpos : 0 < cnt) (hcnt : cnt ≤ 16)
    (h : amongKeys.eval S statements (n + 1) d g = .ok m')
    (hfound : wd m' yFound = some 1) :
    Keeps amongW g m' ∧ ∃ j, j < cnt ∧ dgOf g (.ofNat (D + 1 + 32 * j)) = dgOf g (.ofNat (a + cw kKey)) := by
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨_, v1, wf1, K1⟩ := put_word (by decide) F h1; cases v1
  obtain ⟨m2, h2, h3⟩ := Res.bind_ok h
  obtain ⟨_, v2, wi2, K2⟩ := put_word (by decide) K1.flat h2; cases v2
  have I0 : AmongInv g m2 a D cnt 0 :=
    ⟨(K1.mono (by simp [amongW])).trans (K2.mono (by simp [amongW])),
      by simpa using wi2, 0, (K2.wd K1.flat (by decide) (by decide)).trans wf1, .inl rfl⟩
  have Ifin := among_loop (S := S) F ha hD hL ra rD hcnt (n + 1) d 0 (m' := m') hpos I0 h3
  obtain ⟨f, hf, hfinv⟩ := Ifin.found
  cases hf.symm.trans hfound
  obtain ⟨j, _, hjc, edg⟩ := hfinv.resolve_left (by decide)
  exact ⟨Ifin.keeps, j, hjc, edg⟩

end AmongKeys

/-- If the check's key is absent from the `cnt` keys in `D + 1`, `amongKeys` cannot leave `yFound = 1`. -/
#tooth tooth_amongKeys_missing_key_rejected :
    ∀ {S : Runtime} {n d a D cnt : Nat} {g m' : GuestMem},
      Flat g → wd g yCheck = some (.ofNat a) → wd g dataAt = some (.ofNat D) →
      wd g yLeft = some (.ofNat (32 * cnt)) →
      (input ≤ a ∧ a < 2 ^ 41) → (input ≤ D ∧ D + 1 + 32 * cnt < 2 ^ 41) →
      0 < cnt → cnt ≤ 16 →
      (∀ j, j < cnt → dgOf g (.ofNat (D + 1 + 32 * j)) ≠ dgOf g (.ofNat (a + cw kKey))) →
      amongKeys.eval S statements (n + 1) d g = .ok m' → wd m' yFound ≠ some 1 := by
  intro S n d a D cnt g m' F ha hD hL ra rD hpos hle hmiss hev h1
  obtain ⟨_, j, hj, heq⟩ := amongKeys_ok F ha hD hL ra rD hpos hle hev h1
  exact hmiss j hj heq

#assert_std_axioms amongKeys_ok tooth_amongKeys_missing_key_rejected

end SolanaLift.Vault.Settle
