import Dsig.Crypto.Ring71CrtCore

/-!
# `Dsig.Crypto.Ring71CrtPacked` — the CRT check of `Ring71Crt` on packed integers

`sum_s x_s^d • col_s = X^d` in `Fp61[X] / Phi_71`, for every `d < n`, checked by the kernel's
integer arithmetic (`Dsig.Crypto.Phi71Packed`): each column packed into one number, each degree
144 products and 70 digits, compared with the coefficients `monoRed d` of `X^d`.

`chkAll_sound`: when `chkAll pts cols n` holds for data of the shape `crt71Shape`, the columns
reproduce `X^d` for every `d < n`. It is general in the data; `Ring71Crt` evaluates `chkAll` once
on the 144 slots for all 140 degrees.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

namespace CrtPack

/-- Degree `d`: the digits of `sum_s (x_s^d mod p61) pk_s` are the coefficients of `X^d`. -/
def chk (pts pk : List Nat) (d : Nat) : Bool :=
  digitsMod 70 (dotN (pts.map fun x => (x % p61) ^ d % p61) pk) == monoRed d

/-- Every degree below `n`, on the packed columns. -/
def chkAll (pts : List Nat) (cols : List (List Nat)) (n : Nat) : Bool :=
  (List.range n).all (chk pts (cols.map packL))

/-! ## Soundness -/

/-- **The packed check is the CRT identity.** For points and columns of the shape `crt71Shape`,
if `chkAll pts cols n` holds then `sum_s x_s^d • col_s = X^d` in `Fp61[X] / Phi_71` for every
`d < n`. -/
theorem chkAll_sound (pts : List Nat) (cols : List (List Nat)) (hshape : crt71Shape pts cols = true)
    (n : Nat) (h : chkAll pts cols n = true) :
    ∀ d, d < n → lin m71 (crt71Of pts cols) (fun x => npow x d) = npow (K.X m71) d := by
  intro d hd
  simp only [crt71Shape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨hpl, _⟩, _⟩, hcols⟩ := hshape
  have hlen : ∀ c ∈ cols, c.length = 70 := fun c hc => (hcols c hc).1
  have hlt : ∀ c ∈ cols, ∀ x ∈ c, x < p61 := fun c hc => (hcols c hc).2
  simp only [chkAll, List.all_eq_true, List.mem_range, chk, beq_iff_eq] at h
  have hchk := h d hd
  let g : Nat → Nat := fun x => (x % p61) ^ d % p61
  have hf : ∀ x, (fun y : Fp61 => npow y d) (Fp61.ofNat x) = Fp61.ofNat (g x) := fun x => by
    show npow (Fp61.ofNat x) d = Fp61.ofNat ((x % p61) ^ d % p61)
    rw [npow_eq_ofNat_pow, ofNat_mod61]
    rfl
  have hps : ∀ p ∈ pts.map g, p < p61 := fun p hp => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.mod_lt _ (by decide)
  rw [npow_X_eq_iterMulX, iterMulX_eq]
  apply K.ext
  rw [lin_crt71Of_val _ g hf pts cols hlen, mk71_val (monoRed_length d), ← hchk]
  exact sumCols_map_ofNat _ _ hlen hps hlt (by rw [List.length_map, hpl]; exact Nat.le_refl _)

end CrtPack

end Dsig.BinField
