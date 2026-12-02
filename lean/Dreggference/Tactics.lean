-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Shared AFP Tactics, Byte-Codec Injectivity & Merkle Uniqueness for `Dreggference`

Zero-dependency Lean 4 (`v4.36.0`) proof support used across all four `Dreggference` modules:
- Zero `sorry`, zero `admit`, zero `native_decide`, zero `by bv_decide` (`Lean.ofReduceBool`),
  zero `unsafe` / `@[implemented_by]`.
- Exact fixed-width little-endian `UInt8` encoding/decoding and injectivity (`leBytes_injective`).
- Fixed-prefix list append injectivity (`append_eq_of_len_eq`) and branch-reduction lemmas
  (`ite_true_branch`, `ite_false_branch`).
- Pure-`omega` `UInt32`/`UInt64` modular arithmetic lemmas replacing `bv_decide`
  (`uint32_add_one_ne_zero`, `uint32_sub_one_add_one`).
- Collision-free binary Merkle fold uniqueness (`merkleFold_same_index_unique_leaf`).
- Reusable tactics: `split_opt_guard` (destructures `if ... then some ... else none` hypotheses)
  and `mul_div_le_of_le` (discharges BPS integer-division conservation bounds).
-/

namespace Dreggference.Tactics

set_option autoImplicit false

/-- Canonical 32-byte digest matching Rust `[u8; 32]`. -/
abbrev Digest32 := Vector UInt8 32

/-! ## 1. Branch-Reduction & List-Prefix Injectivity -/

theorem ite_true_branch {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  split
  · rfl
  · rename_i hnc; exact False.elim (hnc hc)

theorem ite_false_branch {α : Sort _} {c : Prop} [Decidable c] (hnc : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  split
  · rename_i hc; exact False.elim (hnc hc)
  · rfl

theorem append_eq_of_len_eq {α : Type} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List α},
      xs₁.length = xs₂.length → xs₁ ++ ys₁ = xs₂ ++ ys₂ → xs₁ = xs₂ ∧ ys₁ = ys₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => absurd hlen (by simp)
  | [], _ :: _, _, _, hlen, _ => absurd hlen (by simp)
  | x₁ :: xs₁, x₂ :: xs₂, ys₁, ys₂, hlen, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hlen' : xs₁.length = xs₂.length := by simp at hlen; exact hlen
    have ih := append_eq_of_len_eq hlen' h.2
    exact ⟨by rw [h.1, ih.1], ih.2⟩

/-! ## 2. Exact Fixed-Width Little-Endian Byte Codecs & Injectivity -/

/-- Exact `width`-byte little-endian encoding of a natural number `n`. -/
def leBytes (n width : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (n / 256 ^ i)

/-- Exact inverse little-endian decoder over a byte list. -/
def decodeLeBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeLeBytes bs

theorem leBytes_length (n width : Nat) : (leBytes n width).length = width := by
  simp [leBytes]

theorem leBytes_succ (n width : Nat) :
    leBytes n (width + 1) = UInt8.ofNat n :: leBytes (n / 256) width := by
  unfold leBytes
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have h0 : n / 256 ^ 0 = n := by simp
  rw [h0]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem decodeLeBytes_leBytes :
    ∀ (width n : Nat), n < 256 ^ width → decodeLeBytes (leBytes n width) = n
  | 0, n, hn => by
    simp only [Nat.pow_zero] at hn
    simp [leBytes, decodeLeBytes]
    omega
  | width + 1, n, hn => by
    rw [leBytes_succ, decodeLeBytes]
    have hDivLt : n / 256 < 256 ^ width := by
      have hp : 256 ^ (width + 1) = 256 * 256 ^ width := by rw [Nat.pow_succ']
      omega
    rw [decodeLeBytes_leBytes width (n / 256) hDivLt, UInt8.toNat_ofNat']
    omega

theorem leBytes_injective {width a b : Nat}
    (ha : a < 256 ^ width) (hb : b < 256 ^ width)
    (h : leBytes a width = leBytes b width) : a = b := by
  have hd := congrArg decodeLeBytes h
  rwa [decodeLeBytes_leBytes width a ha, decodeLeBytes_leBytes width b hb] at hd

theorem leBytes_u32_injective {a b : UInt32} (h : leBytes a.toNat 4 = leBytes b.toNat 4) :
    a = b := by
  have hNat : a.toNat = b.toNat :=
    leBytes_injective (by have := a.toNat_lt; omega) (by have := b.toNat_lt; omega) h
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat)

theorem leBytes_u64_injective {a b : UInt64} (h : leBytes a.toNat 8 = leBytes b.toNat 8) :
    a = b := by
  have hNat : a.toNat = b.toNat :=
    leBytes_injective (by have := a.toNat_lt; omega) (by have := b.toNat_lt; omega) h
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat)

/-! ## 3. Pure-`omega` `UInt32` / `UInt64` Arithmetic (Zero `bv_decide`) -/

theorem uint32_toNat_add_of_lt {x y : UInt32} (h : x.toNat + y.toNat < 2 ^ 32) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem uint32_add_one_ne_zero {x : UInt32} (h : x ≠ 0xffffffff) : x + 1 ≠ 0 := by
  intro hZero
  have hxLt : x.toNat < 2 ^ 32 := x.toNat_lt
  have hxNe : x.toNat ≠ 4294967295 := by
    intro hMax
    apply h
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (show x.toNat = (0xffffffff : UInt32).toNat by exact hMax))
  have hOne : (1 : UInt32).toNat = 1 := rfl
  have hAdd : (x + 1).toNat = x.toNat + 1 := by
    rw [uint32_toNat_add_of_lt (by rw [hOne]; omega), hOne]
  have hZeroNat : (x + 1).toNat = 0 := congrArg UInt32.toNat hZero
  omega

theorem uint32_sub_one_add_one {x : UInt32} (h : x ≠ 0) : (x - 1) + 1 = x := by
  have hxLt : x.toNat < 2 ^ 32 := x.toNat_lt
  have hxNe : x.toNat ≠ 0 := by
    intro hZ
    apply h
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (show x.toNat = (0 : UInt32).toNat by exact hZ))
  have hOne : (1 : UInt32).toNat = 1 := rfl
  have hSub : (x - 1).toNat = x.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le]
    · rw [hOne]
    · exact UInt32.le_iff_toNat_le.mpr (by rw [hOne]; omega)
  have hAdd : ((x - 1) + 1).toNat = (x - 1).toNat + 1 := by
    rw [uint32_toNat_add_of_lt (by rw [hOne, hSub]; omega), hOne]
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (show ((x - 1) + 1).toNat = x.toNat by omega))

theorem uint64_toNat_le_max (x : UInt64) : x.toNat ≤ 2 ^ 64 - 1 := by
  have := x.toNat_lt
  omega

/-! ## 4. Collision-Free Binary Merkle Tree Fold Uniqueness -/

/-- Canonical binary Merkle path fold (matching both TurboSHAKE256 `PTC1` and SHA-256 `PTJ1`). -/
def merkleFold {D : Type} (nodeHash : D → D → D) : D → Nat → List D → D
  | leaf, _, [] => leaf
  | leaf, idx, sibling :: path =>
    merkleFold nodeHash
      (if idx % 2 = 0 then nodeHash leaf sibling else nodeHash sibling leaf)
      (idx / 2) path

/-- Two Merkle openings of equal depth at the SAME leaf index against the SAME root under an
    injective (collision-free) `nodeHash` MUST open the EXACT SAME leaf digest. -/
theorem merkleFold_same_index_unique_leaf {D : Type} (nodeHash : D → D → D)
    (hNodeCF : ∀ l₁ r₁ l₂ r₂, nodeHash l₁ r₁ = nodeHash l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂) :
    ∀ (p₁ p₂ : List D) (leaf₁ leaf₂ : D) (idx : Nat),
      p₁.length = p₂.length →
      merkleFold nodeHash leaf₁ idx p₁ = merkleFold nodeHash leaf₂ idx p₂ →
      leaf₁ = leaf₂
  | [], [], leaf₁, leaf₂, _, _, hEq => hEq
  | _ :: _, [], _, _, _, hLen, _ => absurd hLen (by simp)
  | [], _ :: _, _, _, _, hLen, _ => absurd hLen (by simp)
  | s₁ :: r₁, s₂ :: r₂, leaf₁, leaf₂, idx, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    dsimp only [merkleFold] at hEq
    have hParentEq :
        (if idx % 2 = 0 then nodeHash leaf₁ s₁ else nodeHash s₁ leaf₁) =
        (if idx % 2 = 0 then nodeHash leaf₂ s₂ else nodeHash s₂ leaf₂) :=
      merkleFold_same_index_unique_leaf nodeHash hNodeCF r₁ r₂ _ _ (idx / 2) hLen hEq
    by_cases hEven : idx % 2 = 0
    · rw [ite_true_branch hEven, ite_true_branch hEven] at hParentEq
      exact (hNodeCF _ _ _ _ hParentEq).1
    · rw [ite_false_branch hEven, ite_false_branch hEven] at hParentEq
      exact (hNodeCF _ _ _ _ hParentEq).2

/-! ## 5. Reusable Domain Tactics -/

/-- Destructure an `Option`-returning `if guard then some ... else none` hypothesis `h`,
    discarding the `none` branch and normalizing boolean conjuncts into propositional facts. -/
macro "split_opt_guard" h:ident : tactic =>
  `(tactic| (
      split at $h:ident <;>
      first
        | contradiction
        | (cases $h:term
           try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at *)))

/-- Discharge BPS integer-division bounds `(amt * bps) / 10000 ≤ amt` and `u128` product bounds. -/
theorem mul_div_le_of_le {amt bps denom : Nat} (hPos : 0 < denom) (hBps : bps ≤ denom) :
    (amt * bps) / denom ≤ amt := by
  have hMul : amt * bps ≤ amt * denom := Nat.mul_le_mul_left amt hBps
  have hDiv : (amt * bps) / denom ≤ (amt * denom) / denom := Nat.div_le_div_right hMul
  have hExact : (amt * denom) / denom = amt := Nat.mul_div_cancel amt hPos
  omega

end Dreggference.Tactics
