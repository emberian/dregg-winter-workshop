import Dsig.Piop.Ext5Field

/-!
# `Dsig.Crypto.Phi71Chal` — the challenge sets of the `Phi_71` ring

The model of `crates/dsig-lattice-pcs/src/ring71.rs`: an element of `Fp61[X] / Phi_71` is its 70
power-basis coefficients, `K m71` with `m71 = Phi_71 = X^70 + X^69 + ... + 1`
(`Dsig.BinField.Quot`).

* `chal n w`: the coefficient vectors of length `n` with exactly `w` entries in `{±1, ±2}` and the
  rest zero, the set `sample_challenge71` draws from uniformly.
* `chal_length`: it has `chalCount n w` elements, computed by the recurrence
  `c(n + 1, w + 1) = c(n, w + 1) + 4 c(n, w)`; `chalCount_eq` proves that is `C(n, w) 4^w`.
* `chalSet_nodup`: as ring elements (`chalR`) they are pairwise distinct, because their
  coefficients lie in `[-2, 2]`, far below `p61`.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- The low coefficients of `Phi_71 = X^70 + X^69 + ... + 1`. -/
def low71 : List Fp61 := List.replicate 70 one

/-- The modulus `Phi_71`. -/
def m71 : Modulus Fp61 := ⟨low71, by decide⟩

/-- An element of `Fp61[X] / Phi_71` from at most 70 coefficients below `p61`. -/
def mk71 (l : List Nat) : K m71 :=
  ⟨((l.map Fp61.ofNat) ++ List.replicate 70 zero).take 70, by simp [m71, low71]⟩

def X71 : K m71 := K.X m71

/-! ## The challenge sets -/

/-- Coefficient vectors of length `n` with exactly `w` entries in `{1, -1, 2, -2}`, the rest `0`. -/
def chal : Nat → Nat → List (List Int)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (chal n 0).map (0 :: ·)
  | n + 1, w + 1 => (chal n (w + 1)).map (0 :: ·) ++
      ([1, -1, 2, -2] : List Int).flatMap fun v => (chal n w).map (v :: ·)

/-- `C(n, w) 4^w`, by the recurrence `c(n + 1, w + 1) = c(n, w + 1) + 4 c(n, w)`, row by row. -/
def chalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => let r := chalRow n
      (List.range (n + 2)).map fun w => r.getD w 0 + (if w = 0 then 0 else 4 * r.getD (w - 1) 0)

def chalCount (n w : Nat) : Nat := (chalRow n).getD w 0

theorem chalRow_length : ∀ n, (chalRow n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [chalRow]

theorem chalCount_zero_left (w : Nat) : chalCount 0 (w + 1) = 0 := by
  simp [chalCount, chalRow]

theorem chalCount_succ (n w : Nat) :
    chalCount (n + 1) w = chalCount n w + (if w = 0 then 0 else 4 * chalCount n (w - 1)) := by
  unfold chalCount
  by_cases hw : w < n + 2
  · simp [chalRow, List.getD_eq_getElem?_getD, hw]
  · have h1 : (chalRow (n + 1)).getD w 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [chalRow_length]; omega)]; rfl
    have h2 : (chalRow n).getD w 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [chalRow_length]; omega)]; rfl
    have h3 : (chalRow n).getD (w - 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [chalRow_length]; omega)]; rfl
    rw [h1, h2]
    split <;> simp_all

/-- Binomial coefficients by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, w + 1 => binom n w + binom n (w + 1)

/-- The closed form: `chalCount n w = C(n, w) 4^w`. -/
theorem chalCount_eq : ∀ n w, chalCount n w = binom n w * 4 ^ w
  | 0, 0 => rfl
  | 0, w + 1 => by rw [chalCount_zero_left]; simp [binom]
  | n + 1, 0 => by rw [chalCount_succ, chalCount_eq n 0]; simp [binom]
  | n + 1, w + 1 => by
    simp only [chalCount_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [chalCount_eq n (w + 1), chalCount_eq n w, binom, Nat.pow_succ, Nat.add_mul]
    have h : 4 * (binom n w * 4 ^ w) = binom n w * (4 ^ w * 4) := by
      rw [Nat.mul_comm 4, Nat.mul_assoc]
    rw [h, Nat.add_comm]

theorem chal_length : ∀ n w, (chal n w).length = chalCount n w
  | 0, 0 => rfl
  | 0, w + 1 => (chalCount_zero_left w).symm
  | n + 1, 0 => by
    rw [chal, List.length_map, chal_length n 0, chalCount_succ]; simp
  | n + 1, w + 1 => by
    rw [chal, List.length_append, List.length_map, chal_length n (w + 1), chalCount_succ,
      List.length_flatMap]
    simp [chal_length n w]
    omega

theorem chal_mem_bounded : ∀ n w (v : List Int), v ∈ chal n w → v.length = n ∧ ∀ x ∈ v, -2 ≤ x ∧ x ≤ 2
  | 0, 0, v, h => by simp [chal] at h; subst h; simp
  | 0, w + 1, v, h => by simp [chal] at h
  | n + 1, 0, v, h => by
    simp only [chal, List.mem_map] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨hl, hb⟩ := chal_mem_bounded n 0 u hu
    refine ⟨by simp [hl], ?_⟩
    intro x hx; simp at hx; rcases hx with rfl | hx; · omega
    exact hb x hx
  | n + 1, w + 1, v, h => by
    simp only [chal, List.mem_append, List.mem_map, List.mem_flatMap] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨c, hc, u, hu, rfl⟩
    · obtain ⟨hl, hb⟩ := chal_mem_bounded n (w + 1) u hu
      refine ⟨by simp [hl], ?_⟩
      intro x hx; simp at hx; rcases hx with rfl | hx; · omega
      exact hb x hx
    · obtain ⟨hl, hb⟩ := chal_mem_bounded n w u hu
      refine ⟨by simp [hl], ?_⟩
      intro x hx; simp at hx
      rcases hx with rfl | hx
      · simp at hc; omega
      · exact hb x hx

theorem nodup_map_cons {α : Type} (a : α) : ∀ (l : List (List α)), l.Nodup → (l.map (a :: ·)).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => h.1 (by simpa using hm), nodup_map_cons a l h.2⟩

theorem nodup_cons_maps : ∀ (vs : List Int), vs.Nodup → ∀ (L : List (List Int)), L.Nodup →
    (vs.flatMap fun v => L.map (v :: ·)).Nodup
  | [], _, _, _ => List.nodup_nil
  | v :: vs, hvs, L, hL => by
    rw [List.nodup_cons] at hvs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_cons v L hL, nodup_cons_maps vs hvs.2 L hL, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx
    simp only [List.mem_flatMap, List.mem_map] at hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨c, hc, _, _, rfl⟩ := hy
    exact hvs.1 ((List.cons.inj hxy).1 ▸ hc)

theorem chal_nodup : ∀ n w, (chal n w).Nodup
  | 0, 0 => by simp [chal]
  | 0, w + 1 => by simp [chal]
  | n + 1, 0 => nodup_map_cons 0 _ (chal_nodup n 0)
  | n + 1, w + 1 => by
    rw [chal, List.nodup_append]
    refine ⟨nodup_map_cons 0 _ (chal_nodup n (w + 1)), ?_, ?_⟩
    · exact nodup_cons_maps _ (by decide) _ (chal_nodup n w)
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx
      simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨c, hc, _, _, rfl⟩ := hy
      have := (List.cons.inj hxy).1
      subst this; simp at hc

/-- A coefficient in `[-2, 2]` as an element of `Fp61`. -/
def smallFp (x : Int) : Fp61 := Fp61.ofNat (if 0 ≤ x then x.toNat else p61 - (-x).toNat)

theorem smallFp_inj (x y : Int) (hx : -2 ≤ x ∧ x ≤ 2) (hy : -2 ≤ y ∧ y ≤ 2) (h : smallFp x = smallFp y) :
    x = y := by
  have hv := congrArg Fp61.val h
  have hp : p61 = 2287828610704211969 := rfl
  simp only [smallFp, Fp61.ofNat] at hv
  split at hv <;> split at hv <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv <;> omega

/-- The ring element with coefficient vector `v` (length 70). -/
def chalR (v : List Int) : K m71 := ⟨((v.map smallFp) ++ List.replicate 70 zero).take 70, by simp [m71, low71]⟩

theorem chalR_inj {w : Nat} (u v : List Int) (hu : u ∈ chal 70 w) (hv : v ∈ chal 70 w) (h : chalR u = chalR v) : u = v := by
  obtain ⟨hul, hub⟩ := chal_mem_bounded 70 w u hu
  obtain ⟨hvl, hvb⟩ := chal_mem_bounded 70 w v hv
  have h' := congrArg Subtype.val h
  simp only [chalR] at h'
  rw [List.take_append_of_le_length (by simp [hul]), List.take_append_of_le_length (by simp [hvl]),
    List.take_of_length_le (by simp [hul]), List.take_of_length_le (by simp [hvl])] at h'
  apply List.ext_getElem (by rw [hul, hvl])
  intro i hi1 hi2
  have := congrArg (fun l => l[i]?) h'
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq] at this
  exact smallFp_inj _ _ (hub _ (List.getElem_mem hi1)) (hvb _ (List.getElem_mem hi2)) this

/-- The challenge set of weight `w` as ring elements. -/
def chalSet (w : Nat) : List (K m71) := (chal 70 w).map chalR

theorem chalSet_length (w : Nat) : (chalSet w).length = chalCount 70 w := by
  rw [chalSet, List.length_map, chal_length]

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj_on f l hnd.2 fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb ▸ hb)

theorem chalSet_nodup (w : Nat) : (chalSet w).Nodup :=
  nodup_map_of_inj_on chalR _ (chal_nodup 70 w) fun u hu v hv h => chalR_inj u v hu hv h

/-! ## Split challenge set `C_{t1, t2}` (`t1` entries in `{±1}`, `t2` entries in `{±2}`)

Matches `ring71::sample_chal71_28_9` (`t1 = 28`, `t2 = 9`):
`|C_{28, 9}| = C(70, 28) * C(42, 9) * 2^37 = 2^130.327`, exact `||c||_1 = 46`, `||c||_2^2 = 64`. -/

/-- Coefficient vectors of length `n` with exactly `t1` entries in `{1, -1}`, `t2` entries in
`{2, -2}`, and the rest `0`. -/
def chalSplit : Nat → Nat → Nat → List (List Int)
  | 0, 0, 0 => [[]]
  | 0, _, _ => []
  | n + 1, t1, t2 =>
      (chalSplit n t1 t2).map (0 :: ·) ++
      (match t1 with
        | 0 => []
        | t1' + 1 => ([1, -1] : List Int).flatMap fun v => (chalSplit n t1' t2).map (v :: ·)) ++
      (match t2 with
        | 0 => []
        | t2' + 1 => ([2, -2] : List Int).flatMap fun v => (chalSplit n t1 t2').map (v :: ·))

/-- Closed-form cardinality `C(n, t1) * C(n - t1, t2) * 2^(t1 + t2)`. -/
def chalSplitCount (n t1 t2 : Nat) : Nat :=
  binom n t1 * binom (n - t1) t2 * 2 ^ (t1 + t2)

private theorem binom_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | 0, 0, h => absurd h (by omega)
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
      simp [binom, binom_zero_of_lt n k (by omega), binom_zero_of_lt n (k + 1) (by omega)]

/-- Multinomial Pascal identity:
`C(n+1, t1+1) C(n-t1, t2+1) = C(n, t1+1) C(n-t1-1, t2+1) + C(n, t1) C(n-t1, t2+1) + C(n, t1+1) C(n-t1-1, t2)`. -/
theorem binom_multinom_step (n t1 t2 : Nat) :
    binom (n + 1) (t1 + 1) * binom (n - t1) (t2 + 1)
      = binom n (t1 + 1) * binom (n - (t1 + 1)) (t2 + 1)
        + binom n t1 * binom (n - t1) (t2 + 1)
        + binom n (t1 + 1) * binom (n - (t1 + 1)) t2 := by
  by_cases h1 : t1 + 1 ≤ n
  · have hsub : n - t1 = (n - (t1 + 1)) + 1 := by omega
    rw [binom, Nat.add_mul]
    conv => lhs; rhs; rw [hsub, binom, Nat.mul_add]
    omega
  · have hlt : n < t1 + 1 := by omega
    have hz : binom n (t1 + 1) = 0 := binom_zero_of_lt n (t1 + 1) hlt
    simp [binom, hz]

theorem chalSplit_length : ∀ n t1 t2, (chalSplit n t1 t2).length = chalSplitCount n t1 t2
  | 0, 0, 0 => rfl
  | 0, t1 + 1, t2 => by simp [chalSplit, chalSplitCount, binom]
  | 0, 0, t2 + 1 => by simp [chalSplit, chalSplitCount, binom]
  | n + 1, 0, 0 => by simp [chalSplit, chalSplitCount, chalSplit_length n 0 0, binom]
  | n + 1, t1 + 1, 0 => by
      rw [chalSplit, List.length_append, List.length_append, List.length_map, List.length_nil,
        List.length_flatMap, chalSplit_length n (t1 + 1) 0]
      simp only [List.map_cons, List.map_nil, List.length_map, chalSplit_length n t1 0,
        List.sum_cons, List.sum_nil, Nat.add_zero, chalSplitCount, binom, Nat.mul_one]
      rw [Nat.pow_succ, Nat.add_mul]
      have h2 : binom n t1 * 2 ^ t1 + binom n t1 * 2 ^ t1 = binom n t1 * (2 ^ t1 * 2) := by
        rw [Nat.mul_two (2 ^ t1), Nat.mul_add]
      omega
  | n + 1, 0, t2 + 1 => by
      rw [chalSplit, List.length_append, List.length_append, List.length_map, List.length_nil,
        List.length_flatMap, chalSplit_length n 0 (t2 + 1)]
      simp only [List.map_cons, List.map_nil, List.length_map, chalSplit_length n 0 t2,
        List.sum_cons, List.sum_nil, Nat.add_zero, chalSplitCount, Nat.sub_zero, Nat.zero_add,
        binom, Nat.one_mul]
      rw [Nat.pow_succ, Nat.add_mul]
      have h2 : binom n t2 * 2 ^ t2 + binom n t2 * 2 ^ t2 = binom n t2 * (2 ^ t2 * 2) := by
        rw [Nat.mul_two (2 ^ t2), Nat.mul_add]
      omega
  | n + 1, t1 + 1, t2 + 1 => by
      rw [chalSplit, List.length_append, List.length_append, List.length_map,
        List.length_flatMap, List.length_flatMap, chalSplit_length n (t1 + 1) (t2 + 1)]
      simp only [List.map_cons, List.map_nil, List.length_map,
        chalSplit_length n t1 (t2 + 1), chalSplit_length n (t1 + 1) t2,
        List.sum_cons, List.sum_nil, Nat.add_zero, chalSplitCount]
      have hs1 : n + 1 - (t1 + 1) = n - t1 := by omega
      have hstep := binom_multinom_step n t1 t2
      have hpow : 2 ^ (t1 + 1 + (t2 + 1)) = 2 * 2 ^ (t1 + (t2 + 1)) := by
        rw [show t1 + 1 + (t2 + 1) = (t1 + (t2 + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (t1 + 1 + t2) = 2 ^ (t1 + (t2 + 1)) := by
        congr 1; omega
      have e1 : ∀ A B, A * (2 * B) = A * B + A * B := fun A B => by
        rw [Nat.two_mul, Nat.mul_add]
      rw [hs1, hstep, Nat.add_mul, Nat.add_mul, hpow, hpow2,
        e1 (binom n t1 * binom (n - t1) (t2 + 1)),
        e1 (binom n (t1 + 1) * binom (n - (t1 + 1)) t2)]

theorem chalSplit_mem_bounded : ∀ n t1 t2 (v : List Int), v ∈ chalSplit n t1 t2 →
    v.length = n ∧ ∀ x ∈ v, -2 ≤ x ∧ x ≤ 2
  | 0, 0, 0, v, h => by simp [chalSplit] at h; subst h; simp
  | 0, _ + 1, _, v, h => by simp [chalSplit] at h
  | 0, 0, _ + 1, v, h => by simp [chalSplit] at h
  | n + 1, t1, t2, v, h => by
      simp only [chalSplit, List.mem_append] at h
      rcases h with (h0 | h1) | h2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h0
        obtain ⟨hl, hb⟩ := chalSplit_mem_bounded n t1 t2 u hu
        refine ⟨by simp [hl], fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hb x hx
      · cases t1 with
        | zero => simp at h1
        | succ t1' =>
            simp only [List.mem_flatMap, List.mem_map] at h1
            obtain ⟨c, hc, u, hu, rfl⟩ := h1
            obtain ⟨hl, hb⟩ := chalSplit_mem_bounded n t1' t2 u hu
            refine ⟨by simp [hl], fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp at hc; omega
            · exact hb x hx
      · cases t2 with
        | zero => simp at h2
        | succ t2' =>
            simp only [List.mem_flatMap, List.mem_map] at h2
            obtain ⟨c, hc, u, hu, rfl⟩ := h2
            obtain ⟨hl, hb⟩ := chalSplit_mem_bounded n t1 t2' u hu
            refine ⟨by simp [hl], fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp at hc; omega
            · exact hb x hx

theorem chalSplit_nodup : ∀ n t1 t2, (chalSplit n t1 t2).Nodup
  | 0, 0, 0 => by simp [chalSplit]
  | 0, _ + 1, _ => by simp [chalSplit]
  | 0, 0, _ + 1 => by simp [chalSplit]
  | n + 1, t1, t2 => by
      rw [chalSplit.eq_def]
      simp only [List.nodup_append]
      refine ⟨⟨nodup_map_cons 0 _ (chalSplit_nodup n t1 t2), ?_, ?_⟩, ?_, ?_⟩
      · cases t1 with
        | zero => exact List.nodup_nil
        | succ t1' => exact nodup_cons_maps _ (by decide) _ (chalSplit_nodup n t1' t2)
      · intro x hx y hy hxy
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        cases t1 with
        | zero => simp at hy
        | succ t1' =>
            simp only [List.mem_flatMap, List.mem_map] at hy
            obtain ⟨c, hc, _, _, rfl⟩ := hy
            have := (List.cons.inj hxy).1; subst this; simp at hc
      · cases t2 with
        | zero => exact List.nodup_nil
        | succ t2' => exact nodup_cons_maps _ (by decide) _ (chalSplit_nodup n t1 t2')
      · intro x hx y hy hxy
        cases t2 with
        | zero => simp at hy
        | succ t2' =>
            simp only [List.mem_flatMap, List.mem_map] at hy
            obtain ⟨c2, hc2, _, _, rfl⟩ := hy
            rcases List.mem_append.mp hx with hx0 | hx1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx0
              have := (List.cons.inj hxy).1; subst this; simp at hc2
            · cases t1 with
              | zero => simp at hx1
              | succ t1' =>
                  simp only [List.mem_flatMap, List.mem_map] at hx1
                  obtain ⟨c1, hc1, _, _, rfl⟩ := hx1
                  have := (List.cons.inj hxy).1; subst this; simp at hc1 hc2; omega

theorem chalR_split_inj {t1 t2 : Nat} (u v : List Int) (hu : u ∈ chalSplit 70 t1 t2)
    (hv : v ∈ chalSplit 70 t1 t2) (h : chalR u = chalR v) : u = v := by
  obtain ⟨hul, hub⟩ := chalSplit_mem_bounded 70 t1 t2 u hu
  obtain ⟨hvl, hvb⟩ := chalSplit_mem_bounded 70 t1 t2 v hv
  have h' := congrArg Subtype.val h
  simp only [chalR] at h'
  rw [List.take_append_of_le_length (by simp [hul]), List.take_append_of_le_length (by simp [hvl]),
    List.take_of_length_le (by simp [hul]), List.take_of_length_le (by simp [hvl])] at h'
  apply List.ext_getElem (by rw [hul, hvl])
  intro i hi1 hi2
  have := congrArg (fun l => l[i]?) h'
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq] at this
  exact smallFp_inj _ _ (hub _ (List.getElem_mem hi1)) (hvb _ (List.getElem_mem hi2)) this

/-- The split challenge set `C_{t1, t2}` as elements of `Fp61[X] / Phi_71`. -/
def chalSplitSet (t1 t2 : Nat) : List (K m71) := (chalSplit 70 t1 t2).map chalR

theorem chalSplitSet_length (t1 t2 : Nat) : (chalSplitSet t1 t2).length = chalSplitCount 70 t1 t2 := by
  rw [chalSplitSet, List.length_map, chalSplit_length]

theorem chalSplitSet_nodup (t1 t2 : Nat) : (chalSplitSet t1 t2).Nodup :=
  nodup_map_of_inj_on chalR _ (chalSplit_nodup 70 t1 t2) fun u hu v hv h => chalR_split_inj u v hu hv h

/-- Parameterized two-tier challenge vectors of length `n` (`t1` in `{±1}`, `t2` in `{±2}`). -/
abbrev chalSetTwoTier (n t1 t2 : Nat) : List (List Int) := chalSplit n t1 t2

/-- The deployed `OuterLab` / `Ring71` challenge space `C_{28, 9} ⊆ Fp61[X] / Phi_71`. -/
abbrev chalSet28_9 : List (K m71) := chalSplitSet 28 9

/-- Exact `l_1` norm of an integer coefficient vector. -/
def vecL1 : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + vecL1 xs

/-- Exact squared `l_2` norm of an integer coefficient vector. -/
def vecL2Sq : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + vecL2Sq xs

theorem chalSplit_l1_eq : ∀ n t1 t2 (v : List Int), v ∈ chalSplit n t1 t2 → vecL1 v = t1 + 2 * t2
  | 0, 0, 0, v, h => by simp [chalSplit] at h; subst h; rfl
  | 0, _ + 1, _, v, h => by simp [chalSplit] at h
  | 0, 0, _ + 1, v, h => by simp [chalSplit] at h
  | n + 1, t1, t2, v, h => by
      simp only [chalSplit, List.mem_append] at h
      rcases h with (h0 | h1) | h2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h0
        simpa [vecL1] using chalSplit_l1_eq n t1 t2 u hu
      · cases t1 with
        | zero => simp at h1
        | succ t1' =>
            simp only [List.mem_flatMap, List.mem_map] at h1
            obtain ⟨c, hc, u, hu, rfl⟩ := h1
            have hcu := chalSplit_l1_eq n t1' t2 u hu
            have hcabs : c.natAbs = 1 := by simp at hc; rcases hc with rfl | rfl <;> rfl
            simp only [vecL1, hcabs, hcu]
            omega
      · cases t2 with
        | zero => simp at h2
        | succ t2' =>
            simp only [List.mem_flatMap, List.mem_map] at h2
            obtain ⟨c, hc, u, hu, rfl⟩ := h2
            have hcu := chalSplit_l1_eq n t1 t2' u hu
            have hcabs : c.natAbs = 2 := by simp at hc; rcases hc with rfl | rfl <;> rfl
            simp only [vecL1, hcabs, hcu]
            omega

theorem chalSplit_l2_sq_eq : ∀ n t1 t2 (v : List Int), v ∈ chalSplit n t1 t2 → vecL2Sq v = t1 + 4 * t2
  | 0, 0, 0, v, h => by simp [chalSplit] at h; subst h; rfl
  | 0, _ + 1, _, v, h => by simp [chalSplit] at h
  | 0, 0, _ + 1, v, h => by simp [chalSplit] at h
  | n + 1, t1, t2, v, h => by
      simp only [chalSplit, List.mem_append] at h
      rcases h with (h0 | h1) | h2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h0
        simpa [vecL2Sq] using chalSplit_l2_sq_eq n t1 t2 u hu
      · cases t1 with
        | zero => simp at h1
        | succ t1' =>
            simp only [List.mem_flatMap, List.mem_map] at h1
            obtain ⟨c, hc, u, hu, rfl⟩ := h1
            have hcu := chalSplit_l2_sq_eq n t1' t2 u hu
            have hcabs : c.natAbs * c.natAbs = 1 := by simp at hc; rcases hc with rfl | rfl <;> rfl
            simp only [vecL2Sq, hcabs, hcu]
            omega
      · cases t2 with
        | zero => simp at h2
        | succ t2' =>
            simp only [List.mem_flatMap, List.mem_map] at h2
            obtain ⟨c, hc, u, hu, rfl⟩ := h2
            have hcu := chalSplit_l2_sq_eq n t1 t2' u hu
            have hcabs : c.natAbs * c.natAbs = 4 := by simp at hc; rcases hc with rfl | rfl <;> rfl
            simp only [vecL2Sq, hcabs, hcu]
            omega

/-- Every challenge in `C_{28, 9}` has exact `l_1` norm `46`. -/
theorem chal28_9_l1_eq (v : List Int) (hv : v ∈ chalSplit 70 28 9) : vecL1 v = 46 :=
  chalSplit_l1_eq 70 28 9 v hv

/-- Every challenge in `C_{28, 9}` satisfies `||c||_1 <= 46`. -/
theorem l1_le_46 (v : List Int) (hv : v ∈ chalSplit 70 28 9) : vecL1 v ≤ 46 :=
  Nat.le_of_eq (chal28_9_l1_eq v hv)

/-- Every challenge in `C_{28, 9}` has exact squared `l_2` norm `64`. -/
theorem l2_sq_eq_64 (v : List Int) (hv : v ∈ chalSplit 70 28 9) : vecL2Sq v = 64 :=
  chalSplit_l2_sq_eq 70 28 9 v hv

theorem chalSet28_9_length : chalSet28_9.length = binom 70 28 * binom 42 9 * 2 ^ 37 :=
  chalSplitSet_length 28 9

theorem chalSet28_9_card_ge_2_130 : 2 ^ 130 ≤ chalSet28_9.length := by
  rw [chalSet28_9_length]
  decide +kernel

theorem chalSet28_9_nodup : chalSet28_9.Nodup := chalSplitSet_nodup 28 9

theorem chalR_28_9_inj (u v : List Int) (hu : u ∈ chalSplit 70 28 9)
    (hv : v ∈ chalSplit 70 28 9) (h : chalR u = chalR v) : u = v :=
  chalR_split_inj u v hu hv h

/-- Falsifier: without the coefficient range bound `[-2, 2] ⊂ (-p61/2, p61/2)`, `chalR` is NOT
injective into `K m71` because `p61 ≡ 0 (mod p61)`. -/
theorem unbounded_coeff_collides_in_K_m71 :
    chalR ([(p61 : Int)] ++ List.replicate 69 0) = chalR (List.replicate 70 0) ∧
      ([(p61 : Int)] ++ List.replicate 69 0) ≠ List.replicate 70 0 := by
  constructor
  · apply K.ext
    decide +kernel
  · intro h
    have h0 := congrArg List.head? h
    simp [p61] at h0

end Dsig.BinField
