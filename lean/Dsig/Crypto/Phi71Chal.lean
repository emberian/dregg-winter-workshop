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

end Dsig.BinField
