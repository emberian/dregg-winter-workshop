-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PortChecks
import Dsig.Piop.PointerLinkOneSound
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmHiddenPointerTables` — a pointer link with several hosts: its tables and identities

`Dsig.Piop.PointerLinkVerifier` models `PointerLinkCo::verify_in` for one host. SemVM's exec, arena
and hash links have one host per region with such ports. This module has the tables of a link of `K`
hosts over any committed pointer chunks, and the identities a bound on its
verifier rests on.

* `PLink`: `K` hosts of `P k` ports and `2 ^ m k` lanes, the chunks of their pointer words (any field
  values), the chunk widths, and the entries as tuples of `C` words (the address is one of them for
  an indexed target).
* `aTab`: `access(j) = Σ_k μ_k Σ_x eq(τ_k, x) en_k(x) Π_i chunk_(k,i)(x)(j_i)`; `mle_aTab`: its extension
  at the index point is `Σ_k A_k(r)`, the row sides' access values, for any chunks.
* `Encodes`: the chunks are the one-hot digits of pointers `σ`; `index_defect`: then
  `Σ_j access(j) M(j) - Σ_k R_k` is the lookup defect `PointerLink.rowsDefect`.
* `row_gap`: host `k`'s row sum less its target is `PointerLink.rowGap` of its shares and its mirror sum
  `O_k`; `Ok_eq`, `Ok_rejects`: a chunk that is not one-hot makes `O_k` vanish on few coins, the index
  point counted with them.
-/

namespace PanZk.Zkvm.HiddenPointer

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.Twist.Shared (evalWith prodWith)

/-- A pointer link: hosts, pointer chunks and entries. -/
structure PLink (R : Type) where
  /-- Hosts. -/
  K : Nat
  /-- Port variables, lane variables and ports of a host. -/
  pv : Nat → Nat
  m : Nat → Nat
  P : Nat → Nat
  /-- Words of a record, the address included for an indexed target (`LinkTarget::coords`). -/
  C : Nat
  /-- Chunk widths, low chunk first (`PointerLinkCo::chunk_widths`). -/
  ws : List Nat
  en : Nat → Nat → Nat → R
  port : Nat → Nat → Nat → List Nat
  entry : Nat → List Nat
  /-- `chunk k i x v`: entry `v` of chunk `i` of the pointer word of row `x` of host `k`. -/
  chunk : Nat → Nat → Nat → Nat → R

namespace PLink

section Defs

variable {R : Type} (L : PLink R)

def d : Nat := L.ws.length
/-- The entry variables: the pointer's bits. -/
def w : Nat := L.ws.sum
def sh (i : Nat) : Nat := (L.ws.take i).sum
def wd (i : Nat) : Nat := L.ws.getD i 0
/-- The row variables of host `k`. -/
def n (k : Nat) : Nat := L.pv k + L.m k
/-- The row variables of every host. -/
def rv : List Nat := rowVars L.K L.pv L.m
/-- Coins of the lookup defect: `τ_b`, the coin whose powers are `γ`, the row points, the hosts' weights. -/
def N1 : Nat := 7 + (L.rv.sum + L.K)
/-- Coins drawn at `bind`: those and `d` mirror weights a host. -/
def N0 : Nat := L.N1 + L.K * L.d

/-- The ports fit their variables, and there is a chunk. -/
structure Valid : Prop where
  fit : ∀ k, k < L.K → L.P k ≤ 2 ^ L.pv k
  chunks : 0 < L.d

/-! The coins by name. -/
def τb (z : List R) : List R := ((z.take L.N1).take 7).take 6
/-- The coordinates' weights: the powers of one coin (`PointerLinkCo::bind`, `PointerLink.pows`). -/
def γ [LawfulField R] (z : List R) : List R := pows (((z.take L.N1).take 7).getD 6 zero) L.C
def τs (z : List R) : List R := ((z.take L.N1).drop 7).take L.rv.sum
def μs (z : List R) : List R := ((z.take L.N1).drop 7).drop L.rv.sum
def τ (z : List R) (k : Nat) : List R := hostPt L.rv k (L.τs z)
def α (z : List R) (k : Nat) : List R := ((z.drop L.N1).drop (k * L.d)).take L.d
/-- Chunk `i`'s slice of a point. -/
def sl (r : List R) (i : Nat) : List R := (r.drop (L.sh i)).take (L.wd i)

end Defs

theorem getD_rv {R : Type} (L : PLink R) {k : Nat} (hk : k < L.K) : L.rv.getD k 0 = L.n k := rowVars_getD _ _ _ k hk

section Lengths

variable {R : Type} (L : PLink R) {z : List R}

theorem len_rv : L.rv.length = L.K := by simp [rv, rowVars]

theorem len_γ [LawfulField R] (_ : z.length = L.N0) : (L.γ z).length = L.C := length_pows _ _

theorem len_τb (hz : z.length = L.N0) : (L.τb z).length = 6 := by
  have : L.N1 ≤ z.length := by rw [hz]; unfold N0; omega
  unfold τb N1 at *
  simp only [List.length_take]
  omega

theorem len_μs (hz : z.length = L.N0) : (L.μs z).length = L.K := by
  have : L.N1 ≤ z.length := by rw [hz]; unfold N0; omega
  unfold μs N1 at *
  simp only [List.length_drop, List.length_take]
  omega

theorem len_τs (hz : z.length = L.N0) : (L.τs z).length = L.rv.sum := by
  have : L.N1 ≤ z.length := by rw [hz]; unfold N0; omega
  unfold τs N1 at *
  simp only [List.length_drop, List.length_take]
  omega

theorem len_τ (hz : z.length = L.N0) {k : Nat} (hk : k < L.K) : (L.τ z k).length = L.n k := by
  obtain ⟨c, hc⟩ := offset_split L.rv k (by rw [L.len_rv]; exact hk)
  unfold τ hostPt
  simp only [List.length_drop, List.length_take, L.len_τs hz]
  rw [L.getD_rv hk] at hc ⊢
  omega

theorem sh_wd_le {i : Nat} (hi : i < L.d) : L.sh i + L.wd i ≤ L.w := by
  unfold sh wd w
  rw [← One.take_succ_sum _ _ hi]; exact One.take_sum_le _ _

end Lengths

/-! ## 1. The tables -/

section Tables

variable {R : Type} [LawfulField R] (L : PLink R)

/-- The `en` column of host `k`'s rows. -/
def enR (k x : Nat) : R := portRows (L.pv k) (L.P k) (L.en k) x
/-- Coordinate `c` of host `k`'s rows, compressed. -/
def coR (z : List R) (k c x : Nat) : R :=
  portRows (L.pv k) (L.P k) (fun p u => compress (L.τb z) ((L.port k p u).getD c 0)) x
/-- `V(x) = Σ_c γ_c coord_c(x)`. -/
def vR (z : List R) (k x : Nat) : R := sumTo (fun c => mul ((L.γ z).getD c zero) (L.coR z k c x)) L.C
/-- A chunk at its slice of the index point, and its mirror form. -/
def chE (r : List R) (k i x : Nat) : R := mle (L.chunk k i x) (L.sl r i)
def miE (r : List R) (k i x : Nat) : R := mle (L.chunk k i x) (mirrorPt (L.sl r i))
/-- `Π_i ẽ_i(x)(r_i)`. -/
def prodR (r : List R) (k x : Nat) : R := prodZip ((List.range L.d).map (fun i => L.chunk k i x)) (slices L.ws r)
/-- Host `k`'s weight. -/
def μ (z : List R) (k : Nat) : R := (L.μs z).getD k zero
/-- Host `k`'s access value at the index point `r`. -/
def Ak (z r : List R) (k : Nat) : R :=
  sumTo (fun x => mul (eqTab (L.τ z k) x) (mul (mul (L.μ z k) (L.enR k x)) (L.prodR r k x))) (2 ^ (L.τ z k).length)
/-- Host `k`'s part of `rv`. -/
def Rk (z : List R) (k : Nat) : R :=
  sumTo (fun x => mul (eqTab (L.τ z k) x) (mul (mul (L.μ z k) (L.enR k x)) (L.vR z k x))) (2 ^ (L.τ z k).length)
/-- Host `k`'s batched mirror sum. -/
def Ok (z r : List R) (k : Nat) : R :=
  sumTo (fun x => mul (eqTab (L.τ z k) x) (sumTo (fun i => mul ((L.α z k).getD i zero)
    (sub (mul (L.chE r k i x) (L.miE r k i x)) (mul (realRow (L.pv k) (L.P k) x) (piW (L.sl r i))))) L.d))
    (2 ^ (L.τ z k).length)
/-- The access table. -/
def aTab (z : List R) (j : Nat) : R :=
  sumTo (fun k => sumTo (fun x => mul (eqTab (L.τ z k) x) (mul (mul (L.μ z k) (L.enR k x))
    (One.prodW L.ws (fun i => L.chunk k i x) j))) (2 ^ (L.τ z k).length)) L.K
/-- The compressed entry. -/
def mTab (z : List R) (j : Nat) : R := coord (L.τb z) (L.γ z) (L.entry j)

/-- **The access table's extension at the index point is the sum of the hosts' access values**, for
any chunks. -/
theorem mle_aTab (z r : List R) (hr : r.length = L.w) : mle (L.aTab z) r = sumTo (fun k => L.Ak z r k) L.K := by
  unfold aTab
  rw [mle_sumTo]
  refine sumTo_congr _ (fun k _ => ?_)
  rw [mle_sumTo]
  refine sumTo_congr _ (fun x _ => ?_)
  rw [mle_scale, mle_scale, One.mle_prodW L.ws _ r hr]
  rfl

/-! ## 2. One-hot chunks: the index sum is the lookup -/

/-- The chunks hold the one-hot digits of the pointers `σ`, each below `2 ^ w`, in every port of every
lane. -/
def Encodes (σ : Nat → Nat → Nat → Nat) : Prop :=
  ∀ k p u, k < L.K → p < L.P k → u < 2 ^ L.m k → σ k p u < 2 ^ L.w ∧
    ∀ i, i < L.d → ∀ v, v < 2 ^ L.wd i →
      L.chunk k i (p + 2 ^ L.pv k * u) v = ind (σ k p u / 2 ^ L.sh i % 2 ^ L.wd i) v

theorem ind_mul_split (a j q : Nat) (_hq : 0 < q) :
    mul (ind (a % q) (j % q) : R) (ind (a / q) (j / q)) = ind a j := by
  unfold ind bitVal
  by_cases h : j = a
  · subst h; simp [mul_one]
  · by_cases h1 : j % q = a % q
    · have h2 : ¬ j / q = a / q := fun h2 => h (by
        rw [← Nat.div_add_mod j q, ← Nat.div_add_mod a q, h1, h2])
      simp [h, h2, LawfulCommRing.mul_zero]
    · simp [h, h1, LawfulCommRing.zero_mul]

/-- The product of the one-hot digits of `σ` is the indicator of `σ`. -/
theorem prodW_ind : ∀ (ws : List Nat) (f : Nat → Nat → R) (σ j : Nat), j < 2 ^ ws.sum → σ < 2 ^ ws.sum →
    (∀ i, i < ws.length → ∀ v, v < 2 ^ ws.getD i 0 → f i v = ind (σ / 2 ^ (ws.take i).sum % 2 ^ ws.getD i 0) v) →
    One.prodW ws f j = ind σ j
  | [], f, σ, j, hj, hσ, _ => by
    have h1 : j = 0 := by simpa using hj
    have h2 : σ = 0 := by simpa using hσ
    subst h1; subst h2
    simp [One.prodW, ind, bitVal]
  | w :: ws, f, σ, j, hj, hσ, h => by
    have hp := Nat.two_pow_pos w
    rw [List.sum_cons, Nat.pow_add] at hj hσ
    have h0 := h 0 (by simp) (j % 2 ^ w) (by simpa using Nat.mod_lt _ hp)
    simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, List.getD_cons_zero] at h0
    have ih := prodW_ind ws (fun i => f (i + 1)) (σ / 2 ^ w) (j / 2 ^ w)
      (Nat.div_lt_of_lt_mul hj) (Nat.div_lt_of_lt_mul hσ) (fun i hi v hv => by
        have := h (i + 1) (by simp; omega) v (by simpa using hv)
        simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at this
        rw [this, Nat.div_div_eq_div_mul, ← Nat.pow_add])
    show mul (f 0 (j % 2 ^ w)) (One.prodW ws (fun i => f (i + 1)) (j / 2 ^ w)) = _
    rw [h0, ih]
    exact ind_mul_split σ j (2 ^ w) hp

/-- `σ` in the rows that are ports, entry `0` elsewhere. -/
def σr (σ : Nat → Nat → Nat → Nat) (k p u : Nat) : Nat := if p < L.P k ∧ u < 2 ^ L.m k then σ k p u else 0

theorem vR_eq (hz : ∀ z : List R, z.length = L.N0 → (L.γ z).length = L.C) (z : List R) (hl : z.length = L.N0)
    (k x : Nat) : L.vR z k x = portRows (L.pv k) (L.P k) (fun p u => coord (L.τb z) (L.γ z) (L.port k p u)) x := by
  unfold vR coR portRows
  by_cases h : x % 2 ^ L.pv k < L.P k
  · simp only [ite_eq_left h]
    exact (PortChecks.coord_sum _ _ L.C (hz z hl) _).symm
  · simp only [ite_eq_right h]
    exact sumTo_eq_zero _ (fun _ _ => LawfulCommRing.mul_zero _)

/-- **With one-hot chunks the index sum less the hosts' `rv` parts is the lookup defect.** -/
theorem index_defect (σ : Nat → Nat → Nat → Nat) (hσ : L.Encodes σ) (z : List R)
    (hz : z.length = L.N0) :
    sub (sumTo (fun j => mul (L.aTab z j) (L.mTab z j)) (2 ^ L.w)) (sumTo (fun k => L.Rk z k) L.K)
      = rowsDefect L.K L.pv L.m L.P L.en (L.σr σ) L.port L.entry (L.τb z) (L.γ z) (L.τs z) (L.μs z) := by
  let en' : Nat → Nat → R := fun k x => L.enR k x
  let σ' : Nat → Nat → Nat := fun k x => L.σr σ k (x % 2 ^ L.pv k) (x / 2 ^ L.pv k)
  let V' : Nat → Nat → R := fun k x => coord (L.τb z) (L.γ z) (L.port k (x % 2 ^ L.pv k) (x / 2 ^ L.pv k))
  have hlt : ∀ k x, k < L.K → σ' k x < 2 ^ L.w := fun k x hk => by
    show L.σr σ k _ _ < _
    unfold σr
    split
    · rename_i h; exact (hσ k _ _ hk h.1 h.2).1
    · exact Nat.two_pow_pos _
  have hidx := index_sum_sub_rv L.K L.w (fun k => L.τ z k) en' σ' (L.mTab z) V' (fun k => L.μ z k)
    (fun k x hk _ => hlt k x hk)
  have hA : ∀ j, j < 2 ^ L.w → L.aTab z j = accessAt L.K (fun k => L.τ z k) en' σ' (fun k => L.μ z k) j := by
    intro j hj
    unfold aTab accessAt
    refine sumTo_congr _ (fun k hk => ?_)
    rw [← pl_sumTo_mul_left]
    refine sumTo_congr _ (fun x hx => ?_)
    rw [L.len_τ hz hk] at hx
    have hrow : mul (L.enR k x) (One.prodW L.ws (fun i => L.chunk k i x) j) = mul (en' k x) (ind (σ' k x) j) := by
      show mul (portRows _ _ _ x) _ = mul (portRows _ _ _ x) _
      by_cases h : x % 2 ^ L.pv k < L.P k
      · congr 1
        have hu : x / 2 ^ L.pv k < 2 ^ L.m k := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm]; exact hx
        have hx' : x % 2 ^ L.pv k + 2 ^ L.pv k * (x / 2 ^ L.pv k) = x := Nat.mod_add_div _ _
        obtain ⟨h1, h2⟩ := hσ k _ _ hk h hu
        have hs : σ' k x = σ k (x % 2 ^ L.pv k) (x / 2 ^ L.pv k) := by
          show L.σr σ k _ _ = _
          unfold σr; rw [ite_eq_left ⟨h, hu⟩]
        rw [hs]
        rw [hx'] at h2
        exact prodW_ind L.ws _ _ j hj h1 h2
      · rw [portRows_padding _ _ _ _ (by omega), LawfulCommRing.zero_mul, LawfulCommRing.zero_mul]
    calc mul (eqTab (L.τ z k) x) (mul (mul (L.μ z k) (L.enR k x)) (One.prodW L.ws (fun i => L.chunk k i x) j))
        = mul (mul (eqTab (L.τ z k) x) (L.μ z k)) (mul (L.enR k x) (One.prodW L.ws (fun i => L.chunk k i x) j)) := by
          field_alg
      _ = _ := by rw [hrow]; field_alg
  have hR : ∀ k, k < L.K → L.Rk z k
      = mul (L.μ z k) (sumTo (fun x => mul (mul (eqTab (L.τ z k) x) (en' k x)) (V' k x)) (2 ^ (L.τ z k).length)) := by
    intro k _
    unfold Rk
    rw [← pl_sumTo_mul_left]
    refine sumTo_congr _ (fun x _ => ?_)
    have hrow : mul (L.enR k x) (L.vR z k x) = mul (en' k x) (V' k x) := by
      rw [L.vR_eq (fun z h => L.len_γ h) z hz]
      show mul (portRows _ _ _ x) (portRows _ _ _ x) = mul (portRows _ _ _ x) _
      by_cases h : x % 2 ^ L.pv k < L.P k
      · congr 1
        unfold portRows; rw [ite_eq_left h]
      · rw [portRows_padding _ _ _ _ (by omega), LawfulCommRing.zero_mul, LawfulCommRing.zero_mul]
    calc mul (eqTab (L.τ z k) x) (mul (mul (L.μ z k) (L.enR k x)) (L.vR z k x))
        = mul (mul (eqTab (L.τ z k) x) (L.μ z k)) (mul (L.enR k x) (L.vR z k x)) := by field_alg
      _ = _ := by rw [hrow]; field_alg
  rw [sumTo_congr _ (fun j hj => by rw [hA j hj]), sumTo_congr L.K hR]
  exact hidx

end Tables

/-! ## 3. The row side of one host -/

section Row

variable {R : Type} [LawfulField R] [DecidableEq R] (L : PLink R)

/-- The summand of host `k`'s row sum-check, as terms. -/
def rowT (z r : List R) (lam lam2 : R) (k : Nat) : List (Term R) :=
  One.rowTerms L.d (L.μ z k) lam lam2 (fun i => (L.α z k).getD i zero) (eqTab (L.τ z k)) (L.enR k) (L.vR z k)
    (L.chE r k) (L.miE r k)

/-- Host `k`'s target on its shares (`row_target`). -/
def target (z r : List R) (lam lam2 acc rv : R) (k : Nat) : R :=
  rowTargetModel L.d (fun i => (L.α z k).getD i zero) (fun i => piW (L.sl r i)) lam lam2 acc rv
    (sumTo (eqTab ((L.τ z k).take (L.pv k))) (L.P k))

omit [DecidableEq R] in
theorem rowT_valid (z r : List R) (lam lam2 : R) (k : Nat) : TermsValid (L.rowT z r lam lam2 k) := by
  intro t ht f hf
  simp only [rowT, One.rowTerms, List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | rfl | ⟨i, _, rfl⟩
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at hf
    rcases hf with rfl | rfl | ⟨i, _, rfl⟩ <;> exact Factor.full_valid _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

/-- `PointerLinkCo::row_degree`. -/
def D : Nat := max (L.d + 2) 3

omit [DecidableEq R] in
theorem rowT_deg (z r : List R) (lam lam2 : R) (k : Nat) : ∀ t ∈ L.rowT z r lam lam2 k, ∀ i, termDeg t i ≤ L.D := by
  intro t ht i
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp only [rowT, One.rowTerms, List.mem_cons, List.mem_map, List.mem_range] at ht
  unfold D
  rcases ht with rfl | rfl | ⟨i, _, rfl⟩
  · simp; omega
  · simp; omega
  · simp; omega

/-- The product of the chunk factors at a row. -/
theorem chProd_tab (r : List R) (k x : Nat) : One.chProd (fun f => f.tab x) L.d (L.chE r k) = L.prodR r k x := by
  unfold One.chProd prodR
  have h1 := One.prodWith_foldl (fun f => f.tab x) (fun i => Factor.full (L.chE r k i)) (List.range L.d) one
  rw [one_mul] at h1
  have h2 := One.prodZip_foldl ((List.range L.d).map (fun i => L.chunk k i x)) (slices L.ws r) one
    (by rw [One.slices_length]; simp [d])
  rw [one_mul] at h2
  rw [h1, h2, List.length_map, List.length_range]
  apply One.foldl_congr'
  intro acc i hi
  rw [List.mem_range] at hi
  show mul acc (L.chE r k i x) = _
  congr 1
  unfold chE sl
  rw [One.slices_getD _ _ _ (by simpa [d] using hi)]
  congr 1
  simp [List.getD_eq_getElem?_getD, hi]

/-- **A host's row sum less its target is its row gap.** -/
theorem row_gap (hL : L.Valid) (z r : List R) (hz : z.length = L.N0) (lam lam2 acc rv : R) (k : Nat) (hk : k < L.K) :
    sub (cubeSum (L.rowT z r lam lam2 k) (L.n k)) (L.target z r lam lam2 acc rv k)
      = rowGap (L.Ak z r k) (L.Rk z k) (L.Ok z r k) acc rv [lam, lam2] := by
  have hτ := L.len_τ hz hk
  have hlive : sumTo (fun x => mul (eqTab (L.τ z k) x) (realRow (L.pv k) (L.P k) x)) (2 ^ (L.τ z k).length)
      = sumTo (eqTab ((L.τ z k).take (L.pv k))) (L.P k) := by
    have hpv : ((L.τ z k).take (L.pv k)).length = L.pv k := by simp [hτ, n]
    have := live_weight (L.P k) ((L.τ z k).take (L.pv k)) ((L.τ z k).drop (L.pv k)) (by rw [hpv]; exact hL.fit k hk)
    rw [List.take_append_drop, hpv] at this
    exact this
  unfold cubeSum rowT
  rw [← hτ]
  rw [show Twist.evalTerms (One.rowTerms L.d (L.μ z k) lam lam2 (fun i => (L.α z k).getD i zero) (eqTab (L.τ z k))
      (L.enR k) (L.vR z k) (L.chE r k) (L.miE r k)) = fun x => mul (eqTab (L.τ z k) x)
        (rowSummandModel L.d (L.μ z k) (L.enR k x) (L.vR z k x) (L.prodR r k x) (fun i => (L.α z k).getD i zero)
          (fun i => L.chE r k i x) (fun i => L.miE r k i x) lam lam2) from funext fun x => by
      rw [Shared.evalTerms_eq, One.evalWith_rowTerms, ← L.chProd_tab r k x]; rfl]
  unfold target
  rw [row_identity L.d (L.τ z k) (L.μ z k) (L.enR k) (L.vR z k) (L.prodR r k) (realRow (L.pv k) (L.P k))
    (fun i => (L.α z k).getD i zero) (fun x i => L.chE r k i x) (fun x i => L.miE r k i x) (fun i => piW (L.sl r i))
    lam lam2 acc rv _ hlive]
  show add (add (sub (L.Ak z r k) acc) (mul lam2 (sub (L.Rk z k) rv))) (mul lam (L.Ok z r k))
    = sub (add (add (L.Ak z r k) (mul lam2 (L.Rk z k))) (mul lam (L.Ok z r k))) (add acc (mul lam2 rv))
  field_alg

omit [DecidableEq R] in
/-- The compressed coordinates' extension is the coordinates' extensions combined by `γ`. -/
theorem mle_vR (z ρ : List R) (k : Nat) :
    mle (L.vR z k) ρ = sumTo (fun c => mul ((L.γ z).getD c zero) (mle (L.coR z k c) ρ)) L.C := by
  show mle (fun x => sumTo (fun c => mul ((L.γ z).getD c zero) (L.coR z k c x)) L.C) ρ = _
  rw [mle_sumTo]
  exact sumTo_congr _ (fun c _ => mle_scale _ _ _)

/-- **What the row sum-check ends at**: `eq(τ_k, ρ)` times the summand of the columns' extensions, the coordinates
compressed. -/
theorem rowT_end (z r ρ : List R) (lam lam2 : R) (k : Nat) :
    evalMle (L.rowT z r lam lam2 k) ρ = mul (mle (eqTab (L.τ z k)) ρ)
      (rowSummandModel L.d (L.μ z k) (mle (L.enR k) ρ) (mle (L.vR z k) ρ)
        ((List.range L.d).foldl (fun a i => mul a (mle (L.chE r k i) ρ)) one)
        (fun i => (L.α z k).getD i zero) (fun i => mle (L.chE r k i) ρ) (fun i => mle (L.miE r k i) ρ) lam lam2) := by
  unfold rowT
  rw [Shared.evalMle_eq, One.evalWith_rowTerms]
  have hc : One.chProd (fun f => mle f.tab ρ) L.d (L.chE r k)
      = (List.range L.d).foldl (fun a i => mul a (mle (L.chE r k i) ρ)) one := by
    unfold One.chProd
    have h1 := One.prodWith_foldl (fun f => mle f.tab ρ) (fun i => Factor.full (L.chE r k i)) (List.range L.d) one
    rw [one_mul] at h1
    rw [h1]; rfl
  show mul (mle (eqTab (L.τ z k)) ρ) (rowSummandModel L.d (L.μ z k) (mle (L.enR k) ρ) (mle (L.vR z k) ρ) _ _ _ _ lam lam2) = _
  rw [hc]
  rfl

end Row

/-! ## 4. A chunk that is not one-hot -/

section Mirror

variable {R : Type} [LawfulField R] [DecidableEq R] (L : PLink R)

omit [DecidableEq R] in
/-- Host `k`'s mirror sum is the batched defect of its rows. -/
theorem Ok_eq (z r : List R) (hz : z.length = L.N0) (k : Nat) (hk : k < L.K) :
    L.Ok z r k = linComb zero ((List.range L.d).map fun i =>
      mle (fun x => rowMirror (L.chunk k) L.wd L.sh (L.pv k) (L.P k) i x r) (L.τ z k)) (L.α z k) := by
  have hα : (L.α z k).length = L.d := by
    unfold α
    have : (k + 1) * L.d ≤ L.K * L.d := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [List.length_take, List.length_drop, hz]
    unfold N0; omega
  rw [linComb_range _ L.d _ hα]
  unfold Ok
  rw [sumTo_congr _ (fun x _ => (pl_sumTo_mul_left _ _ _).symm), pl_sumTo_swap]
  refine sumTo_congr _ (fun i _ => ?_)
  rw [← sum_eq_mul_eq_mle, ← pl_sumTo_mul_left]
  refine sumTo_congr _ (fun x _ => ?_)
  show mul _ (mul _ (rowMirror (L.chunk k) L.wd L.sh (L.pv k) (L.P k) i x r)) = _
  exact PointerLink.mul_left_comm' _ _ _

/-- **A chunk that is not one-hot is caught by the coins and the index point.** If chunk `i₀` of port
`p₀` of lane `u₀` of host `k₀` is not one-hot, host `k₀`'s mirror sum vanishes on at most
`(2 w_{i₀} + (pv + m) + d) / |S|` of the coins `z` and the index points `r`, counted together. -/
theorem Ok_rejects (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hL : L.Valid) (k₀ i₀ p₀ u₀ : Nat) (hk : k₀ < L.K)
    (hi : i₀ < L.d) (hp : p₀ < L.P k₀) (hu : u₀ < 2 ^ L.m k₀)
    (hbad : ¬ OneHot (L.chunk k₀ i₀ (p₀ + 2 ^ L.pv k₀ * u₀)) (L.wd i₀)) :
    ((tuples S (L.w + L.N0)).filter fun v => decide (L.Ok (v.drop L.w) (v.take L.w) k₀ = zero)).length * S.length
      ≤ (2 * L.wd i₀ + (L.n k₀ + L.d)) * S.length ^ (L.w + L.N0) := by
  have hp' : p₀ < 2 ^ L.pv k₀ := Nat.lt_of_lt_of_le hp (hL.fit _ hk)
  let x₀ := p₀ + 2 ^ L.pv k₀ * u₀
  have hx : x₀ < 2 ^ L.n k₀ := by
    unfold n; rw [Nat.pow_add]
    calc x₀ < 2 ^ L.pv k₀ + 2 ^ L.pv k₀ * u₀ := by show _ + _ < _; omega
      _ = 2 ^ L.pv k₀ * (u₀ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ L.pv k₀ * 2 ^ L.m k₀ := Nat.mul_le_mul_left _ hu
  have hmod : x₀ % 2 ^ L.pv k₀ < L.P k₀ := by
    show (_ + _) % _ < _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']; exact hp
  have hA := slotDefect_count h2 S hS (L.chunk k₀) L.wd L.sh L.w i₀ x₀ (L.sh_wd_le hi) hbad
  refine count_compose S L.w L.N0 _ _ _ _ hA (fun r hr hAr => ?_)
  have hlr := tuples_length S _ r hr
  have hne : rowMirror (L.chunk k₀) L.wd L.sh (L.pv k₀) (L.P k₀) i₀ x₀ r ≠ zero := by
    rw [rowMirror_port _ _ _ _ _ _ _ _ hmod]
    intro h0; rw [decide_eq_true h0] at hAr; exact absurd hAr (by decide)
  let f : Nat → List R → R := fun i t => mle (fun x => rowMirror (L.chunk k₀) L.wd L.sh (L.pv k₀) (L.P k₀) i x r) t
  -- the coins as: before the row point, the row point, between, the mirror weights, the rest
  obtain ⟨c, hc⟩ := offset_split L.rv k₀ (by rw [L.len_rv]; exact hk)
  rw [L.getD_rv hk] at hc
  let a := 7 + (L.rv.take k₀).sum
  -- the first `N1` coins, then the weights
  have hB1 : ((tuples S L.N1).filter fun z₁ => decide (f i₀ (hostPt L.rv k₀ ((z₁.drop 7).take L.rv.sum)) = zero)).length
      * S.length ≤ L.n k₀ * S.length ^ L.N1 := by
    have h := count_slice S a (L.n k₀) (c + L.K) (L.n k₀) (fun t => decide (f i₀ t = zero))
      (mle_zero_count S hS _ _ ⟨x₀, hx, hne⟩)
    have he : a + (L.n k₀ + (c + L.K)) = L.N1 := by
      unfold N1; show 7 + (L.rv.take k₀).sum + _ = _; omega
    rw [he] at h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    congr 2
    apply List.filter_congr
    intro z hz
    have := tuples_length S _ z hz
    unfold hostPt
    rw [L.getD_rv hk, List.drop_take, List.take_take, List.drop_drop]
    congr 4
    omega
  refine count_compose S L.N1 (L.K * L.d) _ _ _ _ hB1 (fun z₁ hz₁ hBz => ?_)
  have hl₁ := tuples_length S _ z₁ hz₁
  have hne2 : f i₀ (hostPt L.rv k₀ ((z₁.drop 7).take L.rv.sum)) ≠ zero := fun h0 => by
    rw [decide_eq_true h0] at hBz; exact absurd hBz (by decide)
  let vals : List R := (List.range L.d).map fun i => f i (hostPt L.rv k₀ ((z₁.drop 7).take L.rv.sum))
  have hlen : vals.length = L.d := by simp [vals]
  have hlin := lin_zero_count S hS vals ⟨_, List.mem_map.mpr ⟨i₀, List.mem_range.mpr hi, rfl⟩, hne2⟩
  rw [hlen] at hlin
  obtain ⟨e, he⟩ : ∃ e, L.K * L.d = k₀ * L.d + (L.d + e) := by
    have : (k₀ + 1) * L.d ≤ L.K * L.d := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this
    exact ⟨L.K * L.d - k₀ * L.d - L.d, by omega⟩
  have h := count_slice S (k₀ * L.d) L.d e L.d (fun α => decide (linComb zero vals α = zero)) hlin
  rw [← he] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 2
  apply List.filter_congr
  intro z₂ hz₂
  have hl₂ := tuples_length S _ z₂ hz₂
  have hz : (z₁ ++ z₂).length = L.N0 := by rw [List.length_append, hl₁, hl₂]; rfl
  rw [← hlr, List.take_left, List.drop_left, L.Ok_eq _ _ hz k₀ hk]
  have h1 : (z₁ ++ z₂).take L.N1 = z₁ := by rw [← hl₁, List.take_left]
  have h3 : (z₁ ++ z₂).drop L.N1 = z₂ := by rw [← hl₁, List.drop_left]
  unfold τ τs α
  rw [h1, h3]

end Mirror

end PLink

#assert_std_axioms PLink.mle_aTab PLink.prodW_ind PLink.index_defect PLink.row_gap PLink.mle_vR PLink.rowT_end PLink.Ok_eq
  PLink.Ok_rejects

end PanZk.Zkvm.HiddenPointer
