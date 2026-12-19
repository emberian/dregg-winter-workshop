-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkVerifier
import Dsig.Spine.RedGrid
import Dsig.Piop.TwistSharedRed
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.PointerLinkOneTrue` — what each claim of the one-part, one-host pointer link is, on the tables

The true values the verifier of `Dsig.Piop.PointerLinkVerifier` is told about, as functions of the
committed words (`One.Tables`) and the challenges, and the identities that tie them together:

* the row tables of the host (`enRow`, `coRow`, `vRow`: the gathers of `en` and the compressed
  coordinates over the ports, `PointerLinkRows.portRows`) and of the pointer segment (`chunkF`:
  chunk `i` of row `x` as the verifier reads it, `chE`, `miE`: its extension at `r_i` and `1 - r_i`);
* `aTab`: the access table `a(j) = Σ_x eq(τ, x) μ en(x) Π_i e_i(x)(j_i)`, and `mle_aTab`: its
  extension at `r` is the row side's `A(r) = Σ_x eq(τ, x) μ en(x) Π_i ẽ_i(x)(r_i)`, with no one-hot
  hypothesis (`mle_prodW`: the extension of a product over disjoint bit slices is the product of the
  extensions at the slices of the point);
* `mTab`: the compressed entry `M(j) = coord(τ_b, γ, entryTuple j)`, and `mle_mTab`: its extension at
  `r` is what `entry_eval` computes, `eq(r_≥wk, 0) Σ_c γ_c t_c + γ_a idx~(r)`, from the true column
  values `t_c = tcol` (`mle_placed` for the part at entry `0`);
* `col_true`: a column claim of the target batch, `Σ_x eq(column_point_c, x) m(x)` over the part's
  free table `mT` at `r_<wk`, is `tcol` (the column's word of entry `j` is at slot word, entry, high
  bits: `col_index`); `gather_true`: a gather of the host batch is the row column's extension at
  `(π, ρ)` (`PointerLinkRows.mle_portRows`); `ptr_true_ch`, `ptr_true_mi`: a pointer-batch claim at
  `r_i ++ tail_i` (resp. `(1 - r_i) ++ tail_i`) is the chunk's (mirror form's) extension at the row
  point; `mle_mT`, `mle_hF`, `mle_pF`: a batch's free table at its point is the segment's
  extension at the claim's point (`V.ClaimsHold`);
* `twoTerms`, `rowTerms`, `evalWith_rowTerms`: the summands of the index side, the batches and the
  row side as sum-check terms.

These are the identities of the end theorem `pointer_link_sound`, which is not yet in the tree.
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. Products over the bit slices of an index -/

section Slices

variable {R : Type} [LawfulCommRing R]

/-- `Π_i f_i(j_i)`, `j_i` the bits of `j` that chunk `i` (width `ws_i`, low chunk first) covers. -/
def prodW : List Nat → (Nat → Nat → R) → Nat → R
  | [], _, _ => one
  | w :: ws, f, j => mul (f 0 (j % 2 ^ w)) (prodW ws (fun i => f (i + 1)) (j / 2 ^ w))

theorem mle_mul_const_right (v : Nat → R) (c : R) (xs : List R) : mle (fun x => mul (v x) c) xs = mul (mle v xs) c :=
  mle_scale_right c v xs

/-- **The extension of a product over slices** is the product of the extensions at the slices. -/
theorem mle_prodW : ∀ (ws : List Nat) (f : Nat → Nat → R) (r : List R), r.length = ws.sum →
    mle (prodW ws f) r = prodZip ((List.range ws.length).map f) (slices ws r)
  | [], f, r, hr => by
    have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hr)
    subst this; rfl
  | w :: ws, f, r, hr => by
    have hw : (r.take w).length = w := by simp only [List.length_take, hr, List.sum_cons]; omega
    have hr' : (r.drop w).length = ws.sum := by simp only [List.length_drop, hr, List.sum_cons]; omega
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show mle (prodW (w :: ws) f) r = mul (mle (f 0) (r.take w)) (prodZip ((List.range ws.length).map (f ∘ Nat.succ))
      (slices ws (r.drop w)))
    have ih := mle_prodW ws (fun i => f (i + 1)) (r.drop w) hr'
    have hfs : (List.range ws.length).map (fun i => f (i + 1)) = (List.range ws.length).map (f ∘ Nat.succ) := rfl
    rw [← hfs, ← ih]
    conv => lhs; rw [← List.take_append_drop w r]
    rw [mle_append, hw]
    have hin : ∀ hi, mle (fun lo => prodW (w :: ws) f (lo + 2 ^ w * hi)) (r.take w)
        = mul (mle (f 0) (r.take w)) (prodW ws (fun i => f (i + 1)) hi) := fun hi => by
      rw [← mle_mul_const_right]
      apply mle_congr
      intro lo hlo
      rw [hw] at hlo
      show mul (f 0 ((lo + 2 ^ w * hi) % 2 ^ w)) (prodW ws (fun i => f (i + 1)) ((lo + 2 ^ w * hi) / 2 ^ w)) = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [show (fun hi => mle (fun lo => prodW (w :: ws) f (lo + 2 ^ w * hi)) (r.take w))
        = fun hi => mul (mle (f 0) (r.take w)) (prodW ws (fun i => f (i + 1)) hi) from funext hin, mle_scale]

/-- Slice `i` of `slices ws r` is `r[sh_i .. sh_i + w_i]`. -/
theorem slices_getD : ∀ (ws : List Nat) (r : List R) (i : Nat), i < ws.length →
    (slices ws r).getD i [] = (r.drop (ws.take i).sum).take (ws.getD i 0)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | w :: ws, r, 0, _ => by simp [slices]
  | w :: ws, r, i + 1, h => by
    simp only [slices, List.getD_cons_succ, List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
    rw [slices_getD ws (r.drop w) i (by simpa using h), List.drop_drop, Nat.add_comm]

/-- `prodZip` as a left fold over the chunks. -/
theorem prodZip_foldl : ∀ (es : List (Nat → R)) (xs : List (List R)) (acc : R), es.length = xs.length →
    mul acc (prodZip es xs) = ((List.range es.length).foldl
      (fun a i => mul a (mle (es.getD i (fun _ => zero)) (xs.getD i []))) acc)
  | [], [], acc, _ => by simp [prodZip, mul_one]
  | e :: es, x :: xs, acc, h => by
    simp only [List.length_cons] at h ⊢
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    show mul acc (mul (mle e x) (prodZip es xs)) = _
    rw [← mul_assoc, prodZip_foldl es xs _ (by omega)]
    rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

end Slices


/-! ## 2. Extensions with a block of variables spliced in or fixed -/

section Mle

variable {R : Type} [LawfulCommRing R]

/-- **A block spliced in.** The extension at `pt` of the table that evaluates `v`'s extension over
the block `mid` placed after the first `a` variables is `v`'s extension at
`pt_<a ++ mid ++ pt_≥a`. -/
theorem mle_splice (v : Nat → R) (a : Nat) (mid pt : List R) (ha : a ≤ pt.length) :
    mle (fun x => mle (fun m => v (x % 2 ^ a + 2 ^ a * m + 2 ^ (a + mid.length) * (x / 2 ^ a))) mid) pt
      = mle v (pt.take a ++ mid ++ pt.drop a) := by
  have hp1 : (pt.take a).length = a := by simp; omega
  conv => lhs; rw [← List.take_append_drop a pt]
  rw [mle_append (pt.take a) (pt.drop a), mle_append (pt.take a ++ mid) (pt.drop a),
    List.length_append, hp1]
  congr 1
  funext hi
  rw [mle_append (pt.take a) mid, hp1, mle_swap]
  apply mle_congr
  intro m _
  apply mle_congr
  intro lo hlo
  rw [hp1] at hlo
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
    Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- The field elements of `a`'s low `k` bits are a Boolean point whose index is `a mod 2^k`. -/
theorem bitsPt_eq (a k : Nat) : (bitsPt a k : List R) = ((List.range k).map (fun i => a.testBit i)).map bitVal := by
  simp [bitsPt, List.map_map]

theorem bitIndex_range : ∀ (a k : Nat), bitIndex ((List.range k).map (fun i => a.testBit i)) = a % 2 ^ k
  | a, 0 => by simp [bitIndex, Nat.mod_one]
  | a, k + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [bitIndex]
    have ih := bitIndex_range (a / 2) k
    have e : (List.map ((fun i => a.testBit i) ∘ Nat.succ) (List.range k)) = (List.range k).map (fun i => (a / 2).testBit i) := by
      apply List.map_congr_left; intro i _; simp [Nat.testBit_succ]
    rw [e, ih, Nat.pow_succ', Nat.mod_mul, Nat.testBit_zero]
    have h2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : a % 2 = 1
    · simp [h]
    · have h0 : a % 2 = 0 := by omega
      simp [h0]

theorem length_bitsPt (a k : Nat) : (bitsPt a k : List R).length = k := by simp [bitsPt]

/-- **A Boolean block at the end.** -/
theorem mle_bitsPt_right (v : Nat → R) (xs : List R) (a k : Nat) (ha : a < 2 ^ k) :
    mle v (xs ++ bitsPt a k) = mle (fun lo => v (lo + 2 ^ xs.length * a)) xs := by
  rw [mle_append, bitsPt_eq, mle_bits, bitIndex_range, Nat.mod_eq_of_lt ha]

/-- **A Boolean block in the middle.** -/
theorem mle_bitsPt_mid (v : Nat → R) (xs ys : List R) (a k : Nat) (ha : a < 2 ^ k) :
    mle v (xs ++ bitsPt a k ++ ys) = mle (fun y => mle (fun lo => v (lo + 2 ^ xs.length * (a + 2 ^ k * y))) xs) ys := by
  rw [mle_append, List.length_append, length_bitsPt]
  congr 1
  funext y
  rw [mle_bitsPt_right _ _ _ _ ha]
  apply mle_congr
  intro lo _
  congr 1
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]

/-- **The sum of a fold against `eq`** is the extension at the concatenated point. -/
theorem sum_eq_fold (v : Nat → R) (pt ys : List R) :
    sumTo (fun x => mul (eqTab pt x) (mle (fun h => v (x + 2 ^ pt.length * h)) ys)) (2 ^ pt.length)
      = mle v (pt ++ ys) := by
  rw [sum_eq_mul_eq_mle, mle_append, mle_swap]

end Mle

section Lin

variable {R : Type} [LawfulIntegralDomain R]

/-- `linComb` as a sum over the values, the scalars at least as many. -/
theorem linComb_eq_sumTo : ∀ (xs gs : List R) (a : R), xs.length ≤ gs.length →
    linComb a xs gs = add a (sumTo (fun c => mul (gs.getD c zero) (xs.getD c zero)) xs.length)
  | [], _, a, _ => by simp [linComb, sumTo, add_zero]
  | x :: xs, [], a, h => by simp at h
  | x :: xs, g :: gs, a, h => by
    show linComb (add a (mul g x)) xs gs = _
    rw [linComb_eq_sumTo xs gs _ (by simpa using h), List.length_cons, sumTo_succ_left']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [add_assoc]

/-- The extension of a combination of tables is the combination of their extensions. -/
theorem mle_linComb (fs : List (Nat → R)) (gs : List R) (pt : List R) (h : fs.length ≤ gs.length) :
    mle (fun x => linComb zero (fs.map (fun f => f x)) gs) pt = linComb zero (fs.map (fun f => mle f pt)) gs := by
  have e : (fun x => linComb zero (fs.map (fun f => f x)) gs)
      = fun x => sumTo (fun c => mul (gs.getD c zero) ((fs.map (fun f => f x)).getD c zero)) fs.length := by
    funext x
    rw [linComb_eq_sumTo _ _ _ (by simpa using h), zero_add, List.length_map]
  rw [e, linComb_eq_sumTo _ _ _ (by simpa using h), zero_add, List.length_map, mle_sumTo]
  refine sumTo_congr _ (fun c hc => ?_)
  rw [mle_scale]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some,
    Option.getD_some]

end Lin


/-! ## 3. Terms -/

section Terms

variable {R : Type} [LawfulIntegralDomain R]

open Dsig.Piop.Twist.Shared (prodWith evalWith evalWith_range)

private instance instAssocMul' : Std.Associative (α := R) mul := ⟨mul_assoc⟩
private instance instCommMul' : Std.Commutative (α := R) mul := ⟨mul_comm⟩
private instance instAssocAdd' : Std.Associative (α := R) add := ⟨add_assoc⟩
private instance instCommAdd' : Std.Commutative (α := R) add := ⟨add_comm⟩

/-- The summand `A(y) B(y)`: one term of two full factors (the index side and every claim batch). -/
def twoTerms (A B : Nat → R) : List (Term R) := [(one, [Factor.full A, Factor.full B])]

theorem evalWith_two (φ : Factor R → R) (A B : Nat → R) :
    evalWith φ (twoTerms A B) = mul (φ (Factor.full A)) (φ (Factor.full B)) := by
  show add (mul one (mul _ (mul _ one))) zero = _
  rw [add_zero, one_mul, mul_one]

theorem twoTerms_valid (A B : Nat → R) : TermsValid (twoTerms A B) := by
  intro t ht f hf
  simp only [twoTerms, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem twoTerms_deg (A B : Nat → R) : ∀ t, t ∈ twoTerms A B → ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [twoTerms, List.mem_singleton] at ht
  subst ht
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- The row summand as terms: `μ eq en Π_i ch_i`, `μ λ2 eq en V`, and per chunk `λ α_i eq ch_i mi_i`. -/
def rowTerms (d : Nat) (μ lam lam2 : R) (α : Nat → R) (eqT en V : Nat → R) (ch mi : Nat → Nat → R) : List (Term R) :=
  (μ, Factor.full eqT :: Factor.full en :: (List.range d).map (fun i => Factor.full (ch i)))
    :: (mul μ lam2, [Factor.full eqT, Factor.full en, Factor.full V])
    :: (List.range d).map (fun i => (mul lam (α i), [Factor.full eqT, Factor.full (ch i), Factor.full (mi i)]))

/-- The product of the chunk factors under a valuation. -/
def chProd (φ : Factor R → R) (d : Nat) (ch : Nat → Nat → R) : R :=
  prodWith φ ((List.range d).map (fun i => Factor.full (ch i)))

theorem evalWith_rowTerms (φ : Factor R → R) (d : Nat) (μ lam lam2 : R) (α : Nat → R) (eqT en V : Nat → R)
    (ch mi : Nat → Nat → R) :
    evalWith φ (rowTerms d μ lam lam2 α eqT en V ch mi)
      = mul (φ (Factor.full eqT)) (rowSummandModel d μ (φ (Factor.full en)) (φ (Factor.full V)) (chProd φ d ch) α
          (fun i => φ (Factor.full (ch i))) (fun i => φ (Factor.full (mi i))) lam lam2) := by
  show add (mul μ (mul _ (mul _ (chProd φ d ch)))) (add (mul (mul μ lam2) (mul _ (mul _ (mul _ one))))
    (evalWith φ ((List.range d).map _))) = _
  rw [evalWith_range]
  unfold rowSummandModel
  simp only [prodWith, mul_one]
  have hs : sumTo (fun p => mul (mul lam (α p)) (mul (φ (Factor.full eqT)) (mul (φ (Factor.full (ch p)))
      (φ (Factor.full (mi p)))))) d
      = mul (φ (Factor.full eqT)) (mul lam (sumTo (fun i => mul (mul (α i) (φ (Factor.full (ch i)))) (φ (Factor.full (mi i)))) d)) := by
    rw [← sumTo_mul_left, ← sumTo_mul_left]
    exact sumTo_congr d (fun i _ => by ac_rfl)
  rw [hs, left_distrib, left_distrib, left_distrib]
  rw [← add_assoc]
  congr 1
  congr 1 <;> ac_rfl

end Terms

/-! ## 4. The tables -/

section Tables

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables)

/-- The `en` column of the host's rows: bit 0 of each port's `en` word, zero on a row of no port. -/
def enRow (x : Nat) : R := portRows L.pv L.P (fun p u => bitVal ((hostWord L T u (L.enW p)).testBit 0)) x
/-- Coordinate `c` of the host's rows, compressed by `τ_b`. -/
def coRow (τb : List R) (c x : Nat) : R :=
  portRows L.pv L.P (fun p u => compress τb (hostWord L T u (L.colW p (1 + c)))) x
/-- `V(x) = Σ_c γ_c coord_c(x)`. -/
def vRow (τb γ : List R) (x : Nat) : R := linComb zero ((List.range L.K).map (fun c => coRow L T τb c x)) γ
/-- Chunk `i` of row `x` as the verifier reads it: bits `v + 2^w_i ⌊off_i / 2^w_i⌋` of the row's pointer word. -/
def chunkF (i x v : Nat) : R := bits T.pW (v + 2 ^ L.wd i * (L.off i / 2 ^ L.wd i) + 64 * x)
/-- Chunk `i`'s slice of a point. -/
def sl (r : List R) (i : Nat) : List R := (r.drop (L.sh i)).take (L.wd i)
def chE (r : List R) (i x : Nat) : R := mle (chunkF L T i x) (sl L r i)
def miE (r : List R) (i x : Nat) : R := mle (chunkF L T i x) (mirrorPt (sl L r i))
/-- `Π_i ẽ_i(x)(r_i)`. -/
def prodRow (r : List R) (x : Nat) : R := prodZip ((List.range L.d).map (fun i => chunkF L T i x)) (slices L.ws r)
/-- The row side's access value `A(r)`. -/
def Aof (τ : List R) (μ : R) (r : List R) : R :=
  sumTo (fun x => mul (eqTab τ x) (mul (mul μ (enRow L T x)) (prodRow L T r x))) (2 ^ L.n)
/-- The true `rv`. -/
def Rof (τb γ τ : List R) (μ : R) : R :=
  sumTo (fun x => mul (eqTab τ x) (mul (mul μ (enRow L T x)) (vRow L T τb γ x))) (2 ^ L.n)
/-- The batched mirror defect: a port's chunk against `π`, a row of no port's against zero. -/
def Oof (τ α r : List R) : R :=
  sumTo (fun x => mul (eqTab τ x) (sumTo (fun i => mul (α.getD i zero)
    (sub (mul (chE L T r i x) (miE L T r i x)) (mul (realRow L.pv L.P x) (piW (sl L r i))))) L.d)) (2 ^ L.n)
/-- The access table `a(j)`. -/
def aTab (τ : List R) (μ : R) (j : Nat) : R :=
  sumTo (fun x => mul (eqTab τ x) (mul (mul μ (enRow L T x)) (prodW L.ws (fun i => chunkF L T i x) j))) (2 ^ L.n)
/-- The compressed entry `M(j)`. -/
def mTab (τb γ : List R) (j : Nat) : R := coord τb γ (entryTuple L T j)

/-- **The access table's extension is the row side's access value**, for any chunks. -/
theorem mle_aTab (τ : List R) (μ : R) (r : List R) (hr : r.length = L.w) :
    mle (aTab L T τ μ) r = Aof L T τ μ r := by
  unfold aTab Aof
  rw [mle_sumTo]
  refine sumTo_congr _ (fun x _ => ?_)
  rw [mle_scale, mle_scale, mle_prodW L.ws _ r hr]
  rfl

end Tables


/-! ## 5. The claims' true values -/

section Truth

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables)

open Dsig.Spine.IntMulSound (sumTo_split sumTo_comm sumTo_mul_right')

private instance instAssocMul'' : Std.Associative (α := R) mul := ⟨mul_assoc⟩
private instance instCommMul'' : Std.Commutative (α := R) mul := ⟨mul_comm⟩

/-- **A table folded on its high variables** is the extension at the concatenated point. -/
theorem mle_fold_high (v : Nat → R) (xs ys : List R) :
    mle (fun x => mle (fun h => v (x + 2 ^ xs.length * h)) ys) xs = mle v (xs ++ ys) := by
  rw [mle_append, mle_swap]

theorem bits_word (W : Nat → Nat) (b q : Nat) (hb : b < 64) :
    (bits W (b + 64 * q) : R) = wordBits (W q) b := by
  unfold bits wordBits
  rw [show (b + 64 * q) / 64 = q by omega, show (b + 64 * q) % 64 = b by omega]

/-- The extension of a word's bit table at the six bit variables is its compression. -/
theorem mle_bits_word (W : Nat → Nat) (τb : List R) (hτ : τb.length = 6) (q : Nat) :
    mle (fun b => (bits W (b + 64 * q) : R)) τb = compress τb (W q) := by
  unfold compress
  apply mle_congr
  intro b hb
  rw [hτ] at hb
  exact bits_word W b q (by simpa using hb)

/-! ### The part -/

/-- The part's free table at the entry point `r_<wk`: the segment's extension with the entry block
bound, as a function of the other variables `x = slot | high`. -/
def mT (r : List R) (x : Nat) : R :=
  mle (fun mid => bits T.tW (x % 2 ^ L.sv + 2 ^ L.sv * mid + 2 ^ (L.sv + L.wk) * (x / 2 ^ L.sv))) (r.take L.wk)

/-- `TargetPart::column_point` without its entry block. -/
def colPtOf (τb : List R) (c : Nat) : List R :=
  τb ++ bitsPt (L.base c % 2 ^ L.sv / 64) (L.sv - 6) ++ bitsPt (L.base c / 2 ^ (L.sv + L.wk)) (L.tv - L.sv - L.wk)

/-- Column `c` of the part, compressed, at the entry point. -/
def tcol (τb r : List R) (c : Nat) : R :=
  mle (fun j => compress τb (T.tW ((L.base c + j * 2 ^ L.sv) / 64))) (r.take L.wk)

theorem mle_mT (r x : List R) (hr : L.wk ≤ r.length) (hx : L.sv ≤ x.length) :
    mle (mT L T r) x = mle (bits T.tW) (x.take L.sv ++ r.take L.wk ++ x.drop L.sv) := by
  have hk : (r.take L.wk).length = L.wk := by simp; omega
  unfold mT
  rw [← mle_splice _ L.sv _ x hx, hk]

/-- Where column `c`'s word of entry `j` sits: the slot word, the entry, the high bits. -/
theorem col_index (hv : L.Valid) (c : Nat) (hc : c < L.C) (j : Nat) :
    64 * (L.base c % 2 ^ L.sv / 64) + 2 ^ L.sv * j + 2 ^ (L.sv + L.wk) * (L.base c / 2 ^ (L.sv + L.wk))
      = 64 * ((L.base c + j * 2 ^ L.sv) / 64) := by
  have h6 := hv.sv6
  have hsv : 2 ^ L.sv = 64 * 2 ^ (L.sv - 6) := by
    rw [show (64 : Nat) = 2 ^ 6 by rfl, ← Nat.pow_add, show 6 + (L.sv - 6) = L.sv by omega]
  have hsw : 2 ^ (L.sv + L.wk) = 2 ^ L.sv * 2 ^ L.wk := Nat.pow_add _ _ _
  generalize hB : L.base c = B at *
  have h64 : B % 64 = 0 := hB ▸ hv.col64 c hc
  have hE : B / 2 ^ L.sv % 2 ^ L.wk = 0 := hB ▸ hv.colEntry c hc
  generalize hP : 2 ^ (L.sv - 6) = P at *
  generalize hS : 2 ^ L.sv = S at *
  generalize hQ : 2 ^ L.wk = Q at *
  have hPpos : 0 < P := hP ▸ Nat.two_pow_pos _
  have hQpos : 0 < Q := hQ ▸ Nat.two_pow_pos _
  subst hsv
  rw [hsw]
  have hm : B % (64 * P) % 64 = 0 := by rw [Nat.mod_mul_right_mod]; exact h64
  have hd : B / (64 * P) = Q * (B / (64 * P * Q)) := by
    rw [← Nat.div_div_eq_div_mul B (64 * P) Q]
    have := Nat.div_add_mod (B / (64 * P)) Q
    omega
  have hB2 : B = B % (64 * P) + 64 * P * (B / (64 * P)) := (Nat.mod_add_div B (64 * P)).symm
  generalize B % (64 * P) = M at *
  generalize B / (64 * P * Q) = H at *
  rw [hd] at hB2
  subst hB2
  have e1 : 64 * P * j = 64 * (P * j) := by rw [Nat.mul_assoc]
  have e2 : 64 * P * Q * H = 64 * (P * Q * H) := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have e3 : 64 * P * (Q * H) = 64 * (P * Q * H) := by rw [Nat.mul_assoc, Nat.mul_assoc]
  have e4 : j * (64 * P) = 64 * (P * j) := by rw [Nat.mul_comm, Nat.mul_assoc]
  rw [e1, e2, e3, e4]
  omega

/-- **A column's claim is the compressed column at the entry point.** -/
theorem col_true (hv : L.Valid) (τb r : List R) (hτ : τb.length = 6) (hr : L.wk ≤ r.length) (c : Nat) (hc : c < L.C) :
    sumTo (fun x => mul (eqTab (colPtOf L τb c) x) (mT L T r x)) (2 ^ L.ft) = tcol L T τb r c := by
  have h6 := hv.sv6
  have hf := hv.fits
  have hwis : L.base c % 2 ^ L.sv / 64 < 2 ^ (L.sv - 6) := by
    have h1 := hv.colSlot c hc
    have hsv : 2 ^ L.sv = 64 * 2 ^ (L.sv - 6) := by
      rw [show (64 : Nat) = 2 ^ 6 by rfl, ← Nat.pow_add, show 6 + (L.sv - 6) = L.sv by omega]
    rw [hsv] at h1 ⊢
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm (2 ^ (L.sv - 6)) 64]
    omega
  have hhi : L.base c / 2 ^ (L.sv + L.wk) < 2 ^ (L.tv - L.sv - L.wk) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show L.tv - L.sv - L.wk + (L.sv + L.wk) = L.tv by omega]
    exact hv.colTop c hc
  have h1 : (τb ++ (bitsPt (L.base c % 2 ^ L.sv / 64) (L.sv - 6) : List R)).length = L.sv := by
    rw [List.length_append, hτ, length_bitsPt]; omega
  have hlen : (colPtOf L τb c).length = L.ft := by
    unfold colPtOf Shape.ft; rw [List.length_append, h1, length_bitsPt]; omega
  rw [← hlen, sum_eq_mul_eq_mle, mle_mT L T r _ hr (by rw [hlen]; unfold Shape.ft; omega)]
  unfold colPtOf
  rw [List.take_left' h1, List.drop_left' h1, mle_bitsPt_right _ _ _ _ hhi, mle_append, h1]
  unfold tcol
  apply mle_congr
  intro j _
  rw [mle_bitsPt_right _ _ _ _ hwis, hτ, ← mle_bits_word T.tW τb hτ]
  apply mle_congr
  intro b _
  congr 1
  rw [List.length_append, List.length_take, h1, show min L.wk r.length = L.wk by omega]
  have := col_index L hv c hc j
  rw [show (2 : Nat) ^ 6 = 64 by rfl]
  omega

/-! ### The compressed entry -/

theorem mTab_eq (τb γ : List R) (hγ : γ.length = L.K) (j : Nat) :
    mTab L T τb γ j = add (sumTo (fun c => mul (γ.getD c zero)
        (placed L.wk 0 (fun j => compress τb (T.tW ((L.base c + j * 2 ^ L.sv) / 64))) j)) L.C)
      (mul (γ.getD L.C zero) (compress τb j)) := by
  unfold mTab coord entryTuple
  have hl : ((if j < 2 ^ L.wk then L.cols.map (fun b => T.tW ((b + j * 2 ^ L.sv) / 64))
      else List.replicate L.C 0).map (compress τb)).length = L.C := by
    split <;> simp [Shape.C]
  rw [List.map_append, List.map_singleton, linComb_snoc _ _ _ _ (by rw [hl, hγ]; rfl), hl,
    linComb_eq_sumTo _ _ _ (by rw [hl, hγ]; unfold Shape.K; omega), hl, zero_add]
  congr 1
  refine sumTo_congr _ (fun c hc => ?_)
  congr 1
  unfold placed
  by_cases hj : j < 2 ^ L.wk
  · rw [ite_eq_left hj, ite_eq_left (by omega), Nat.sub_zero]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa [Shape.C] using hc)]
    simp [Shape.base, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c < L.cols.length from hc)]
    rfl
  · rw [ite_eq_right hj, ite_eq_right (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_replicate]
    rw [ite_eq_left (by simpa [Shape.C] using hc)]
    simp [compress_zero]

/-- **The compressed entry's extension** is what `entry_eval` computes from the true column values. -/
theorem mle_mTab (hv : L.Valid) (τb γ r : List R) (hγ : γ.length = L.K) (hr : r.length = L.w) :
    mle (mTab L T τb γ) r = add (mul (mle (ind 0) (r.drop L.wk)) (sumTo (fun c => mul (γ.getD c zero) (tcol L T τb r c)) L.C))
      (mul (γ.getD L.C zero) (mle (compress τb) r)) := by
  have hwk : L.wk ≤ r.length := by rw [hr, hv.wsum]; omega
  have hk : (r.take L.wk).length = L.wk := by simp; omega
  rw [show mTab L T τb γ = fun j => _ from funext (mTab_eq L T τb γ hγ), mle_add, mle_sumTo, mle_scale]
  congr 1
  rw [← sumTo_mul_left]
  refine sumTo_congr _ (fun c _ => ?_)
  rw [mle_scale]
  conv => lhs; rw [← List.take_append_drop L.wk r]
  rw [mle_placed _ _ _ _ _ hk (Nat.dvd_zero _), Nat.zero_div]
  unfold tcol
  ac_rfl

/-! ### The host's gathers -/

/-- `Gather` of row column `col` as a table over a lane's bits and words (`V.gatherTab`). -/
def gT (τb π : List R) (col x : Nat) : R :=
  mul (if col = 0 then (if x % 64 = 0 then one else zero) else eqTab τb (x % 64))
    (sumTo (fun p => if x / 64 = L.colW p col then eqTab π p else zero) L.P)

/-- The host's free table at the lane point `ρ`. -/
def hF (ρ : List R) (x : Nat) : R := mle (fun lane => bits T.hW (x + 2 ^ L.st * lane)) ρ

/-- Row column `col`: `en`, then the coordinates. -/
def rowTab (τb : List R) (col x : Nat) : R := if col = 0 then enRow L T x else coRow L T τb (col - 1) x

theorem mle_hF (ρ xh : List R) (hx : xh.length = L.st) : mle (hF L T ρ) xh = mle (bits T.hW) (xh ++ ρ) := by
  unfold hF; rw [← hx]; exact mle_fold_high _ _ _

/-- **A gather's claim is the row column at the row point.** -/
theorem gather_true (hv : L.Valid) (τb π ρ : List R) (hτ : τb.length = 6) (hπ : π.length = L.pv)
    (col : Nat) (hcol : col < 1 + L.K) :
    sumTo (fun x => mul (gT L τb π col x) (hF L T ρ x)) (2 ^ L.st) = mle (rowTab L T τb col) (π ++ ρ) := by
  have hst : 2 ^ L.st = 64 * L.lw := by
    unfold Shape.lw; rw [show (64 : Nat) = 2 ^ 6 by rfl, ← Nat.pow_add, show 6 + (L.st - 6) = L.st by have := hv.st6; omega]
  let low : Nat → R := fun b => if col = 0 then (if b = 0 then one else zero) else eqTab τb b
  let f : Nat → Nat → R := fun p lane =>
    if col = 0 then bitVal ((hostWord L T lane (L.enW p)).testBit 0) else compress τb (hostWord L T lane (L.colW p col))
  have hrow : rowTab L T τb col = portRows π.length L.P f := by
    funext x
    unfold rowTab enRow coRow
    rw [hπ]
    unfold portRows
    by_cases h0 : col = 0
    · simp only [h0, ite_true, f]
    · simp only [h0, ite_false, f]
      split <;> simp [show 1 + (col - 1) = col by omega]
  rw [hrow, mle_portRows _ _ _ _ (by rw [hπ]; exact hv.pvP)]
  -- one port's term
  have hport : ∀ p, p < L.P →
      sumTo (fun b => mul (low b) (hF L T ρ (b + 64 * L.colW p col))) 64 = mle (f p) ρ := by
    intro p hp
    unfold hF
    rw [sumTo_congr 64 (fun b _ => (mle_scale (low b) (fun lane => bits T.hW (b + 64 * L.colW p col + 2 ^ L.st * lane)) ρ).symm),
      ← mle_sumTo (fun b lane => mul (low b) (bits T.hW (b + 64 * L.colW p col + 2 ^ L.st * lane))) ρ 64]
    apply mle_congr
    intro lane _
    have hb : ∀ b, b < 64 → (bits T.hW (b + 64 * L.colW p col + 2 ^ L.st * lane) : R)
        = wordBits (hostWord L T lane (L.colW p col)) b := fun b hb => by
      rw [hst, show b + 64 * L.colW p col + 64 * L.lw * lane = b + 64 * (L.colW p col + L.lw * lane) by
        rw [Nat.mul_add, Nat.mul_assoc]; omega, bits_word _ _ _ hb]; rfl
    rw [sumTo_congr 64 (fun b hb' => by rw [hb b hb'])]
    by_cases h0 : col = 0
    · simp only [f, low, h0, ite_true]
      rw [sumTo_single (k := 0) 64 (by decide) (fun i _ hi => by rw [ite_eq_right hi, zero_mul]), ite_eq_left rfl, one_mul]
      rfl
    · simp only [f, low, h0, ite_false]
      unfold compress
      rw [← sum_eq_mul_eq_mle, hτ]
  rw [hst, sumTo_split]
  -- pull the ports out
  have hx : ∀ q b, b < 64 → mul (gT L τb π col (b + 64 * q)) (hF L T ρ (b + 64 * q))
      = sumTo (fun p => if q = L.colW p col then mul (eqTab π p) (mul (low b) (hF L T ρ (b + 64 * q))) else zero) L.P := by
    intro q b hb
    unfold gT
    rw [show (b + 64 * q) % 64 = b by omega, show (b + 64 * q) / 64 = q by omega, ← sumTo_mul_left,
      sumTo_mul_right']
    refine sumTo_congr _ (fun p _ => ?_)
    by_cases hq : q = L.colW p col
    · rw [ite_eq_left hq, ite_eq_left hq]
      simp only [low]; ac_rfl
    · rw [ite_eq_right hq, ite_eq_right hq, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul]
  rw [sumTo_congr L.lw (fun q _ => sumTo_congr 64 (fun b hb => hx q b hb))]
  rw [sumTo_congr L.lw (fun q _ => sumTo_comm _ 64 L.P), sumTo_comm _ L.lw L.P]
  refine sumTo_congr _ (fun p hp => ?_)
  have hw : L.colW p col < L.lw := hv.words p col hp (by omega)
  rw [sumTo_single (k := L.colW p col) L.lw hw (fun q _ hq => sumTo_eq_zero _ (fun b _ => ite_eq_right hq))]
  rw [sumTo_congr 64 (fun b _ => ite_eq_left rfl), sumTo_mul_left, hport p hp]

/-! ### The pointer segment -/

theorem take_sum_le (l : List Nat) (n : Nat) : (l.take n).sum ≤ l.sum := by
  conv => rhs; rw [← List.take_append_drop n l]
  rw [List.sum_append]; omega

theorem take_succ_sum (l : List Nat) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l.getD i 0 := by
  rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

theorem sh_wd_le (i : Nat) (hi : i < L.d) : L.sh i + L.wd i ≤ L.w := by
  unfold Shape.sh Shape.wd Shape.w
  rw [← take_succ_sum _ _ hi]; exact take_sum_le _ _

theorem off_wd_le (hv : L.Valid) (i : Nat) (hi : i < L.d) : L.off i + 2 ^ L.wd i ≤ 64 := by
  have h := hv.chunks64
  unfold Shape.off Shape.wd
  have hi' : i < (L.ws.map (2 ^ ·)).length := by simpa [Shape.d] using hi
  have e := take_succ_sum (L.ws.map (2 ^ ·)) i hi'
  have e2 : (L.ws.map (2 ^ ·)).getD i 0 = 2 ^ L.ws.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < L.ws.length from hi)]
  rw [List.map_take, ← e2, ← e]
  exact Nat.le_trans (take_sum_le _ _) h

theorem tail_bound (hv : L.Valid) (i : Nat) (hi : i < L.d) : L.off i / 2 ^ L.wd i < 2 ^ (6 - L.wd i) := by
  have h1 := off_wd_le L hv i hi
  have h6 := hv.wd6 i hi
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 6 - L.wd i + L.wd i = 6 by omega]
  have : 0 < 2 ^ L.wd i := Nat.two_pow_pos _
  show L.off i < 64
  omega

theorem sl_length (r : List R) (hr : r.length = L.w) (i : Nat) (hi : i < L.d) : (sl L r i).length = L.wd i := by
  have := sh_wd_le L i hi
  simp [sl]; omega

/-- The pointer segment's free table at the row point. -/
def pF (rp : List R) (x : Nat) : R := mle (fun row => bits T.pW (x + 64 * row)) rp

theorem mle_pF (rp xp : List R) (hx : xp.length = 6) : mle (pF T rp) xp = mle (bits T.pW) (xp ++ rp) := by
  unfold pF
  have := mle_fold_high (bits T.pW : Nat → R) xp rp
  rw [hx] at this
  exact this

theorem ptr_true_gen (hv : L.Valid) (i : Nat) (hi : i < L.d) (rp s : List R)
    (hs : s.length = L.wd i) :
    sumTo (fun x => mul (eqTab (s ++ V.tail L i) x) (pF T rp x)) 64
      = mle (fun row => mle (chunkF L T i row) s) rp := by
  have h6 := hv.wd6 i hi
  have hlen : (s ++ (V.tail L i : List R)).length = 6 := by
    unfold V.tail; rw [List.length_append, hs, length_bitsPt]; omega
  rw [show (64 : Nat) = 2 ^ (s ++ (V.tail L i : List R)).length by rw [hlen], sum_eq_mul_eq_mle,
    mle_pF T rp _ hlen, mle_append, hlen]
  apply mle_congr
  intro row _
  unfold V.tail
  rw [mle_bitsPt_right _ _ _ _ (tail_bound L hv i hi), hs]
  apply mle_congr
  intro v _
  unfold chunkF
  congr 1

/-- **A chunk's claim is its extension at the row point.** -/
theorem ptr_true_ch (hv : L.Valid) (r : List R) (hr : r.length = L.w) (i : Nat) (hi : i < L.d) (rp : List R) :
    sumTo (fun x => mul (eqTab (sl L r i ++ V.tail L i) x) (pF T rp x)) 64 = mle (fun row => chE L T r i row) rp :=
  ptr_true_gen L T hv i hi rp _ (sl_length L r hr i hi)

/-- **A mirror form's claim.** -/
theorem ptr_true_mi (hv : L.Valid) (r : List R) (hr : r.length = L.w) (i : Nat) (hi : i < L.d) (rp : List R) :
    sumTo (fun x => mul (eqTab (mirrorPt (sl L r i) ++ V.tail L i) x) (pF T rp x)) 64 = mle (fun row => miE L T r i row) rp :=
  ptr_true_gen L T hv i hi rp _ (by rw [length_mirrorPt]; exact sl_length L r hr i hi)

end Truth

#assert_std_axioms mle_prodW mle_splice mle_aTab mle_mTab col_true gather_true ptr_true_ch ptr_true_mi
  evalWith_rowTerms mle_mT mle_hF mle_pF mle_linComb

end One

end Dsig.Piop.PointerLink
