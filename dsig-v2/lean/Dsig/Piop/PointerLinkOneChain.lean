-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkOneSound
import Dsig.Piop.PointerLinkOneGrid

/-!
# `Dsig.Piop.PointerLinkOneChain` — the one-part, one-host pointer link verifier model as a chain of reductions

The verifier model of `Dsig.Piop.PointerLinkVerifier` as twelve reductions in the framework of
`Dsig.Spine.IntMulSound` (`Red`, `Red.Sound`), composed in `verify_in`'s coin order (`chain`). The
receiver's state is `St`; the prover's messages are one strategy under the tags of `enc`.

1. `stCoins`: over the coins `τ_b, γ, τ, μ, α`, two grid tests side by side (`Red.par`): the lookup
   defect `FL` on `G^c1`, `G` a grid that tells tuples apart (`Separates`), and the batched mirror defect `FO` on `{0, 1, g}^(c1 + w)`, of which these
   coins are the first `c1` variables.
2. `stRv`: `rv`.
3. `stIdx`: the index sum-check from `rv` (degree 2, `w` rounds) beside the mirror's grid test on the
   index point `r`, on the same challenges.
4. `stTv`: `access` and the part's value, its columns combined by `γ`; the index check
   `reduced = access · M(r)`.
5. `stT`: the target batch (`batchRed`) of one claim, whose weight is the columns' combined by `γ`.
6. `stSh`: the shares are `(access, rv)`.
7. `stGap`: the row gap of `λ, λ2` on `{0, 1}^2` (`rowGap`).
8. `stLm`: `row_target`.
9. `stRow`: the row sum-check (degree `D`, `n` rounds).
10. `stVal`: the row values; the row check.
11. `stH`: the host batch of two claims, `en` and the coordinates combined by `γ`.
12. `stP`: the pointer batch.

`chain_sound`: the chain is round-by-round sound from the relation `Good` to `finalOut` (the lengths and
the claims on the part, the host and the pointer segment). The junctions are the identities of
`Dsig.Piop.PointerLinkOneTrue` and `Dsig.Piop.PointerLinkOneSound`. `PointerLinkOneGrid.bad_witness`
starts the chain: a false relation is a nonzero point of one of the two grids. `chain_N`: it draws
`Shape.N` challenges. `chain_degSum`: its flips sum to `errorNumerator`.
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound
open Dsig.Piop.Twist.Shared (prodWith evalWith evalTerms_eq evalMle_eq evalWith_range)

/-! ## 1. The receiver's state -/

/-- What the receiver has drawn and been sent so far. -/
structure St (R : Type) where
  cs : List R
  rv : R
  r : List R
  tv : R
  acc : R
  bt : R
  xt : List R
  tbv : R
  sh : R × R
  lm : List R
  pt : List R
  vals : List R
  bh : R
  xh : List R
  hbv : R
  bp : R
  xp : List R
  pbv : R

section Chain

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables) (node : Nat → R) (g : R)

def st0 : St R := ⟨[], zero, [], zero, zero, zero, [], zero, (zero, zero), [], [], [], zero, [], zero, zero, [], zero⟩

/-! ### Quantities of a state -/

def St.τb (s : St R) : List R := τbU s.cs
def St.γ (s : St R) : List R := γU L s.cs
def St.τ (s : St R) : List R := τU L s.cs
def St.μ (s : St R) : R := μU L s.cs
def St.α (s : St R) : List R := αU L s.cs
def St.lm1 (s : St R) : R := s.lm.getD 0 zero
def St.lm2 (s : St R) : R := s.lm.getD 1 zero

/-- `entry_eval` from the part's sent value. -/
def mOf (s : St R) (r : List R) (t : R) : R :=
  add (mul (mle (ind 0) (r.drop L.wk)) t) (mul ((s.γ L).getD L.C zero) (mle (compress s.τb) r))

def idxT (s : St R) : List (Term R) := twoTerms (aTab L T (s.τ L) (s.μ L)) (mTab L T s.τb (s.γ L))

/-- `row_target` from the shares and `λ, λ2`. -/
def rowTS (s : St R) : R :=
  rowTargetModel L.d (fun i => (s.α L).getD i zero) (fun i => piW (sl L s.r i)) s.lm1 s.lm2 s.sh.1 s.sh.2
    (sumTo (eqTab ((s.τ L).take L.pv)) L.P)

def rowTs (s : St R) : List (Term R) := rowT' L T s.τb (s.γ L) (s.τ L) (s.μ L) (s.α L) s.r s.lm1 s.lm2

/-- `row_summand` of sent values. -/
def summOf (s : St R) (v : List R) : R :=
  rowSummandModel L.d (s.μ L) (v.getD 0 zero)
    (v.getD 1 zero)
    ((List.range L.d).foldl (fun acc i => mul acc (v.getD (2 + i) zero)) one)
    (fun i => (s.α L).getD i zero) (fun i => v.getD (2 + i) zero) (fun i => v.getD (2 + L.d + i) zero)
    s.lm1 s.lm2

def ptrValsOf (v : List R) : List R :=
  (List.range L.d).flatMap fun i => [v.getD (2 + i) zero, v.getD (2 + L.d + i) zero]

def ptrPtsOf (s : St R) : List (List R) :=
  (List.range L.d).flatMap fun i => [sl L s.r i ++ V.tail L i, mirrorPt (sl L s.r i) ++ V.tail L i]

/-! ### The claims between the stages -/

/-- The coins and the index point have their lengths. -/
def okLen (s : St R) : Bool := decide (s.cs.length = L.c1) && decide (s.r.length = L.w)
/-- `rv` is true. -/
def okRv (s : St R) : Bool := decide (s.rv = Rof L T s.τb (s.γ L) (s.τ L) (s.μ L))
/-- `access` is the row side's value and the mirror sum vanishes. -/
def okAcc (s : St R) : Bool :=
  decide (s.acc = Aof L T (s.τ L) (s.μ L) s.r) && decide (Oof L T (s.τ L) (s.α L) s.r = zero)
/-- The part's claim holds. -/
def okT (s : St R) : Bool := decide (s.tbv = mle (mT L T s.r) s.xt) && decide (s.xt.length = L.ft)
/-- The chunk and mirror values, true at the row point, in the order the pointer batch takes them. -/
def ptrTrue (s : St R) : List R :=
  (List.range L.d).flatMap fun i => [mle (fun x => chE L T s.r i x) s.pt, mle (fun x => miE L T s.r i x) s.pt]
/-- The pointer values are true at the row point. -/
def okPtr (s : St R) : Bool := decide (ptrValsOf L s.vals = ptrTrue L T s)
/-- The host's claim holds. -/
def okH (s : St R) : Bool := decide (s.hbv = mle (hF L T (s.pt.drop L.pv)) s.xh) && decide (s.xh.length = L.st)
/-- The pointer segment's claim holds. -/
def okP (s : St R) : Bool := decide (s.pbv = mle (pF T s.pt) s.xp) && decide (s.xp.length = 6)

end Chain


/-! ## 2. Lists of challenges -/

section Lists

variable {R : Type} [LawfulCommRing R]

theorem seg_take' (u : List R) (a b n : Nat) (h : a + b ≤ n) : seg (u.take n) a b = seg u a b := by
  unfold seg
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem take_drop_seg (u : List R) (n m : Nat) : (u.take (n + m)).drop n = seg u n m := by
  unfold seg; rw [List.drop_take, Nat.add_sub_cancel_left]

theorem take_take_add (u : List R) (n m : Nat) : (u.take (n + m)).take n = u.take n := by
  rw [List.take_take, Nat.min_eq_left (by omega)]

theorem take_succ_getD (u : List R) (a : Nat) (h : a < u.length) : u.take a ++ [u.getD a zero] = u.take (a + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem seg_cons (u : List R) (a b : Nat) (h : a < u.length) : seg u a (b + 1) = u.getD a zero :: seg u (a + 1) b := by
  unfold seg
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_take' (u : List R) (a n : Nat) (h : a < n) : (u.take n).getD a zero = u.getD a zero := by
  simp [List.getD_eq_getElem?_getD, h]

theorem seg_append_left (l₁ l₂ : List R) (a b : Nat) (h : a + b ≤ l₁.length) : seg (l₁ ++ l₂) a b = seg l₁ a b := by
  unfold seg
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem seg_append_right (l₁ l₂ : List R) (b : Nat) (h : l₂.length = b) : seg (l₁ ++ l₂) l₁.length b = l₂ := by
  unfold seg
  rw [List.drop_left, List.take_of_length_le (by omega)]

theorem getD_map_range (f : Nat → R) (n c : Nat) (hc : c < n) : ((List.range n).map f).getD c zero = f c := by
  simp [List.getD_eq_getElem?_getD, hc]

theorem flatMap_pair_eq {a b a' b' : Nat → R} : ∀ n, ((List.range n).flatMap fun j => [a j, b j])
    = ((List.range n).flatMap fun j => [a' j, b' j]) → ∀ i, i < n → a i = a' i ∧ b i = b' i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append] at h
    have hl : ((List.range n).flatMap fun j => [a j, b j]).length = ((List.range n).flatMap fun j => [a' j, b' j]).length := by
      simp [List.length_flatMap]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    by_cases hin : i < n
    · exact flatMap_pair_eq n h1 i hin
    · have : i = n := by omega
      subst this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons.injEq] at h2
      exact ⟨h2.1, h2.2.1⟩

theorem flatMap_congr_range {β : Type} (f g : Nat → List β) : ∀ n, (∀ i, i < n → f i = g i) →
    (List.range n).flatMap f = (List.range n).flatMap g
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, flatMap_congr_range f g n (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h n (by omega)]

end Lists

/-! ## 3. The stages -/

noncomputable section Stages

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables) (node : Nat → R) (g : R) (G : List R)

private instance instAssocAddC : Std.Associative (α := R) add := ⟨add_assoc⟩
private instance instCommAddC : Std.Commutative (α := R) add := ⟨add_comm⟩
private instance instAssocMulC : Std.Associative (α := R) mul := ⟨mul_assoc⟩
private instance instCommMulC : Std.Commutative (α := R) mul := ⟨mul_comm⟩

/-- The prover's messages under their tags: `0` `rv`, `1` the index rounds, `2` `access` and the
part's value, `3` the target rounds, `4` its value, `5` the shares, `6` the row rounds, `7` the row
values, `8` the host rounds, `9` its value, `10` the pointer rounds, `11` its value. -/
def enc (P : Prover R) : Strat R := fun pref k =>
  match k with
  | 0 => [P.rv pref]
  | 1 => P.idx pref
  | 2 => [P.access pref, P.tval pref]
  | 3 => P.tb pref
  | 4 => [P.tbv pref]
  | 5 => [(P.shares pref).1, (P.shares pref).2]
  | 6 => P.row pref
  | 7 => P.vals pref
  | 8 => P.hb pref
  | 9 => [P.hbv pref]
  | 10 => P.pb pref
  | _ => [P.pbv pref]

theorem cubeSum_two (A B : Nat → R) (m : Nat) : cubeSum (twoTerms A B) m = sumTo (fun j => mul (A j) (B j)) (2 ^ m) := by
  unfold cubeSum; congr 1; funext j; rw [evalTerms_eq, evalWith_two]; rfl

theorem evalMle_two (A B : Nat → R) (rs : List R) : evalMle (twoTerms A B) rs = mul (mle A rs) (mle B rs) := by
  rw [evalMle_eq, evalWith_two]; rfl

theorem c1_ge (L : Shape) : 7 + L.n + 1 + L.d = L.c1 := by
  simp only [Shape.c1, Shape.oα, Shape.oμ, Shape.oτ]

theorem St.τb_length (s : St R) (h : s.cs.length = L.c1) : s.τb.length = 6 := by
  have := c1_ge L; simp [St.τb, τbU, h]; omega

theorem St.γ_length (s : St R) : (s.γ L).length = L.K := length_pows _ _

theorem St.τ_length (s : St R) (h : s.cs.length = L.c1) : (s.τ L).length = L.n := by
  have := c1_ge L; unfold St.τ τU; rw [seg_length _ _ _ (by simp only [Shape.oτ]; omega)]

/-! ### Stage 1: the two grid tests on the coins -/

def coinsIn (_ : Unit × Unit) : Bool :=
  gridLive (FL (R := R) L T) G L.c1 [] && gridLive (FO (R := R) L T) [zero, one, g] (L.c1 + L.w) []

def coinsOut (b : (Unit × List R) × (Unit × List R)) : Bool :=
  (decide (b.1.2.length = L.c1) && gridLive (FL L T) G L.c1 b.1.2) &&
    (decide (b.2.2.length = L.c1) && gridLive (FO L T) [zero, one, g] (L.c1 + L.w) b.2.2)

noncomputable def stCoins : Red R (Unit × Unit) ((Unit × List R) × (Unit × List R)) :=
  (gridRed G L.c1 L.c1 (degL L) (fun (_ : Unit) => FL (R := R) L T) (fun _ => true)).par
    (gridRed [zero, one, g] (L.c1 + L.w) L.c1 (degO L) (fun (_ : Unit) => FO (R := R) L T) (fun _ => true))

theorem stCoins_sound : (stCoins L T g G).Sound (coinsIn L T g G) (coinsOut L T g G) := by
  have h := Red.par_sound (by rfl)
    (gridRed_sound G L.c1 L.c1 (Nat.le_refl _) (degL L) (fun (_ : Unit) => FL (R := R) L T) (fun _ => true)
      (fun _ => pd_FL L T))
    (gridRed_sound [zero, one, g] (L.c1 + L.w) L.c1 (by omega) (degO L) (fun (_ : Unit) => FO (R := R) L T) (fun _ => true)
      (fun _ => pd_FO L T))
  refine h.weaken (fun a ha => ?_) (fun b hb => ?_)
  · simpa [coinsIn] using ha
  · simpa [coinsOut] using hb

/-! ### Stage 2: `rv` -/

def rvF (b : (Unit × List R) × (Unit × List R)) (msg : List R) : Option ((St R × R) × List R) :=
  if b.1.2 = b.2.2 then some ((({ (st0 : St R) with cs := b.1.2, rv := msg.getD 0 zero } : St R), msg.getD 0 zero), b.1.2)
  else none

noncomputable def stRv : Red R ((Unit × List R) × (Unit × List R)) ((St R × R) × List R) :=
  Red.step 0 rvF (coinsOut L T g G)

/-- The coins have their length and `rv` is true. -/
def okA (s : St R) : Bool := decide (s.cs.length = L.c1) && okRv L T s
def okB (cs : List R) : Bool := decide (cs.length = L.c1)
/-- The mirror defect with the coins fixed, as a function of the index point. -/
def mirF (cs rr : List R) : R := FO L T (cs ++ rr)

def idxIn (a : (St R × R) × List R) : Bool :=
  scIn L.w (idxT L T) (okA L T) a.1 && (okB L a.2 && gridLive (mirF L T a.2) [zero, one, g] L.w [])

theorem stRv_sound : (stRv L T g G).Sound (coinsOut L T g G) (idxIn L T g) := by
  refine Red.step_sound 0 _ _ _ (fun a msg b hb hin => ?_)
  obtain ⟨⟨_, cs⟩, ⟨_, cs'⟩⟩ := a
  unfold rvF at hb
  split at hb
  · next he =>
    cases hb
    have he' : cs = cs' := he
    subst he'
    simp only [idxIn, scIn, okA, okB, okRv, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨⟨⟨hlen, hrv⟩, hsum⟩, -, hgl⟩ := hin
    dsimp only [St.τb, St.γ, St.τ, St.μ, idxT] at hsum hrv
    rw [cubeSum_two] at hsum
    simp only [coinsOut, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hlen, ?_⟩, hlen, ?_⟩
    · rw [← hlen, gridLive_full]
      apply decide_eq_true
      unfold FL
      split
      · rw [← hrv, ← hsum]
        exact LawfulCommRing.sub_self _
      · rfl
    · rw [gridLive_drop, hlen, Nat.add_sub_cancel_left]
      exact hgl
  · cases hb

/-! ### Stage 3: the index sum-check beside the mirror's grid test on the index point -/

def stIdx : Red R ((St R × R) × List R) ((St R × List R × R) × (List R × List R)) :=
  (scRedNodes node 1 L.w (fun _ => 2) (idxT L T) (okA L T)).par
    (gridRed [zero, one, g] L.w L.w (fun _ => 2) (mirF L T) (okB L))

def idxOut (b : (St R × List R × R) × (List R × List R)) : Bool :=
  scOut L.w (idxT L T) (okA L T) b.1 &&
    (okB L b.2.1 && decide (b.2.2.length = L.w) && gridLive (mirF L T b.2.1) [zero, one, g] L.w b.2.2)

theorem degO_le_two (i : Nat) : degO L i ≤ 2 := by unfold degO; (repeat' split) <;> omega

theorem stIdx_sound (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 3) :
    (stIdx L T node g).Sound (idxIn L T g) (idxOut L T g) :=
  Red.par_sound (by rfl)
    (scRedNodes_sound node h0 h1 1 L.w (fun _ => 2) (fun _ => hnd) (idxT L T) (okA L T)
      (fun _ => twoTerms_valid _ _) (fun _ t ht i => twoTerms_deg _ _ t ht i))
    (gridRed_sound [zero, one, g] L.w L.w (Nat.le_refl _) (fun _ => 2) (mirF L T) (okB L)
      (fun cs pref suf => polyDeg_mono (degO_le_two L _)
        (polyDeg_congr (fun r => by simp only [mirF, List.append_assoc]) (pd_FO L T (cs ++ pref) suf))))

/-! ### Stage 4: `access` and the part's value -/

def tvF (b : (St R × List R × R) × (List R × List R)) (msg : List R) : Option (St R) :=
  if b.2.1 = b.1.1.cs ∧ b.2.2 = b.1.2.1 ∧
      b.1.2.2 = mul (msg.getD 0 zero) (mOf L b.1.1 b.1.2.1 (msg.getD 1 zero))
  then some { b.1.1 with r := b.1.2.1, tv := msg.getD 1 zero, acc := msg.getD 0 zero } else none

noncomputable def stTv : Red R ((St R × List R × R) × (List R × List R)) (St R) := Red.step 2 (tvF L) (idxOut L T g)

def ok5 (s : St R) : Bool :=
  decide (s.cs.length = L.c1) && decide (s.r.length = L.w) && okRv L T s && okAcc L T s
/-- The columns' weights, and their combination: the weight of the part's one claim. -/
def colLs (τb : List R) : List (Nat → R) := (List.range L.C).map (fun c => eqTab (colPtOf L τb c))
def LsT (s : St R) : List (Nat → R) := [gamTab (s.γ L) (colLs L s.τb)]
def tIn (s : St R) : Bool := ok5 L T s && decide ([s.tv] = batchTrue L.ft (LsT L s) (mT L T s.r))

theorem batchTrue_T (hv : L.Valid) (τb γ r : List R) (hτ : τb.length = 6) (hr : L.wk ≤ r.length) :
    batchTrue L.ft [gamTab γ (colLs L τb)] (mT L T r)
      = [linComb zero ((List.range L.C).map (tcol L T τb r)) γ] := by
  unfold batchTrue colLs
  rw [List.map_cons, List.map_nil, sum_gamTab, List.map_map]
  congr 2
  apply List.map_congr_left
  intro c hc
  exact col_true L T hv τb r hτ hr c (List.mem_range.mp hc)

theorem mOf_true (hv : L.Valid) (s : St R) (r : List R) (hγ : (s.γ L).length = L.K) (hr : r.length = L.w) :
    mOf L s r (linComb zero ((List.range L.C).map (tcol L T s.τb r)) (s.γ L)) = mle (mTab L T s.τb (s.γ L)) r := by
  rw [mle_mTab L T hv _ _ r hγ hr]
  unfold mOf
  rw [linComb_eq_sumTo', zero_add, List.length_map, List.length_range,
    sumTo_congr L.C (fun c hc => by rw [getD_map_range _ _ _ hc])]

theorem FO_append (cs r : List R) (hcs : cs.length = L.c1) (hr : r.length = L.w) :
    FO L T (cs ++ r) = Oof L T (τU L cs) (αU L cs) r := by
  have := c1_ge L
  unfold FO τU αU rU
  rw [seg_append_left _ _ _ _ (by simp only [Shape.oτ]; omega), seg_append_left _ _ _ _ (by simp only [Shape.oα, Shape.oμ, Shape.oτ]; omega),
    ← hcs, seg_append_right _ _ _ hr]

theorem stTv_sound (hv : L.Valid) : (stTv L T g).Sound (idxOut L T g) (tIn L T) := by
  refine Red.step_sound 2 _ _ _ (fun a msg b hb hin => ?_)
  obtain ⟨⟨s, r, red⟩, ⟨cs, rr⟩⟩ := a
  unfold tvF at hb
  split at hb
  · next hc =>
    obtain ⟨hcs, hrr, hred⟩ := hc
    simp only at hcs hrr hred
    cases hb
    subst hcs hrr
    simp only [tIn, ok5, okRv, okAcc, Bool.and_eq_true, decide_eq_true_eq] at hin
    dsimp only [St.τb, St.γ, St.τ, St.μ, St.α, LsT] at hin ⊢
    obtain ⟨⟨⟨⟨hcl, hrl⟩, hrv⟩, hA, hO⟩, htv⟩ := hin
    have hτ : (τbU s.cs).length = 6 := St.τb_length L s hcl
    have hγ : (γU L s.cs).length = L.K := St.γ_length L s
    simp only [idxOut, scOut, okA, okB, okRv, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [St.τb, St.γ, St.τ, St.μ, St.α, idxT]
    refine ⟨⟨⟨⟨hcl, hrv⟩, hrl⟩, ?_⟩, ⟨hcl, hrl⟩, ?_⟩
    · rw [hred, evalMle_two, mle_aTab L T _ _ _ hrl, ← hA]
      congr 1
      rw [batchTrue_T L T hv _ _ _ hτ (by rw [hrl, hv.wsum]; omega)] at htv
      rw [(List.cons.inj htv).1]
      exact mOf_true L T hv s _ hγ hrl
    · rw [← hrl, gridLive_full]
      apply decide_eq_true
      unfold mirF
      rw [FO_append L T _ _ hcl hrl]
      exact hO
  · cases hb

/-! ### Stage 5: the target batch -/

def finT (s : St R) (β : R) (x : List R) (v : R) : St R := { s with bt := β, xt := x, tbv := v }

def stT : Red R (St R) (St R) :=
  batchRed node 3 4 L.ft 1 (fun s : St R => [s.tv]) (LsT L) (fun s => mT L T s.r) (ok5 L T) finT

def tOut (s : St R) : Bool := ok5 L T s && okT L T s

theorem stT_sound (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 3) :
    (stT L T node).Sound (tIn L T) (tOut L T) :=
  batchRed_sound node h0 h1 hnd 3 4 L.ft 1 _ (LsT L) _ (ok5 L T) finT (tOut L T)
    (fun _ _ => ⟨rfl, Nat.le_refl 1⟩)
    (fun s β x v h => by
      have e : ok5 L T (finT s β x v) = ok5 L T s := rfl
      have e2 : okT L T (finT s β x v) = (decide (v = mle (mT L T s.r) x) && decide (x.length = L.ft)) := rfl
      simp only [tOut, e, e2, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2.2, h.2.1⟩)

/-! ### Stage 6: the shares -/

def shF (s : St R) (msg : List R) : Option (St R) :=
  if msg.getD 0 zero = s.acc ∧ msg.getD 1 zero = s.rv then some { s with sh := (msg.getD 0 zero, msg.getD 1 zero) }
  else none

noncomputable def stSh : Red R (St R) (St R) := Red.step 5 (shF (R := R)) (tOut L T)

def ok7 (s : St R) : Bool :=
  decide (s.cs.length = L.c1) && decide (s.r.length = L.w) && okT L T s

/-- The row gap at `(λ, λ2)`, with the row side's true values and the sent shares. -/
def gapF (s : St R) (l : List R) : R :=
  rowGap (Aof L T (s.τ L) (s.μ L) s.r) (Rof L T s.τb (s.γ L) (s.τ L) (s.μ L)) (Oof L T (s.τ L) (s.α L) s.r) s.sh.1 s.sh.2 l

def gapIn (s : St R) : Bool := ok7 L T s && gridLive (gapF L T s) [zero, one] 2 []

theorem stSh_sound : (stSh (R := R) L T).Sound (tOut L T) (gapIn L T) := by
  refine Red.step_sound 5 _ _ _ (fun s msg b hb hin => ?_)
  unfold shF at hb
  split at hb
  · next hc =>
    cases hb
    simp only [gapIn, Bool.and_eq_true] at hin
    obtain ⟨hok, hgl⟩ := hin
    obtain ⟨hA, hR, hO⟩ := rowGap_grid _ _ _ _ _ hgl
    simp only [ok7, okT, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [hc.1, hc.2] at hA hR
    simp only [tOut, ok5, okRv, okAcc, okT, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hok.1.1, hok.1.2⟩, hR⟩, hA, hO⟩, hok.2⟩
  · cases hb

/-! ### Stage 7: `λ, λ2` -/

theorem rowGap_deg (A Rt O acc rv : R) (pref suf : List R) :
    PolyDeg (fun r => rowGap A Rt O acc rv (pref ++ r :: suf)) 1 := by
  match pref, suf with
  | [], [] => exact polyDeg_const (zero : R) 1
  | [], l2 :: _ =>
    refine polyDeg_congr (fun r => ?_) (polyDeg_affine (sub (add A (mul l2 Rt)) (add acc (mul l2 rv))) O)
    show _ = sub (add (add A (mul l2 Rt)) (mul r O)) (add acc (mul l2 rv))
    rw [sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  | [l], _ =>
    refine polyDeg_congr (fun r => ?_) (polyDeg_affine (sub (add A (mul l O)) acc) (sub Rt rv))
    show _ = sub (add (add A (mul r Rt)) (mul l O)) (add acc (mul r rv))
    rw [mul_sub]
    simp only [sub_eq_add_neg, neg_add]
    ac_rfl
  | _ :: _ :: _, _ => exact polyDeg_const _ 1

def stGap : Red R (St R) (St R × List R) := gridRed [zero, one] 2 2 (fun _ => 1) (gapF L T) (ok7 L T)

def gapOut (o : St R × List R) : Bool :=
  ok7 L T o.1 && decide (o.2.length = 2) && gridLive (gapF L T o.1) [zero, one] 2 o.2

theorem stGap_sound : (stGap (R := R) L T).Sound (gapIn L T) (gapOut L T) :=
  gridRed_sound [zero, one] 2 2 (Nat.le_refl _) (fun _ => 1) (gapF L T) (ok7 L T)
    (fun _ pref suf => rowGap_deg _ _ _ _ _ pref suf)

/-! ### Stage 8: the row target -/

def lmF (o : St R × List R) (_ : List R) : Option (St R × R) :=
  some ({ o.1 with lm := o.2 }, rowTS L { o.1 with lm := o.2 })

noncomputable def stLm : Red R (St R × List R) (St R × R) := Red.step 6 (lmF L) (gapOut L T)

def ok9 (s : St R) : Bool := ok7 L T s && decide (s.lm.length = 2)

def rowIn : St R × R → Bool := scIn L.n (rowTs L T) (ok9 L T)

theorem stLm_sound (hv : L.Valid) : (stLm (R := R) L T).Sound (gapOut L T) (rowIn L T) := by
  refine Red.step_sound 6 _ _ _ (fun o msg b hb hin => ?_)
  obtain ⟨s, l⟩ := o
  cases hb
  have e : ok7 L T { s with lm := l } = ok7 L T s := rfl
  simp only [rowIn, scIn, ok9, e, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨hok, hl⟩, hsum⟩ := hin
  simp only [gapOut, hok, hl, Bool.true_and, decide_true]
  have hcl : s.cs.length = L.c1 := by simp only [ok7, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1
  match l, hl with
  | [a, b], _ =>
    rw [show (2 : Nat) = [a, b].length from rfl, gridLive_full]
    apply decide_eq_true
    have hg := rowSum_gap L T hv s.τb (s.γ L) (s.τ L) (St.τ_length L s hcl) (s.μ L) (s.α L) s.r a b s.sh.1 s.sh.2
    unfold gapF
    rw [← hg]
    have e1 : rowTs L T { s with lm := [a, b] } = rowT' L T s.τb (s.γ L) (s.τ L) (s.μ L) (s.α L) s.r a b := rfl
    have e2 : rowTS L { s with lm := [a, b] } = rowTargetModel L.d (fun i => (s.α L).getD i zero) (fun i => piW (sl L s.r i))
        a b s.sh.1 s.sh.2 (sumTo (eqTab ((s.τ L).take L.pv)) L.P) := rfl
    rw [e1] at hsum
    rw [e2] at hsum
    rw [← hsum]
    exact LawfulCommRing.sub_self _

/-! ### Stage 9: the row sum-check -/

def stRow : Red R (St R × R) (St R × List R × R) := scRedNodes node 6 L.n (fun _ => L.D) (rowTs L T) (ok9 L T)

def rowOut : St R × List R × R → Bool := scOut L.n (rowTs L T) (ok9 L T)

theorem rowTerms_valid (d : Nat) (μ lam lam2 : R) (α : Nat → R) (eqT en V : Nat → R) (ch mi : Nat → Nat → R) :
    TermsValid (rowTerms d μ lam lam2 α eqT en V ch mi) := by
  intro t ht f hf
  simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | rfl | ⟨i, _, rfl⟩
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at hf
    rcases hf with rfl | rfl | ⟨j, _, rfl⟩ <;> exact Factor.full_valid _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

theorem rowTerms_deg (d : Nat) (μ lam lam2 : R) (α : Nat → R) (eqT en V : Nat → R) (ch mi : Nat → Nat → R) :
    ∀ t, t ∈ rowTerms d μ lam lam2 α eqT en V ch mi → ∀ i, termDeg t i ≤ max (d + 2) 3 := by
  intro t ht i
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | rfl | ⟨j, _, rfl⟩
  · simp only [List.length_cons, List.length_map, List.length_range]; omega
  · simp only [List.length_cons, List.length_nil]; omega
  · simp only [List.length_cons, List.length_nil]; omega

theorem stRow_sound (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node (L.D + 1)) :
    (stRow L T node).Sound (rowIn L T) (rowOut L T) :=
  scRedNodes_sound node h0 h1 6 L.n (fun _ => L.D) (fun _ => hnd) (rowTs L T) (ok9 L T)
    (fun _ => rowTerms_valid _ _ _ _ _ _ _ _ _ _) (fun _ t ht i => rowTerms_deg _ _ _ _ _ _ _ _ _ _ t ht i)

/-! ### Stage 10: the row values -/

def valF (o : St R × List R × R) (msg : List R) : Option (St R) :=
  if o.2.2 = mul (summOf L o.1 msg) (mle (eqTab (o.1.τ L)) o.2.1) then some { o.1 with pt := o.2.1, vals := msg }
  else none

noncomputable def stVal : Red R (St R × List R × R) (St R) := Red.step 7 (valF L) (rowOut L T)

def ok11 (s : St R) : Bool := ok9 L T s && decide (s.pt.length = L.n) && okPtr L T s
def vsH (s : St R) : List R := [s.vals.getD 0 zero, s.vals.getD 1 zero]
/-- The coordinates' gathers at the port point `π`. -/
def coLs (τb π : List R) : List (Nat → R) := (List.range L.K).map (fun c => gT L τb π (1 + c))
def LsH (s : St R) : List (Nat → R) := [gT L s.τb (s.pt.take L.pv) 0, gamTab (s.γ L) (coLs L s.τb (s.pt.take L.pv))]
def hIn (s : St R) : Bool := ok11 L T s && decide (vsH s = batchTrue L.st (LsH L s) (hF L T (s.pt.drop L.pv)))

theorem rsm_congr (d : Nat) (mu en en' V V' prod prod' : R) (α e e' f f' : Nat → R) (lam lam2 : R)
    (hen : en = en') (hV : V = V') (hp : prod = prod') (he : ∀ i, i < d → e i = f i) (he' : ∀ i, i < d → e' i = f' i) :
    rowSummandModel d mu en V prod α e e' lam lam2 = rowSummandModel d mu en' V' prod' α f f' lam lam2 := by
  unfold rowSummandModel
  rw [hen, hV, hp, sumTo_congr d (fun i hi => by rw [he i hi, he' i hi])]

theorem mle_vRow (τb γ pt : List R) (hγ : γ.length = L.K) :
    mle (vRow L T τb γ) pt = linComb zero ((List.range L.K).map (fun c => mle (coRow L T τb c) pt)) γ := by
  have h := mle_linComb ((List.range L.K).map (fun c => coRow L T τb c)) γ pt (by simp [hγ])
  have e : vRow L T τb γ = fun x => linComb zero (((List.range L.K).map (fun c => coRow L T τb c)).map (fun f => f x)) γ := by
    funext x; unfold vRow; rw [List.map_map]; rfl
  rw [e, h, List.map_map]; rfl

/-- **The row summand of true row values** is the row terms' value at the row point. -/
theorem summOf_true (s : St R) (pt vals : List R) (hγ : (s.γ L).length = L.K)
    (hen : vals.getD 0 zero = mle (enRow L T) pt)
    (hco : vals.getD 1 zero = linComb zero ((List.range L.K).map (fun c => mle (coRow L T s.τb c) pt)) (s.γ L))
    (hch : ∀ i, i < L.d → vals.getD (2 + i) zero = mle (fun x => chE L T s.r i x) pt)
    (hmi : ∀ i, i < L.d → vals.getD (2 + L.d + i) zero = mle (fun x => miE L T s.r i x) pt) :
    mul (summOf L s vals) (mle (eqTab (s.τ L)) pt) = evalMle (rowTs L T s) pt := by
  rw [evalMle_eq]
  unfold rowTs rowT'
  rw [evalWith_rowTerms, mul_comm]
  congr 1
  unfold summOf
  apply rsm_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hen
  · show _ = mle (vRow L T s.τb (s.γ L)) pt
    rw [mle_vRow L T _ _ _ hγ]
    exact hco
  · unfold chProd
    rw [← one_mul (prodWith _ _), prodWith_foldl]
    exact foldl_congr' _ _ _ _ (fun acc i hi => by rw [hch i (List.mem_range.mp hi)]; rfl)
  · exact hch
  · exact hmi

theorem batchTrue_H (hv : L.Valid) (s : St R) (hτ : s.τb.length = 6) (hpt : s.pt.length = L.n) :
    batchTrue L.st (LsH L s) (hF L T (s.pt.drop L.pv)) = [mle (enRow L T) s.pt,
      linComb zero ((List.range L.K).map (fun c => mle (coRow L T s.τb c) s.pt)) (s.γ L)] := by
  have col : ∀ c, c < 1 + L.K → sumTo (fun y => mul (gT L s.τb (s.pt.take L.pv) c y) (hF L T (s.pt.drop L.pv) y)) (2 ^ L.st)
      = mle (rowTab L T s.τb c) s.pt := fun c hc => by
    have := gather_true L T hv s.τb (s.pt.take L.pv) (s.pt.drop L.pv) hτ (by simp [hpt, Shape.n]) c hc
    rwa [List.take_append_drop] at this
  unfold batchTrue LsH coLs
  rw [List.map_cons, List.map_cons, List.map_nil, sum_gamTab, List.map_map, col 0 (by omega)]
  congr 3
  apply List.map_congr_left
  intro c hc
  have e : rowTab L T s.τb (1 + c) = coRow L T s.τb c := by
    funext x; unfold rowTab; rw [ite_eq_right (by omega), show 1 + c - 1 = c by omega]
  rw [← e]
  exact col (1 + c) (by have := List.mem_range.mp hc; omega)

theorem stVal_sound (hv : L.Valid) : (stVal (R := R) L T).Sound (rowOut L T) (hIn L T) := by
  refine Red.step_sound 7 _ _ _ (fun o msg b hb hin => ?_)
  obtain ⟨s, pt, red⟩ := o
  unfold valF at hb
  split at hb
  · next hc =>
    cases hb
    have e : ok9 L T { s with pt := pt, vals := msg } = ok9 L T s := rfl
    simp only [hIn, ok11, okPtr, ptrTrue, e, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨⟨⟨hok, hpt⟩, hptr⟩, hH⟩ := hin
    have hcl : s.cs.length = L.c1 := by simp only [ok9, ok7, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1.1
    have hτ : s.τb.length = 6 := St.τb_length L s hcl
    rw [show vsH { s with pt := pt, vals := msg } = [msg.getD 0 zero, msg.getD 1 zero] from rfl,
      batchTrue_H L T hv { s with pt := pt, vals := msg } hτ hpt] at hH
    obtain ⟨hen, hco⟩ := List.cons.inj hH
    have hp0 := of_decide_eq_true hptr
    unfold ptrValsOf at hp0
    have hptr' := flatMap_pair_eq L.d hp0
    simp only [rowOut, scOut, hok, hpt, Bool.true_and, decide_true, decide_eq_true_eq]
    dsimp only at hc
    rw [hc]
    exact summOf_true L T s pt msg (St.γ_length L s) hen (List.cons.inj hco).1 (fun i hi => (hptr' i hi).1)
      (fun i hi => (hptr' i hi).2)
  · cases hb

/-! ### Stage 11: the host batch -/

def finH (s : St R) (β : R) (x : List R) (v : R) : St R := { s with bh := β, xh := x, hbv := v }

def stH : Red R (St R) (St R) :=
  batchRed node 8 9 L.st 2 vsH (LsH L) (fun s => hF L T (s.pt.drop L.pv)) (ok11 L T) finH

def hOut (s : St R) : Bool := ok11 L T s && okH L T s

theorem stH_sound (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 3) :
    (stH L T node).Sound (hIn L T) (hOut L T) :=
  batchRed_sound node h0 h1 hnd 8 9 L.st 2 vsH (LsH L) _ (ok11 L T) finH (hOut L T)
    (fun _ _ => ⟨rfl, Nat.le_refl 2⟩)
    (fun s β x v h => by
      have e : ok11 L T (finH s β x v) = ok11 L T s := rfl
      have e2 : okH L T (finH s β x v) = (decide (v = mle (hF L T (s.pt.drop L.pv)) x) && decide (x.length = L.st)) := rfl
      simp only [hOut, e, e2, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2.2, h.2.1⟩)

/-! ### Stage 12: the pointer batch -/

def ok12 (s : St R) : Bool := ok9 L T s && decide (s.pt.length = L.n) && okH L T s
def LsP (s : St R) : List (Nat → R) := (ptrPtsOf L s).map eqTab
def pIn (s : St R) : Bool := ok12 L T s && decide (ptrValsOf L s.vals = batchTrue 6 (LsP L s) (pF T s.pt))

def finP (s : St R) (β : R) (x : List R) (v : R) : St R := { s with bp := β, xp := x, pbv := v }

def stP : Red R (St R) (St R) :=
  batchRed node 10 11 6 (2 * L.d) (fun s => ptrValsOf L s.vals) (LsP L) (fun s => pF T s.pt) (ok12 L T) finP

/-- **The final claim**: the lengths, the part's, the host's and the pointer segment's claims. -/
def finalOut (s : St R) : Bool := ok12 L T s && okP T s

theorem batchTrue_P (hv : L.Valid) (s : St R) (hr : s.r.length = L.w) :
    batchTrue 6 (LsP L s) (pF T s.pt) = ptrTrue L T s := by
  unfold batchTrue LsP ptrPtsOf ptrTrue
  rw [List.map_map, List.map_flatMap]
  apply flatMap_congr_range
  intro i hi
  simp only [List.map_cons, List.map_nil, Function.comp_apply]
  rw [show (2 : Nat) ^ 6 = 64 from rfl, ptr_true_ch L T hv s.r hr i hi, ptr_true_mi L T hv s.r hr i hi]

theorem flatMap_pair_length {β : Type} (a b : Nat → β) : ∀ n, ((List.range n).flatMap fun i => [a i, b i]).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_pair_length a b n]; simp; omega

theorem ptrValsOf_length (v : List R) : (ptrValsOf L v).length = 2 * L.d := flatMap_pair_length _ _ _

theorem stP_sound (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 3) :
    (stP L T node).Sound (pIn L T) (finalOut L T) :=
  batchRed_sound node h0 h1 hnd 10 11 6 (2 * L.d) _ (LsP L) _ (ok12 L T) finP (finalOut L T)
    (fun s _ => by
      refine ⟨?_, Nat.le_of_eq (ptrValsOf_length L _)⟩
      rw [ptrValsOf_length]
      unfold LsP ptrPtsOf
      rw [List.length_map, flatMap_pair_length])
    (fun s β x v h => by
      have e : ok12 L T (finP s β x v) = ok12 L T s := rfl
      have e2 : okP T (finP s β x v) = (decide (v = mle (pF T s.pt) x) && decide (x.length = 6)) := rfl
      simp only [finalOut, e, e2, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2.2, h.2.1⟩)

/-! ### The junction of the last two stages -/

theorem pIn_hOut (hv : L.Valid) (s : St R) (h : pIn L T s = true) : hOut L T s = true := by
  simp only [pIn, ok12, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hpt⟩, hH⟩, hP⟩ := h
  have hr : s.r.length = L.w := by simp only [ok9, ok7, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1.2
  rw [batchTrue_P L T hv s hr] at hP
  simp only [hOut, ok11, okPtr, hok, hpt, hH, hP, Bool.and_self, decide_true]

end Stages


/-! ## 4. The chain -/

noncomputable section Whole

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables) (node : Nat → R) (g : R) (G : List R)

/-- **The pointer link's verifier as a chain of reductions**, in `verify_in`'s order. -/
def chain : Red R (Unit × Unit) (St R) :=
  (((((((((((stCoins L T g G).comp (stRv L T g G)).comp (stIdx L T node g)).comp (stTv L T g)).comp (stT L T node)).comp
    (stSh L T)).comp (stGap L T)).comp (stLm L T)).comp (stRow L T node)).comp (stVal L T)).comp (stH L T node)).comp
    (stP L T node)

theorem nodes3 (hnd : NodesDistinct node (L.D + 1)) : NodesDistinct node 3 :=
  fun i j hi hj h => hnd i j (by unfold Shape.D; omega) (by unfold Shape.D; omega) h

open Classical in
/-- **Round-by-round soundness of the chain**: from the relation `Good` to the final claim. -/
theorem chain_sound (hG : Separates G L.K) (h2 : Char2 R) (hv : L.Valid) (hT : ∀ q, T.tW q < 2 ^ 64 ∧ T.hW q < 2 ^ 64)
    (hg0 : g ≠ zero) (hg1 : g ≠ one) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (L.D + 1)) :
    (chain L T node g G).Sound (fun _ => decide (Good L T)) (finalOut L T) := by
  have hnd3 := nodes3 L node hnd
  have c := Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound
    (Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound (stCoins_sound L T g G)
    (stRv_sound L T g G)) (stIdx_sound L T node g h0 h1 hnd3)) (stTv_sound L T g hv)) (stT_sound L T node h0 h1 hnd3))
    (stSh_sound L T)) (stGap_sound L T)) (stLm_sound L T hv)) (stRow_sound L T node h0 h1 hnd))
    (stVal_sound L T hv)) (stH_sound L T node h0 h1 hnd3)
  have c' := Red.comp_sound' c (stP_sound L T node h0 h1 hnd3) (fun s h => pIn_hOut L T hv s h)
  refine c'.weaken (fun a ha => ?_) (fun b hb => hb)
  by_cases hg : Good L T
  · exact decide_eq_true hg
  · exfalso
    rcases bad_witness L T G hG h2 hv hT g hg0 hg1 hg with ⟨c, hc, hne⟩ | ⟨c, hc, hne⟩
    · have := gridLive_false_of (FL L T) G L.c1 c hc hne
      simp [coinsIn, this] at ha
    · have := gridLive_false_of (FO L T) [zero, one, g] (L.c1 + L.w) c hc hne
      simp [coinsIn, this] at ha

theorem chain_N : (chain L T node g G).N = L.N := by
  show L.c1 + 0 + L.w + 0 + (1 + L.ft + 0) + 0 + 2 + 0 + L.n + 0 + (1 + L.st + 0) + (1 + 6 + 0) = L.N
  simp only [Shape.N, Shape.c5, Shape.c4, Shape.c3, Shape.c2]
  omega

theorem batchRed_degSum {X Y : Type} (kR kV f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R))
    (m : X → Nat → R) (ok : X → Bool) (fin : X → R → List R → R → Y) :
    degSum (batchRed node kR kV f M vs Ls m ok fin).deg 0 (batchRed node kR kV f M vs Ls m ok fin).N = (M - 1) + f * 2 := by
  unfold batchRed
  rw [Red.comp_degSum, Red.comp_degSum]
  show degSum (fun _ => M - 1) 0 1 + degSum (fun _ => 2) 0 f + degSum (fun _ => 0) 0 0 = _
  rw [degSum_const _ 2 f 0 (fun _ _ => rfl)]
  simp [degSum]

theorem degSum_add (f : Nat → Nat) : ∀ (m s n : Nat), degSum f s (m + n) = degSum f s m + degSum f (s + m) n
  | 0, s, n => by simp [degSum]
  | m + 1, s, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega, degSum, degSum, degSum_add f m (s + 1) n,
      show s + 1 + m = s + (m + 1) by omega, Nat.add_assoc]

theorem step_degSum {A B : Type} (k : Nat) (f : A → List R → Option B) (inA : A → Bool) :
    degSum (Red.step k f inA).deg 0 (Red.step k f inA).N = 0 := rfl

/-- **The chain's error** is `errorNumerator`. -/
theorem chain_degSum : degSum (chain L T node g G).deg 0 (chain L T node g G).N = errorNumerator L := by
  unfold chain
  simp only [Red.comp_degSum]
  unfold stRv stTv stSh stLm stVal stT stH stP
  rw [step_degSum, step_degSum, step_degSum, step_degSum, step_degSum, batchRed_degSum, batchRed_degSum, batchRed_degSum]
  have e1 : degSum (stCoins L T g G).deg 0 (stCoins L T g G).N = 6 + L.C + L.n + 1 + L.d := by
    show degSum (fun i => max (degL L i) (degO L i)) 0 L.c1 = _
    have e0 : L.oμ = 7 + L.n := rfl
    have e2 : L.oα = L.oμ + 1 := rfl
    have e3 : L.c1 = L.oα + L.d := rfl
    have e4 : L.oτ = 7 := rfl
    have hone : ∀ i, i < L.c1 → i ≠ 6 → max (degL L i) (degO L i) = 1 := fun i hi h6 => by
      have ha : degL L i ≤ 1 := by unfold degL; rw [ite_eq_right h6]; split <;> omega
      have hb : degO L i ≤ 1 := by unfold degO; (repeat' split) <;> omega
      have hab : degL L i = 1 ∨ degO L i = 1 := by unfold degL degO; rw [ite_eq_right h6]; (repeat' split) <;> omega
      omega
    have hsix : max (degL L 6) (degO L 6) = L.C := by
      have : degO L 6 = 0 := by unfold degO; (repeat' split) <;> omega
      rw [this]; unfold degL; rw [ite_eq_left rfl]; exact Nat.max_eq_left (Nat.zero_le _)
    rw [show L.c1 = 6 + (1 + (L.n + 1 + L.d)) by omega, degSum_add, degSum_add,
      degSum_const _ 1 6 0 (fun i hi => hone (0 + i) (by omega) (by omega)),
      degSum_const _ 1 (L.n + 1 + L.d) _ (fun i hi => hone (0 + 6 + 1 + i) (by omega) (by omega))]
    show 6 * 1 + ((max (degL L 6) (degO L 6) + 0) + _) = _
    rw [hsix]
    omega
  have e3 : degSum (stIdx L T node g).deg 0 (stIdx L T node g).N = L.w * 2 :=
    degSum_const _ 2 L.w 0 (fun _ _ => rfl)
  have e7 : degSum (stGap (R := R) L T).deg 0 (stGap (R := R) L T).N = 2 :=
    degSum_const _ 1 2 0 (fun _ _ => rfl)
  have e9 : degSum (stRow L T node).deg 0 (stRow L T node).N = L.n * L.D :=
    degSum_const _ L.D L.n 0 (fun _ _ => rfl)
  rw [e1, e3, e7, e9]
  unfold errorNumerator
  rw [Nat.mul_comm L.D L.n]
  omega

end Whole

#assert_std_axioms chain_sound chain_degSum chain_N

end One

end Dsig.Piop.PointerLink
