-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Hashed
import Dsig.Piop.TwistMleAlgebra
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.Opens` — what `AcceptsH` takes as true of the table is one weighted sum

`AcceptsH` takes the opening as true of the table `T` in one field, `opened`: the combination by powers of `γ` of the
values the prover sent equals that of the linear functions of `T` they are said to be (`truthsH`). Each of those is a
linear function of the `2^(11 + k)` cells (`Lin`), so their combination is `Σ_y W y · T y` for the weight table
`weightH` (`combine_truthsH`), and `opened` says exactly that this sum is the combined value (`opened_iff`). That is
the claim an opening of the committed table proves: `SolanaLift.LastProof.Opening` states the hypothesis under which the
last proof's opening proves it.

* `Lin N F`: `F` is additive, homogeneous, and reads the table below `N` only; `Lin.expand`: such an `F` is
  `Σ_{y < N} F (dlt y) · T y`. Closed under sums, scalings, `sumTo`, a test that does not read the table, and `mle` of a
  table each of whose entries is one (`linMle`).
* `Fits`: the coins have the lengths the check draws (no point has more coordinates than the table it is a point of),
  the addresses have at most twelve pairs of bits, and the columns' rows lie in the table.
* `truthsH_lin`, `combine_truthsH`, `opened_iff`.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing
open Dsig.Emit

section Lin

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- `F` is a linear function of the table that reads it below `N` only. -/
structure Lin (N : Nat) (F : (Nat → E) → E) : Prop where
  hadd : ∀ T T', F (fun y => add (T y) (T' y)) = add (F T) (F T')
  hsmul : ∀ c T, F (fun y => mul c (T y)) = mul c (F T)
  hsupp : ∀ T T', (∀ y, y < N → T y = T' y) → F T = F T'

/-- The table that is one at `y` and zero elsewhere. -/
def dlt (y : Nat) : Nat → E := fun z => if z = y then one else zero

/-- `Σ_{y < N} W y · T y`. -/
def wsum (W T : Nat → E) (N : Nat) : E := sumTo (fun y => mul (W y) (T y)) N

theorem Lin.at_zero {N : Nat} {F : (Nat → E) → E} (h : Lin N F) : F (fun _ => zero) = zero := by
  have e := h.hsmul zero (fun _ => zero)
  simp only [LawfulCommRing.zero_mul] at e
  exact e

theorem Lin.family {N : Nat} {F : (Nat → E) → E} (h : Lin N F) (T : Nat → E) : ∀ M,
    F (fun z => sumTo (fun y => mul (T y) (dlt y z)) M) = sumTo (fun y => mul (T y) (F (dlt y))) M
  | 0 => h.at_zero
  | M + 1 => by
    show F (fun z => add (sumTo (fun y => mul (T y) (dlt y z)) M) (mul (T M) (dlt M z))) =
      add (sumTo (fun y => mul (T y) (F (dlt y))) M) (mul (T M) (F (dlt M)))
    rw [h.hadd, Lin.family h T M, h.hsmul]

theorem sumTo_dlt (T : Nat → E) (z : Nat) : ∀ M,
    sumTo (fun y => mul (T y) (dlt y z)) M = if z < M then T z else zero
  | 0 => by simp [sumTo]
  | M + 1 => by
    show add (sumTo (fun y => mul (T y) (dlt y z)) M) (mul (T M) (dlt M z)) = _
    rw [sumTo_dlt T z M]
    unfold dlt
    by_cases h1 : z < M
    · rw [if_pos h1, if_neg (show z ≠ M by omega), LawfulCommRing.mul_zero, LawfulCommRing.add_zero, if_pos (by omega)]
    · by_cases h2 : z = M
      · subst h2; rw [if_neg h1, if_pos rfl, LawfulCommRing.mul_one, LawfulCommRing.zero_add, if_pos (by omega)]
      · rw [if_neg h1, if_neg h2, LawfulCommRing.mul_zero, LawfulCommRing.add_zero, if_neg (by omega)]

/-- **A linear function of the table is a weighted sum of its cells**, the weight of cell `y` its value on `dlt y`. -/
theorem Lin.expand {N : Nat} {F : (Nat → E) → E} (h : Lin N F) (T : Nat → E) :
    F T = wsum (fun y => F (dlt y)) T N := by
  rw [h.hsupp T (fun z => sumTo (fun y => mul (T y) (dlt y z)) N) (fun y hy => by rw [sumTo_dlt, if_pos hy]), h.family T N]
  exact sumTo_congr N fun y _ => LawfulCommRing.mul_comm _ _

theorem linCell {N a : Nat} (ha : a < N) : Lin N (fun T : Nat → E => T a) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h a ha⟩

theorem linZero (N : Nat) : Lin N (fun _ : Nat → E => (zero : E)) :=
  ⟨fun _ _ => (LawfulCommRing.add_zero _).symm, fun _ _ => (LawfulCommRing.mul_zero _).symm, fun _ _ _ => rfl⟩

theorem linAdd {N : Nat} {F G : (Nat → E) → E} (hF : Lin N F) (hG : Lin N G) : Lin N (fun T => add (F T) (G T)) :=
  ⟨fun T T' => by rw [hF.hadd, hG.hadd, add_add_add_comm],
   fun c T => by rw [hF.hsmul, hG.hsmul, ← left_distrib],
   fun T T' h => by rw [hF.hsupp T T' h, hG.hsupp T T' h]⟩

theorem linSmul {N : Nat} (c : E) {F : (Nat → E) → E} (hF : Lin N F) : Lin N (fun T => mul c (F T)) :=
  ⟨fun T T' => by rw [hF.hadd, left_distrib],
   fun d T => by rw [hF.hsmul, ← mul_assoc, ← mul_assoc, mul_comm c d],
   fun T T' h => by rw [hF.hsupp T T' h]⟩

theorem linIte {N : Nat} (p : Prop) [Decidable p] {F G : (Nat → E) → E} (hF : p → Lin N F) (hG : ¬ p → Lin N G) :
    Lin N (fun T => if p then F T else G T) := by
  by_cases hp : p
  · simp only [if_pos hp]; exact hF hp
  · simp only [if_neg hp]; exact hG hp

theorem linSum {N : Nat} (F : Nat → (Nat → E) → E) : ∀ m, (∀ i, i < m → Lin N (F i)) →
    Lin N (fun T => sumTo (fun i => F i T) m)
  | 0, _ => linZero N
  | m + 1, h => linAdd (linSum F m fun i hi => h i (by omega)) (h m (by omega))

/-- The extension at `rs` of a table each of whose first `2^rs.length` entries is linear. -/
theorem linMle {N : Nat} (G : (Nat → E) → Nat → E) (rs : List E) (h : ∀ i, i < 2 ^ rs.length → Lin N (fun T => G T i)) :
    Lin N (fun T => mle (G T) rs) := by
  have e : (fun T => mle (G T) rs) = fun T => sumTo (fun i => mul (eqTab rs i) (G T i)) (2 ^ rs.length) :=
    funext fun T => (sum_eq_mul_eq_mle rs (G T)).symm
  rw [e]
  exact linSum (fun i T => mul (eqTab rs i) (G T i)) _ fun i hi => linSmul _ (h i hi)

/-- The combination by powers of `γ` of linear functions. -/
theorem linCombine {N : Nat} (γ : E) : ∀ fs : List ((Nat → E) → E), (∀ f ∈ fs, Lin N f) →
    Lin N (fun T => combine γ (fs.map fun f => f T))
  | [], _ => linZero N
  | f :: fs, h => by
    have hf := h f List.mem_cons_self
    have hfs := linCombine γ fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact linAdd hf (linSmul γ hfs)

end Lin

/-! ## The functions `truthsH` names are linear -/

section Truths

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- What the opening's check needs of the coins and the circuit for its functions to be of the table's cells: no point
has more coordinates than the table it is a point of, at most twelve pairs of address bits, at least 32 rows, and the
columns' 64 rows in the table. -/
structure Fits (k nch : Nat) (cols : Option (Nat × Nat)) (c : CoinsH E) : Prop where
  zeta : c.zeta.length ≤ 11 + k
  z : c.z.length ≤ 11 + k
  r : c.r.length ≤ k
  s : c.s.length ≤ k + 5
  r2 : c.r2.length ≤ k
  zh : c.zh.length ≤ 11 + k
  kappa : c.kappa.length ≤ 14
  nch : nch ≤ 12
  k5 : 5 ≤ k
  cols : ∀ D R, cols = some (D, R) → D + 64 ≤ 2 ^ k ∧ R + 64 ≤ 2 ^ k

theorem cellAt_lt11 {k r b u : Nat} (hr : r < 2 ^ k) (hb : b < 32) (hu : u < 64) : cellAt r b u < 2 ^ (11 + k) := by
  rw [Nat.pow_add, show (2 : Nat) ^ 11 = 2048 from rfl]
  unfold cellAt
  omega

theorem pow_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

theorem linBlock {k r b : Nat} (β : E) (hr : r < 2 ^ k) (hb : b < 32) :
    Lin (2 ^ (11 + k)) (fun T : Nat → E => blockAt T β r b) := by
  unfold blockAt
  exact linSum (fun u T => mul (ringPow β u) (T (cellAt r b u))) 64 fun u hu => linSmul _ (linCell (cellAt_lt11 hr hb hu))

theorem linVal {k r : Nat} (β : E) (hr : r < 2 ^ k) : Lin (2 ^ (11 + k)) (fun T : Nat → E => valE T β r) := by
  unfold valE comb3
  exact linAdd (linBlock β hr (by decide)) (linAdd (linSmul _ (linBlock β hr (by decide))) (linSmul _ (linBlock β hr (by decide))))

theorem linQuot {k r : Nat} (β : E) (hr : r < 2 ^ k) : Lin (2 ^ (11 + k)) (fun T : Nat → E => quotE T β r) := by
  unfold quotE comb3
  exact linAdd (linBlock β hr (by decide)) (linAdd (linSmul _ (linBlock β hr (by decide))) (linSmul _ (linBlock β hr (by decide))))

theorem linCarry {k r e : Nat} (β : E) (hr : r < 2 ^ k) (he : e < 3) :
    Lin (2 ^ (11 + k)) (fun T : Nat → E => carryE T β r e) := by
  unfold carryE
  refine linAdd (linSum (fun j T => mul (natToRing (2 * 5 ^ j))
      (add (blockAt T β r (6 + 6 * e + 2 * j)) (mul (ringPow β 64) (blockAt T β r (6 + 6 * e + 2 * j + 1))))) 3
    fun j hj => linSmul _ (linAdd (linBlock β hr (by omega)) (linSmul _ (linBlock β hr (by omega))))) ?_
  exact linIte (e = 0) (fun _ => linZero _) fun _ => linSmul _ (linBlock β hr (by omega))

theorem linCarries {k r : Nat} (β : E) (hr : r < 2 ^ k) : Lin (2 ^ (11 + k)) (fun T : Nat → E => carriesE T β r) := by
  unfold carriesE comb3
  exact linAdd (linCarry β hr (by decide)) (linAdd (linSmul _ (linCarry β hr (by decide))) (linSmul _ (linCarry β hr (by decide))))

theorem linMem {k s : Nat} (β : E) (i : Nat) (hs : s < 2 ^ (k + 5)) : Lin (2 ^ (11 + k)) (fun T : Nat → E => memAt T β i s) := by
  have hr : s / 32 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_add] at hs; omega)
  unfold memAt
  exact linIte _ (fun h => linBlock β hr h) fun _ => linZero _

theorem linEC {k nch r t c : Nat} (s : List E) (hn : nch ≤ 12) (hr : r < 2 ^ k) (ht : t < 4) (hc : c < nch) :
    Lin (2 ^ (11 + k)) (fun T : Nat → E => eC T s t c r) := by
  unfold eC
  refine linSum (fun j T => mul (chunkW s c j) (T (hotCell r t c j))) 4 fun j hj => linSmul _ (linCell ?_)
  unfold hotCell
  exact cellAt_lt11 hr (by omega) (by omega)

theorem linPubRows {k : Nat} (β : E) (ξ : List E) (hk : 5 ≤ k) : Lin (2 ^ (11 + k)) (fun T : Nat → E => pubRowsE T β ξ) := by
  have h32 : 32 ≤ 2 ^ k := pow_le_of_le hk
  unfold pubRowsE
  exact linSum (fun j T => mul (eqTab ξ j) (valE T β (16 + j))) 16 fun j hj => linSmul _ (linVal β (by omega))

theorem hCell_lt11 (k y : Nat) : hCell k y < 2 ^ (11 + k) :=
  cellAt_lt11 (rev_lt k _) (hWord_lt k y) (hPlace_lt k y)

/-- The linear functions of `truthsH`, as functions of the table. -/
def truthFns (k nch : Nat) (cols : Option (Nat × Nat)) (c : CoinsH E) : List ((Nat → E) → E) :=
  [fun T => mle T c.zeta, fun T => mle T c.z, fun T => mle (valE T c.beta) c.r, fun T => mle (quotE T c.beta) c.r,
    fun T => mle (carriesE T c.beta) c.r, fun T => mle (kapE T c.beta) c.r, fun T => mle (svE T) c.r,
    fun T => mle (cpE T) c.r, fun T => mle (cmE T) c.r, fun T => mle (memAt T c.beta 0) c.s,
    fun T => mle (memAt T c.beta 1) c.s, fun T => mle (memAt T c.beta 2) c.s] ++
  ((List.range (4 * nch)).map fun i => fun T => mle (eC T c.s (i / nch) (i % nch)) c.r2) ++
  [fun T => pubRowsE T c.beta c.xi] ++
  ((fun T => mle (rawE T) c.r) :: ((List.range nReads).map fun j => fun T => mle (hashReadTab k T j) c.zh) ++
    match cols with
    | none => []
    | some (D, R) => [fun T => mle (colL D T) c.kappa, fun T => mle (colR R T) c.kappa])

theorem truthsH_eq (k nch : Nat) (cols : Option (Nat × Nat)) (c : CoinsH E) (T : Nat → E) :
    truthsH k nch T cols c = (truthFns k nch cols c).map fun f => f T := by
  cases cols with
  | none => simp [truthsH, truthsW, truthFns, List.map_append, List.map_map, Function.comp_def]
  | some dr => obtain ⟨D, R⟩ := dr; simp [truthsH, truthsW, truthFns, List.map_append, List.map_map, Function.comp_def]

theorem truthFns_lin {k nch : Nat} {cols : Option (Nat × Nat)} {c : CoinsH E} (hf : Fits k nch cols c) :
    ∀ f ∈ truthFns k nch cols c, Lin (2 ^ (11 + k)) f := by
  have hN (n : Nat) (h : n ≤ 11 + k) (i : Nat) (hi : i < 2 ^ n) : i < 2 ^ (11 + k) :=
    Nat.lt_of_lt_of_le hi (pow_le_of_le h)
  have hR (i : Nat) (hi : i < 2 ^ c.r.length) : i < 2 ^ k := Nat.lt_of_lt_of_le hi (pow_le_of_le hf.r)
  have h32 : 32 ≤ 2 ^ k := pow_le_of_le hf.k5
  intro f hfm
  rcases List.mem_append.mp hfm with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
        · exact linMle (fun T => T) _ fun i hi => linCell (hN _ hf.zeta i hi)
        · exact linMle (fun T => T) _ fun i hi => linCell (hN _ hf.z i hi)
        · exact linMle (fun T => valE T c.beta) _ fun i hi => linVal _ (hR i hi)
        · exact linMle (fun T => quotE T c.beta) _ fun i hi => linQuot _ (hR i hi)
        · exact linMle (fun T => carriesE T c.beta) _ fun i hi => linCarries _ (hR i hi)
        · exact linMle (fun T => kapE T c.beta) _ fun i hi => linBlock _ (hR i hi) (by decide)
        · exact linMle (fun T => svE T) _ fun i hi => linCell (cellAt_lt11 (hR i hi) (by decide) (by decide))
        · exact linMle (fun T => cpE T) _ fun i hi => linCell (cellAt_lt11 (hR i hi) (by decide) (by decide))
        · exact linMle (fun T => cmE T) _ fun i hi => linCell (cellAt_lt11 (hR i hi) (by decide) (by decide))
        · exact linMle (fun T => memAt T c.beta 0) _ fun i hi =>
            linMem _ 0 (Nat.lt_of_lt_of_le hi (pow_le_of_le (by have := hf.s; omega)))
        · exact linMle (fun T => memAt T c.beta 1) _ fun i hi =>
            linMem _ 1 (Nat.lt_of_lt_of_le hi (pow_le_of_le (by have := hf.s; omega)))
        · exact linMle (fun T => memAt T c.beta 2) _ fun i hi =>
            linMem _ 2 (Nat.lt_of_lt_of_le hi (pow_le_of_le (by have := hf.s; omega)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        rw [List.mem_range] at hi
        have hnch : 0 < nch := by
          rcases Nat.eq_zero_or_pos nch with h0 | h0
          · subst h0; simp at hi
          · exact h0
        exact linMle (fun T => eC T c.s (i / nch) (i % nch)) _ fun r hr =>
          linEC _ hf.nch (Nat.lt_of_lt_of_le hr (pow_le_of_le hf.r2))
            (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)) (Nat.mod_lt _ hnch)
    · rw [List.mem_singleton] at h
      subst h
      exact linPubRows _ _ hf.k5
  · rcases List.mem_cons.mp h with h | h
    · subst h
      exact linMle (fun T => rawE T) _ fun i hi => linCell (cellAt_lt11 (hR i hi) (by decide) (by decide))
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
        exact linMle (fun T => hashReadTab k T j) _ fun y hy => linCell (hashRead_lt j k _ (hCell_lt11 k y))
      · cases hc : cols with
        | none => rw [hc] at h; simp at h
        | some dr =>
          obtain ⟨D, R⟩ := dr
          obtain ⟨hD, hR'⟩ := hf.cols D R hc
          rw [hc] at h
          have hx (x : Nat) (hx : x < 2 ^ c.kappa.length) : x < 2 ^ 14 := Nat.lt_of_lt_of_le hx (pow_le_of_le hf.kappa)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · refine linMle (fun T => colL D T) _ fun x hx' => ?_
            unfold colL
            have := hx x hx'
            exact linIte _ (fun h3 => linCell (cellAt_lt11 (by have := Nat.mod_lt x (show 0 < 64 by decide); omega)
              (by omega) (Nat.mod_lt _ (by decide)))) fun _ => linZero _
          · refine linMle (fun T => colR R T) _ fun x hx' => ?_
            unfold colR
            have := hx x hx'
            exact linIte _ (fun h3 => linCell (cellAt_lt11 (by have := Nat.mod_lt (x / 64) (show 0 < 64 by decide); omega)
              (by omega) (Nat.mod_lt _ (by decide)))) fun _ => linZero _

/-- The combination of `truthsH` is a linear function of the table's cells. -/
theorem truthsH_lin {k nch : Nat} {cols : Option (Nat × Nat)} {c : CoinsH E} (hf : Fits k nch cols c) :
    Lin (2 ^ (11 + k)) (fun T => combine c.gamma (truthsH k nch T cols c)) := by
  have e : (fun T => combine c.gamma (truthsH k nch T cols c)) =
      fun T => combine c.gamma ((truthFns k nch cols c).map fun f => f T) := funext fun T => by rw [truthsH_eq]
  rw [e]
  exact linCombine _ _ (truthFns_lin hf)

/-- **The weight of cell `y`** in the opened claim: the combination of `truthsH` on the table that is one at `y`. -/
def weightH (k nch : Nat) (cols : Option (Nat × Nat)) (c : CoinsH E) (y : Nat) : E :=
  combine c.gamma (truthsH k nch (dlt y) cols c)

/-- **The combination of what the opening is said to be is one weighted sum of the cells.** -/
theorem combine_truthsH {k nch : Nat} {cols : Option (Nat × Nat)} {c : CoinsH E} (hf : Fits k nch cols c) (T : Nat → E) :
    combine c.gamma (truthsH k nch T cols c) = wsum (weightH k nch cols c) T (2 ^ (11 + k)) :=
  (truthsH_lin hf).expand T

/-- **What `AcceptsH` takes as true of the table**: its field `opened` says exactly that the claim the opening starts
from, the combined value, is `Σ_y weightH y · T y` over the table's cells. -/
theorem opened_iff {k nch : Nat} {pub : Nat → Limbs} {cols : Option (Nat × Nat)} {c : CoinsH E} (p : SentH E)
    (hf : Fits k nch cols c) (T : Nat → E) :
    combine c.gamma (valuesH nch pub cols c p) = combine c.gamma (truthsH k nch T cols c) ↔
      combine c.gamma (valuesH nch pub cols c p) = wsum (weightH k nch cols c) T (2 ^ (11 + k)) := by
  rw [combine_truthsH hf]

end Truths

end Dsig.LastProof

#assert_std_axioms Dsig.LastProof.Lin.expand Dsig.LastProof.truthsH_lin Dsig.LastProof.combine_truthsH Dsig.LastProof.opened_iff
