import Dsig.Piop.Core
import Dsig.BinField.BinExt
import Dsig.BinField.ChallengeField
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.LinearCapabilityChannel` — Char-2 UFD Linear Capability Channel Soundness & Additive LogUp Forgery Refuters

Formalizes the zero-column linear capability channel (`dsig-slab/src/channel.rs`, `ChannelCo`)
over characteristic-2 extension fields (`GF(2^320)` = `Dsig.BinField.BinExt320`):

1. **Characteristic-2 Additive LogUp Forgery Refuters (`P_forge = 1`):**
   * `double_mint_char2_logup_forges`: over any field `F` with `1 + 1 = 0`, fabricating two
     identical unminted capabilities `[xStar, xStar]` cancels `(γ + xStar)⁻¹ + (γ + xStar)⁻¹ = 0`
     for EVERY challenge `γ : F`, colliding with `[]` while failing multiset equality.
   * `triple_spend_char2_logup_forges`: even when emitted capabilities are duplicate-free (`[v]`),
     consuming `v` three times (`[v, v, v]`) satisfies `logUpSum γ [v] = logUpSum γ [v, v, v]` for
     EVERY challenge `γ : F` because `1 + 1 + 1 = 1` in characteristic 2.
2. **Multiplicative `F[γ]` UFD Grand-Product Multiset Soundness:**
   * `ufd_grand_product_multiset_sound`: over any `LawfulIntegralDomain F` (including `BinExt320`),
     `capChannelPoly emits = capChannelPoly recvs ↔ (activeCaps emits).Perm (activeCaps recvs)`
     (and exact `ℕ`-multiplicity conservation `ufd_grand_product_exact_count`).
   * `linear_capability_no_double_spend_or_unminted`: when minted capabilities have unique IDs
     (`Nodup`), exact UFD balance enforces no unminted consumption, no double-spend, and no silent
     capability leak.
   * `ufd_channel_eval_sound_bound` / `ufd_channel_eval_sound_bound_field`: constructive
     Schwartz–Zippel bound `≤ max |active emits| |active recvs| / 2^bits` on random `γ` from a
     challenge field (`GF(2^320)` or `GF(2^192)`).
   * `ufd_rejects_double_mint` and `ufd_rejects_triple_spend`: direct polynomial separation and
     concrete `≤ 2 / 2^320`, `≤ 3 / 2^320` evaluation error bounds on the exact attacks that break
     char-2 LogUp with probability `1`.
   * `multiport_grand_product_eq_flatten` and `onePad_rows_preserve_product`: unequal-depth
     multi-port batching and `OnePad` disabled-row padding preserve exact grand products.
-/

namespace Dsig.Piop.LinearCapabilityChannel

open Dsig.Piop Dsig.BinField

set_option autoImplicit false

/-! ## 1. Characteristic-2 Algebra & `BinExt320` -/

/-- `BinExt320 = GF(2^320)` has characteristic 2 (`1 + 1 = 0`). -/
theorem binExt320_char2 :
    CommRingOps.add (CommRingOps.one : BinExt320) CommRingOps.one = CommRingOps.zero := by
  decide

/-- In any commutative ring of characteristic 2, every element is its own additive inverse (`a + a = 0`). -/
theorem char2_add_self {F : Type} [LawfulCommRing F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero) (a : F) :
    CommRingOps.add a a = CommRingOps.zero := by
  have h1 : CommRingOps.add a a =
      CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one) a := by
    rw [LawfulCommRing.right_distrib, LawfulCommRing.one_mul]
  rw [h1, hchar2, LawfulCommRing.zero_mul]

/-- In any commutative ring of characteristic 2, `a + (a + a) = a` (triple addition collapses to single). -/
theorem char2_add_triple {F : Type} [LawfulCommRing F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero) (a : F) :
    CommRingOps.add a (CommRingOps.add a a) = a := by
  rw [char2_add_self hchar2 a, LawfulCommRing.add_zero]

/-! ## 2. Naive Characteristic-2 Additive LogUp Forgery Refuters (`P_forge = 1`) -/

/-- Naive additive logarithmic-derivative (LogUp) sum `∑_{x ∈ xs} (γ + x)⁻¹` over any `LawfulField F`. -/
def logUpSum {F : Type} [LawfulField F] (γ : F) : List F → F
  | [] => CommRingOps.zero
  | x :: xs => CommRingOps.add (LawfulField.inv (CommRingOps.add γ x)) (logUpSum γ xs)

/-- In characteristic 2, prepending any duplicated capability `[x, x]` leaves `logUpSum` unchanged. -/
theorem logUpSum_cons_dup_char2 {F : Type} [LawfulField F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero)
    (γ x : F) (xs : List F) :
    logUpSum γ (x :: x :: xs) = logUpSum γ xs := by
  simp only [logUpSum, ← LawfulCommRing.add_assoc, char2_add_self hchar2, LawfulCommRing.zero_add]

/-- **Double-Mint Forgery on Naive Char-2 Additive LogUp (`double_mint_char2_logup_forges`).**
Over any field `F` with `1 + 1 = 0`, a cheating prover fabricates an unminted capability `xStar`
twice (`recvs = [xStar, xStar]`, `emits = []`): the additive LogUp sums match identically (`0 = 0`)
for EVERY verifier challenge `γ : F` (forgery probability `1`), even though `recvs` is not a
permutation of `emits` and consumes `xStar` twice with zero emissions. -/
theorem double_mint_char2_logup_forges {F : Type} [LawfulField F] [DecidableEq F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero)
    (xStar : F) :
    (∀ γ : F, logUpSum γ ([] : List F) = logUpSum γ [xStar, xStar]) ∧
    ¬ ([] : List F).Perm [xStar, xStar] ∧
    ([xStar, xStar].count xStar = 2 ∧ ([] : List F).count xStar = 0) := by
  refine ⟨fun γ => ?_, ?_, ?_, rfl⟩
  · simp only [logUpSum, LawfulCommRing.add_zero]
    exact (char2_add_self hchar2 (LawfulField.inv (CommRingOps.add γ xStar))).symm
  · intro hperm
    have hlen := hperm.length_eq
    simp at hlen
  · simp

/-- Concrete `BinExt320 = GF(2^320)` specialization of `double_mint_char2_logup_forges`. -/
theorem double_mint_binExt320_logup_forges (xStar : BinExt320) :
    (∀ γ : BinExt320, logUpSum γ ([] : List BinExt320) = logUpSum γ [xStar, xStar]) ∧
    ¬ ([] : List BinExt320).Perm [xStar, xStar] ∧
    ([xStar, xStar].count xStar = 2 ∧ ([] : List BinExt320).count xStar = 0) :=
  double_mint_char2_logup_forges binExt320_char2 xStar

/-- **Triple-Spend Forgery on Naive Char-2 Additive LogUp (`triple_spend_char2_logup_forges`).**
Even when emitted capabilities are strictly duplicate-free (`[v].Nodup`, modeling unique birth IDs
`cap_id`), consuming a single honest capability `v` THREE times (`recvs = [v, v, v]`) satisfies
`logUpSum γ [v] = logUpSum γ [v, v, v]` for EVERY verifier challenge `γ : F` (forgery probability `1`),
while failing multiset balance (`count v` is `1` vs `3`). -/
theorem triple_spend_char2_logup_forges {F : Type} [LawfulField F] [DecidableEq F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero)
    (v : F) :
    ([v] : List F).Nodup ∧
    (∀ γ : F, logUpSum γ [v] = logUpSum γ [v, v, v]) ∧
    ¬ ([v] : List F).Perm [v, v, v] ∧
    ([v].count v = 1 ∧ [v, v, v].count v = 3) := by
  refine ⟨by simp, fun γ => ?_, ?_, ?_, ?_⟩
  · simp only [logUpSum, LawfulCommRing.add_zero]
    exact (char2_add_triple hchar2 (LawfulField.inv (CommRingOps.add γ v))).symm
  · intro hperm
    have hlen := hperm.length_eq
    simp at hlen
  · simp
  · simp

/-- Concrete `BinExt320 = GF(2^320)` specialization of `triple_spend_char2_logup_forges`. -/
theorem triple_spend_binExt320_logup_forges (v : BinExt320) :
    ([v] : List BinExt320).Nodup ∧
    (∀ γ : BinExt320, logUpSum γ [v] = logUpSum γ [v, v, v]) ∧
    ¬ ([v] : List BinExt320).Perm [v, v, v] ∧
    ([v].count v = 1 ∧ [v, v, v].count v = 3) :=
  triple_spend_char2_logup_forges binExt320_char2 v

/-! ## 3. Zero-Column Multiplicative UFD Linear-Capability Channel (`ChannelCo`) -/

/-- A committed host-segment row `(en, tuple)` read in-place by `ChannelCo`. -/
abbrev CapRow (F : Type) := Bool × F

/-- Filter rows down to the active multiset of enabled capability tuples (`en = true`). -/
def activeCaps {F : Type} : List (CapRow F) → List F
  | [] => []
  | (false, _) :: rest => activeCaps rest
  | (true, t) :: rest => t :: activeCaps rest

/-- Unspecialized multiplicative grand-product polynomial `∏_{en_i} (X + tuple_i)` in `UniPoly F`.
Disabled rows (`en = false`) and inactive regions (`[]`) multiply by the identity `1`. -/
def capChannelPoly {F : Type} [CommRingOps F] : List (CapRow F) → UniPoly F
  | [] => ⟨[CommRingOps.one]⟩
  | (false, _) :: rest => capChannelPoly rest
  | (true, t) :: rest => mulLinFactor (CommRingOps.neg t) (capChannelPoly rest)

/-- Evaluated multiplicative grand product `∏_{en_i} (γ + tuple_i)` at challenge `γ : F`. -/
def evalCapProduct {F : Type} [CommRingOps F] (γ : F) : List (CapRow F) → F
  | [] => CommRingOps.one
  | (false, _) :: rest => evalCapProduct γ rest
  | (true, t) :: rest => CommRingOps.mul (CommRingOps.add γ t) (evalCapProduct γ rest)

@[simp] theorem activeCaps_nil {F : Type} : activeCaps ([] : List (CapRow F)) = [] := rfl
@[simp] theorem activeCaps_false {F : Type} (t : F) (rest : List (CapRow F)) :
    activeCaps ((false, t) :: rest) = activeCaps rest := rfl
@[simp] theorem activeCaps_true {F : Type} (t : F) (rest : List (CapRow F)) :
    activeCaps ((true, t) :: rest) = t :: activeCaps rest := rfl

theorem activeCaps_append {F : Type} : ∀ (xs ys : List (CapRow F)),
    activeCaps (xs ++ ys) = activeCaps xs ++ activeCaps ys
  | [], _ => rfl
  | (false, _) :: xs, ys => activeCaps_append xs ys
  | (true, t) :: xs, ys => by simp [activeCaps, activeCaps_append xs ys]

theorem capChannelPoly_all_disabled {F : Type} [CommRingOps F] :
    ∀ rows : List (CapRow F), (∀ r ∈ rows, r.1 = false) →
      capChannelPoly rows = ⟨[CommRingOps.one]⟩
  | [], _ => rfl
  | (false, _) :: rest, h =>
    capChannelPoly_all_disabled rest (fun r hr => h r (List.mem_cons_of_mem _ hr))
  | (true, _) :: _, h => by
    have h0 := h (true, _) List.mem_cons_self
    cases h0

theorem capChannelPoly_eq_charPoly_neg {F : Type} [CommRingOps F] :
    ∀ rows : List (CapRow F),
      capChannelPoly rows = charPoly ((activeCaps rows).map CommRingOps.neg)
  | [] => rfl
  | (false, _) :: rest => capChannelPoly_eq_charPoly_neg rest
  | (true, t) :: rest => by
    simp only [capChannelPoly, activeCaps, List.map_cons, charPoly]
    rw [capChannelPoly_eq_charPoly_neg rest]

theorem capChannelPoly_eval {F : Type} [LawfulCommRing F] (γ : F) :
    ∀ rows : List (CapRow F), (capChannelPoly rows).eval γ = evalCapProduct γ rows
  | [] => by
    simp [capChannelPoly, evalCapProduct, UniPoly.eval, UniPoly.evalCoeffs,
      LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | (false, _) :: rest => capChannelPoly_eval γ rest
  | (true, t) :: rest => by
    simp only [capChannelPoly, evalCapProduct]
    rw [eval_mulLinFactor, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_neg,
      capChannelPoly_eval γ rest]

theorem evalCapProduct_append {F : Type} [LawfulCommRing F] (γ : F) :
    ∀ (xs ys : List (CapRow F)),
      evalCapProduct γ (xs ++ ys) = CommRingOps.mul (evalCapProduct γ xs) (evalCapProduct γ ys)
  | [], ys => by simp [evalCapProduct, LawfulCommRing.one_mul]
  | (false, _) :: xs, ys => by simp [evalCapProduct, evalCapProduct_append γ xs ys]
  | (true, t) :: xs, ys => by
    simp only [List.cons_append, evalCapProduct, evalCapProduct_append γ xs ys,
      LawfulCommRing.mul_assoc]

theorem evalCapProduct_all_disabled {F : Type} [CommRingOps F] (γ : F) :
    ∀ rows : List (CapRow F), (∀ r ∈ rows, r.1 = false) → evalCapProduct γ rows = CommRingOps.one
  | [], _ => rfl
  | (false, _) :: rest, h =>
    evalCapProduct_all_disabled γ rest (fun r hr => h r (List.mem_cons_of_mem _ hr))
  | (true, _) :: _, h => by
    have h0 := h (true, _) List.mem_cons_self
    cases h0

/-- Padding a port with arbitrary disabled rows (`OnePad` leaf factor `1`) preserves the channel
product identically. -/
theorem onePad_rows_preserve_product {F : Type} [LawfulCommRing F] (γ : F)
    (rows pad : List (CapRow F)) (hpad : ∀ r ∈ pad, r.1 = false) :
    evalCapProduct γ (rows ++ pad) = evalCapProduct γ rows := by
  rw [evalCapProduct_append, evalCapProduct_all_disabled γ pad hpad, LawfulCommRing.mul_one]

/-- Multiplying per-port grand products across unequal-depth ports equals the flattened channel
grand product (models `ChannelCo`'s batched `OnePad_ν` ragged GKR walk across active ports). -/
def multiPortProduct {F : Type} [CommRingOps F] (γ : F) : List (List (CapRow F)) → F
  | [] => CommRingOps.one
  | port :: rest => CommRingOps.mul (evalCapProduct γ port) (multiPortProduct γ rest)

theorem multiport_grand_product_eq_flatten {F : Type} [LawfulCommRing F] (γ : F) :
    ∀ ports : List (List (CapRow F)),
      multiPortProduct γ ports = evalCapProduct γ ports.flatten
  | [] => rfl
  | port :: rest => by
    simp only [multiPortProduct, List.flatten_cons, evalCapProduct_append,
      multiport_grand_product_eq_flatten γ rest]

private theorem perm_map_neg_iff {F : Type} [LawfulCommRing F] (xs ys : List F) :
    (xs.map CommRingOps.neg).Perm (ys.map CommRingOps.neg) ↔ xs.Perm ys := by
  constructor
  · intro h
    have h2 := h.map CommRingOps.neg
    have hinv : ∀ l : List F, (l.map CommRingOps.neg).map CommRingOps.neg = l := fun l => by
      rw [List.map_map]
      have hfn : (CommRingOps.neg (R := F) ∘ CommRingOps.neg) = id := by
        funext z; exact LawfulCommRing.neg_neg z
      rw [hfn, List.map_id]
    rwa [hinv xs, hinv ys] at h2
  · intro h
    exact h.map CommRingOps.neg

/-- **Multiplicative UFD Grand-Product Multiset Soundness (`ufd_grand_product_multiset_sound`).**
Over ANY integral domain `F` (including characteristic-2 `BinExt320`), equality of unspecialized
grand-product polynomials `∏_{en} (X + a) = ∏_{en} (X + b)` holds **if and only if** the multiset
of active emitted capabilities is a permutation of the active received capabilities (`Perm`). -/
theorem ufd_grand_product_multiset_sound {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (CapRow F)) :
    capChannelPoly emits = capChannelPoly recvs ↔
      (activeCaps emits).Perm (activeCaps recvs) := by
  rw [capChannelPoly_eq_charPoly_neg, capChannelPoly_eq_charPoly_neg,
    charPoly_eq_iff_perm, perm_map_neg_iff]

/-- Exact `ℕ`-multiplicity conservation: zero mod-2 wraparound in any characteristic. -/
theorem ufd_grand_product_exact_count {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (CapRow F)) :
    capChannelPoly emits = capChannelPoly recvs ↔
      ∀ x : F, (activeCaps emits).count x = (activeCaps recvs).count x := by
  rw [ufd_grand_product_multiset_sound, List.perm_iff_count]

/-- **Linear Capability Enforcement (`linear_capability_no_double_spend_or_unminted`).**
When every minted capability carries a unique birth identifier (`(activeCaps emits).Nodup`), exact
UFD channel balance enforces strict linearity:
1. No unminted consumption (`∀ x ∈ activeCaps recvs, x ∈ activeCaps emits`),
2. No double-spend (`(activeCaps recvs).Nodup`),
3. Exact-once consumption (`∀ x, (activeCaps recvs).count x = if x ∈ activeCaps emits then 1 else 0`),
4. No silent capability leak (`∀ x ∈ activeCaps emits, x ∈ activeCaps recvs`). -/
private theorem count_eq_one_of_nodup_mem {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x : α}, l.Nodup → x ∈ l → l.count x = 1
  | [], _, _, hmem => nomatch hmem
  | y :: ys, x, hnd, hmem => by
    have ⟨hy_not_in, hys_nd⟩ := List.nodup_cons.mp hnd
    by_cases hxy : y = x
    · subst hxy
      simp [List.count_cons_self, List.count_eq_zero_of_not_mem hy_not_in]
    · have hmem' : x ∈ ys := by
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd rfl hxy
        · exact hrest
      have hne : (y == x) = false := beq_eq_false_iff_ne.mpr hxy
      simp [List.count_cons, hne, count_eq_one_of_nodup_mem hys_nd hmem']

theorem linear_capability_no_double_spend_or_unminted {F : Type}
    [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (CapRow F))
    (huniq : (activeCaps emits).Nodup)
    (hpoly : capChannelPoly emits = capChannelPoly recvs) :
    (∀ x ∈ activeCaps recvs, x ∈ activeCaps emits) ∧
    (activeCaps recvs).Nodup ∧
    (∀ x : F, (activeCaps recvs).count x = if x ∈ activeCaps emits then 1 else 0) ∧
    (∀ x ∈ activeCaps emits, x ∈ activeCaps recvs) := by
  have hperm : (activeCaps emits).Perm (activeCaps recvs) :=
    (ufd_grand_product_multiset_sound emits recvs).mp hpoly
  refine ⟨fun x hx => hperm.mem_iff.mpr hx, hperm.nodup_iff.mp huniq, fun x => ?_,
    fun x hx => hperm.mem_iff.mp hx⟩
  rw [← hperm.count_eq]
  by_cases hmem : x ∈ activeCaps emits
  · simp only [hmem, ↓reduceIte]
    exact count_eq_one_of_nodup_mem huniq hmem
  · simp only [hmem, ↓reduceIte]
    exact List.count_eq_zero_of_not_mem hmem

/-! ## 4. Constructive Schwartz–Zippel Evaluation Soundness Bound & UFD Attack Refuters -/

private theorem charPoly_monic {F : Type} [CommRingOps F] :
    ∀ xs : List F, (charPoly xs).coeffs.getLast? = some CommRingOps.one
  | [] => rfl
  | a :: rest => by
    have ih := charPoly_monic rest
    show (mulLinFactorAux CommRingOps.zero a (charPoly rest).coeffs).getLast? = some CommRingOps.one
    have haux : ∀ (prev : F) (cs : List F),
        cs.getLast? = some CommRingOps.one →
        (mulLinFactorAux prev a cs).getLast? = some CommRingOps.one := by
      intro prev cs
      induction cs generalizing prev with
      | nil => intro h; cases h
      | cons c cs' ihcs =>
        intro hlast
        cases cs' with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          rfl
        | cons c₂ cs'' =>
          have htail : (c₂ :: cs'').getLast? = some CommRingOps.one := by
            simpa [List.getLast?_cons_cons] using hlast
          have hstep := ihcs c htail
          have hne : mulLinFactorAux c a (c₂ :: cs'') ≠ [] := by
            intro he; simp [mulLinFactorAux] at he
          simpa [mulLinFactorAux, List.getLast?_cons, hne] using hstep
    exact haux CommRingOps.zero (charPoly rest).coeffs ih

private theorem capChannelPoly_monic {F : Type} [CommRingOps F] (rows : List (CapRow F)) :
    (capChannelPoly rows).coeffs.getLast? = some CommRingOps.one := by
  rw [capChannelPoly_eq_charPoly_neg]
  exact charPoly_monic _

private theorem capChannelPoly_length {F : Type} [CommRingOps F] (rows : List (CapRow F)) :
    (capChannelPoly rows).coeffs.length = (activeCaps rows).length + 1 := by
  rw [capChannelPoly_eq_charPoly_neg, charPoly_length, List.length_map]

private theorem sub_all_zero_implies_eq_of_monic {F : Type} [LawfulIntegralDomain F]
    {p q : UniPoly F}
    (hp : p.coeffs.getLast? = some CommRingOps.one)
    (hq : q.coeffs.getLast? = some CommRingOps.one)
    (hzero : ∀ c ∈ (p.sub q).coeffs, c = CommRingOps.zero) :
    p = q := by
  cases p with
  | mk ps =>
    cases q with
    | mk qs =>
      congr 1
      have haux : ∀ (xs ys : List F),
          xs.getLast? = some CommRingOps.one →
          ys.getLast? = some CommRingOps.one →
          (∀ c ∈ UniPoly.subCoeffs xs ys, c = CommRingOps.zero) →
          xs = ys := by
        intro xs
        induction xs with
        | nil => intro _ h; cases h
        | cons x xs' ih =>
          intro ys hxs hys hz
          cases ys with
          | nil => cases hys
          | cons y ys' =>
            have hhead : CommRingOps.sub x y = CommRingOps.zero :=
              hz _ (by simp [UniPoly.subCoeffs])
            have hxy : x = y := by
              have h1 := congrArg (fun z => CommRingOps.add z y) hhead
              rw [LawfulCommRing.zero_add, LawfulCommRing.sub_eq_add_neg,
                  LawfulCommRing.add_assoc, LawfulCommRing.add_left_neg,
                  LawfulCommRing.add_zero] at h1
              exact h1
            have htail : ∀ c ∈ UniPoly.subCoeffs xs' ys', c = CommRingOps.zero :=
              fun c hc => hz c (by simp [UniPoly.subCoeffs, hc])
            cases xs' with
            | nil =>
              cases ys' with
              | nil => rw [hxy]
              | cons y₂ ys'' =>
                have hlasty : (y₂ :: ys'').getLast? = some CommRingOps.one := by
                  simpa [List.getLast?_cons_cons] using hys
                have hmem1 : CommRingOps.one ∈ (y₂ :: ys'') := List.mem_of_getLast? hlasty
                have hmemNeg : CommRingOps.neg CommRingOps.one ∈ UniPoly.subCoeffs [] (y₂ :: ys'') := by
                  simp only [UniPoly.subCoeffs, List.mem_map]
                  exact ⟨CommRingOps.one, hmem1, rfl⟩
                have hneg0 : CommRingOps.neg (CommRingOps.one : F) = CommRingOps.zero := htail _ hmemNeg
                have h01 : (CommRingOps.zero : F) = CommRingOps.one := by
                  have := congrArg CommRingOps.neg hneg0
                  rw [LawfulCommRing.neg_neg, LawfulCommRing.neg_zero] at this
                  exact this.symm
                exact absurd h01 LawfulIntegralDomain.zero_ne_one
            | cons x₂ xs'' =>
              cases ys' with
              | nil =>
                have hlastx : (x₂ :: xs'').getLast? = some CommRingOps.one := by
                  simpa [List.getLast?_cons_cons] using hxs
                have hmem1 : CommRingOps.one ∈ (x₂ :: xs'') := List.mem_of_getLast? hlastx
                have h10 : (CommRingOps.one : F) = CommRingOps.zero := by
                  exact htail CommRingOps.one (by simpa [UniPoly.subCoeffs] using hmem1)
                exact absurd h10.symm LawfulIntegralDomain.zero_ne_one
              | cons y₂ ys'' =>
                have hxs' : (x₂ :: xs'').getLast? = some CommRingOps.one := by
                  simpa [List.getLast?_cons_cons] using hxs
                have hys' : (y₂ :: ys'').getLast? = some CommRingOps.one := by
                  simpa [List.getLast?_cons_cons] using hys
                rw [hxy, ih (y₂ :: ys'') hxs' hys' htail]
      exact haux ps qs hp hq hzero

private theorem subCoeffs_length_le {F : Type} [CommRingOps F] :
    ∀ (xs ys : List F), (UniPoly.subCoeffs xs ys).length ≤ max xs.length ys.length
  | [], [] => Nat.le_refl 0
  | x :: xs, [] => by simp [UniPoly.subCoeffs]
  | [], y :: ys => by simp [UniPoly.subCoeffs]
  | x :: xs, y :: ys => by
    simp only [UniPoly.subCoeffs, List.length_cons]
    have ih := subCoeffs_length_le xs ys
    omega

private theorem exists_nonzero_of_not_all_zero {F : Type} [CommRingOps F] [DecidableEq F] :
    ∀ (l : List F), (¬ ∀ c ∈ l, c = CommRingOps.zero) → ∃ c ∈ l, c ≠ CommRingOps.zero
  | [], hall => absurd (fun _ h => nomatch h) hall
  | x :: xs, hall => by
    by_cases hx : x = CommRingOps.zero
    · have hnot : ¬ ∀ c ∈ xs, c = CommRingOps.zero := by
        intro hxs; apply hall; intro c hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact hx
        · exact hxs c hrest
      obtain ⟨c, hcm, hcne⟩ := exists_nonzero_of_not_all_zero xs hnot
      exact ⟨c, List.mem_cons_of_mem x hcm, hcne⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

/-- **Constructive Schwartz–Zippel Channel Soundness Bound (`ufd_channel_eval_sound_bound`).**
Whenever the active emitted and received capability multisets differ, at most
`max (activeCaps emits).length (activeCaps recvs).length` challenges `γ ∈ S` can make the
evaluated grand products collide. -/
theorem ufd_channel_eval_sound_bound {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (CapRow F)) (S : List F) (hS : S.Nodup)
    (hne : ¬ (activeCaps emits).Perm (activeCaps recvs)) :
    (S.filter fun γ => decide (evalCapProduct γ emits = evalCapProduct γ recvs)).length ≤
      max (activeCaps emits).length (activeCaps recvs).length := by
  let p := capChannelPoly emits
  let q := capChannelPoly recvs
  let d := max (activeCaps emits).length (activeCaps recvs).length
  have hlen : (p.sub q).coeffs.length ≤ d + 1 := by
    have hsub : (p.sub q).coeffs.length ≤ max p.coeffs.length q.coeffs.length :=
      subCoeffs_length_le p.coeffs q.coeffs
    have hp : p.coeffs.length = (activeCaps emits).length + 1 := capChannelPoly_length emits
    have hq : q.coeffs.length = (activeCaps recvs).length + 1 := capChannelPoly_length recvs
    rw [hp, hq] at hsub
    omega
  have hnz : ∃ c ∈ (p.sub q).coeffs, c ≠ CommRingOps.zero := by
    apply exists_nonzero_of_not_all_zero
    intro hall
    have hpq : p = q :=
      sub_all_zero_implies_eq_of_monic (capChannelPoly_monic emits) (capChannelPoly_monic recvs) hall
    exact hne ((ufd_grand_product_multiset_sound emits recvs).mp hpq)
  have hsz := schwartzZippel_roots_le_deg d (p.sub q) S hS hlen hnz
  have hfilt : (S.filter fun γ => decide (evalCapProduct γ emits = evalCapProduct γ recvs)) =
      (S.filter fun γ => decide ((p.sub q).eval γ = CommRingOps.zero)) := by
    congr 1; funext γ
    apply decide_eq_decide.mpr
    rw [UniPoly.eval_sub, capChannelPoly_eval, capChannelPoly_eval]
    constructor
    · intro heq; rw [heq, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.add_comm, LawfulCommRing.add_left_neg]
    · intro h0
      have h1 := congrArg (fun z => CommRingOps.add z (evalCapProduct γ recvs)) h0
      rw [LawfulCommRing.zero_add, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.add_assoc,
          LawfulCommRing.add_left_neg, LawfulCommRing.add_zero] at h1
      exact h1
  rw [hfilt]
  exact hsz

/-- At a challenge field (`Dsig.BinField.ChallengeField`: `bin320`, `bin192`): at most
`max |emits| |recvs|` bad challenges out of `2^bits`. -/
theorem ufd_channel_eval_sound_bound_field (F : Dsig.BinField.ChallengeField)
    (emits recvs : List (CapRow F.E))
    (hne : ¬ (activeCaps emits).Perm (activeCaps recvs)) :
    (F.elems.filter fun γ => decide (evalCapProduct γ emits = evalCapProduct γ recvs)).length ≤
      max (activeCaps emits).length (activeCaps recvs).length ∧
    F.elems.length = 2 ^ F.bits :=
  ⟨ufd_channel_eval_sound_bound emits recvs F.elems F.nodup_elems hne, F.length_elems⟩

/-- **Direct UFD Refutation of the Double-Mint Attack (`ufd_rejects_double_mint`).**
In sharp contrast to `double_mint_binExt320_logup_forges` (where naive char-2 LogUp accepts with
probability `1`), `ChannelCo`'s UFD polynomial strictly separates `[]` from `[xStar, xStar]` and
evaluates identically on at most `2` challenges out of `2^320`. -/
theorem ufd_rejects_double_mint (xStar : BinExt320) :
    capChannelPoly ([] : List (CapRow BinExt320)) ≠ capChannelPoly [(true, xStar), (true, xStar)] ∧
    (BinExt320.elems.filter fun γ =>
      decide (evalCapProduct γ ([] : List (CapRow BinExt320)) =
              evalCapProduct γ [(true, xStar), (true, xStar)])).length ≤ 2 := by
  have hne : ¬ (activeCaps ([] : List (CapRow BinExt320))).Perm
      (activeCaps [(true, xStar), (true, xStar)]) := by
    intro hperm
    have hlen := hperm.length_eq
    simp [activeCaps] at hlen
  refine ⟨fun heq => hne ((ufd_grand_product_multiset_sound _ _).mp heq), ?_⟩
  exact Nat.le_trans (ufd_channel_eval_sound_bound_field Dsig.BinField.bin320 [] [(true, xStar), (true, xStar)] hne).1
    (by simp [activeCaps]; exact Nat.le_of_eq rfl)

/-- **Direct UFD Refutation of the Triple-Spend Attack (`ufd_rejects_triple_spend`).**
In sharp contrast to `triple_spend_binExt320_logup_forges` (where naive char-2 LogUp accepts with
probability `1`), `ChannelCo`'s UFD polynomial strictly separates `[v]` from `[v, v, v]` and
evaluates identically on at most `3` challenges out of `2^320`. -/
theorem ufd_rejects_triple_spend (v : BinExt320) :
    capChannelPoly [(true, v)] ≠ capChannelPoly [(true, v), (true, v), (true, v)] ∧
    (BinExt320.elems.filter fun γ =>
      decide (evalCapProduct γ [(true, v)] =
              evalCapProduct γ [(true, v), (true, v), (true, v)])).length ≤ 3 := by
  have hne : ¬ (activeCaps [(true, v)]).Perm (activeCaps [(true, v), (true, v), (true, v)]) := by
    intro hperm
    have hlen := hperm.length_eq
    simp [activeCaps] at hlen
  refine ⟨fun heq => hne ((ufd_grand_product_multiset_sound _ _).mp heq), ?_⟩
  exact Nat.le_trans (ufd_channel_eval_sound_bound_field Dsig.BinField.bin320 [(true, v)] [(true, v), (true, v), (true, v)] hne).1
    (by simp [activeCaps]; exact Nat.le_of_eq rfl)

end Dsig.Piop.LinearCapabilityChannel

#assert_std_axioms
  Dsig.Piop.LinearCapabilityChannel.binExt320_char2
  Dsig.Piop.LinearCapabilityChannel.char2_add_self
  Dsig.Piop.LinearCapabilityChannel.char2_add_triple
  Dsig.Piop.LinearCapabilityChannel.logUpSum_cons_dup_char2
  Dsig.Piop.LinearCapabilityChannel.double_mint_char2_logup_forges
  Dsig.Piop.LinearCapabilityChannel.double_mint_binExt320_logup_forges
  Dsig.Piop.LinearCapabilityChannel.triple_spend_char2_logup_forges
  Dsig.Piop.LinearCapabilityChannel.triple_spend_binExt320_logup_forges
  Dsig.Piop.LinearCapabilityChannel.onePad_rows_preserve_product
  Dsig.Piop.LinearCapabilityChannel.multiport_grand_product_eq_flatten
  Dsig.Piop.LinearCapabilityChannel.ufd_grand_product_multiset_sound
  Dsig.Piop.LinearCapabilityChannel.ufd_grand_product_exact_count
  Dsig.Piop.LinearCapabilityChannel.linear_capability_no_double_spend_or_unminted
  Dsig.Piop.LinearCapabilityChannel.ufd_channel_eval_sound_bound
  Dsig.Piop.LinearCapabilityChannel.ufd_channel_eval_sound_bound_field
  Dsig.Piop.LinearCapabilityChannel.ufd_rejects_double_mint
  Dsig.Piop.LinearCapabilityChannel.ufd_rejects_triple_spend
