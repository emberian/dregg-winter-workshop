import Dsig.Piop.Core
import Dsig.BinField.BinExt
import PanZk.Zkvm.BinExtVole

/-! # Characteristic-2 UFD Multiplicative Channel & Dynamic Procedure Activation Soundness

Static unrolling cannot express dynamic multi-region procedure calls, branches, or loops without
an algebraic multiset channel balancing emitted calls/returns against received calls/returns across
static regions `R_0 .. R_{K-1}`.

In characteristic-2 extension fields (such as `GF(2^320)` = `Dsig.BinField.BinExt320`), additive
logarithmic-derivative (LogUp) sums are **unsound** because `1 + 1 = 0`: any duplicated emission
`[x, x]` cancels to `0` and collides with the empty multiset `[]`. By contrast, the polynomial ring
`F[X]` over ANY integral domain `F` (including characteristic-2 fields) is a Unique Factorization
Domain, so multiplicative grand-product polynomials `∏_{en_i} (X + tuple_i)` preserve exact
`ℕ`-multiplicities.

This module proves:
1. `char2_logup_unsound_duplication`: over any `LawfulField F` with `1 + 1 = 0`, `[x, x]` has the
   same additive LogUp sum `0` as `[]` for every challenge `γ : F` (and concretely on `BinExt320`).
2. `channel_poly_eq_iff_multiset_eq`: unspecialized `channelPoly` equality in `UniPoly F` holds iff
   the enabled emitted tuples are a permutation of the enabled received tuples (`Perm`, equivalently
   exact `ℕ`-counts via `channel_poly_eq_iff_exact_count`), with disabled padding rows and inactive
   regions mapping to the multiplicative identity `1`.
3. `channel_eval_sound_bound`: via constructive Schwartz–Zippel (`schwartzZippel_roots_le_deg`),
   when active multisets differ, at most `max |emits| |recvs|` challenges `γ ∈ S` can equate the
   evaluated grand products (instantiated over `BinExt320.elems` of size `2^320`).
4. `proc_activation_trace_sound` & `proc_activation_channel_poly_sound`: for a closed multi-region
   call/return trace across static regions `R_0 .. R_{K-1}` with exact call/return multiset balance,
   well-founded fuel decrease (`subcall.fuelIn < caller.fuelIn`), and unique `(region, callId)`
   assignments, the entry-to-exit relation satisfies the recursive big-step functional semantics
   `evalProc`.
5. Concrete positive and negative teeth (including a 2-region recursive execution witness, a char-2
   duplication separation witness, and a duplicate-`callId` return-swap forgery tooth). -/

namespace PanZk.Zkvm.ActivationChannel

open Dsig.Piop Dsig.BinField

set_option autoImplicit false

/-! ## 1. Characteristic-2 Additive LogUp Unsoundness -/

/-- Additive LogUp sum `∑_{x ∈ xs} (γ + x)⁻¹` over any `LawfulField F`. -/
def logUpSum {F : Type} [LawfulField F] (γ : F) : List F → F
  | [] => CommRingOps.zero
  | x :: xs => CommRingOps.add (LawfulField.inv (CommRingOps.add γ x)) (logUpSum γ xs)

private theorem char2_add_self {F : Type} [LawfulCommRing F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero) (a : F) :
    CommRingOps.add a a = CommRingOps.zero := by
  have h1 : CommRingOps.add a a =
      CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one) a := by
    rw [LawfulCommRing.right_distrib, LawfulCommRing.one_mul]
  rw [h1, hchar2, LawfulCommRing.zero_mul]

/-- **Characteristic-2 LogUp Duplication Attack (`char2_logup_unsound_duplication`).**
Over any field `F` with `1 + 1 = 0`, two identical active emissions `[x, x]` have additive LogUp
sum `(γ + x)⁻¹ + (γ + x)⁻¹ = 0`, matching the empty multiset `[]` for EVERY challenge `γ : F`,
even though `[x, x]` is NOT a permutation of `[]`. -/
theorem char2_logup_unsound_duplication {F : Type} [LawfulField F]
    (hchar2 : CommRingOps.add (CommRingOps.one : F) CommRingOps.one = CommRingOps.zero)
    (γ x : F) :
    logUpSum γ [x, x] = logUpSum γ [] ∧ ¬ ([x, x] : List F).Perm [] := by
  refine ⟨?_, ?_⟩
  · simp only [logUpSum, LawfulCommRing.add_zero]
    exact char2_add_self hchar2 (LawfulField.inv (CommRingOps.add γ x))
  · intro hperm
    have hlen := hperm.length_eq
    simp at hlen

/-- Concrete instantiation of the LogUp duplication attack over `BinExt320 = GF(2^320)`. -/
theorem binExt320_logup_unsound_duplication (γ x : BinExt320) :
    logUpSum γ [x, x] = logUpSum γ [] ∧ ¬ ([x, x] : List BinExt320).Perm [] :=
  char2_logup_unsound_duplication (PanZk.Zkvm.BinExtVole.binExt_add_self CommRingOps.one) γ x

/-! ## 2. Multiplicative Grand-Product Channel `channelPoly` & UFD Soundness -/

/-- Filter a list of `(enabled, tuple)` channel rows down to its active multiset of tuples. -/
def activeTuples {F : Type} : List (Bool × F) → List F
  | [] => []
  | (false, _) :: rest => activeTuples rest
  | (true, t) :: rest => t :: activeTuples rest

/-- Unspecialized multiplicative grand-product polynomial `∏_{en_i} (X + tuple_i)` in `UniPoly F`.
Disabled padding rows (`en = false`) multiply by the identity `1`, and inactive regions (`[]`)
evaluate to the identity polynomial `1` (`⟨[one]⟩`). -/
def channelPoly {F : Type} [CommRingOps F] : List (Bool × F) → UniPoly F
  | [] => ⟨[CommRingOps.one]⟩
  | (false, _) :: rest => channelPoly rest
  | (true, t) :: rest => mulLinFactor (CommRingOps.neg t) (channelPoly rest)

/-- Evaluated multiplicative grand product `∏_{en_i} (γ + tuple_i)` at challenge `γ : F`. -/
def evalProduct {F : Type} [CommRingOps F] (γ : F) : List (Bool × F) → F
  | [] => CommRingOps.one
  | (false, _) :: rest => evalProduct γ rest
  | (true, t) :: rest => CommRingOps.mul (CommRingOps.add γ t) (evalProduct γ rest)

/-- An inactive region (`0` rows) yields the multiplicative identity polynomial `1`. -/
@[simp] theorem channelPoly_nil {F : Type} [CommRingOps F] :
    channelPoly ([] : List (Bool × F)) = ⟨[CommRingOps.one]⟩ := rfl

/-- Disabled padding rows (`en = false`) act as multiplicative identity `1`. -/
@[simp] theorem channelPoly_disabled {F : Type} [CommRingOps F] (t : F) (rest : List (Bool × F)) :
    channelPoly ((false, t) :: rest) = channelPoly rest := rfl

/-- An inactive region evaluates to `1` at every challenge `γ`. -/
@[simp] theorem evalProduct_nil {F : Type} [CommRingOps F] (γ : F) :
    evalProduct γ ([] : List (Bool × F)) = CommRingOps.one := rfl

/-- Disabled padding rows evaluate to `1` at every challenge `γ`. -/
@[simp] theorem evalProduct_disabled {F : Type} [CommRingOps F] (γ t : F) (rest : List (Bool × F)) :
    evalProduct γ ((false, t) :: rest) = evalProduct γ rest := rfl

/-- A list of all-disabled rows acts identically to an inactive region (`1`). -/
theorem channelPoly_all_disabled {F : Type} [CommRingOps F] :
    ∀ rows : List (Bool × F), (∀ r ∈ rows, r.1 = false) →
      channelPoly rows = ⟨[CommRingOps.one]⟩
  | [], _ => rfl
  | (false, _) :: rest, h =>
    channelPoly_all_disabled rest (fun r hr => h r (List.mem_cons_of_mem _ hr))
  | (true, _) :: _, h => by
    have h0 := h (true, _) List.mem_cons_self
    cases h0

/-- Bridge between `channelPoly rows` and `charPoly ((activeTuples rows).map neg)`. -/
theorem channelPoly_eq_charPoly_neg {F : Type} [CommRingOps F] :
    ∀ rows : List (Bool × F),
      channelPoly rows = charPoly ((activeTuples rows).map CommRingOps.neg)
  | [] => rfl
  | (false, _) :: rest => channelPoly_eq_charPoly_neg rest
  | (true, t) :: rest => by
    simp only [channelPoly, activeTuples, List.map_cons, charPoly]
    rw [channelPoly_eq_charPoly_neg rest]

/-- Evaluating `channelPoly rows` at `γ` equals `evalProduct γ rows` over any `LawfulCommRing`. -/
theorem channelPoly_eval {F : Type} [LawfulCommRing F] (γ : F) :
    ∀ rows : List (Bool × F), (channelPoly rows).eval γ = evalProduct γ rows
  | [] => by
    simp [channelPoly, evalProduct, UniPoly.eval, UniPoly.evalCoeffs,
      LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | (false, _) :: rest => channelPoly_eval γ rest
  | (true, t) :: rest => by
    simp only [channelPoly, evalProduct]
    rw [eval_mulLinFactor, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_neg,
      channelPoly_eval γ rest]

/-- Concatenation of row lists multiplies their evaluated products. -/
theorem evalProduct_append {F : Type} [LawfulCommRing F] (γ : F) :
    ∀ (xs ys : List (Bool × F)),
      evalProduct γ (xs ++ ys) = CommRingOps.mul (evalProduct γ xs) (evalProduct γ ys)
  | [], ys => by simp [evalProduct, LawfulCommRing.one_mul]
  | (false, _) :: xs, ys => by simp [evalProduct, evalProduct_append γ xs ys]
  | (true, t) :: xs, ys => by
    simp only [List.cons_append, evalProduct, evalProduct_append γ xs ys, LawfulCommRing.mul_assoc]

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

/-- **Multiplicative Channel UFD Multiset Soundness (`channel_poly_eq_iff_multiset_eq`).**
Over ANY integral domain `F` (including characteristic-2 fields such as `BinExt320`), equality of
unspecialized `channelPoly` polynomials holds **if and only if** the multiset of enabled emitted
tuples equals the multiset of enabled received tuples (`Perm`, preserving exact `ℕ`-multiplicities). -/
theorem channel_poly_eq_iff_multiset_eq {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (Bool × F)) :
    channelPoly emits = channelPoly recvs ↔
      (activeTuples emits).Perm (activeTuples recvs) := by
  rw [channelPoly_eq_charPoly_neg, channelPoly_eq_charPoly_neg,
    charPoly_eq_iff_perm, perm_map_neg_iff]

/-- Exact `ℕ`-multiplicity formulation of `channel_poly_eq_iff_multiset_eq` (no mod-2 wraparound). -/
theorem channel_poly_eq_iff_exact_count {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (Bool × F)) :
    channelPoly emits = channelPoly recvs ↔
      ∀ x : F, (activeTuples emits).count x = (activeTuples recvs).count x := by
  rw [channel_poly_eq_iff_multiset_eq, List.perm_iff_count]

/-- Direct contrast with `binExt320_logup_unsound_duplication`: in characteristic-2 `BinExt320`,
the multiplicative channel strictly separates `[x, x]` from `[]`. -/
theorem char2_channel_separates_duplicate (x : BinExt320) :
    channelPoly [(true, x), (true, x)] ≠ channelPoly ([] : List (Bool × BinExt320)) := by
  intro heq
  have hperm := (channel_poly_eq_iff_multiset_eq _ _).mp heq
  have hlen := hperm.length_eq
  simp [activeTuples] at hlen

/-! ## 3. Constructive Schwartz–Zippel Channel Evaluation Soundness Bound -/

private theorem subCoeffs_all_zero_monic_eq {F : Type} [LawfulIntegralDomain F] :
    ∀ (cs ds : List F), cs.getLast? = some CommRingOps.one → ds.getLast? = some CommRingOps.one →
      (∀ z ∈ UniPoly.subCoeffs cs ds, z = CommRingOps.zero) → cs = ds
  | [], _, h1, _, _ => by cases h1
  | _, [], _, h2, _ => by cases h2
  | [c], [d], h1, h2, _ => by simp at h1 h2; subst h1 h2; rfl
  | [_], _ :: d2 :: ds2, _, h2, hz => by
    exfalso
    have hneg0 : CommRingOps.neg (CommRingOps.one : F) = CommRingOps.zero :=
      hz _ (by
        change _ ∈ CommRingOps.sub _ _ :: (d2 :: ds2).map CommRingOps.neg
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_getLast? h2)))
    have h01 := congrArg (CommRingOps.add CommRingOps.one) hneg0
    rw [LawfulCommRing.add_right_neg, LawfulCommRing.add_zero] at h01
    exact LawfulIntegralDomain.zero_ne_one h01
  | _ :: c2 :: cs2, [_], h1, _, hz => by
    exfalso
    have h10 : (CommRingOps.one : F) = CommRingOps.zero :=
      hz _ (by
        change _ ∈ CommRingOps.sub _ _ :: c2 :: cs2
        exact List.mem_cons_of_mem _ (List.mem_of_getLast? h1))
    exact LawfulIntegralDomain.zero_ne_one h10.symm
  | c :: c2 :: cs2, d :: d2 :: ds2, h1, h2, hz => by
    change ∀ z ∈ CommRingOps.sub c d :: UniPoly.subCoeffs (c2 :: cs2) (d2 :: ds2), z = CommRingOps.zero at hz
    have hcd : c = d := LawfulCommRing.eq_of_sub_eq_zero (hz _ List.mem_cons_self)
    have htail : c2 :: cs2 = d2 :: ds2 := subCoeffs_all_zero_monic_eq (c2 :: cs2) (d2 :: ds2) h1 h2
      (fun z hm => hz z (List.mem_cons_of_mem _ hm))
    rw [hcd, htail]

private theorem mulLinFactorAux_getLast_local {F : Type} [CommRingOps F] (a : F) :
    ∀ (cs : List F) (prev : F), cs ≠ [] → (mulLinFactorAux prev a cs).getLast? = cs.getLast?
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | _ :: v :: vs, _, _ => mulLinFactorAux_getLast_local a (v :: vs) _ (by simp)

private theorem charPoly_monic_local {F : Type} [CommRingOps F] :
    ∀ l : List F, (charPoly l).coeffs.getLast? = some CommRingOps.one
  | [] => rfl
  | a :: as => by
    simp only [charPoly, mulLinFactor]
    rw [mulLinFactorAux_getLast_local a (charPoly as).coeffs CommRingOps.zero
      (fun he => by have hl := charPoly_length as; rw [he] at hl; exact Nat.noConfusion hl)]
    exact charPoly_monic_local as

private theorem channelPoly_monic {F : Type} [CommRingOps F] (rows : List (Bool × F)) :
    (channelPoly rows).coeffs.getLast? = some CommRingOps.one := by
  rw [channelPoly_eq_charPoly_neg]
  exact charPoly_monic_local _

private theorem channelPoly_length {F : Type} [CommRingOps F] (rows : List (Bool × F)) :
    (channelPoly rows).coeffs.length = (activeTuples rows).length + 1 := by
  rw [channelPoly_eq_charPoly_neg, charPoly_length, List.length_map]

/-- **Channel Evaluation Soundness Bound (`channel_eval_sound_bound`).**
Over ANY `LawfulIntegralDomain F`, if the enabled emission multiset does NOT equal the enabled
reception multiset, then within any duplicate-free challenge set `S : List F`, at most
`max (activeTuples emits).length (activeTuples recvs).length` challenges `γ ∈ S` can make
`evalProduct γ emits = evalProduct γ recvs`. -/
theorem channel_eval_sound_bound {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (emits recvs : List (Bool × F)) (S : List F) (hS : S.Nodup)
    (hne : ¬ (activeTuples emits).Perm (activeTuples recvs)) :
    (S.filter fun γ => decide (evalProduct γ emits = evalProduct γ recvs)).length ≤
      max (activeTuples emits).length (activeTuples recvs).length := by
  let p := channelPoly emits
  let q := channelPoly recvs
  let diff := p.sub q
  let d := max (activeTuples emits).length (activeTuples recvs).length
  have hDiffLen : diff.coeffs.length ≤ d + 1 := by
    have hl := UniPoly.subCoeffs_length_le p.coeffs q.coeffs
    have hp : p.coeffs.length = (activeTuples emits).length + 1 := channelPoly_length emits
    have hq : q.coeffs.length = (activeTuples recvs).length + 1 := channelPoly_length recvs
    unfold diff UniPoly.sub; dsimp only; omega
  have hDiffNz : ∃ c ∈ diff.coeffs, c ≠ CommRingOps.zero := by
    cases hb : diff.coeffs.all (fun c => decide (c = CommRingOps.zero)) with
    | false => exact exists_ne_zero_of_all_false diff.coeffs hb
    | true =>
      exfalso
      have hall : ∀ z ∈ UniPoly.subCoeffs p.coeffs q.coeffs, z = CommRingOps.zero :=
        fun z hz => of_decide_eq_true (List.all_eq_true.mp hb z hz)
      have hce : p.coeffs = q.coeffs :=
        subCoeffs_all_zero_monic_eq p.coeffs q.coeffs
          (channelPoly_monic emits) (channelPoly_monic recvs) hall
      have hpq : p = q := by
        cases hp' : p
        cases hq' : q
        simp only [hp', hq'] at hce
        exact congrArg UniPoly.mk hce
      exact hne ((channel_poly_eq_iff_multiset_eq emits recvs).mp hpq)
  have hPredEq :
      (fun γ : F => decide (evalProduct γ emits = evalProduct γ recvs)) =
      (fun γ : F => decide (diff.eval γ = CommRingOps.zero)) := by
    funext γ
    have hiff : evalProduct γ emits = evalProduct γ recvs ↔ diff.eval γ = CommRingOps.zero := by
      unfold diff p q
      rw [UniPoly.eval_sub, channelPoly_eval, channelPoly_eval,
        LawfulIntegralDomain.sub_eq_zero_iff]
    by_cases h : evalProduct γ emits = evalProduct γ recvs
    · simp [h, hiff.mp h]
    · have h' : diff.eval γ ≠ CommRingOps.zero := fun hz => h (hiff.mpr hz)
      simp [h, h']
  rw [hPredEq]
  exact schwartzZippel_roots_le_deg d diff S hS hDiffLen hDiffNz

/-- Concrete soundness bound over `BinExt320` (`|BinExt320.elems| = 2^320`): if active multisets
differ, at most `max |activeEmits| |activeRecvs|` of the `2^320` challenges collide. -/
theorem channel_eval_sound_bound_binExt320
    (emits recvs : List (Bool × BinExt320))
    (hne : ¬ (activeTuples emits).Perm (activeTuples recvs)) :
    (BinExt320.elems.filter fun γ => decide (evalProduct γ emits = evalProduct γ recvs)).length ≤
      max (activeTuples emits).length (activeTuples recvs).length ∧
    BinExt320.elems.length = 2 ^ 320 :=
  ⟨channel_eval_sound_bound emits recvs BinExt320.elems BinExt320.nodup_elems hne,
   BinExt320.length_elems⟩

/-! ## 4. Multi-Region Recursive Procedure Activation Soundness -/

/-- Functional behavior of a single static region `R_k` (`k : Fin K`): given `(arg, fuelIn)`, it
either returns `(val, fuelOut)` immediately, or issues a subcall `(callee, subArg, subFuel)` and
continues with `cont retVal retFuel` upon receiving the subcall's return. Branches, loops, and
mutual recursion across `R_0 .. R_{K-1}` are all directly represented. -/
inductive RegionTree (K : Nat) (Val : Type) where
  | ret (val : Val) (fuelOut : Nat)
  | call (callee : Fin K) (arg : Val) (fuelIn : Nat) (cont : Val → Nat → RegionTree K Val)

/-- Evaluate a `RegionTree` using a recursive evaluator `evalSub` for strictly smaller fuel budgets. -/
def evalTreeWith {K : Nat} {Val : Type} {bound : Nat}
    (evalSub : (k : Fin K) → Val → (f : Nat) → f < bound → Val × Nat) :
    RegionTree K Val → Val × Nat
  | .ret v fuelOut => (v, fuelOut)
  | .call callee subArg subFuel cont =>
    if h : subFuel < bound then
      let res := evalSub callee subArg subFuel h
      evalTreeWith evalSub (cont res.1 res.2)
    else
      (subArg, 0)

/-- Recursive big-step functional semantics across static regions `R_0 .. R_{K-1}`, defined by
well-founded recursion on `fuelIn`. -/
def evalProc {K : Nat} {Val : Type} (prog : Fin K → Val → Nat → RegionTree K Val)
    (k : Fin K) (arg : Val) (fuelIn : Nat) : Val × Nat :=
  evalTreeWith (bound := fuelIn)
    (fun callee subArg subFuel _ => evalProc prog callee subArg subFuel)
    (prog k arg fuelIn)
termination_by fuelIn

/-- A message on the Call activation channel: `(region, callId, arg, fuelIn)`. -/
structure CallMsg (K : Nat) (CallId Val : Type) where
  region : Fin K
  callId : CallId
  arg : Val
  fuelIn : Nat
  deriving DecidableEq, Repr

/-- A message on the Return activation channel: `(region, callId, ret, fuelOut)`. -/
structure RetMsg (K : Nat) (CallId Val : Type) where
  region : Fin K
  callId : CallId
  ret : Val
  fuelOut : Nat
  deriving DecidableEq, Repr

/-- Honest execution relation for a single activation of a `RegionTree` under fuel budget `bound`:
every emitted subcall strictly decreases fuel (`subFuel < bound`) and carries the same
`(callee, subId)` on both the emitted call and the consumed return. -/
inductive TreeExec {K : Nat} {CallId Val : Type} (bound : Nat) :
    RegionTree K Val →
    List (CallMsg K CallId Val) →
    List (RetMsg K CallId Val) →
    Val → Nat → Prop where
  | ret (v : Val) (fuelOut : Nat) :
      TreeExec bound (.ret v fuelOut) [] [] v fuelOut
  | call (callee : Fin K) (subArg : Val) (subFuel : Nat)
      (cont : Val → Nat → RegionTree K Val)
      (subId : CallId) (retVal : Val) (retFuel : Nat)
      (restCalls : List (CallMsg K CallId Val))
      (restRets : List (RetMsg K CallId Val))
      (finalVal : Val) (finalFuel : Nat) :
      subFuel < bound →
      TreeExec bound (cont retVal retFuel) restCalls restRets finalVal finalFuel →
      TreeExec bound (.call callee subArg subFuel cont)
        ({ region := callee, callId := subId, arg := subArg, fuelIn := subFuel } :: restCalls)
        ({ region := callee, callId := subId, ret := retVal, fuelOut := retFuel } :: restRets)
        finalVal finalFuel

/-- One activation record of a static region `R_k` in a multi-region execution trace. -/
structure Activation (K : Nat) (CallId Val : Type) where
  region : Fin K
  callId : CallId
  arg : Val
  fuelIn : Nat
  ret : Val
  fuelOut : Nat
  subCalls : List (CallMsg K CallId Val)
  subRets : List (RetMsg K CallId Val)
  deriving DecidableEq, Repr

/-- All Call messages emitted in the closed system: the entry call plus all subcalls. -/
def allCallEmits {K : Nat} {CallId Val : Type}
    (entryCall : CallMsg K CallId Val) (acts : List (Activation K CallId Val)) :
    List (CallMsg K CallId Val) :=
  entryCall :: acts.flatMap Activation.subCalls

/-- All Call messages received by region activations. -/
def allCallRecvs {K : Nat} {CallId Val : Type}
    (acts : List (Activation K CallId Val)) :
    List (CallMsg K CallId Val) :=
  acts.map fun a => ⟨a.region, a.callId, a.arg, a.fuelIn⟩

/-- All Return messages emitted by region activations. -/
def allRetEmits {K : Nat} {CallId Val : Type}
    (acts : List (Activation K CallId Val)) :
    List (RetMsg K CallId Val) :=
  acts.map fun a => ⟨a.region, a.callId, a.ret, a.fuelOut⟩

/-- All Return messages received in the closed system: the final return plus all subreturns. -/
def allRetRecvs {K : Nat} {CallId Val : Type}
    (finalRet : RetMsg K CallId Val) (acts : List (Activation K CallId Val)) :
    List (RetMsg K CallId Val) :=
  finalRet :: acts.flatMap Activation.subRets

private theorem eq_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: as, hnd, x, y, hx, hy, hfeq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exfalso; exact hnd.1 (hfeq ▸ List.mem_map_of_mem hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exfalso; exact hnd.1 (hfeq.symm ▸ List.mem_map_of_mem hx')
      · exact eq_of_nodup_map f hnd.2 hx' hy' hfeq

private theorem perm_map_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs ys : List α}, (xs.map f).Perm (ys.map f) → xs.Perm ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    have hlen := h.length_eq
    simp only [List.map_nil, List.length_nil, List.length_map] at hlen
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys h
    have hmem : f x ∈ ys.map f := h.subset (by simp)
    rcases List.mem_map.mp hmem with ⟨y, hyMem, hfy⟩
    have hxy : x = y := (hinj x y hfy.symm)
    subst hxy
    have hpermY : ys.Perm (x :: ys.erase x) := List.perm_cons_erase hyMem
    have hmap : (x :: xs).map f |>.Perm ((x :: ys.erase x).map f) :=
      h.trans (hpermY.map f)
    simp only [List.map_cons] at hmap
    have htail := ih (List.Perm.cons_inv hmap)
    exact (htail.cons x).trans hpermY.symm

/-- **Multi-Region Procedure Activation Trace Soundness (`proc_activation_trace_sound`).**
For a closed call/return activation trace across static regions `R_0 .. R_{K-1}`:
1. Every activation `a ∈ acts` honestly executes its region body `prog a.region a.arg a.fuelIn`
   with well-founded fuel decrease (`subcall.fuelIn < caller.fuelIn`);
2. The Call channel multiset balances (`allCallEmits entryCall acts ~ allCallRecvs acts`);
3. The Return channel multiset balances (`allRetEmits acts ~ allRetRecvs finalRet acts`);
4. Activation identifiers `(region, callId)` are unique across `acts`;
5. `finalRet` matches `entryCall`'s `(region, callId)`.

Then `(finalRet.ret, finalRet.fuelOut) = evalProc prog entryCall.region entryCall.arg entryCall.fuelIn`. -/
theorem proc_activation_trace_sound {K : Nat} {CallId Val : Type}
    (prog : Fin K → Val → Nat → RegionTree K Val)
    (entryCall : CallMsg K CallId Val)
    (finalRet : RetMsg K CallId Val)
    (acts : List (Activation K CallId Val))
    (hValid : ∀ a ∈ acts,
      TreeExec a.fuelIn (prog a.region a.arg a.fuelIn) a.subCalls a.subRets a.ret a.fuelOut)
    (hCallBal : (allCallEmits entryCall acts).Perm (allCallRecvs acts))
    (hRetBal : (allRetEmits acts).Perm (allRetRecvs finalRet acts))
    (hUniqueId : (acts.map fun a => (a.region, a.callId)).Nodup)
    (hEntry : finalRet.region = entryCall.region ∧ finalRet.callId = entryCall.callId) :
    (finalRet.ret, finalRet.fuelOut) =
      evalProc prog entryCall.region entryCall.arg entryCall.fuelIn := by
  have hActCorrect : ∀ (f : Nat) (a : Activation K CallId Val),
      a ∈ acts → a.fuelIn ≤ f → (a.ret, a.fuelOut) = evalProc prog a.region a.arg a.fuelIn := by
    intro f
    induction f using Nat.strongRecOn with
    | ind f ihf =>
      intro a ha hle
      have hexec := hValid a ha
      have hcallsIn : ∀ cm ∈ a.subCalls, cm ∈ allCallRecvs acts := fun cm hcm =>
        hCallBal.subset (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, hcm⟩))
      have hretsIn : ∀ rm ∈ a.subRets, rm ∈ allRetEmits acts := fun rm hrm =>
        hRetBal.symm.subset (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, hrm⟩))
      have hTree :
          ∀ {tree : RegionTree K Val} {sc : List (CallMsg K CallId Val)}
            {sr : List (RetMsg K CallId Val)} {v : Val} {fo : Nat},
            TreeExec a.fuelIn tree sc sr v fo →
            (∀ cm ∈ sc, cm ∈ allCallRecvs acts) →
            (∀ rm ∈ sr, rm ∈ allRetEmits acts) →
            (v, fo) = evalTreeWith (bound := a.fuelIn)
              (fun callee subArg subFuel _ => evalProc prog callee subArg subFuel) tree := by
        intro tree sc sr v fo ht
        induction ht with
        | ret v fuelOut =>
          intro _ _; rfl
        | call callee subArg subFuel cont subId retVal retFuel restCalls restRets fv ff hlt hRest ihRest =>
          intro hsc hsr
          have hcm : ({ region := callee, callId := subId, arg := subArg, fuelIn := subFuel } :
              CallMsg K CallId Val) ∈ allCallRecvs acts := hsc _ List.mem_cons_self
          have hrm : ({ region := callee, callId := subId, ret := retVal, fuelOut := retFuel } :
              RetMsg K CallId Val) ∈ allRetEmits acts := hsr _ List.mem_cons_self
          rcases List.mem_map.mp hcm with ⟨b, hbMem, hbEq⟩
          rcases List.mem_map.mp hrm with ⟨b', hb'Mem, hb'Eq⟩
          have hbReg : b.region = callee := congrArg CallMsg.region hbEq
          have hbId : b.callId = subId := congrArg CallMsg.callId hbEq
          have hbArg : b.arg = subArg := congrArg CallMsg.arg hbEq
          have hbFuel : b.fuelIn = subFuel := congrArg CallMsg.fuelIn hbEq
          have hb'Reg : b'.region = callee := congrArg RetMsg.region hb'Eq
          have hb'Id : b'.callId = subId := congrArg RetMsg.callId hb'Eq
          have hb'Ret : b'.ret = retVal := congrArg RetMsg.ret hb'Eq
          have hb'FuelOut : b'.fuelOut = retFuel := congrArg RetMsg.fuelOut hb'Eq
          have hbb' : b = b' := eq_of_nodup_map (fun x => (x.region, x.callId)) hUniqueId hbMem hb'Mem
            (by rw [hbReg, hbId, hb'Reg, hb'Id])
          subst hbb'
          have hsubEval : (retVal, retFuel) = evalProc prog callee subArg subFuel := by
            have hcorr := ihf subFuel (by omega) b hbMem (by omega)
            rw [← hb'Ret, ← hb'FuelOut, ← hbReg, ← hbArg, ← hbFuel]
            exact hcorr
          have hcontEq := ihRest
            (fun cm hcm' => hsc cm (List.mem_cons_of_mem _ hcm'))
            (fun rm hrm' => hsr rm (List.mem_cons_of_mem _ hrm'))
          simp only [evalTreeWith, hlt, ↓reduceDIte]
          rw [← hsubEval]
          exact hcontEq
      rw [evalProc]
      exact hTree hexec hcallsIn hretsIn
  -- Match the entry call and final return to the same unique activation `a0 ∈ acts`.
  have hEntryIn : entryCall ∈ allCallRecvs acts := hCallBal.subset List.mem_cons_self
  have hRetIn : finalRet ∈ allRetEmits acts := hRetBal.symm.subset List.mem_cons_self
  rcases List.mem_map.mp hEntryIn with ⟨a0, ha0Mem, ha0Eq⟩
  rcases List.mem_map.mp hRetIn with ⟨a1, ha1Mem, ha1Eq⟩
  have ha0Reg : a0.region = entryCall.region := congrArg CallMsg.region ha0Eq
  have ha0Id : a0.callId = entryCall.callId := congrArg CallMsg.callId ha0Eq
  have ha0Arg : a0.arg = entryCall.arg := congrArg CallMsg.arg ha0Eq
  have ha0Fuel : a0.fuelIn = entryCall.fuelIn := congrArg CallMsg.fuelIn ha0Eq
  have ha1Reg : a1.region = finalRet.region := congrArg RetMsg.region ha1Eq
  have ha1Id : a1.callId = finalRet.callId := congrArg RetMsg.callId ha1Eq
  have ha1Ret : a1.ret = finalRet.ret := congrArg RetMsg.ret ha1Eq
  have ha1FuelOut : a1.fuelOut = finalRet.fuelOut := congrArg RetMsg.fuelOut ha1Eq
  have ha01 : a0 = a1 := eq_of_nodup_map (fun x => (x.region, x.callId)) hUniqueId ha0Mem ha1Mem
    (by rw [ha0Reg, ha0Id, ha1Reg, ha1Id, hEntry.1, hEntry.2])
  subst ha01
  have hcorr := hActCorrect a0.fuelIn a0 ha0Mem (Nat.le_refl _)
  rw [← ha1Ret, ← ha1FuelOut, ← ha0Reg, ← ha0Arg, ← ha0Fuel]
  exact hcorr

/-- **End-to-End Bridge (`proc_activation_channel_poly_sound`):**
Connects padded multiplicative channel polynomials over ANY integral domain `F` (including
characteristic-2 `BinExt320`) with injective tuple encodings directly to the recursive big-step
functional semantics `evalProc`. -/
theorem proc_activation_channel_poly_sound
    {K : Nat} {CallId Val F : Type}
    [DecidableEq CallId] [DecidableEq Val]
    [LawfulIntegralDomain F] [DecidableEq F]
    (prog : Fin K → Val → Nat → RegionTree K Val)
    (encCall : CallMsg K CallId Val → F)
    (encRet : RetMsg K CallId Val → F)
    (hEncCallInj : ∀ x y, encCall x = encCall y → x = y)
    (hEncRetInj : ∀ x y, encRet x = encRet y → x = y)
    (entryCall : CallMsg K CallId Val)
    (finalRet : RetMsg K CallId Val)
    (acts : List (Activation K CallId Val))
    (callEmitRows callRecvRows retEmitRows retRecvRows : List (Bool × F))
    (hCallEmitActive : activeTuples callEmitRows = (allCallEmits entryCall acts).map encCall)
    (hCallRecvActive : activeTuples callRecvRows = (allCallRecvs acts).map encCall)
    (hRetEmitActive : activeTuples retEmitRows = (allRetEmits acts).map encRet)
    (hRetRecvActive : activeTuples retRecvRows = (allRetRecvs finalRet acts).map encRet)
    (hCallPoly : channelPoly callEmitRows = channelPoly callRecvRows)
    (hRetPoly : channelPoly retEmitRows = channelPoly retRecvRows)
    (hValid : ∀ a ∈ acts,
      TreeExec a.fuelIn (prog a.region a.arg a.fuelIn) a.subCalls a.subRets a.ret a.fuelOut)
    (hUniqueId : (acts.map fun a => (a.region, a.callId)).Nodup)
    (hEntry : finalRet.region = entryCall.region ∧ finalRet.callId = entryCall.callId) :
    (finalRet.ret, finalRet.fuelOut) =
      evalProc prog entryCall.region entryCall.arg entryCall.fuelIn := by
  have hCallPermEnc := (channel_poly_eq_iff_multiset_eq callEmitRows callRecvRows).mp hCallPoly
  rw [hCallEmitActive, hCallRecvActive] at hCallPermEnc
  have hCallBal : (allCallEmits entryCall acts).Perm (allCallRecvs acts) :=
    perm_map_injective hEncCallInj hCallPermEnc
  have hRetPermEnc := (channel_poly_eq_iff_multiset_eq retEmitRows retRecvRows).mp hRetPoly
  rw [hRetEmitActive, hRetRecvActive] at hRetPermEnc
  have hRetBal : (allRetEmits acts).Perm (allRetRecvs finalRet acts) :=
    perm_map_injective hEncRetInj hRetPermEnc
  exact proc_activation_trace_sound prog entryCall finalRet acts hValid hCallBal hRetBal hUniqueId hEntry

/-! ## 5. Concrete Positive & Negative Teeth -/

/-- A 2-region recursive program:
- Region `0` computes `sumTo(n)` recursively by calling region `1` when `n > 0` (and returning `0`
  at `n = 0` or `fuel = 0`);
- Region `1` calls region `0` on `n - 1` with `fuel - 1`, then adds `n` to the returned sum. -/
def toothRecProg : Fin 2 → Nat → Nat → RegionTree 2 Nat
  | ⟨0, _⟩, 0, fuel => .ret 0 fuel
  | ⟨0, _⟩, n + 1, 0 => .ret 0 0
  | ⟨0, _⟩, n + 1, fuel + 1 =>
      .call ⟨1, by decide⟩ (n + 1) fuel (fun rv rf => .ret rv rf)
  | ⟨1, _⟩, n, 0 => .ret 0 0
  | ⟨1, _⟩, n, fuel + 1 =>
      .call ⟨0, by decide⟩ (n - 1) fuel (fun rv rf => .ret (rv + n) rf)

/-- **Positive tooth:** a concrete closed activation trace of `toothRecProg` computing `sumTo(2) = 3`
across mutual calls `R_0 -> R_1 -> R_0 -> R_1 -> R_0` balances both channels and evaluates to `(3, 0)`
matching `evalProc`. -/
theorem tooth_mutual_rec_trace_sound :
    evalProc toothRecProg ⟨0, by decide⟩ 2 4 = (3, 0) := by
  let r0 : Fin 2 := ⟨0, by decide⟩
  let r1 : Fin 2 := ⟨1, by decide⟩
  let entry : CallMsg 2 Nat Nat := ⟨r0, 0, 2, 4⟩
  let finalR : RetMsg 2 Nat Nat := ⟨r0, 0, 3, 0⟩
  let a0 : Activation 2 Nat Nat := ⟨r0, 0, 2, 4, 3, 0, [⟨r1, 1, 2, 3⟩], [⟨r1, 1, 3, 0⟩]⟩
  let a1 : Activation 2 Nat Nat := ⟨r1, 1, 2, 3, 3, 0, [⟨r0, 2, 1, 2⟩], [⟨r0, 2, 1, 0⟩]⟩
  let a2 : Activation 2 Nat Nat := ⟨r0, 2, 1, 2, 1, 0, [⟨r1, 3, 1, 1⟩], [⟨r1, 3, 1, 0⟩]⟩
  let a3 : Activation 2 Nat Nat := ⟨r1, 3, 1, 1, 1, 0, [⟨r0, 4, 0, 0⟩], [⟨r0, 4, 0, 0⟩]⟩
  let a4 : Activation 2 Nat Nat := ⟨r0, 4, 0, 0, 0, 0, [], []⟩
  let acts := [a0, a1, a2, a3, a4]
  have hValid : ∀ a ∈ acts,
      TreeExec a.fuelIn (toothRecProg a.region a.arg a.fuelIn) a.subCalls a.subRets a.ret a.fuelOut := by
    intro a ha
    simp only [acts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact TreeExec.call _ _ _ _ _ _ _ _ _ _ _ (by decide) (TreeExec.ret _ _)
    · exact TreeExec.call _ _ _ _ _ _ _ _ _ _ _ (by decide) (TreeExec.ret _ _)
    · exact TreeExec.call _ _ _ _ _ _ _ _ _ _ _ (by decide) (TreeExec.ret _ _)
    · exact TreeExec.call _ _ _ _ _ _ _ _ _ _ _ (by decide) (TreeExec.ret _ _)
    · exact TreeExec.ret _ _
  have hCallBal : (allCallEmits entry acts).Perm (allCallRecvs acts) := by
    simp only [allCallEmits, allCallRecvs, acts, a0, a1, a2, a3, a4, entry, List.flatMap, List.map]
    exact List.Perm.refl _
  have hRetBal : (allRetEmits acts).Perm (allRetRecvs finalR acts) := by
    simp only [allRetEmits, allRetRecvs, acts, a0, a1, a2, a3, a4, finalR, List.flatMap, List.map]
    exact List.Perm.refl _
  have hUnique : (acts.map fun a => (a.region, a.callId)).Nodup := by decide
  have hSound := proc_activation_trace_sound toothRecProg entry finalR acts
    hValid hCallBal hRetBal hUnique ⟨rfl, rfl⟩
  exact hSound.symm

/-- **Negative tooth (necessity of unique `callId`):**
If two activations of the same region share a duplicate `callId`, then even with exact call and
return multiset balance and valid local `TreeExec`, a malicious prover can swap the two return
values and forge an output that disagrees with `evalProc`! -/
theorem tooth_duplicate_callId_forges_return :
    let prog : Fin 2 → Nat → Nat → RegionTree 2 Nat := fun k arg fuel =>
      match k.val with
      | 0 =>
        if fuel = 0 then .ret 0 0
        else .call ⟨1, by decide⟩ 10 (fuel - 1) (fun v1 _ =>
               .call ⟨1, by decide⟩ 20 (fuel - 1) (fun _ _ => .ret v1 0))
      | _ => .ret arg 0
    let r0 : Fin 2 := ⟨0, by decide⟩
    let r1 : Fin 2 := ⟨1, by decide⟩
    let entry : CallMsg 2 Nat Nat := ⟨r0, 0, 0, 1⟩
    -- Honest `evalProc` returns `(10, 0)`, but swapping returns on shared `callId = 1` forges `(20, 0)`!
    let forgedFinal : RetMsg 2 Nat Nat := ⟨r0, 0, 20, 0⟩
    let a0 : Activation 2 Nat Nat :=
      ⟨r0, 0, 0, 1, 20, 0,
        [⟨r1, 1, 10, 0⟩, ⟨r1, 1, 20, 0⟩],
        [⟨r1, 1, 20, 0⟩, ⟨r1, 1, 10, 0⟩]⟩
    let a1 : Activation 2 Nat Nat := ⟨r1, 1, 10, 0, 10, 0, [], []⟩
    let a2 : Activation 2 Nat Nat := ⟨r1, 1, 20, 0, 20, 0, [], []⟩
    let acts := [a0, a1, a2]
    (∀ a ∈ acts, TreeExec a.fuelIn (prog a.region a.arg a.fuelIn) a.subCalls a.subRets a.ret a.fuelOut) ∧
    (allCallEmits entry acts).Perm (allCallRecvs acts) ∧
    (allRetEmits acts).Perm (allRetRecvs forgedFinal acts) ∧
    (forgedFinal.ret, forgedFinal.fuelOut) ≠ evalProc prog entry.region entry.arg entry.fuelIn := by
  intro prog r0 r1 entry forgedFinal a0 a1 a2 acts
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [acts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact TreeExec.call _ _ _ _ _ _ _ _ _ _ _ (by decide)
        (TreeExec.call _ _ _ _ _ _ _ _ _ _ _ (by decide) (TreeExec.ret _ _))
    · exact TreeExec.ret _ _
    · exact TreeExec.ret _ _
  · simp only [allCallEmits, allCallRecvs, acts, a0, a1, a2, entry, List.flatMap, List.map]
    exact List.Perm.refl _
  · simp only [allRetEmits, allRetRecvs, acts, a0, a1, a2, forgedFinal, List.flatMap, List.map]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · have heval : evalProc prog entry.region entry.arg entry.fuelIn = (10, 0) := by
      rw [evalProc]
      simp only [prog, entry, r0, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte,
        evalTreeWith, show (1 : Nat) - 1 < 1 by decide, ↓reduceDIte]
      rw [evalProc]
      simp only [evalTreeWith]
    rw [heval]
    decide

/-! ## 6. Axiom Hygiene Verification -/

/-- info: 'PanZk.Zkvm.ActivationChannel.char2_logup_unsound_duplication' depends on axioms: [propext] -/
#guard_msgs in
#print axioms char2_logup_unsound_duplication

/-- info: 'PanZk.Zkvm.ActivationChannel.channel_poly_eq_iff_multiset_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms channel_poly_eq_iff_multiset_eq

/-- info: 'PanZk.Zkvm.ActivationChannel.channel_eval_sound_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms channel_eval_sound_bound

/-- info: 'PanZk.Zkvm.ActivationChannel.proc_activation_trace_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms proc_activation_trace_sound

/--
info: 'PanZk.Zkvm.ActivationChannel.proc_activation_channel_poly_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proc_activation_channel_poly_sound

end PanZk.Zkvm.ActivationChannel
