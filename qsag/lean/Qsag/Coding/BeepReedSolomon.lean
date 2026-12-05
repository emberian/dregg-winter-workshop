module
public import Qsag.Coding.Beep
public import Qsag.Coding.WhirProfiles
public import Qsag.Math.CoeffPoly
public import Qsag.Math.Tactic.CommRing
import Qsag.Tactic.AssuranceKit

/-!
# BEEP for Reed–Solomon codes and the DEEP-list WHIR certificate

Instantiates `Qsag.Beep` at the Reed–Solomon code of polynomial functions of degree at most
`d` over a finite field enumerated by a complete duplicate-free list `Fs`, with the `m`-point
univariate evader of Bloemen–Garreta (ePrint `2026/2930`) Definition 2.4.

* `rsCode_linear`, `rsCode_roots_le`: the code is linear and a nonzero codeword has at most
  `d` roots.
* `rs_evader_error`: Lemma 2.5. A nonzero codeword vanishes at all `m` points of at most `d^m`
  of the `|F|^m` tuples.
* `rsClose`: the list of every codeword agreeing with a word on `A` points, of length at most
  the Johnson bound (`rsClose_length_le`).
* `beep_rs_deepList_level`: every level accepted by `deepListLevelOk` has a decidable set of
  heavy samples of probability at most `2^-T`, outside which at most `e + 1` challenges are
  DEEP-MCA-bad, and `(e + 1) / |F| ≤ 2^-T`.
* `checkWhirDeepListWitness_sound`: the stage checker gives that statement at every fold level
  and the exact distinct-fiber query bound.
* `deepList_rate_half_certified` and the rejected mutations: the rate-1/2 table and three single-parameter
  mutations (agreement at the Johnson radius, four evader points, one query fewer) that the
  checker rejects.

The composition of the fold levels with the sumcheck, the batching round and the code switch
(Bloemen–Garreta Theorems 4.3 and 4.6) is not formalized here.
-/

public section
namespace Qsag
namespace Beep
set_option autoImplicit false
set_option exponentiation.threshold 2048
open CommRingOps

variable {F : Type} [LawfulField F]

/-! ## The code -/

/-- Reed–Solomon codewords of degree at most `d`, as polynomial functions on all of `F`. -/
@[expose] def RsCode (d : Nat) (c : F → F) : Prop :=
  ∃ p : List F, p.length ≤ d + 1 ∧ ∀ x, c x = RoundPoly.evalCoeffs p x

theorem evalCoeffs_map_mul (a : F) :
    ∀ (p : List F) (x : F),
      RoundPoly.evalCoeffs (p.map (mul a)) x = mul a (RoundPoly.evalCoeffs p x)
  | [], x => by
    rw [List.map_nil, RoundPoly.evalCoeffs_nil, LawfulCommRing.mul_zero]
  | c :: cs, x => by
    rw [List.map_cons, RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons,
      evalCoeffs_map_mul a cs x]
    constructive_ring

theorem rawAddCoeffs_length_le :
    ∀ (a b : List F) (k : Nat), a.length ≤ k → b.length ≤ k → (rawAddCoeffs a b).length ≤ k
  | [], b, _, _, hb => by
    have e : rawAddCoeffs ([] : List F) b = b := by cases b <;> rfl
    rw [e]; exact hb
  | c :: cs, [], _, ha, _ => by
    have e : rawAddCoeffs (c :: cs) ([] : List F) = c :: cs := by rfl
    rw [e]; exact ha
  | c :: cs, d :: ds, k, ha, hb => by
    have e : rawAddCoeffs (c :: cs) (d :: ds) = add c d :: rawAddCoeffs cs ds := by rfl
    rw [e, List.length_cons]
    rw [List.length_cons] at ha hb
    have := rawAddCoeffs_length_le cs ds (k - 1) (by omega) (by omega)
    omega

theorem rsCode_linear (d : Nat) : LinearCode (RsCode (F := F) d) := by
  refine ⟨fun a b u v hu hv => ?_⟩
  obtain ⟨p, hp, hpu⟩ := hu
  obtain ⟨r, hr, hrv⟩ := hv
  refine ⟨rawAddCoeffs (p.map (mul a)) (r.map (mul b)),
    rawAddCoeffs_length_le _ _ _ (by rw [List.length_map]; exact hp)
      (by rw [List.length_map]; exact hr), fun x => ?_⟩
  show add (mul a (u x)) (mul b (v x)) = _
  rw [evalCoeffs_rawAdd, evalCoeffs_map_mul, evalCoeffs_map_mul, hpu x, hrv x]

/-- Function equality decided on a complete list of the field. -/
@[instance_reducible] def funDecEq (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) [DecidableEq F] :
    DecidableEq (F → F) := fun f g =>
  if h : Fs.all (fun x => decide (f x = g x)) = true then
    isTrue (funext fun x => of_decide_eq_true (List.all_eq_true.mp h x (hFs x)))
  else
    isFalse (fun e => h (List.all_eq_true.mpr fun x _ => decide_eq_true (congrFun e x)))

theorem exists_of_all_false {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = false → ∃ x, p x = false
  | [], h => by rw [List.all_nil] at h; exact Bool.noConfusion h
  | x :: l, h => by
    cases hx : p x with
    | false => exact ⟨x, hx⟩
    | true =>
      rw [List.all_cons, hx, Bool.true_and] at h
      exact exists_of_all_false p l h

theorem exists_ne_zero_of_ne [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs)
    (c : F → F) (hc : c ≠ zeroW) : ∃ x, c x ≠ zero := by
  cases h : Fs.all (fun x => decide (c x = zero)) with
  | true =>
    exact absurd (funext fun x => of_decide_eq_true (List.all_eq_true.mp h x (hFs x))) hc
  | false =>
    obtain ⟨x, hx⟩ := exists_of_all_false _ Fs h
    exact ⟨x, of_decide_eq_false hx⟩

/-- A nonzero codeword has at most `d` roots in any duplicate-free list. -/
theorem rsCode_roots_le [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (d : Nat)
    (c : F → F) (hc : RsCode d c) (hne : c ≠ zeroW) (S : List F) (hS : S.Nodup) :
    (S.filter (fun x => decide (c x = zero))).length ≤ d := by
  obtain ⟨p, hp, hpc⟩ := hc
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne Fs hFs c hne
  letI : NoZeroDivisors F := LawfulField.toNoZeroDivisors F
  have h := RoundPoly.roots_nodup_length_le d p S hS hp ⟨x₀, by rw [← hpc x₀]; exact hx₀⟩
  have e : (S.filter (fun x => decide (c x = zero))) =
      S.filter (fun r => decide (RoundPoly.evalCoeffs p r = zero)) := by
    have : (fun x => decide (c x = zero)) =
        (fun r => decide (RoundPoly.evalCoeffs p r = zero)) := by
      funext x; rw [hpc x]
    rw [this]
  rw [e]; exact h

/-- Distinct codewords agree on at most `d` points of a duplicate-free domain. -/
theorem rsCode_agree_le [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (d : Nat)
    (D : List F) (hD : D.Nodup) (c c' : F → F) (hc : RsCode d c) (hc' : RsCode d c')
    (hne : c ≠ c') : (D.filter (fun x => decide (c x = c' x))).length ≤ d := by
  have hm := (rsCode_linear (F := F) d).comb_mem one (neg one) c c' hc hc'
  have hz : comb one (neg one) c c' ≠ zeroW := by
    intro h
    apply hne
    funext x
    have hx := congrFun h x
    change add (mul one (c x)) (mul (neg one) (c' x)) = zero at hx
    have e : c x = add (add (mul one (c x)) (mul (neg one) (c' x))) (c' x) := by
      constructive_ring
    rw [e, hx, LawfulCommRing.zero_add]
  refine Nat.le_trans (len_filter_le_of_imp _ _ D (fun x _ h => ?_))
    (rsCode_roots_le Fs hFs d _ hm hz D hD)
  apply decide_eq_true
  show add (mul one (c x)) (mul (neg one) (c' x)) = zero
  rw [of_decide_eq_true h]
  constructive_ring

/-! ## The `m`-point univariate evader -/

/-- All lists of length `m` over `Fs`. -/
def tuples {α : Type} (Fs : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => Fs.flatMap (fun x => (tuples Fs m).map (x :: ·))

theorem tuples_zero {α : Type} (Fs : List α) : tuples Fs 0 = [[]] := by rfl

theorem tuples_succ {α : Type} (Fs : List α) (m : Nat) :
    tuples Fs (m + 1) = Fs.flatMap (fun x => (tuples Fs m).map (x :: ·)) := by rfl

theorem len_flatMap_eq {α β : Type} (f : α → List β) :
    ∀ xs : List α, (xs.flatMap f).length = natSum (xs.map (fun x => (f x).length))
  | [] => by rw [List.flatMap_nil, List.map_nil, natSum_nil]; rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, natSum_cons, len_flatMap_eq f xs]

theorem filter_flatMap_len {α β : Type} (f : α → List β) (p : β → Bool) (xs : List α) :
    ((xs.flatMap f).filter p).length = natSum (xs.map (fun x => ((f x).filter p).length)) := by
  induction xs with
  | nil => rw [List.flatMap_nil, List.map_nil, natSum_nil]; rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, natSum_cons,
      ih]

theorem filter_cons_map_len {α : Type} (p : α → Bool) (x : α) :
    ∀ L : List (List α), ((L.map (x :: ·)).filter (fun z => z.all p)).length =
      ind (p x) * (L.filter (fun z => z.all p)).length
  | [] => by rw [List.map_nil, List.filter_nil, List.length_nil, Nat.mul_zero]
  | z :: L => by
    have ih := filter_cons_map_len p x L
    rw [List.map_cons]
    cases hx : p x with
    | true =>
      rw [hx, ind_true, Nat.one_mul] at ih
      rw [ind_true, Nat.one_mul]
      have hall : (x :: z).all p = z.all p := by
        rw [List.all_cons, hx, Bool.true_and]
      cases hz : z.all p with
      | true =>
        rw [List.filter_cons_of_pos (p := fun z : List α => z.all p) (by rw [hall, hz]),
          List.filter_cons_of_pos (p := fun z : List α => z.all p) hz,
          List.length_cons, List.length_cons, ih]
      | false =>
        rw [List.filter_cons_of_neg (p := fun z : List α => z.all p) (by rw [hall, hz]; decide),
          List.filter_cons_of_neg (p := fun z : List α => z.all p) (by rw [hz]; decide), ih]
    | false =>
      rw [hx, ind_false, Nat.zero_mul] at ih
      rw [ind_false, Nat.zero_mul]
      have hall : (x :: z).all p = false := by
        rw [List.all_cons, hx, Bool.false_and]
      rw [List.filter_cons_of_neg (p := fun z : List α => z.all p) (by rw [hall]; decide), ih]

/-- The tuples all of whose entries satisfy `p` number `|Fs.filter p|^m`. -/
theorem tuples_all_count {α : Type} (Fs : List α) (p : α → Bool) :
    ∀ m : Nat, ((tuples Fs m).filter (fun z => z.all p)).length = (Fs.filter p).length ^ m
  | 0 => by rw [tuples_zero]; rfl
  | m + 1 => by
    rw [tuples_succ, filter_flatMap_len, Nat.pow_succ]
    have e : ∀ x ∈ Fs, (((tuples Fs m).map (x :: ·)).filter (fun z => z.all p)).length =
        ind (p x) * (Fs.filter p).length ^ m := by
      intro x _
      rw [filter_cons_map_len, tuples_all_count Fs p m]
    have h1 := List.map_congr_left e
    rw [h1]
    have e2 : ∀ (L : List α) (c : Nat),
        natSum (L.map (fun x => ind (p x) * c)) = (L.filter p).length * c := by
      intro L c
      induction L with
      | nil => simp [natSum_nil]
      | cons y L ih =>
        rw [List.map_cons, natSum_cons, ih]
        cases hy : p y
        · rw [List.filter_cons_of_neg (by rw [hy]; decide), ind_false, Nat.zero_mul,
            Nat.zero_add]
        · rw [List.filter_cons_of_pos hy, ind_true, Nat.one_mul, List.length_cons,
            Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [e2, Nat.mul_comm]

theorem tuples_length {α : Type} (Fs : List α) :
    ∀ m : Nat, (tuples Fs m).length = Fs.length ^ m
  | 0 => by rfl
  | m + 1 => by
    rw [tuples_succ, len_flatMap_eq, Nat.pow_succ]
    have e : ∀ x ∈ Fs, ((tuples Fs m).map (x :: ·)).length = Fs.length ^ m := by
      intro x _; rw [List.length_map, tuples_length Fs m]
    rw [List.map_congr_left e, natSum_map_const, Nat.mul_comm]

theorem mem_tuples_length {α : Type} (Fs : List α) :
    ∀ (m : Nat) (z : List α), z ∈ tuples Fs m → z.length = m
  | 0, z, h => by
    rw [tuples_zero] at h
    cases h with
    | head => rfl
    | tail _ h => cases h
  | m + 1, z, h => by
    rw [tuples_succ] at h
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [List.length_cons, mem_tuples_length Fs m t ht]

/-- The evader `φ_z(c) j = c(z_j)`. -/
def rsEval (z : List F) (c : F → F) (j : Nat) : F := c (z.getD j zero)

theorem rsEval_linear (C : (F → F) → Prop) (m : Nat) :
    EvaderLinear C (List.range m) (rsEval (F := F)) := by
  intro _ _ _ _ _ _ _ _ _; rfl

theorem range_all_getD (p : F → Bool) :
    ∀ z : List F, (List.range z.length).all (fun j => p (z.getD j zero)) = z.all p
  | [] => by rfl
  | x :: z => by
    rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map, List.all_cons]
    have e : ((fun j => p ((x :: z).getD j zero)) ∘ Nat.succ) = (fun j => p (z.getD j zero)) := by
      funext j; rfl
    rw [e, range_all_getD p z]
    rfl

/-- **Lemma 2.5.** The `m`-point univariate evader kills a nonzero codeword at no more than
    `d^m` of the `|F|^m` tuples. -/
theorem rs_evader_error [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (hFsNd : Fs.Nodup)
    (d m : Nat) : EvaderError (RsCode d) (List.range m) (rsEval (F := F)) (tuples Fs m) (d ^ m) := by
  intro c hc hne
  have e : (tuples Fs m).filter (fun z => vanishes (List.range m) rsEval z c) =
      (tuples Fs m).filter (fun z => z.all (fun x => decide (c x = zero))) := by
    apply List.filter_congr
    intro z hz
    have hl := mem_tuples_length Fs m z hz
    unfold vanishes
    rw [← hl]
    exact range_all_getD (fun x => decide (c x = zero)) z
  rw [e, tuples_all_count]
  exact Nat.pow_le_pow_left (rsCode_roots_le Fs hFs d c hc hne Fs hFsNd) m

/-! ## The list of close codewords -/

theorem evalCoeffs_append_zeros :
    ∀ (p : List F) (k : Nat) (x : F),
      RoundPoly.evalCoeffs (p ++ List.replicate k zero) x = RoundPoly.evalCoeffs p x
  | [], 0, _ => by rfl
  | [], k + 1, x => by
    rw [List.nil_append, List.replicate_succ, RoundPoly.evalCoeffs_cons,
      ← List.nil_append (List.replicate k zero), evalCoeffs_append_zeros [] k x,
      RoundPoly.evalCoeffs_nil, LawfulCommRing.mul_zero, LawfulCommRing.zero_add]
  | c :: cs, k, x => by
    rw [List.cons_append, RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons,
      evalCoeffs_append_zeros cs k x]

theorem mem_tuples_of_length {α : Type} (Fs : List α) (hFs : ∀ x : α, x ∈ Fs) :
    ∀ (z : List α), z ∈ tuples Fs z.length
  | [] => by show [] ∈ tuples Fs 0; rw [tuples_zero]; exact .head _
  | x :: z => by
    rw [List.length_cons, tuples_succ]
    exact List.mem_flatMap.mpr ⟨x, hFs x, List.mem_map.mpr ⟨z, mem_tuples_of_length Fs hFs z, rfl⟩⟩

/-- Agreement count of two functions on `D`. -/
@[expose] def agreeOn [DecidableEq F] (D : List F) (f g : F → F) : Nat :=
  (D.filter (fun x => decide (f x = g x))).length

/-- Every codeword of degree at most `d` agreeing with `w` on at least `A` points of `D`,
    each listed once. -/
def rsClose [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (D : List F) (d A : Nat)
    (w : F → F) : List (F → F) :=
  @JohnsonBound.dedupFirst (F → F) (funDecEq Fs hFs)
    (((tuples Fs (d + 1)).map (fun p => RoundPoly.evalCoeffs p)).filter
      (fun c => decide (A ≤ agreeOn D c w)))

theorem mem_rsClose [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (D : List F)
    (d A : Nat) (w c : F → F) :
    c ∈ rsClose Fs hFs D d A w ↔ RsCode d c ∧ A ≤ agreeOn D c w := by
  unfold rsClose
  rw [@JohnsonBound.mem_dedupFirst_iff (F → F) (funDecEq Fs hFs), List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hA⟩
    exact ⟨⟨p, Nat.le_of_eq (mem_tuples_length Fs (d + 1) p hp), fun _ => rfl⟩,
      of_decide_eq_true hA⟩
  · rintro ⟨⟨p, hp, hpc⟩, hA⟩
    refine ⟨⟨p ++ List.replicate (d + 1 - p.length) zero, ?_, ?_⟩, decide_eq_true hA⟩
    · have hl : (p ++ List.replicate (d + 1 - p.length) zero).length = d + 1 := by
        rw [List.length_append, List.length_replicate]; omega
      have := mem_tuples_of_length Fs hFs (p ++ List.replicate (d + 1 - p.length) zero)
      rw [hl] at this
      exact this
    · funext x
      rw [evalCoeffs_append_zeros, hpc x]

/-- **Johnson list size for Reed–Solomon codes.** -/
theorem rsClose_length_le [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (D : List F)
    (hD : D.Nodup) (d A : Nat) (w : F → F) (hDen : D.length * d < A * A) :
    (rsClose Fs hFs D d A w).length ≤ JohnsonBound.johnsonBound D.length A d := by
  letI : DecidableEq (F → F) := funDecEq Fs hFs
  refine beep_johnson_list_le D hD d A w (rsClose Fs hFs D d A w)
    (JohnsonBound.dedupFirst_nodup _) ?_ ?_ hDen
  · intro c hc c' hc' hne
    exact rsCode_agree_le Fs hFs d D hD c c' ((mem_rsClose Fs hFs D d A w c).mp hc).1
      ((mem_rsClose Fs hFs D d A w c').mp hc').1 hne
  · intro c hc
    exact ((mem_rsClose Fs hFs D d A w c).mp hc).2

/-! ## One fold level -/

theorem natSum_div_cancel {a b c : Nat} (hb : 0 < b) (h : a * b ≤ c * b) : a ≤ c :=
  Nat.le_of_mul_le_mul_right h hb

/-- **A DEEP-list fold level.** If `deepListLevelOk n d A m |F| T` holds for a duplicate-free
    domain `D` of `n` points, then for all words `u₁, u₂` and every reply strategy `b` there is a
    decidable set of heavy samples, of probability at most `2^-T` over the `|F|^m` tuples,
    outside which at most `e + 1 = n - A + 1` challenges are DEEP-MCA-bad; and
    `(e + 1) / |F| ≤ 2^-T`. -/
theorem beep_rs_deepList_level [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs)
    (hFsNd : Fs.Nodup) (D : List F) (hD : D.Nodup) (d A m T : Nat)
    (hok : deepListLevelOk D.length d A m Fs.length T = true) (u₁ u₂ : F → F)
    (b : List F → (Nat → F) × (Nat → F)) :
    ∃ H : List F → Bool,
      ((tuples Fs m).filter H).length * 2 ^ T ≤ (tuples Fs m).length ∧
      (∀ z, H z = false → ∀ As : List F, As.Nodup →
        (∀ α ∈ As, DeepBad D (RsCode d) (D.length - A) u₁ u₂ (List.range m) rsEval z
          (b z).1 (b z).2 α) → As.length ≤ D.length - A + 1) ∧
      (D.length - A + 1) * 2 ^ T ≤ Fs.length := by
  letI : DecidableEq (F → F) := funDecEq Fs hFs
  have hp := of_decide_eq_true hok
  obtain ⟨hdA, hAn, hDen, hDeep, hFold⟩ := hp
  let n := D.length
  let e := n - A
  let L := n * (A - d) / (A * A - n * d)
  let close : F → List (F → F) := fun α => rsClose Fs hFs D d A (lineW u₁ u₂ α)
  let P := pretenderPairs Fs close
  have hcover : ∀ (α : F) (c : F → F), Pretender D (RsCode d) e u₁ u₂ α c → (α, c) ∈ P := by
    intro α c h
    refine beep_pretender_pairs_cover D (RsCode d) e u₁ u₂ Fs hFs close ?_ α c h
    intro α' c' hc' hagr
    exact (mem_rsClose Fs hFs D d A _ c').mpr ⟨hc', by unfold agreeOn; omega⟩
  have hPC : ∀ p ∈ P, RsCode d p.2 := beep_pretender_pairs_codewords (RsCode d) Fs close
    (fun α c hc => ((mem_rsClose Fs hFs D d A _ c).mp hc).1)
  have hPlen : P.length ≤ Fs.length * L := beep_pretender_pairs_length_le Fs close L (fun α => by
    have := rsClose_length_le Fs hFs D hD d A (lineW u₁ u₂ α) hDen
    rw [JohnsonBound.johnsonBound_eq] at this
    exact this)
  refine ⟨heavy (List.range m) rsEval P e (e + 2) b, ?_, ?_, hFold⟩
  · have hc := beep_heavy_count_le (RsCode d) (rsCode_linear d) (List.range m) rsEval
      (rsEval_linear _ m) (tuples Fs m) (d ^ m) (rs_evader_error Fs hFs hFsNd d m) P hPC b e
      (e + 2)
    have ht : (e + 2) * (e + 2 - 1) * (e + 2 - (e + 1)) = (e + 2) * (e + 1) := by
      rw [show e + 2 - 1 = e + 1 by omega, show e + 2 - (e + 1) = 1 by omega, Nat.mul_one]
    rw [ht] at hc
    have hP3 : P.length * P.length * P.length * d ^ m ≤ (Fs.length * L) ^ 3 * d ^ m := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hPlen hPlen) hPlen)
    have hchain : ((tuples Fs m).filter (heavy (List.range m) rsEval P e (e + 2) b)).length *
        2 ^ T * ((e + 2) * (e + 1)) ≤ (tuples Fs m).length * ((e + 2) * (e + 1)) := by
      rw [tuples_length]
      calc _ = ((tuples Fs m).filter (heavy (List.range m) rsEval P e (e + 2) b)).length *
              ((e + 2) * (e + 1)) * 2 ^ T := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ T), ← Nat.mul_assoc]
        _ ≤ P.length * P.length * P.length * d ^ m * 2 ^ T := Nat.mul_le_mul_right _ hc
        _ ≤ (Fs.length * L) ^ 3 * d ^ m * 2 ^ T := Nat.mul_le_mul_right _ hP3
        _ ≤ (e + 2) * (e + 1) * Fs.length ^ m := hDeep
        _ = Fs.length ^ m * ((e + 2) * (e + 1)) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos (by omega) (by omega))
  · intro z hz As hAs hBad
    exact beep_fold_round D (RsCode d) (rsCode_linear d) e u₁ u₂ (List.range m) rsEval P hcover
      b z hz As hAs hBad

/-! ## The stage checker -/

theorem deepListLevelsOk_of_lt (w : WhirDeepListWitness) (q : Nat) :
    ∀ k : Nat, deepListLevelsOk w q k = true → ∀ j, j < k →
      deepListLevelOk (w.fibers * 2 ^ j) (w.fibers * 2 ^ j / w.blowup + 2) (w.A * 2 ^ j) w.m q
        w.queryTargetBits = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    have h' : (deepListLevelsOk w q k && deepListLevelOk (w.fibers * 2 ^ k)
        (w.fibers * 2 ^ k / w.blowup + 2) (w.A * 2 ^ k) w.m q w.queryTargetBits) = true := h
    obtain ⟨hk, hlast⟩ := Bool.and_eq_true_iff.mp h'
    by_cases hjk : j = k
    · rw [hjk]; exact hlast
    · exact deepListLevelsOk_of_lt w q k hk j (by omega)

/-- **The DEEP-list stage certificate.** A witness accepted over a field enumerated by `Fs`
    gives, at every fold level `j < sFolds` on any duplicate-free domain of
    `fibers * 2^j` points, the statement of `beep_rs_deepList_level`; and among duplicate-free
    query tuples on a duplicate-free fiber list, those inside any set of at most `A` fibers
    are fewer than a `2^-T` fraction. -/
theorem checkWhirDeepListWitness_sound [DecidableEq F] (w : WhirDeepListWitness) (Fs : List F)
    (hFs : ∀ x : F, x ∈ Fs) (hFsNd : Fs.Nodup)
    (hok : checkWhirDeepListWitness w Fs.length = true) :
    (∀ j, j < w.sFolds → ∀ (D : List F), D.Nodup → D.length = w.fibers * 2 ^ j →
      ∀ (u₁ u₂ : F → F) (b : List F → (Nat → F) × (Nat → F)),
      ∃ H : List F → Bool,
        ((tuples Fs w.m).filter H).length * 2 ^ w.queryTargetBits ≤ (tuples Fs w.m).length ∧
        (∀ z, H z = false → ∀ As : List F, As.Nodup →
          (∀ α ∈ As, DeepBad D (RsCode (w.fibers * 2 ^ j / w.blowup + 2))
            (D.length - w.A * 2 ^ j) u₁ u₂ (List.range w.m) rsEval z (b z).1 (b z).2 α) →
          As.length ≤ D.length - w.A * 2 ^ j + 1) ∧
        (D.length - w.A * 2 ^ j + 1) * 2 ^ w.queryTargetBits ≤ Fs.length) ∧
    (∀ {I : Type} [DecidableEq I] (U : List I) (good : I → Bool), U.Nodup →
      U.length = w.fibers → (U.filter good).length ≤ w.A →
      ((affineDistinctTuples w.queries U).filter (fun t => t.all good)).length *
          2 ^ w.queryTargetBits < (affineDistinctTuples w.queries U).length) := by
  unfold checkWhirDeepListWitness at hok
  obtain ⟨hab, hq⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨_, hlev⟩ := Bool.and_eq_true_iff.mp hab
  have hquery := of_decide_eq_true hq
  refine ⟨fun j hj D hD hlen u₁ u₂ b => ?_, fun {I} _ U good hU hUlen hgood => ?_⟩
  · have h := deepListLevelsOk_of_lt w Fs.length w.sFolds hlev j hj
    have h' : deepListLevelOk D.length (w.fibers * 2 ^ j / w.blowup + 2) (w.A * 2 ^ j) w.m
        Fs.length w.queryTargetBits = true := by rw [hlen]; exact h
    exact beep_rs_deepList_level Fs hFs hFsNd D hD _ _ _ _ h' u₁ u₂ b
  · have hle := affineDistinctTuples_all_good_le w.queries w.A U good hU hgood
    rw [affineDistinctTuples_length w.queries hU, hUlen]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hquery

/-! ## The rate-1/2 table and the mutations it rejects -/

/-- `|F_{p^5}|` for the Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
@[expose] def quinticGoldilocksOrder : Nat := (2 ^ 64 - 2 ^ 32 + 1) ^ 5

/-- Stage-0 folds of `pcs.rs::stage_geometry` for `16 ≤ logCells ≤ 28`. -/
@[expose] def stage0Folds (logCells : Nat) : Nat :=
  if logCells ≤ 16 then 4 else if logCells ≤ 20 then 5 else 6

/-- Rate-1/2 Stage-0 agreement threshold and query count at `T = 267`, five evader points. -/
def rateHalfDeepListAQ (logCells : Nat) : Nat × Nat :=
  match logCells with
  | 16 => (5795, 515) | 17 => (5795, 515) | 18 => (11587, 524) | 19 => (23172, 529)
  | 20 => (46343, 532) | 21 => (46343, 532) | 22 => (92684, 533) | 23 => (185366, 534)
  | 24 => (370730, 534) | 25 => (741457, 534) | 26 => (1482912, 534) | 27 => (2965823, 534)
  | _ => (5931644, 534)

/-- The rate-1/2 DEEP-list Stage-0 witness for a table of `2^logCells` cells. -/
def rateHalfDeepListWitness (logCells : Nat) : WhirDeepListWitness where
  fibers := 2 * 2 ^ (logCells - stage0Folds logCells)
  blowup := 2
  sFolds := stage0Folds logCells
  A := (rateHalfDeepListAQ logCells).1
  m := 5
  queries := (rateHalfDeepListAQ logCells).2
  queryTargetBits := 267

/-- Every rate-1/2 Stage-0 witness for `2^16 … 2^28` cells is accepted. -/
theorem deepList_rate_half_certified :
    (List.range 13).all (fun i =>
      checkWhirDeepListWitness (rateHalfDeepListWitness (16 + i)) quinticGoldilocksOrder) =
      true := by
  decide +kernel

/-- The `2^20` witness with the agreement lowered by one sits at the Johnson radius
    (`(A - 1)^2 ≤ n d` on the first fold level) and is rejected. -/
theorem deepList_check_rejects_agreement_at_johnson_radius :
    ¬ (checkWhirDeepListWitness { rateHalfDeepListWitness 20 with A := 46342 }
      quinticGoldilocksOrder = true) := by
  decide +kernel

/-- Four evader points do not make the DEEP round meet `2^-267`. -/
theorem deepList_check_rejects_four_evader_points :
    ¬ (checkWhirDeepListWitness { rateHalfDeepListWitness 20 with m := 4 }
      quinticGoldilocksOrder = true) := by
  decide +kernel

/-- One query fewer misses the exact distinct-fiber bound. -/
theorem deepList_check_rejects_one_query_fewer :
    ¬ (checkWhirDeepListWitness { rateHalfDeepListWitness 20 with queries := 531 }
      quinticGoldilocksOrder = true) := by
  decide +kernel

/-! ## Out-of-domain samples pin a list -/

/-- `c` answers `r` at every sampled point of `z`. -/
def oodMatches [DecidableEq F] (m : Nat) (z : List F) (r : Nat → F) (c : F → F) : Bool :=
  (List.range m).all (fun j => decide (c (z.getD j zero) = r j))

/-- Union bound for a filter by an existential over a list. -/
theorem len_filter_any_le {α β : Type} (g : β → α → Bool) (Zs : List α) :
    ∀ L : List β, (Zs.filter (fun z => L.any (fun p => g p z))).length ≤
      natSum (L.map (fun p => (Zs.filter (g p)).length))
  | [] => by
    rw [List.map_nil, natSum_nil]
    refine Nat.le_of_eq ?_
    refine Nat.eq_zero_of_le_zero (Nat.le_trans (len_filter_le_of_imp _ (fun _ => false) Zs
      (fun z _ h => by rw [List.any_nil] at h; exact h)) (Nat.le_of_eq (len_filter_false Zs)))
  | p :: L => by
    rw [List.map_cons, natSum_cons]
    have ih := len_filter_any_le g Zs L
    have hsplit : (Zs.filter (fun z => (p :: L).any (fun p => g p z))).length ≤
        (Zs.filter (g p)).length + (Zs.filter (fun z => L.any (fun p => g p z))).length := by
      have h := len_filter_split (fun z => (p :: L).any (fun p => g p z)) (g p) Zs
      have h1 : (Zs.filter (fun z => (p :: L).any (fun p => g p z) && g p z)).length ≤
          (Zs.filter (g p)).length :=
        len_filter_le_of_imp _ _ Zs (fun z _ hz => (Bool.and_eq_true_iff.mp hz).2)
      have h2 : (Zs.filter (fun z => (p :: L).any (fun p => g p z) && !g p z)).length ≤
          (Zs.filter (fun z => L.any (fun p => g p z))).length :=
        len_filter_le_of_imp _ _ Zs (fun z _ hz => by
          obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp hz
          rw [List.any_cons] at ha
          cases hg : g p z with
          | true => rw [hg] at hn; exact Bool.noConfusion hn
          | false => rw [hg, Bool.false_or] at ha; exact ha)
      omega
    omega

/-- **Out-of-domain samples pin a list.** For any list `cs` of codewords of degree at most `d`
    and any reply function `r`, at most `|cs|² d^m` of the `|F|^m` sample tuples admit two
    distinct members of `cs` that both match the reply at all `m` points. Outside that set at
    most one member of a decoded list is consistent with the prover's out-of-domain answers. -/
theorem rs_ood_pins_list [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs)
    (hFsNd : Fs.Nodup) (d m : Nat) (cs : List (F → F)) (hcs : ∀ c ∈ cs, RsCode d c)
    (r : List F → Nat → F) :
    ((tuples Fs m).filter (fun z => cs.any (fun c => cs.any (fun c' =>
        @decide (c ≠ c') (@instDecidableNot _ (funDecEq Fs hFs c c')) &&
          oodMatches m z (r z) c && oodMatches m z (r z) c')))).length ≤
      cs.length * cs.length * d ^ m := by
  letI : DecidableEq (F → F) := funDecEq Fs hFs
  let pairs := cs.flatMap (fun c => cs.map (fun c' => (c, c')))
  let g : (F → F) × (F → F) → List F → Bool := fun p z =>
    decide (p.1 ≠ p.2) && vanishes (List.range m) rsEval z (comb one (neg one) p.1 p.2)
  have himp := len_filter_le_of_imp
    (fun z => cs.any (fun c => cs.any (fun c' =>
        decide (c ≠ c') && oodMatches m z (r z) c && oodMatches m z (r z) c')))
    (fun z => pairs.any (fun p => g p z)) (tuples Fs m) (fun z _ hz => by
      obtain ⟨c, hc, hz'⟩ := List.any_eq_true.mp hz
      obtain ⟨c', hc', hzz⟩ := List.any_eq_true.mp hz'
      obtain ⟨hab, hm'⟩ := Bool.and_eq_true_iff.mp hzz
      obtain ⟨hne, hm⟩ := Bool.and_eq_true_iff.mp hab
      refine List.any_eq_true.mpr ⟨(c, c'), List.mem_flatMap.mpr ⟨c, hc,
        List.mem_map.mpr ⟨c', hc', rfl⟩⟩, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨hne, ?_⟩
      unfold vanishes
      refine List.all_eq_true.mpr (fun j hj => decide_eq_true ?_)
      have e1 := of_decide_eq_true (List.all_eq_true.mp hm j hj)
      have e2 := of_decide_eq_true (List.all_eq_true.mp hm' j hj)
      show add (mul one (c (z.getD j zero))) (mul (neg one) (c' (z.getD j zero))) = zero
      rw [e1, e2]
      constructive_ring)
  refine Nat.le_trans himp (Nat.le_trans (len_filter_any_le g (tuples Fs m) pairs) ?_)
  have hterm : ∀ p ∈ pairs, ((tuples Fs m).filter (g p)).length ≤ d ^ m := by
    intro p hp
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
    by_cases hne : c = c'
    · refine Nat.le_trans (len_filter_le_of_imp _ (fun _ => false) _ (fun z _ hz => ?_))
        (Nat.le_trans (Nat.le_of_eq (len_filter_false _)) (Nat.zero_le _))
      have := (Bool.and_eq_true_iff.mp hz).1
      exact absurd hne (of_decide_eq_true this)
    · have hmem := (rsCode_linear (F := F) d).comb_mem one (neg one) c c' (hcs c hc) (hcs c' hc')
      have hz : comb one (neg one) c c' ≠ zeroW := by
        intro h
        apply hne
        funext x
        have hx := congrFun h x
        change add (mul one (c x)) (mul (neg one) (c' x)) = zero at hx
        have e : c x = add (add (mul one (c x)) (mul (neg one) (c' x))) (c' x) := by
          constructive_ring
        rw [e, hx, LawfulCommRing.zero_add]
      refine Nat.le_trans (len_filter_le_of_imp _ _ _ (fun z _ hz' =>
        (Bool.and_eq_true_iff.mp hz').2)) ?_
      exact rs_evader_error Fs hFs hFsNd d m _ hmem hz
  refine Nat.le_trans (natSum_map_le _ (fun _ => d ^ m) pairs hterm) ?_
  rw [natSum_map_const]
  have hl : pairs.length = cs.length * cs.length :=
    flatMap_const_length cs.length _ cs (fun c _ => List.length_map _)
  rw [hl]
  exact Nat.le_refl _

-- Owning-module audit certificates.
#verify_constructive Qsag.Beep.rsCode_linear
#verify_constructive Qsag.Beep.rs_evader_error
#verify_constructive Qsag.Beep.rsClose_length_le
#verify_constructive Qsag.Beep.rs_ood_pins_list
#verify_constructive Qsag.Beep.beep_rs_deepList_level
#verify_constructive Qsag.Beep.checkWhirDeepListWitness_sound
#verify_constructive Qsag.Beep.deepList_rate_half_certified
#tooth_pair Qsag.Beep.deepList_rate_half_certified vs Qsag.Beep.deepList_check_rejects_agreement_at_johnson_radius
#tooth_pair Qsag.Beep.deepList_rate_half_certified vs Qsag.Beep.deepList_check_rejects_four_evader_points
#tooth_pair Qsag.Beep.deepList_rate_half_certified vs Qsag.Beep.deepList_check_rejects_one_query_fewer

end Beep
end Qsag
end
