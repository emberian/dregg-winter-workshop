-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowOrderAdmission
import PanZk.Pool.FlowSilentHandover

/-!
# From short coefficients to exact opening of a flow batch

The two NTT products in `orderNoise` are centered CRT representatives of signed
negacyclic sums. Centering can only decrease their absolute values. This lets
us budget the error using the key coefficients before transformation.

The packed admission fields and the full NTT spend relation have different
bounds. An admission checks drawn equations. The arithmetic for its packed
words does not require that the draws establish all the NTT equations.
-/

namespace PanZk.Pool.FlowCurve

open PanZk.Pool.FlowSilentHandover (negacyclicMulInt negacyclicMulMod negacyclicMulCrt
  ntt256_negacyclicMul sumFinInt sumFinNat)
open PanZk.Pool.MultiVenueSuperposition

set_option autoImplicit false

abbrev FlowCoeffs := Fin flowRank → Fin 256 → Int

/-- Transform a vector of signed coefficients as in the spend relation. -/
def flowHat {n : Nat} (x : Fin n → Fin 256 → Int) : CrtVec n :=
  fun k => crtNtt256 (encodeIntPoly (x k))

private theorem signed_product_mod {q : Nat} (hq : 0 < q) (a b : Int) (wrap : Prop)
    [Decidable wrap] :
    let p := ((a % (q : Int)).toNat * (b % (q : Int)).toNat) % q
    ((if wrap then (q - p) % q else p : Nat) : Int) =
      ((if wrap then -1 else 1 : Int) * (a * b)) % (q : Int) := by
  intro p
  have hp : (p : Int) = (a * b) % (q : Int) := by
    unfold p
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← Int.mul_emod]
  split
  · have lt : p < q := Nat.mod_lt _ hq
    rw [Int.natCast_emod, Int.ofNat_sub (by omega : p ≤ q), hp, Int.sub_emod_emod,
      Int.neg_one_mul, Int.neg_emod_eq_sub_emod]
  · rw [Int.one_mul, hp]

private theorem sum_mod_signed {q : Nat} {α : Type} (xs : List α) (f : α → Nat) (g : α → Int)
    (h : ∀ i, (f i : Int) = g i % (q : Int)) :
    (((xs.map f).sum % q : Nat) : Int) = (xs.map g).sum % (q : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Int.natCast_emod] at ih
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.natCast_emod,
      Int.natCast_add, Int.add_emod, h x, Int.emod_emod, ih, ← Int.add_emod]

private theorem negacyclic_signed {q : Nat} (hq : 0 < q) (a b : Fin 256 → Int) (i : Fin 256) :
    negacyclicMulMod q (fun j => (a j % (q : Int)).toNat) (fun j => (b j % (q : Int)).toNat) i =
      (negacyclicMulInt a b i % (q : Int)).toNat := by
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  unfold negacyclicMulMod negacyclicMulInt sumFinNat sumFinInt
  apply sum_mod_signed
  intro u
  simpa only [ite_not] using signed_product_mod hq (a u)
    (b ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩) (¬u.val ≤ i.val)

private theorem ntt_signed_product (a b : Fin 256 → Int) :
    crtPointwiseMul (crtNtt256 (encodeIntPoly a)) (crtNtt256 (encodeIntPoly b)) =
      crtNtt256 (encodeIntPoly (negacyclicMulInt a b)) := by
  have prod : negacyclicMulCrt (encodeIntPoly a) (encodeIntPoly b) =
      encodeIntPoly (negacyclicMulInt a b) := funext fun i =>
    Prod.ext (negacyclic_signed (q := q0) (by decide) a b i)
      (negacyclic_signed (q := q1) (by decide) a b i)
  rw [← prod]
  symm
  funext j
  exact Prod.ext
    (ntt256_negacyclicMul (q := q0) (by decide) psi0_root512_spec.1 psi0_root512_spec.2
      (fun i => (encodeIntPoly a i).1) (fun i => (encodeIntPoly b i).1) j)
    (ntt256_negacyclicMul (q := q1) (by decide) psi1_root512_spec.1 psi1_root512_spec.2
      (fun i => (encodeIntPoly a i).2) (fun i => (encodeIntPoly b i).2) j)

private theorem negacyclic_norm {A B : Nat} {a b : Fin 256 → Int}
    (ha : IntNormLe A a) (hb : IntNormLe B b) :
    IntNormLe (256 * (A * B)) (negacyclicMulInt a b) := by
  intro i
  unfold negacyclicMulInt sumFinInt
  refine Nat.le_trans (natAbs_sum_map_le _ _ (A * B) ?_) (by simp)
  intro u _
  have h := Nat.mul_le_mul (ha u) (hb ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩)
  dsimp only
  split <;> simp only [Int.one_mul, Int.neg_one_mul, Int.natAbs_neg, Int.natAbs_mul] <;> exact h

private theorem encode_add (a b : Fin 256 → Int) :
    crtAdd (encodeIntPoly a) (encodeIntPoly b) = encodeIntPoly (fun i => a i + b i) := by
  funext i
  apply Prod.ext <;> simp only [crtAdd, encodeIntPoly, q0, q1] <;> omega

private theorem ntt_zero : crtNtt256 crtZero = crtZero := by
  have h := crtNtt256_add crtZero crtZero
  rw [show crtAdd crtZero crtZero = crtZero from rfl] at h
  funext i
  have e := congrFun h i
  obtain ⟨h₀, h₁⟩ := crtNtt256_canonical crtZero i
  have e₀ := congrArg Prod.fst e
  have e₁ := congrArg Prod.snd e
  apply Prod.ext <;> simp only [crtAdd, crtZero, q0, q1] at e₀ e₁ h₀ h₁ ⊢ <;> omega

/-- An integer representative of the transformed dot product, with no
hypothesis on its size relative to the CRT modulus. -/
private theorem dot_lift {A B : Nat} {n : Nat} (a b : Fin n → Fin 256 → Int)
    (ha : ∀ k, IntNormLe A (a k)) (hb : ∀ k, IntNormLe B (b k)) :
    ∃ z, IntNormLe (n * (256 * (A * B))) z ∧
      crtDot (flowHat a) (flowHat b) = crtNtt256 (encodeIntPoly z) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    exact ntt_zero.symm
  | succ n ih =>
    obtain ⟨z, hz, hd⟩ := ih (fun k => a k.castSucc) (fun k => b k.castSucc)
      (fun k => ha _) (fun k => hb _)
    let j := Fin.last n
    refine ⟨fun i => z i + negacyclicMulInt (a j) (b j) i, ?_, ?_⟩
    · intro i
      have h₁ := hz i
      have h₂ := negacyclic_norm (ha j) (hb j) i
      rw [Nat.succ_mul]
      dsimp only
      omega
    · rw [← encode_add, crtNtt256_add, ← hd, ← ntt_signed_product]
      funext i
      exact Prod.ext (Nat.add_mod_mod _ _ _).symm (Nat.add_mod_mod _ _ _).symm

private theorem centered_encode_le (z : Fin 256 → Int) (i : Fin 256) :
    (centeredLift (encodeIntPoly z i)).natAbs ≤ (z i).natAbs := by
  let x := (z i % (modulusQ : Int)).toNat
  have hx : (x : Int) = z i % (modulusQ : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hxlt : x < modulusQ := by unfold modulusQ q0 q1 at hx ⊢; omega
  have h₀ : x % q0 = (encodeIntPoly z i).1 := by
    simp only [encodeIntPoly, modulusQ, q0, q1] at hx ⊢; omega
  have h₁ : x % q1 = (encodeIntPoly z i).2 := by
    simp only [encodeIntPoly, modulusQ, q0, q1] at hx ⊢; omega
  unfold centeredLift
  rw [← h₀, ← h₁, crtReconstruct_of_mods x hxlt]
  unfold modulusQ q0 q1 at hx ⊢
  split <;> omega

/-- The actual inverse NTT of the pointwise inner product has centered
coefficients bounded by the number of products times their maximum size. -/
theorem keyMask_norm {A B : Nat} {a b : FlowCoeffs}
    (ha : ∀ k, IntNormLe A (a k)) (hb : ∀ k, IntNormLe B (b k)) :
    IntNormLe (flowRank * (256 * (A * B)))
      (fun i => centeredLift (keyMask (flowHat a) (fun k => encodeIntPoly (b k)) i)) := by
  obtain ⟨z, hz, hd⟩ := dot_lift a b ha hb
  have hc : (encodeIntPoly z).Canonical := by
    intro i
    simp only [encodeIntPoly, q0, q1]
    omega
  change IntNormLe _ (fun i => centeredLift (crtIntt256 (crtDot (flowHat a) (flowHat b)) i))
  rw [hd, crtIntt256_crtNtt256 _ hc]
  exact fun i => Nat.le_trans (centered_encode_le z i) (hz i)

theorem orderNoise_norm {S P R U W : Nat} {s pk r e₁ : FlowCoeffs} {e₂ : Fin 256 → Int}
    (hs : ∀ k, IntNormLe S (s k)) (hp : ∀ k, IntNormLe P (pk k))
    (hr : ∀ k, IntNormLe R (r k)) (hu : ∀ k, IntNormLe U (e₁ k)) (hw : IntNormLe W e₂) :
    IntNormLe (orderNoiseBound S P R U W) (orderNoise (flowHat s) (flowHat pk) r e₁ e₂) := by
  intro i
  have h₁ := keyMask_norm hp hr i
  have h₂ := keyMask_norm hs hu i
  have h₃ := hw i
  dsimp only at h₁ h₂
  unfold orderNoiseBound orderNoise
  omega

/-! ## Opening at the limits of the node -/

/-- A coefficient bound on the aggregate secret or public-key error.
A transferred key can use any proved bound up to `2^40`. -/
def KeyBound (K : Nat) (x : FlowCoeffs) : Prop := ∀ k, IntNormLe K (x k)

/-- Sum of at most 2048 dealers with `FLOW_SHORT_BOUND = 4` per coefficient. -/
theorem dealerBound_sum (xs : List FlowCoeffs) (count : xs.length ≤ 2048)
    (short : ∀ x ∈ xs, ∀ k, IntNormLe 4 (x k)) :
    KeyBound (2048 * 4) (fun k i => (xs.map (fun x => x k i)).sum) :=
  fun k i => Nat.le_trans (natAbs_sum_map_le xs (fun x => x k i) 4 (fun x h => short x h k i))
    (Nat.mul_le_mul_right 4 count)

/-- Bound for the full widths of `FlowOrderAdmission.cuts`, including their negative endpoints. -/
def admissionNoiseBound (K : Nat) : Nat :=
  orderNoiseBound K K 8 (2 ^ 16) (2 ^ 18)

/-- The admission widths fit the Rust residual cap with room for larger
key norms than a fresh deal. The combined flood is counted once. -/
theorem admission_budget {B K : Nat} (cap : B ≤ 48) (keyCap : K ≤ 2 ^ 40) :
    B * admissionNoiseBound K + 2048 * 2 ^ 64 < 2 ^ 80 := by
  have h := Nat.mul_le_mul_right (admissionNoiseBound K) cap
  unfold admissionNoiseBound orderNoiseBound flowRank at h ⊢
  omega

#tooth doubled_count_exceeds_residual_budget :
    2 ^ 80 ≤ 2 ^ 39 * admissionNoiseBound (2048 * 4) + 2048 * 2 ^ 64 := by decide

private theorem noiseSum_eq {V : Nat} (os : List (SuperpositionOrder V)) (i : Fin 256) :
    noiseSum os i = (os.map (fun o => o.noise i)).sum := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [noiseSum, ih, List.map_cons, List.sum_cons]

private theorem volume_le {V : Nat} (os : List (SuperpositionOrder V))
    (h : ∀ o ∈ os, ∀ i, slotOf o.wide i ≤ 2 ^ 30) (i : Fin 256) :
    slotOf (sumSchedules (os.map (·.wide))) i ≤ os.length * 2 ^ 30 := by
  induction os with
  | nil => simp [slotOf, sumSchedules]
  | cons o os ih =>
    have a := h o List.mem_cons_self i
    have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have eq : slotOf (sumSchedules ((o :: os).map (·.wide))) i =
        slotOf o.wide i + slotOf (sumSchedules (os.map (·.wide))) i := by
      unfold slotOf
      split <;> rfl
    rw [eq, List.length_cons, Nat.succ_mul]
    omega

/-- The signed output is exact even before converting to `Nat`. -/
def OpensExactly {V : Nat} (sHat : CrtVecFlow) (os : List (SuperpositionOrder V))
    (flood : Fin 256 → Int) : Prop :=
  let U := crtVecSumBatch (os.map (·.u))
  let W := crtSumBatch (os.map (·.w))
  let D := crtAdd (keyMask sHat U) (encodeIntPoly flood)
  let S := sumSchedules (os.map (·.wide))
  (∀ i, (noiseSum os i - flood i).natAbs < flowDelta / 2 ∧
    roundDeltaInt (centeredLift (crtSub W D i)) = (slotOf S i : Int)) ∧
    decodeAggregate (crtSub W D) = S

private theorem bounded_batch_opens {V B K : Nat} (keyCap : K ≤ 2 ^ 40) (sHat : CrtVecFlow)
    (os : List (SuperpositionOrder V)) (count : os.length ≤ B) (cap : B ≤ 48)
    (flood : Fin 256 → Int) (hf : IntNormLe (2048 * 2 ^ 64) flood)
    (h : ∀ o ∈ os, o.Decrypts sHat ∧ IntNormLe (admissionNoiseBound K) o.noise ∧
      ∀ i, slotOf o.wide i ≤ 2 ^ 30) :
    OpensExactly sHat os flood := by
  have vol : ∀ i, slotOf (sumSchedules (os.map (·.wide))) i ≤ flowMaxAggregateLots := by
    intro i
    have hv := volume_le os (fun o ho => (h o ho).2.2) i
    unfold flowMaxAggregateLots
    omega
  have budget := Nat.lt_trans (admission_budget cap keyCap) rank25_admission_budget.2.2
  have err (i : Fin 256) := batchNoise_roundDelta os (fun o => o.noise i) (flood i) count
    (fun o ho => (h o ho).2.1 i) (hf i) budget
  have range (i : Fin 256) :
      -((flowDelta / 2 : Nat) : Int) ≤ noiseSum os i - flood i ∧
        noiseSum os i - flood i < ((flowDelta / 2 : Nat) : Int) := by
    have small := (err i).1
    rw [noiseSum_eq]
    omega
  have lift := lifts_opened sHat os (fun o ho => (h o ho).1) flood
  refine ⟨fun i => ?_, decodeAggregate_exact lift vol range⟩
  rw [centeredLift_scaled _ _ _ (lift i).1 (lift i).2 (vol i) (range i).1 (range i).2,
    noiseSum_eq]
  exact ⟨(err i).1, (err i).2 _⟩

private theorem tick_le_total (f : Fin 128 → Nat) (i : Fin 128) : f i ≤ sumTicks f := by
  have aux (l : List (Fin 128)) (n : Nat) :
      n ≤ l.foldl (fun acc t => acc + f t) n ∧
      (i ∈ l → f i ≤ l.foldl (fun acc t => acc + f t) n) := by
    induction l generalizing n with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hle, hm⟩ := ih (n + f j)
      rw [List.foldl_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro (rfl | mem)
      · omega
      · exact hm mem
  exact (aux (List.finRange 128) 0).2 (List.mem_finRange i)

/-- The NTT spend relation and the escrow cap expressed in lots. `noise` in
the batch record is exactly the noise of this witness. -/
def Spent {V : Nat} (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (o : SuperpositionOrder V) : Prop :=
  ∃ price tag cm r e₁ e₂ note,
    FlowOrderNttSat a (fun j => crtAdd (crtMatTransposeVec a (flowHat s) j) (flowHat pk j))
      price tag cm o.u o.w r e₁ e₂ o.wide note ∧
    note.amount.toNat < (2 ^ 30 + 1) * price ∧
    o.noise = orderNoise (flowHat s) (flowHat pk) r e₁ e₂

/-- From funded NTT spends to exact signed rounding and decoding. The node
truncates a batch at `MAX_FLOW_ORDERS = 48`. Neither a bound on the opened
residual nor a CRT no-wrap premise is required. -/
theorem flowOrderNttSat_batch_exact {V B : Nat} (a : Fin flowRank → CrtVecFlow)
    {s pk : FlowCoeffs} {K : Nat} (hs : KeyBound K s) (hp : KeyBound K pk) (keyCap : K ≤ 2 ^ 40)
    (os : List (SuperpositionOrder V)) (count : os.length ≤ B) (cap : B ≤ 48)
    (passed : ∀ o ∈ os, Spent a s pk o)
    (flood : Fin 256 → Int) (hf : IntNormLe (2048 * 2 ^ 64) flood) :
    OpensExactly (flowHat s) os flood := by
  apply bounded_batch_opens keyCap _ os count cap flood hf
  intro o ho
  obtain ⟨price, tag, cm, r, e₁, e₂, note, sat, paid, noise⟩ := passed o ho
  obtain ⟨_, buy, sell, _⟩ := flowOrderNttSat_sound a (flowHat s) (flowHat pk)
    price tag cm o.u o.w r e₁ e₂ o.wide note sat
  refine ⟨?_, ?_, ?_⟩
  · unfold SuperpositionOrder.Decrypts
    rw [noise]
    exact order_decrypts a _ _ _ _ _ _ _ _ sat.u_ntt_rel sat.w_ntt_rel
  · rw [noise]
    have short := orderNoise_norm hs hp sat.r_short sat.e1_short sat.e2_short
    have le : orderNoiseBound K K 4 (4 + 2 ^ 15) (4 + 2 ^ 17) ≤ admissionNoiseBound K := by
      unfold admissionNoiseBound orderNoiseBound flowRank
      omega
    exact fun i => Nat.le_trans (short i) le
  · have lots (f : Fin 128 → Nat) (h : sumTicks f * price ≤ note.amount.toNat) (t : Fin 128) :
        f t ≤ 2 ^ 30 := by
      have le := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h paid)
      have := tick_le_total f t
      omega
    intro i
    unfold slotOf
    split
    · exact lots _ buy _
    · exact lots _ sell _

/-! ## The actual packed words used by admission -/

open PanZk.Pool.FlowKeeperSettle (Market Order)
open PanZk.Pool.FlowOrderAdmission (Admitted Cut cuts cutsFrom Ladder)
open PanZk.Pool.SwapClear (Word)

/-- The very list used by `Admitted.each`. -/
def packedWords (bs : List (List Word)) : List Nat :=
  PanZk.Pool.FlowOrderAdmission.nats (cuts.map (Cut.of bs.flatten))

private theorem segment_le (bs : List (List Word)) (pre post : List Cut)
    (base bits per n j k : Nat) (shape : cuts = pre ++ (cutsFrom base bits per n ++ post))
    (idx : j = pre.length + k) (hk : k < n) :
    (packedWords bs).getD j 0 ≤ (BitVec.ofNat 64 (2 ^ bits - 1)).toNat := by
  have len : k < (cutsFrom base bits per n).length := by simpa [cutsFrom] using hk
  simp only [packedWords, PanZk.Pool.FlowOrderAdmission.nats, List.getD_eq_getElem?_getD,
    List.getElem?_map, shape, idx]
  rw [List.getElem?_append_right (by omega : pre.length ≤ pre.length + k),
    Nat.add_sub_cancel_left, List.getElem?_append_left len]
  simp only [cutsFrom, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact Cut.of_le _ _

def packedR (bs : List (List Word)) : FlowCoeffs :=
  fun k i => ((packedWords bs).getD (k.val * 256 + i.val) 0 : Int) - 8

def packedE₁ (bs : List (List Word)) : FlowCoeffs :=
  fun k i => ((packedWords bs).getD (6400 + (k.val * 256 + i.val)) 0 : Int) - 65536

def packedE₂ (bs : List (List Word)) : Fin 256 → Int :=
  fun i => ((packedWords bs).getD (12800 + i.val) 0 : Int) - 262144

theorem packed_norms (bs : List (List Word)) :
    (∀ k, IntNormLe 8 (packedR bs k)) ∧ (∀ k, IntNormLe (2 ^ 16) (packedE₁ bs k)) ∧
    IntNormLe (2 ^ 18) (packedE₂ bs) := by
  have idx (k : Fin flowRank) (i : Fin 256) : k.val * 256 + i.val < 6400 := by
    have := k.isLt
    unfold flowRank at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    have h : (packedWords bs).getD (k.val * 256 + i.val) 0 ≤ 15 :=
      segment_le bs [] (cutsFrom 400 17 3 6400 ++ cutsFrom 2534 19 3 256) 0 4 16 6400 _ _
        (by rw [cuts, List.append_assoc, List.nil_append]) (by simp) (idx k i)
    unfold packedR
    omega
  · intro k i
    have h : (packedWords bs).getD (6400 + (k.val * 256 + i.val)) 0 ≤ 131071 :=
      segment_le bs (cutsFrom 0 4 16 6400) (cutsFrom 2534 19 3 256) 400 17 3 6400 _ _
        (by rw [cuts, List.append_assoc]) (by simp [cutsFrom]) (idx k i)
    unfold packedE₁
    omega
  · intro i
    have h : (packedWords bs).getD (12800 + i.val) 0 ≤ 524287 :=
      segment_le bs (cutsFrom 0 4 16 6400 ++ cutsFrom 400 17 3 6400) [] 2534 19 3 256 _ _
        (by rw [cuts, List.append_nil]) (by simp [cutsFrom]) i.isLt
    unfold packedE₂
    omega

/-- The NTT ciphertext of a schedule and its short words. -/
def nttEntry (a : Fin flowRank → CrtVecFlow) (s pk r e₁ : FlowCoeffs)
    (e₂ : Fin 256 → Int) (sched : FlowStepSchedule) : SuperpositionOrder 1 :=
  let b := fun j => crtAdd (crtMatTransposeVec a (flowHat s) j) (flowHat pk j)
  let u := fun i => crtAdd (crtIntt256 (crtMatVec a (flowHat r) i)) (encodeIntPoly (e₁ i))
  let w := crtAdd (crtAdd (crtIntt256 (crtDot b (flowHat r))) (encodeIntPoly e₂))
    (encodeScaledSchedule sched)
  ⟨0, sched, u, w, orderNoise (flowHat s) (flowHat pk) r e₁ e₂⟩

private theorem wide_one (o : SuperpositionOrder 1) : o.wide = o.sched := by
  have hv : o.venue.val = 0 := by omega
  have step (f : Fin 128 → Nat) : embedSteps 1 0 f = f := by
    funext i
    have t : i.val < ticksPerSide 1 := i.isLt
    unfold embedSteps
    rw [ite_eq_left (Nat.div_eq_of_lt t)]
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt t))
  rw [SuperpositionOrder.wide, hv, embedVenue, step, step]

/-- The ciphertext computed from the admitted note and its digest's packed words. -/
def admissionEntry (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (x : Order × List (List Word)) : SuperpositionOrder 1 :=
  nttEntry a s pk (packedR x.2) (packedE₁ x.2) (packedE₂ x.2) x.1.schedule

@[simp] theorem admissionEntry_wide (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (x : Order × List (List Word)) : (admissionEntry a s pk x).wide = x.1.schedule :=
  wide_one _

/-- For every admitted batch the NTT ciphertexts of those witnesses open
exactly. The lot bound follows from the ladder's `FLOW_ADMIT_MAX_LOTS`.
This statement concerns the computed ciphertexts. The separate draw theorem
in `FlowOrderDraw` describes the check of supplied equations. -/
theorem admitted_batch_exact {B : Nat} (a : Fin flowRank → CrtVecFlow)
    {s pk : FlowCoeffs} {K : Nat} (hs : KeyBound K s) (hp : KeyBound K pk) (keyCap : K ≤ 2 ^ 40)
    {market : Market} {ladder : Ladder} (most : ladder.most.toNat ≤ 2 ^ 30)
    (xs : List (Order × List (List Word))) (count : xs.length ≤ B) (cap : B ≤ 48)
    (passed : ∀ x ∈ xs, ∃ cm feeCm digest eqs, Admitted market ladder cm feeCm digest eqs x.1 x.2)
    (flood : Fin 256 → Int) (hf : IntNormLe (2048 * 2 ^ 64) flood) :
    OpensExactly (flowHat s) (xs.map (admissionEntry a s pk)) flood := by
  apply bounded_batch_opens keyCap _ _ (by rw [List.length_map]; exact count : _ ≤ B) cap flood hf
  intro o ho
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
  obtain ⟨cm, feeCm, digest, eqs, ok⟩ := passed x hx
  obtain ⟨hr, hu, hw⟩ := packed_norms x.2
  refine ⟨?_, orderNoise_norm hs hp hr hu hw, ?_⟩
  · rw [SuperpositionOrder.Decrypts, wide_one]
    exact order_decrypts a (flowHat s) (flowHat pk) _ _ (packedR x.2) (packedE₁ x.2)
      (packedE₂ x.2) x.1.schedule (fun _ => rfl) rfl
  · intro i
    rw [admissionEntry_wide]
    have lot := Nat.le_trans ok.most most
    simp only [slotOf, Order.schedule]
    split <;> split <;> (try split) <;> omega

namespace Rank25Example

open PanZk.Pool.FlowOrderAdmission (blocks chain Equation nats dot moduli)
open PanZk.Pool.Pool5Spend (note5Commit)

private def secret : FlowCoeffs := fun _ _ => 1
private def keyError : FlowCoeffs := fun _ _ => -1
private def flood : Fin 256 → Int := fun _ => 2 ^ 64 - 1
private def schedule : FlowStepSchedule := ⟨fun _ => 1, fun _ => 0⟩

private theorem hs : KeyBound (2048 * 4) secret := fun _ _ => by simp [secret]
private theorem hp : KeyBound (2048 * 4) keyError := fun _ _ => by simp [keyError]
private theorem hf : IntNormLe (2048 * 2 ^ 64) flood := fun _ => by unfold flood; decide

private theorem ticks_const (v : Nat) : sumTicks (fun _ => v) = 128 * v := by
  have aux (l : List (Fin 128)) (n : Nat) :
      l.foldl (fun acc _ => acc + v) n = n + l.length * v := by
    induction l generalizing n with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons, ih, List.length_cons, Nat.succ_mul]; omega
  rw [sumTicks, aux, List.length_finRange, Nat.zero_add]

/-- Two funded orders, nonzero keys, randomness, both errors and flood.
The matrix is arbitrary. The batch opens to two lots at each buy tick. -/
theorem two_spends (a : Fin flowRank → CrtVecFlow) :
    let o := nttEntry a secret keyError secret secret (fun _ => 1) schedule
    Spent a secret keyError o ∧
    OpensExactly (flowHat secret) [o, o] flood ∧
    ∀ t, (sumSchedules [o.wide, o.wide]).buySteps t = 2 := by
  intro o
  have spent : Spent a secret keyError o := by
    let b := fun j => crtAdd (crtMatTransposeVec a (flowHat secret) j) (flowHat keyError j)
    have sat := flowOrderNttSat_of_formulas a b 1 (fun _ => List.replicate 4 0#64)
      secret secret (fun _ => 1) schedule (List.replicate 4 0#64) (List.replicate 4 1#64)
      (List.replicate 3 1#64) 128#64
      (by simp only [schedule, ticks_const]; decide) (by simp only [schedule, ticks_const]; decide)
      (fun _ _ => by simp [secret]) (fun _ _ => by simp [secret]) (fun _ => by simp)
    unfold Spent
    rw [wide_one]
    exact ⟨_, _, _, _, _, _, _, sat, by decide, rfl⟩
  refine ⟨spent, flowOrderNttSat_batch_exact (B := 2) a hs hp (by decide) [o, o] (Nat.le_refl 2) (by decide)
    ?_ flood hf, ?_⟩
  · intro x hx
    have e : x = o := by simpa using hx
    exact e.symm ▸ spent
  · intro t
    rw [wide_one]
    rfl

private def order : Order :=
  ⟨false, 256#64, 1#64, 0#64, 256#64, List.replicate 4 1#64, List.replicate 3 2#64,
    List.replicate 4 3#64, List.replicate 4 4#64, List.replicate 3 5#64⟩
private def market : Market := ⟨List.replicate 4 1#64, List.replicate 4 2#64, List.replicate 4 3#64⟩
private def ladder : Ladder := ⟨1#64, 1#64, 1#64, 1#64⟩
/-- The third output of the order's spend: the fee of its one lot. -/
private def feeCm : List Word :=
  note5Commit (market.pick order.sell) 5000#64 order.owner (order.note market) order.saltIn
private def words : List (List Word) := List.replicate blocks (List.replicate 12 0#64)
private def row : Equation :=
  ⟨List.replicate 13056 0#64, List.replicate 13056 0#64, 1#64 :: List.replicate 255 0#64,
    List.replicate 256 0#64, 1#64, 0#64⟩

private theorem dot_zeros (xs : List Nat) (n : Nat) :
    dot xs (nats (List.replicate n 0#64)) = 0 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.replicate_succ]
      change x * 0 + dot xs (nats (List.replicate n 0#64)) = 0
      rw [Nat.mul_zero, Nat.zero_add, ih]

/-- All four rows check the quantity at the first buy tick. Zero packed
words exercise the negative endpoints of all three coefficient ranges. -/
theorem two_admissions (a : Fin flowRank → CrtVecFlow) :
    let eqs := moduli.map (fun q => (q, row))
    let o := admissionEntry a secret keyError (order, words)
    (∀ e ∈ eqs, e.2.Shaped) ∧
    Admitted market ladder (order.note market) feeCm (chain (List.replicate 4 0#64) words) eqs order words ∧
    OpensExactly (flowHat secret) [o, o] flood ∧
    (sumSchedules [o.wide, o.wide]).buySteps 0 = 2 := by
  intro eqs o
  have ok : Admitted market ladder (order.note market) feeCm (chain (List.replicate 4 0#64) words)
      eqs order words := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨5000#64, by decide, by rw [feeCm]⟩, by decide, by decide, by decide, by decide,
      by decide, List.length_replicate, ?_, rfl, ?_⟩
    · intro b hb
      obtain rfl := (List.mem_replicate.mp hb).2
      exact List.length_replicate
    · intro e he
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
      unfold Equation.Holds Equation.left Equation.right
      simp only [row, dot_zeros]
      rfl
  refine ⟨?_, ok, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
    exact ⟨List.length_replicate, List.length_replicate,
      by simp only [row, List.length_cons, List.length_replicate], List.length_replicate⟩
  · exact admitted_batch_exact (B := 2) a hs hp (by decide) (market := market) (ladder := ladder)
      (by decide) [(order, words), (order, words)] (by decide) (by decide) (by
        intro x hx
        have e : x = (order, words) := by simpa using hx
        rw [e]
        exact ⟨_, _, _, _, ok⟩) flood hf
  · rw [wide_one]
    rfl

end Rank25Example

#assert_std_axioms keyMask_norm orderNoise_norm dealerBound_sum admission_budget doubled_count_exceeds_residual_budget
  flowOrderNttSat_batch_exact
  packed_norms admissionEntry_wide admitted_batch_exact Rank25Example.two_spends Rank25Example.two_admissions

end PanZk.Pool.FlowCurve
