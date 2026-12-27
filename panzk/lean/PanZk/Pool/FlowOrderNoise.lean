-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowOrderAdmission
import PanZk.Pool.FlowOrderDraw
import PanZk.Pool.FlowSilentHandover

/-!
# From short coefficients and wire-bound admission draws to exact opening of a flow batch

The two NTT products in `orderNoise` are centered CRT representatives of signed
negacyclic sums. Centering can only decrease their absolute values. This lets
us budget the error using the key coefficients before transformation.

A submitted wire ciphertext `(u, w)` is tied to the packed admission witnesses
`(packedR bs, packedE₁ bs, packedE₂ bs)` and the escrow order `ord` by `6,656`
scalar Hint-MLWE equations modulo each CRT prime `q0`, `q1` (`ciphertextRowsQ0`,
`ciphertextRowsQ1`), matching `panzk_zkvm::solana_squared::flow_admit::derive_flow_admission_equations`.
`wire_eq_admissionEntry_iff_rows_hold` proves that a canonical wire `(u, w)` equals
`admissionEntry a s pk (ord, bs)` if and only if all `6,656` rows hold modulo both
`q0` and `q1`.

The checker supplies two independent draws per prime. The admission is for
those four combinations in order. The error count assumes a fixed batch
and uniform draws. The correspondence of the Rust generator with these
rows and the distribution of hash-derived challenges are separate questions.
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
open PanZk.Pool.FlowOrderAdmission (Admitted Cut cuts cutsFrom Ladder Equation)
open PanZk.Pool.SwapClear (Word)

/-- The very list used by `Admitted.each`. -/
def packedWords (bs : List (List Word)) : List Nat :=
  PanZk.Pool.FlowOrderAdmission.nats (cuts.map (Cut.of bs.flatten))

private theorem packedWords_length (bs : List (List Word)) : (packedWords bs).length = 13056 := by
  simp [packedWords, PanZk.Pool.FlowOrderAdmission.nats, cuts, cutsFrom]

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

/-- Epoch public key `b̂ = Âᵀ ŝ + ê_pk`. -/
def epochPubKey (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs) : CrtVecFlow :=
  fun j => crtAdd (crtMatTransposeVec a (flowHat s) j) (flowHat pk j)

/-- The NTT ciphertext of a schedule and its short words. -/
def nttEntry (a : Fin flowRank → CrtVecFlow) (s pk r e₁ : FlowCoeffs)
    (e₂ : Fin 256 → Int) (sched : FlowStepSchedule) : SuperpositionOrder 1 :=
  let b := epochPubKey a s pk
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

/-- For every admitted batch the **recomputed** NTT ciphertexts `admissionEntry` of those
witnesses open exactly. This helper does not bind submitted wire ciphertexts `(u, w)`;
see `admitted_batch_exact` below for the wire-ciphertext theorem. -/
theorem computed_batch_exact {B : Nat} (a : Fin flowRank → CrtVecFlow)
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

/-! ## Wire-ciphertext equations and draw soundness weld -/

open Dsig.Piop.Twist (tuples)
open Dsig.Spine.PrimeField (PField PrimeModulus)
open PanZk.Pool.FlowOrderCombine (Row weigh weigh_zero weigh_linear combine passing mem_passing
  combine_count)

set_option maxHeartbeats 800000
set_option maxRecDepth 640

private theorem gsStage_zero {q psi len : Nat} (hdiv : (2 * len) ∣ 256)
    (hpos : 0 < len) :
    gsStage q psi len hdiv hpos (fun _ => 0) = fun _ => 0 := by
  funext idx
  unfold gsStage
  dsimp only
  split <;> simp [Nat.zero_mod, Nat.mod_self]

private theorem intt256_zero {q psi inv256 : Nat} :
    intt256 q psi inv256 (fun _ => 0) = fun _ => 0 := by
  unfold intt256
  simp only [gsStage_zero]
  funext i
  simp [polyScaleMod]

private theorem intt256_mod (q psi inv256 : Nat) (b : Fin 256 → Nat) :
    intt256 q psi inv256 (fun i => b i % q) = intt256 q psi inv256 b := by
  unfold intt256
  have h : gsStage q psi 1 ⟨128, rfl⟩ (by decide) (fun i => b i % q) =
      gsStage q psi 1 ⟨128, rfl⟩ (by decide) b := by
    funext idx
    unfold gsStage
    dsimp only
    split <;> simp only [Nat.mod_mod]
  rw [h]

private theorem intt256_pointwise_mul {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (hinv256 : (256 * inv256) % q = 1)
    (pHat r : Fin 256 → Nat) :
    intt256 q psi inv256 (fun j => (pHat j * ntt256 q psi r j) % q) =
      negacyclicMulMod q r (intt256 q psi inv256 pHat) := by
  have hp_ntt : ntt256 q psi (intt256 q psi inv256 pHat) = fun j => pHat j % q := by
    rw [← intt256_mod]
    exact ntt256_intt256_eq hq hok hinv256 (fun j => pHat j % q) (fun j => Nat.mod_lt _ (by omega))
  have hntt : ntt256 q psi (negacyclicMulMod q r (intt256 q psi inv256 pHat)) =
      fun j => (pHat j * ntt256 q psi r j) % q := by
    funext j
    rw [ntt256_negacyclicMul hq h256 h512, hp_ntt]
    dsimp only
    rw [Nat.mul_comm, Nat.mod_mul_mod]
  rw [← hntt]
  exact intt256_ntt256_eq hq hok (by rw [Nat.mul_comm]; exact hinv256) _
    (fun i => Nat.mod_lt _ (by omega))

private theorem intt256_sumFinMod {q psi inv256 : Nat} (hq : 0 < q) :
    ∀ (k : Nat) (f : Fin k → Fin 256 → Nat) (c : Fin 256),
      intt256 q psi inv256 (fun j => sumFinMod q k (fun t => f t j)) c =
        sumFinMod q k (fun t => intt256 q psi inv256 (f t) c)
  | 0, _, c => congrFun (intt256_zero (q := q) (psi := psi) (inv256 := inv256)) c
  | k + 1, f, c => by
    have hadd := intt256_add (q := q) (psi := psi) (inv256 := inv256) hq
      (fun j => sumFinMod q k (fun t => f t.castSucc j)) (f ⟨k, Nat.lt_succ_self k⟩)
    have hEq := congrFun hadd c
    simp only [sumFinMod]
    change intt256 q psi inv256 (polyAddMod q _ _) c = _
    rw [hEq, polyAddMod, intt256_sumFinMod hq k (fun t => f t.castSucc) c]

private theorem sumFinMod_mod_local (q : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinMod q n (fun i => f i % q) = sumFinMod q n f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFinMod]
    rw [sumFinMod_mod_local q n (fun i => f i.castSucc), Nat.add_mod_mod]

private theorem intt256_dotMod {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (hinv256 : (256 * inv256) % q = 1)
    (k : Nat) (pHat r : Fin k → Fin 256 → Nat) (c : Fin 256) :
    intt256 q psi inv256 (fun j => dotMod q k (fun t => pHat t j) (fun t => ntt256 q psi (r t) j)) c =
      sumFinMod q k (fun t => negacyclicMulMod q (r t) (intt256 q psi inv256 (pHat t)) c) := by
  have hdot : (fun j => dotMod q k (fun t => pHat t j) (fun t => ntt256 q psi (r t) j)) =
      fun j => sumFinMod q k (fun t => (pHat t j * ntt256 q psi (r t) j) % q) := by
    funext j
    exact (sumFinMod_mod_local q k (fun t => pHat t j * ntt256 q psi (r t) j)).symm
  rw [hdot]
  refine (intt256_sumFinMod (psi := psi) (inv256 := inv256) (q := q) (by omega) k
    (fun t j => (pHat t j * ntt256 q psi (r t) j) % q) c).trans ?_
  apply congrArg (sumFinMod q k)
  funext t
  exact congrFun (intt256_pointwise_mul hq hok h256 h512 hinv256 (pHat t) (r t)) c

/-- Negacyclic multiplication matrix entry: coefficient of `r[k]` in `(r *_{neg} P)[c] mod q`. -/
def negacyclicCoef (q : Nat) (P : Fin 256 → Nat) (c k : Fin 256) : Nat :=
  let v : Fin 256 := ⟨(c.val + 256 - k.val) % 256, Nat.mod_lt _ (by decide)⟩
  if k.val ≤ c.val then P v % q else (q - P v % q) % q

private theorem mul_neg_mod {q : Nat} (hq : 0 < q) (x y : Nat) :
    (x * ((q - y % q) % q)) % q = (q - (x * y) % q) % q := by
  have neg (z : Nat) : (((q - z % q) % q : Nat) : Int) = (-(z : Int)) % (q : Int) := by
    rw [Int.natCast_emod, Int.ofNat_sub (Nat.le_of_lt (Nat.mod_lt _ hq)), Int.natCast_emod,
      Int.sub_emod_emod, Int.neg_emod_eq_sub_emod]
  apply Int.ofNat_inj.mp
  rw [neg (x*y), Int.natCast_emod, Int.natCast_mul, neg y, Int.mul_emod (x : Int), Int.emod_emod, ← Int.mul_emod,
    Int.mul_neg, Int.natCast_mul]

private theorem sum_map_mod_congr_local {α : Type} (q : Nat) : ∀ {l : List α} {f g : α → Nat},
    (∀ x ∈ l, f x % q = g x % q) → (l.map f).sum % q = (l.map g).sum % q
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod (f x), h x List.mem_cons_self,
        sum_map_mod_congr_local q (fun y hy => h y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]

private theorem negacyclicMulMod_eq_sumFinNat {q : Nat} (hq : 0 < q) (r P : Fin 256 → Nat) (c : Fin 256) :
    negacyclicMulMod q r P c = (sumFinNat 256 fun k => r k * negacyclicCoef q P c k) % q := by
  unfold negacyclicMulMod sumFinNat
  apply sum_map_mod_congr_local q
  intro k _
  unfold negacyclicCoef
  dsimp only
  split
  · rw [Nat.mod_mod, Nat.mul_mod_mod]
  · rw [Nat.mod_mod, mul_neg_mod hq]

private theorem finRange_map_val : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [← finRange_map_val n, List.map_map]
    rfl

private theorem sumFinNat_eq_sum_range (n : Nat) (f : Fin n → Nat) (g : Nat → Nat)
    (h : ∀ i : Fin n, f i = g i.val) :
    sumFinNat n f = ((List.range n).map g).sum := by
  unfold sumFinNat
  have hmap : (List.finRange n).map f = ((List.finRange n).map Fin.val).map g := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => h i
  rw [hmap, finRange_map_val]

private theorem sum_range_add (a b : Nat) (f : Nat → Nat) :
    ((List.range (a + b)).map f).sum =
      ((List.range a).map f).sum + ((List.range b).map fun i => f (a + i)).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b+1) = a+b+1 by omega, List.range_succ (n := a+b), List.range_succ (n := b),
      List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp [Nat.add_assoc]

private theorem sum_range_mul (m n : Nat) (f : Nat → Nat) :
    ((List.range (m * n)).map f).sum =
      ((List.range m).map fun j => ((List.range n).map fun k => f (j * n + k)).sum).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private theorem sumFinNat_mod_eq_sumFinMod {q : Nat} : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinNat n f % q = sumFinMod q n f
  | 0, _ => by simp [sumFinNat, sumFinMod]
  | n + 1, f => by
    let g : Nat → Nat := fun i => if h : i < n + 1 then f ⟨i, h⟩ else 0
    have h1 : sumFinNat (n + 1) f = ((List.range (n + 1)).map g).sum :=
      sumFinNat_eq_sum_range (n + 1) f g fun i => by simp [g, i.isLt]
    have h2 : sumFinNat n (fun i => f i.castSucc) = ((List.range n).map g).sum :=
      sumFinNat_eq_sum_range n (fun i => f i.castSucc) g fun i => by
        have hi : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
        simp [g, hi]; rfl
    rw [h1, List.range_succ, List.map_append, List.sum_append, ← h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, g,
      Nat.lt_succ_self, dite_true, sumFinMod]
    rw [Nat.add_mod, sumFinNat_mod_eq_sumFinMod n (fun i => f i.castSucc), Nat.add_mod_mod]

private theorem weigh_eq_sum_range (xs : List Nat) (f : Nat → Nat) :
    weigh xs f = ((List.range xs.length).map fun i => xs.getD i 0 * f i).sum := by
  induction xs generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [weigh, ih]
    rfl

private theorem weigh_single (xs : List Nat) (j : Nat) (hj : j < xs.length) :
    weigh xs (fun t => if t = j then 1 else 0) = xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    cases j with
    | zero =>
      simp only [weigh, ↓reduceIte, Nat.mul_one, List.getD_cons_zero]
      have hz : (fun i => if i + 1 = 0 then 1 else 0) = fun _ => 0 := by funext i; simp
      rw [hz, weigh_zero, Nat.add_zero]
    | succ j =>
      simp only [weigh, show (0 : Nat) ≠ j + 1 by omega, ↓reduceIte, Nat.mul_zero,
        Nat.zero_add, List.getD_cons_succ]
      have hsucc : (fun i => if i + 1 = j + 1 then 1 else 0) = fun i => if i = j then 1 else 0 := by
        funext i; simp
      rw [hsucc]
      exact ih j (by simpa using hj)

private theorem weigh_add (xs : List Nat) (f g : Nat → Nat) :
    weigh xs (fun i => f i + g i) = weigh xs f + weigh xs g := by
  have h := weigh_linear 1 xs f g
  simpa only [Nat.one_mul] using h

private theorem sum_range_zero (n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i = 0) :
    ((List.range n).map f).sum = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp [h n (Nat.lt_succ_self n)]

private theorem weigh_r_block (xs : List Nat) (hlen : xs.length = 13056)
    (g : Fin flowRank → Fin 256 → Nat) :
    weigh xs (fun idx =>
      if h : idx < 6400 then
        g ⟨idx / 256, by unfold flowRank; omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else 0) =
      sumFinNat flowRank (fun j => sumFinNat 256 (fun k => xs.getD (j.val * 256 + k.val) 0 * g j k)) := by
  rw [weigh_eq_sum_range, hlen]
  have hsplit : (13056 : Nat) = 6400 + 6656 := rfl
  rw [hsplit, sum_range_add]
  have htail : ((List.range 6656).map fun i =>
      xs.getD (6400 + i) 0 *
        (if h : 6400 + i < 6400 then
          g ⟨(6400 + i) / 256, by unfold flowRank; omega⟩ ⟨(6400 + i) % 256, Nat.mod_lt _ (by decide)⟩
        else 0)).sum = 0 :=
    sum_range_zero 6656 _ fun i _ => by rw [dite_eq_right (by omega)]; simp
  rw [htail, Nat.add_zero]
  rw [show List.range 6400 = List.range (flowRank * 256) from rfl]
  rw [sum_range_mul]
  rw [sumFinNat_eq_sum_range flowRank _ (fun j =>
    ((List.range 256).map fun k =>
      xs.getD (j * 256 + k) 0 *
        if h : j * 256 + k < 6400 then
          g ⟨(j * 256 + k) / 256, by unfold flowRank; omega⟩ ⟨(j * 256 + k) % 256, Nat.mod_lt _ (by decide)⟩
        else 0).sum)]
  intro j
  rw [sumFinNat_eq_sum_range 256 _ (fun k =>
    xs.getD (j.val * 256 + k) 0 *
      if h : j.val * 256 + k < 6400 then
        g ⟨(j.val * 256 + k) / 256, by unfold flowRank; omega⟩ ⟨(j.val * 256 + k) % 256, Nat.mod_lt _ (by decide)⟩
      else 0)]
  intro k
  have hlt : j.val * 256 + k.val < 6400 := by have := j.isLt; have := k.isLt; unfold flowRank at *; omega
  rw [dite_eq_left hlt]
  have hj : (⟨(j.val * 256 + k.val) / 256, by unfold flowRank; omega⟩ : Fin flowRank) = j := by
    apply Fin.ext; dsimp only; have := k.isLt; omega
  have hk : (⟨(j.val * 256 + k.val) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = k := by
    apply Fin.ext; dsimp only; have := k.isLt; omega
  rw [hj, hk]

private theorem add_mod_cancel_right {q a b s : Nat} (_hq : 0 < q) :
    (a + s) % q = (b + s) % q ↔ a % q = b % q := by
  constructor
  · intro h
    have e := congrArg (fun u : Nat => ((u : Int) - (s : Int)) % (q : Int)) h
    simp only [Int.natCast_emod, Int.natCast_add, Int.emod_sub_emod, Int.add_sub_cancel] at e
    exact Int.ofNat_inj.mp (by rw [Int.natCast_emod, Int.natCast_emod]; exact e)
  · intro h
    rw [Nat.add_mod, h, ← Nat.add_mod]

private theorem shifted_word_mod {q : Nat} (hq : 0 < q) (x shift : Nat) :
    x % q = ((((x : Int) - (shift : Int)) % (q : Int)).toNat + shift) % q := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_emod]
  congr 1
  omega

/-- Scalar linear equation for coefficient `(i, c)` of wire `u` modulo `q` (`proj` picks the CRT limb). -/
def uRow (q psi inv256 : Nat) (proj : Nat × Nat → Nat)
    (a : Fin flowRank → CrtVecFlow) (u : CrtVecFlow) (i : Fin flowRank) (c : Fin 256) : Row :=
  let coefR (j : Fin flowRank) (k : Fin 256) : Nat :=
    negacyclicCoef q (intt256 q psi inv256 (fun t => proj (a i j t))) c k
  let shiftR : Nat := sumFinNat flowRank fun j => sumFinNat 256 fun k => coefR j k
  { coef := fun idx =>
      if h : idx < 6400 then
        coefR ⟨idx / 256, by unfold flowRank; omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else if idx = 6400 + (i.val * 256 + c.val) then 1
      else 0
    lot := fun _ => 0
    side := proj (u i c) + 8 * shiftR + 2 ^ 16 }

/-- Scalar linear equation for coefficient `c` of wire `w` modulo `q` (`proj` picks the CRT limb). -/
def wRow (q psi inv256 : Nat) (proj : Nat × Nat → Nat)
    (b : CrtVecFlow) (w : CrtPoly) (c : Fin 256) : Row :=
  let coefR (j : Fin flowRank) (k : Fin 256) : Nat :=
    negacyclicCoef q (intt256 q psi inv256 (fun t => proj (b j t))) c k
  let shiftR : Nat := sumFinNat flowRank fun j => sumFinNat 256 fun k => coefR j k
  { coef := fun idx =>
      if h : idx < 6400 then
        coefR ⟨idx / 256, by unfold flowRank; omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else if idx = 12800 + c.val then 1
      else 0
    lot := fun t => if t = c.val then flowDelta % q else 0
    side := proj (w c) + 8 * shiftR + 2 ^ 18 }

/-- All `6,656` scalar equations (`25 * 256` for `u`, `256` for `w`) of wire `(u, w)` modulo `q`,
    matching the system linearly combined by `flow_admit::derive_flow_admission_equations`. -/
def ciphertextRows (q psi inv256 : Nat) (proj : Nat × Nat → Nat)
    (a : Fin flowRank → CrtVecFlow) (b : CrtVecFlow) (u : CrtVecFlow) (w : CrtPoly) : List Row :=
  ((List.finRange flowRank).flatMap fun i =>
    (List.finRange 256).map fun c => uRow q psi inv256 proj a u i c) ++
  ((List.finRange 256).map fun c => wRow q psi inv256 proj b w c)

/-- The `6,656` scalar equations of wire `(u, w)` modulo `q0`. -/
def ciphertextRowsQ0 (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (u : CrtVecFlow) (w : CrtPoly) : List Row :=
  ciphertextRows q0 psi0 inv256Q0 Prod.fst a (epochPubKey a s pk) u w

/-- The `6,656` scalar equations of wire `(u, w)` modulo `q1`. -/
def ciphertextRowsQ1 (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (u : CrtVecFlow) (w : CrtPoly) : List Row :=
  ciphertextRows q1 psi1 inv256Q1 Prod.snd a (epochPubKey a s pk) u w

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

theorem ciphertextRows_length (q psi inv256 : Nat) (proj : Nat × Nat → Nat)
    (a : Fin flowRank → CrtVecFlow) (b : CrtVecFlow) (u : CrtVecFlow) (w : CrtPoly) :
    (ciphertextRows q psi inv256 proj a b u w).length = 6656 := by
  unfold ciphertextRows
  rw [List.length_append, length_flatMap_const _ _ 256 (fun _ _ => by simp), List.length_map,
      List.length_finRange, List.length_finRange]
  rfl

private theorem uRow_mem_ciphertextRows (q psi inv256 : Nat) (proj : Nat × Nat → Nat)
    (a : Fin flowRank → CrtVecFlow) (b : CrtVecFlow) (u : CrtVecFlow) (w : CrtPoly)
    (i : Fin flowRank) (c : Fin 256) :
    uRow q psi inv256 proj a u i c ∈ ciphertextRows q psi inv256 proj a b u w := by
  unfold ciphertextRows
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩)

private theorem wRow_mem_ciphertextRows (q psi inv256 : Nat) (proj : Nat × Nat → Nat)
    (a : Fin flowRank → CrtVecFlow) (b : CrtVecFlow) (u : CrtVecFlow) (w : CrtPoly)
    (c : Fin 256) :
    wRow q psi inv256 proj b w c ∈ ciphertextRows q psi inv256 proj a b u w := by
  unfold ciphertextRows
  exact List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)

private theorem sum_r_shifted_mod {q : Nat} (hq : 0 < q) (bs : List (List Word))
    (M : Fin flowRank → Fin 256 → Nat) :
    (sumFinNat flowRank fun j => sumFinNat 256 fun k =>
        (packedWords bs).getD (j.val * 256 + k.val) 0 * M j k) % q =
      ((sumFinNat flowRank fun j => sumFinNat 256 fun k =>
          (packedR bs j k % (q : Int)).toNat * M j k) +
       8 * (sumFinNat flowRank fun j => sumFinNat 256 fun k => M j k)) % q := by
  have hsum_add : ∀ {α : Type} (l : List α) (f g : α → Nat),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum_mul : ∀ {α : Type} (c : Nat) (l : List α) (f : α → Nat),
      c * (l.map f).sum = (l.map fun x => c * f x).sum := by
    intro α c l f
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
  have hinner (j : Fin flowRank) :
      (sumFinNat 256 fun k => (packedWords bs).getD (j.val * 256 + k.val) 0 * M j k) % q =
        ((sumFinNat 256 fun k => (packedR bs j k % (q : Int)).toNat * M j k) +
         8 * (sumFinNat 256 fun k => M j k)) % q := by
    unfold sumFinNat
    rw [hsum_mul, ← hsum_add]
    apply sum_map_mod_congr_local q
    intro k _
    have hsh := shifted_word_mod hq ((packedWords bs).getD (j.val * 256 + k.val) 0) 8
    rw [Nat.mul_mod, hsh, ← Nat.mul_mod, Nat.add_mul]
    rfl
  unfold sumFinNat
  rw [hsum_mul, ← hsum_add]
  apply sum_map_mod_congr_local q
  intro j _
  exact hinner j

private theorem dot_ntt_r_mod {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (hinv256 : (256 * inv256) % q = 1)
    (pHat : Fin flowRank → Fin 256 → Nat) (bs : List (List Word)) (c : Fin 256) :
    intt256 q psi inv256
        (fun t => dotMod q flowRank (fun j => pHat j t)
          (fun j => ntt256 q psi (fun k => (packedR bs j k % (q : Int)).toNat) t)) c =
      (sumFinNat flowRank fun j => sumFinNat 256 fun k =>
        (packedR bs j k % (q : Int)).toNat *
          negacyclicCoef q (intt256 q psi inv256 (pHat j)) c k) % q := by
  rw [intt256_dotMod hq hok h256 h512 hinv256 flowRank pHat
        (fun j k => (packedR bs j k % (q : Int)).toNat) c,
      ← sumFinNat_mod_eq_sumFinMod]
  unfold sumFinNat
  apply sum_map_mod_congr_local q
  intro j _
  rw [negacyclicMulMod_eq_sumFinNat (by omega), Nat.mod_mod]
  rfl

private theorem uRow_holds_iff {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (hinv256 : (256 * inv256) % q = 1)
    (proj : Nat × Nat → Nat)
    (a : Fin flowRank → CrtVecFlow) (u : CrtVecFlow) (bs : List (List Word))
    (at_ qty : Nat) (i : Fin flowRank) (c : Fin 256) :
    (uRow q psi inv256 proj a u i c).Holds q (packedWords bs) at_ qty ↔
      (intt256 q psi inv256
          (fun t => dotMod q flowRank (fun j => proj (a i j t))
            (fun j => ntt256 q psi (fun k => (packedR bs j k % (q : Int)).toNat) t)) c +
        (packedE₁ bs i c % (q : Int)).toNat) % q = proj (u i c) % q := by
  let coefR (j : Fin flowRank) (k : Fin 256) : Nat :=
    negacyclicCoef q (intt256 q psi inv256 (fun t => proj (a i j t))) c k
  let shiftR : Nat := sumFinNat flowRank fun j => sumFinNat 256 fun k => coefR j k
  have hcoef_split : (uRow q psi inv256 proj a u i c).coef = fun idx =>
      (if h : idx < 6400 then
        coefR ⟨idx / 256, by unfold flowRank; omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else 0) +
      (if idx = 6400 + (i.val * 256 + c.val) then 1 else 0) := by
    funext idx
    unfold uRow
    dsimp only
    by_cases hlt : idx < 6400
    · rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_right (by omega), Nat.add_zero]
    · rw [dite_eq_right hlt, dite_eq_right hlt, Nat.zero_add]
  have hidx_lt : 6400 + (i.val * 256 + c.val) < (packedWords bs).length := by
    rw [packedWords_length]
    have := i.isLt; have := c.isLt; unfold flowRank at *; omega
  have hleft : (uRow q psi inv256 proj a u i c).left (packedWords bs) at_ qty =
      (sumFinNat flowRank fun j => sumFinNat 256 fun k =>
          (packedWords bs).getD (j.val * 256 + k.val) 0 * coefR j k) +
        (packedWords bs).getD (6400 + (i.val * 256 + c.val)) 0 := by
    unfold Row.left
    rw [hcoef_split, weigh_add, weigh_r_block _ (packedWords_length bs) coefR,
        weigh_single _ _ hidx_lt]
    simp [uRow]
  have hleft_mod : (uRow q psi inv256 proj a u i c).left (packedWords bs) at_ qty % q =
      (((intt256 q psi inv256
          (fun t => dotMod q flowRank (fun j => proj (a i j t))
            (fun j => ntt256 q psi (fun k => (packedR bs j k % (q : Int)).toNat) t)) c +
        (packedE₁ bs i c % (q : Int)).toNat) % q) + (8 * shiftR + 2 ^ 16)) % q := by
    rw [hleft, Nat.add_mod, sum_r_shifted_mod (by omega) bs coefR,
        shifted_word_mod (by omega) ((packedWords bs).getD (6400 + (i.val * 256 + c.val)) 0) (2 ^ 16),
        dot_ntt_r_mod hq hok h256 h512 hinv256 (fun j t => proj (a i j t)) bs c]
    have he1 : ((packedWords bs).getD (6400 + (i.val * 256 + c.val)) 0 : Int) - ((2 ^ 16 : Nat) : Int) =
        packedE₁ bs i c := rfl
    rw [he1]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    apply congrArg (fun n => n % q)
    dsimp only [shiftR, coefR]
    omega
  unfold Row.Holds
  rw [hleft_mod]
  change _ = (proj (u i c) + 8 * shiftR + 2 ^ 16) % q ↔ _
  rw [Nat.add_assoc (proj (u i c)), add_mod_cancel_right (by omega), Nat.mod_mod]

private theorem place_eq_slotOf (ord : Order) (ht : ord.tick.toNat < 128) (c : Fin 256) :
    (if FlowOrderAdmission.place ord = c.val then ord.qty.toNat else 0) =
      slotOf ord.schedule c := by
  unfold FlowOrderAdmission.place slotOf Order.schedule
  cases hsell : ord.sell
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    by_cases hc : c.val < 128
    · rw [dite_eq_left hc]
      by_cases heq : ord.tick.toNat = c.val
      · rw [ite_eq_left heq, ite_eq_left heq.symm]
      · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]
    · rw [dite_eq_right hc, ite_eq_right (by omega)]
  · simp only [↓reduceIte]
    by_cases hc : c.val < 128
    · rw [dite_eq_left hc, ite_eq_right (by omega)]
    · rw [dite_eq_right hc]
      by_cases heq : 128 + ord.tick.toNat = c.val
      · rw [ite_eq_left heq, ite_eq_left (by omega)]
      · rw [ite_eq_right heq, ite_eq_right (by omega)]

private theorem wRow_holds_iff {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (hinv256 : (256 * inv256) % q = 1)
    (proj : Nat × Nat → Nat)
    (b : CrtVecFlow) (w : CrtPoly) (ord : Order) (ht : ord.tick.toNat < 128)
    (bs : List (List Word)) (c : Fin 256) :
    (wRow q psi inv256 proj b w c).Holds q (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat ↔
      ((intt256 q psi inv256
          (fun t => dotMod q flowRank (fun j => proj (b j t))
            (fun j => ntt256 q psi (fun k => (packedR bs j k % (q : Int)).toNat) t)) c +
        (packedE₂ bs c % (q : Int)).toNat) % q + (flowDelta * slotOf ord.schedule c) % q) % q =
      proj (w c) % q := by
  let coefR (j : Fin flowRank) (k : Fin 256) : Nat :=
    negacyclicCoef q (intt256 q psi inv256 (fun t => proj (b j t))) c k
  let shiftR : Nat := sumFinNat flowRank fun j => sumFinNat 256 fun k => coefR j k
  have hcoef_split : (wRow q psi inv256 proj b w c).coef = fun idx =>
      (if h : idx < 6400 then
        coefR ⟨idx / 256, by unfold flowRank; omega⟩ ⟨idx % 256, Nat.mod_lt _ (by decide)⟩
      else 0) +
      (if idx = 12800 + c.val then 1 else 0) := by
    funext idx
    unfold wRow
    dsimp only
    by_cases hlt : idx < 6400
    · rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_right (by omega), Nat.add_zero]
    · rw [dite_eq_right hlt, dite_eq_right hlt, Nat.zero_add]
  have hidx_lt : 12800 + c.val < (packedWords bs).length := by
    rw [packedWords_length]; have := c.isLt; omega
  have hlot : (wRow q psi inv256 proj b w c).lot (FlowOrderAdmission.place ord) * ord.qty.toNat % q =
      (flowDelta * slotOf ord.schedule c) % q := by
    unfold wRow
    dsimp only
    rw [← place_eq_slotOf ord ht c]
    split
    · rw [Nat.mod_mul_mod]
    · simp
  have hleft : (wRow q psi inv256 proj b w c).left (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat =
      (sumFinNat flowRank fun j => sumFinNat 256 fun k =>
          (packedWords bs).getD (j.val * 256 + k.val) 0 * coefR j k) +
        (packedWords bs).getD (12800 + c.val) 0 +
        (wRow q psi inv256 proj b w c).lot (FlowOrderAdmission.place ord) * ord.qty.toNat := by
    unfold Row.left
    rw [hcoef_split, weigh_add, weigh_r_block _ (packedWords_length bs) coefR,
        weigh_single _ _ hidx_lt]
  have hleft_mod : (wRow q psi inv256 proj b w c).left (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat % q =
      ((((intt256 q psi inv256
          (fun t => dotMod q flowRank (fun j => proj (b j t))
            (fun j => ntt256 q psi (fun k => (packedR bs j k % (q : Int)).toNat) t)) c +
        (packedE₂ bs c % (q : Int)).toNat) % q + (flowDelta * slotOf ord.schedule c) % q) % q) +
        (8 * shiftR + 2 ^ 18)) % q := by
    rw [hleft, Nat.add_mod _ (_ * _), hlot, Nat.add_mod _ ((packedWords bs).getD _ _),
        sum_r_shifted_mod (by omega) bs coefR,
        shifted_word_mod (by omega) ((packedWords bs).getD (12800 + c.val) 0) (2 ^ 18),
        dot_ntt_r_mod hq hok h256 h512 hinv256 (fun j t => proj (b j t)) bs c]
    have he2 : ((packedWords bs).getD (12800 + c.val) 0 : Int) - ((2 ^ 18 : Nat) : Int) =
        packedE₂ bs c := rfl
    rw [he2]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    apply congrArg (fun n => n % q)
    dsimp only [shiftR, coefR]
    omega
  unfold Row.Holds
  rw [hleft_mod]
  change _ = (proj (w c) + 8 * shiftR + 2 ^ 18) % q ↔ _
  rw [Nat.add_assoc (proj (w c)), add_mod_cancel_right (by omega), Nat.mod_mod]

private theorem uRow_holds_q0_iff (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (u : CrtVecFlow) (ord : Order) (bs : List (List Word)) (i : Fin flowRank) (c : Fin 256) :
    (uRow q0 psi0 inv256Q0 Prod.fst a u i c).Holds q0 (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat ↔
      ((admissionEntry a s pk (ord, bs)).u i c).1 = (u i c).1 % q0 := by
  have base := uRow_holds_iff (q := q0) (psi := psi0) (inv256 := inv256Q0) (by decide) zetasQ0_valid psi0_root512_spec.1 psi0_root512_spec.2
    inv256_spec.1 Prod.fst a u bs (FlowOrderAdmission.place ord) ord.qty.toNat i c
  simp only [admissionEntry, nttEntry, crtAdd, crtIntt256, crtMatVec, crtDot, flowHat, crtNtt256,
    encodeIntPoly, intt256Q0, intt256Q1, ntt256Q0, ntt256Q1]
  exact base

private theorem uRow_holds_q1_iff (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (u : CrtVecFlow) (ord : Order) (bs : List (List Word)) (i : Fin flowRank) (c : Fin 256) :
    (uRow q1 psi1 inv256Q1 Prod.snd a u i c).Holds q1 (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat ↔
      ((admissionEntry a s pk (ord, bs)).u i c).2 = (u i c).2 % q1 := by
  have base := uRow_holds_iff (q := q1) (psi := psi1) (inv256 := inv256Q1) (by decide) zetasQ1_valid psi1_root512_spec.1 psi1_root512_spec.2
    inv256_spec.2 Prod.snd a u bs (FlowOrderAdmission.place ord) ord.qty.toNat i c
  simp only [admissionEntry, nttEntry, crtAdd, crtIntt256, crtMatVec, crtDot, flowHat, crtNtt256,
    encodeIntPoly, intt256Q0, intt256Q1, ntt256Q0, ntt256Q1]
  exact base

private theorem wRow_holds_q0_iff (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (w : CrtPoly) (ord : Order) (ht : ord.tick.toNat < 128) (bs : List (List Word)) (c : Fin 256) :
    (wRow q0 psi0 inv256Q0 Prod.fst (epochPubKey a s pk) w c).Holds q0 (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat ↔
      ((admissionEntry a s pk (ord, bs)).w c).1 = (w c).1 % q0 := by
  have base := wRow_holds_iff (by decide : 1 < q0) zetasQ0_valid psi0_root512_spec.1 psi0_root512_spec.2
    inv256_spec.1 Prod.fst (epochPubKey a s pk) w ord ht bs c
  simp only [admissionEntry, nttEntry, crtAdd, crtIntt256, crtMatVec, crtDot, flowHat, crtNtt256,
    encodeIntPoly, intt256Q0, intt256Q1, ntt256Q0, ntt256Q1, encodeScaledSchedule]
  exact base

private theorem wRow_holds_q1_iff (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (w : CrtPoly) (ord : Order) (ht : ord.tick.toNat < 128) (bs : List (List Word)) (c : Fin 256) :
    (wRow q1 psi1 inv256Q1 Prod.snd (epochPubKey a s pk) w c).Holds q1 (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat ↔
      ((admissionEntry a s pk (ord, bs)).w c).2 = (w c).2 % q1 := by
  have base := wRow_holds_iff (by decide : 1 < q1) zetasQ1_valid psi1_root512_spec.1 psi1_root512_spec.2
    inv256_spec.2 Prod.snd (epochPubKey a s pk) w ord ht bs c
  simp only [admissionEntry, nttEntry, crtAdd, crtIntt256, crtMatVec, crtDot, flowHat, crtNtt256,
    encodeIntPoly, intt256Q0, intt256Q1, ntt256Q0, ntt256Q1, encodeScaledSchedule]
  exact base

/-- A submitted flow order on the wire: its escrow order, packed short-word blocks,
    and the decompressed wire ciphertext `(u, w)` that the node actually admits and sums. -/
structure WireFlowOrder where
  ord : Order
  bs : List (List Word)
  u : CrtVecFlow
  w : CrtPoly

/-- Canonical CRT residues on the decompressed wire ciphertext `(u, w)`. -/
def WireFlowOrder.Canonical (x : WireFlowOrder) : Prop :=
  (∀ i : Fin flowRank, (x.u i).Canonical) ∧ x.w.Canonical

/-- The `SuperpositionOrder 1` carrying the **submitted wire ciphertext** `(x.u, x.w)`
    directly (never recomputed), paired with the order's schedule and intrinsic noise. -/
def WireFlowOrder.toSuperposition (s pk : FlowCoeffs) (x : WireFlowOrder) : SuperpositionOrder 1 :=
  ⟨0, x.ord.schedule, x.u, x.w,
    orderNoise (flowHat s) (flowHat pk) (packedR x.bs) (packedE₁ x.bs) (packedE₂ x.bs)⟩

@[simp] theorem WireFlowOrder.toSuperposition_wide (s pk : FlowCoeffs) (x : WireFlowOrder) :
    (x.toSuperposition s pk).wide = x.ord.schedule :=
  wide_one _

/-- **Exact equivalence between a canonical wire ciphertext and its `2 * 6,656` CRT rows.**
    A canonical wire `(x.u, x.w)` equals `admissionEntry a s pk (x.ord, x.bs)` if and only if
    every row of `ciphertextRowsQ0` holds modulo `q0` and every row of `ciphertextRowsQ1`
    holds modulo `q1`. -/
theorem wire_eq_admissionEntry_iff_rows_hold (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (x : WireFlowOrder) (hc : x.Canonical) (ht : x.ord.tick.toNat < 128) :
    (x.u = (admissionEntry a s pk (x.ord, x.bs)).u ∧
     x.w = (admissionEntry a s pk (x.ord, x.bs)).w) ↔
    (∀ r ∈ ciphertextRowsQ0 a s pk x.u x.w,
      r.Holds q0 (packedWords x.bs) (FlowOrderAdmission.place x.ord) x.ord.qty.toNat) ∧
    (∀ r ∈ ciphertextRowsQ1 a s pk x.u x.w,
      r.Holds q1 (packedWords x.bs) (FlowOrderAdmission.place x.ord) x.ord.qty.toNat) := by
  constructor
  · rintro ⟨hu, hw⟩
    constructor
    · intro r hr
      unfold ciphertextRowsQ0 ciphertextRows at hr
      rcases List.mem_append.mp hr with h1 | h2
      · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h1
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
        rw [uRow_holds_q0_iff a s pk x.u x.ord x.bs i c, hu, Nat.mod_eq_of_lt (by rw [← hu]; exact (hc.1 i c).1)]
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2
        rw [wRow_holds_q0_iff a s pk x.w x.ord ht x.bs c, hw, Nat.mod_eq_of_lt (by rw [← hw]; exact (hc.2 c).1)]
    · intro r hr
      unfold ciphertextRowsQ1 ciphertextRows at hr
      rcases List.mem_append.mp hr with h1 | h2
      · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h1
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
        rw [uRow_holds_q1_iff a s pk x.u x.ord x.bs i c, hu, Nat.mod_eq_of_lt (by rw [← hu]; exact (hc.1 i c).2)]
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2
        rw [wRow_holds_q1_iff a s pk x.w x.ord ht x.bs c, hw, Nat.mod_eq_of_lt (by rw [← hw]; exact (hc.2 c).2)]
  · rintro ⟨h0, h1⟩
    constructor
    · funext i c
      have e0 := (uRow_holds_q0_iff a s pk x.u x.ord x.bs i c).mp
        (h0 _ (uRow_mem_ciphertextRows q0 psi0 inv256Q0 Prod.fst a (epochPubKey a s pk) x.u x.w i c))
      have e1 := (uRow_holds_q1_iff a s pk x.u x.ord x.bs i c).mp
        (h1 _ (uRow_mem_ciphertextRows q1 psi1 inv256Q1 Prod.snd a (epochPubKey a s pk) x.u x.w i c))
      rw [Nat.mod_eq_of_lt (hc.1 i c).1] at e0
      rw [Nat.mod_eq_of_lt (hc.1 i c).2] at e1
      exact Prod.ext e0.symm e1.symm
    · funext c
      have e0 := (wRow_holds_q0_iff a s pk x.w x.ord ht x.bs c).mp
        (h0 _ (wRow_mem_ciphertextRows q0 psi0 inv256Q0 Prod.fst a (epochPubKey a s pk) x.u x.w c))
      have e1 := (wRow_holds_q1_iff a s pk x.w x.ord ht x.bs c).mp
        (h1 _ (wRow_mem_ciphertextRows q1 psi1 inv256Q1 Prod.snd a (epochPubKey a s pk) x.u x.w c))
      rw [Nat.mod_eq_of_lt (hc.2 c).1] at e0
      rw [Nat.mod_eq_of_lt (hc.2 c).2] at e1
      exact Prod.ext e0.symm e1.symm

/-- Completeness sanity check: an honest `admissionEntry` ciphertext satisfies every
    `q0` and `q1` row of `ciphertextRowsQ0` / `ciphertextRowsQ1`. -/
theorem admissionEntry_rows_hold (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (ord : Order) (ht : ord.tick.toNat < 128) (bs : List (List Word)) :
    let e := admissionEntry a s pk (ord, bs)
    (∀ r ∈ ciphertextRowsQ0 a s pk e.u e.w,
      r.Holds q0 (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat) ∧
    (∀ r ∈ ciphertextRowsQ1 a s pk e.u e.w,
      r.Holds q1 (packedWords bs) (FlowOrderAdmission.place ord) ord.qty.toNat) := by
  intro e
  have hc : (WireFlowOrder.mk ord bs e.u e.w).Canonical := by
    refine ⟨fun i c => ?_, fun c => ?_⟩
    · exact ⟨Nat.mod_lt _ (by unfold q0; omega), Nat.mod_lt _ (by unfold q1; omega)⟩
    · exact ⟨Nat.mod_lt _ (by unfold q0; omega), Nat.mod_lt _ (by unfold q1; omega)⟩
  exact (wire_eq_admissionEntry_iff_rows_hold a s pk ⟨ord, bs, e.u, e.w⟩ hc ht).mp ⟨rfl, rfl⟩

/-- One independent pair of draws at each of the two CRT primes. -/
structure WireDraws where
  g0a : List (PField q0)
  g0b : List (PField q0)
  g1a : List (PField q1)
  g1b : List (PField q1)

def linkedDraw {q : Nat} (S : List (PField q)) (rs : List Row)
    (gs : List (PField q)) (e : Equation) : Prop :=
  gs ∈ tuples S rs.length ∧ FlowOrderDraw.Is q e (combine (gs.map PField.val) rs) 13056

/-- The four equations are the very ones in the admission, in public input order. -/
def WireAdmitted (market : Market) (ladder : Ladder)
    (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (S1 : List (PField q1)) (x : WireFlowOrder) (d : WireDraws) : Prop :=
  x.Canonical ∧ ∃ cm feeCm digest e f g h,
    Admitted market ladder cm feeCm digest [(q0,e),(q0,f),(q1,g),(q1,h)] x.ord x.bs ∧
    linkedDraw S0 (ciphertextRowsQ0 a s pk x.u x.w) d.g0a e ∧
    linkedDraw S0 (ciphertextRowsQ0 a s pk x.u x.w) d.g0b f ∧
    linkedDraw S1 (ciphertextRowsQ1 a s pk x.u x.w) d.g1a g ∧
    linkedDraw S1 (ciphertextRowsQ1 a s pk x.u x.w) d.g1b h

def WireFlowOrder.matchesEntry (x : WireFlowOrder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs) : Prop :=
  x.u = (admissionEntry a s pk (x.ord, x.bs)).u ∧ x.w = (admissionEntry a s pk (x.ord, x.bs)).w

def passingWire {q : Nat} [PrimeModulus q] (S : List (PField q)) (x : WireFlowOrder) (rs : List Row) :=
  passing S rs (packedWords x.bs) (FlowOrderAdmission.place x.ord) x.ord.qty.toNat

/-- A mismatched ciphertext and the actual four draws, all passing. -/
def WireBadDraw (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (S1 : List (PField q1)) (x : WireFlowOrder) (d : WireDraws) : Prop :=
  ¬ x.matchesEntry a s pk ∧
    d.g0a ∈ passingWire S0 x (ciphertextRowsQ0 a s pk x.u x.w) ∧
    d.g0b ∈ passingWire S0 x (ciphertextRowsQ0 a s pk x.u x.w) ∧
    d.g1a ∈ passingWire S1 x (ciphertextRowsQ1 a s pk x.u x.w) ∧
    d.g1b ∈ passingWire S1 x (ciphertextRowsQ1 a s pk x.u x.w)

private theorem linked_passes {q : Nat} [PrimeModulus q] {market : Market} {ladder : Ladder}
    {cm feeCm digest : List Word} {eqs : List (Nat × Equation)} {x : WireFlowOrder}
    (ok : Admitted market ladder cm feeCm digest eqs x.ord x.bs)
    {S : List (PField q)} {rs : List Row} {gs : List (PField q)} {e : Equation}
    (link : linkedDraw S rs gs e) (mem : (q,e) ∈ eqs) : gs ∈ passingWire S x rs := by
  have len : (FlowOrderDraw.short cuts x.bs).length = 13056 := packedWords_length x.bs
  exact FlowOrderDraw.AdmittedOf.passes ok mem link.1 (by rw [len]; exact link.2)

/-- **The submitted batch opens to the sum of the escrow schedules**, unless both
draws at a prime with a failed row passed. No equality with a recomputation is assumed. -/
theorem admitted_batch_exact {B : Nat} (a : Fin flowRank → CrtVecFlow)
    {s pk : FlowCoeffs} {K : Nat} (hs : KeyBound K s) (hp : KeyBound K pk) (keyCap : K ≤ 2 ^ 40)
    {market : Market} {ladder : Ladder} (most : ladder.most.toNat ≤ 2 ^ 30)
    {S0 : List (PField q0)} {S1 : List (PField q1)}
    (xs : List (WireFlowOrder × WireDraws)) (count : xs.length ≤ B) (cap : B ≤ 48)
    (passed : ∀ p ∈ xs, WireAdmitted market ladder a s pk S0 S1 p.1 p.2)
    (flood : Fin 256 → Int) (hf : IntNormLe (2048 * 2 ^ 64) flood) :
    ((∀ p ∈ xs, p.1.matchesEntry a s pk) ∧
      OpensExactly (flowHat s) (xs.map fun p => p.1.toSuperposition s pk) flood) ∨
    (∃ p ∈ xs, WireBadDraw a s pk S0 S1 p.1 p.2) := by
  classical
  by_cases all : ∀ p ∈ xs, p.1.matchesEntry a s pk
  · refine .inl ⟨all, ?_⟩
    have same : xs.map (fun p => p.1.toSuperposition s pk) =
        (xs.map fun p => (p.1.ord, p.1.bs)).map (admissionEntry a s pk) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hm
      obtain ⟨hu, hw⟩ := all p hm
      unfold WireFlowOrder.toSuperposition
      rw [hu, hw]
      rfl
    rw [same]
    refine computed_batch_exact (B := B) (market := market) a hs hp keyCap most _ (by simpa using count) cap ?_ flood hf
    intro y hy
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, cm, fee, dig, e, f, g, h, ok, _⟩ := passed p hm
    exact ⟨_, _, _, _, ok⟩
  · obtain ⟨p, hm⟩ := Classical.not_forall.mp all
    have mem : p ∈ xs := Classical.byContradiction fun h => hm (fun m => absurd m h)
    obtain ⟨_, cm, fee, dig, e, f, g, h, ok, l₁, l₂, l₃, l₄⟩ := passed p mem
    exact .inr ⟨p, mem, fun eq => hm (fun _ => eq),
      linked_passes ok l₁ (by simp), linked_passes ok l₂ (by simp),
      linked_passes ok l₃ (by simp), linked_passes ok l₄ (by simp)⟩

private theorem draw_card {α : Type} (S : List α) (n : Nat) : (tuples S n).length = S.length ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tuples, length_flatMap_const S _ (tuples S n).length (by intro x _; rw [List.length_map]),
        ih, Nat.pow_succ, Nat.mul_comm]

private theorem pass_le {q : Nat} [PrimeModulus q] (S : List (PField q))
    (x : WireFlowOrder) (rs : List Row) : (passingWire S x rs).length ≤ S.length ^ rs.length := by
  rw [← draw_card]
  exact List.length_filter_le _ _

/-- Sizes of the two independent pairs of passing sets, with zero contribution
for matching orders. The bad tuples are their Cartesian product. -/
noncomputable def badDrawCount (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (S1 : List (PField q1)) (x : WireFlowOrder) : Nat := by
  classical
  exact if x.matchesEntry a s pk then 0 else
    (passingWire S0 x (ciphertextRowsQ0 a s pk x.u x.w)).length ^ 2 *
    (passingWire S1 x (ciphertextRowsQ1 a s pk x.u x.w)).length ^ 2

private theorem count_product {a b c d m : Nat} (ha : a ≤ c) (hb : b ≤ d)
    (one : a * m ≤ c ∨ b * m ≤ d) : a^2 * b^2 * m^2 ≤ c^2 * d^2 := by
  rcases one with h | h
  · rw [Nat.mul_right_comm, ← Nat.mul_pow a m]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left hb _)
  · rw [Nat.mul_assoc, ← Nat.mul_pow b m]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_left h _)

/-- Sum of bad fractions (union bound) over the fixed orders. The denominator is
the same for every order, two length-6656 draws at each prime. -/
theorem batch_badDraw_union_count (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (h0 : S0.Nodup) (S1 : List (PField q1)) (h1 : S1.Nodup)
    (xs : List WireFlowOrder) (ok : ∀ x ∈ xs, x.Canonical ∧ x.ord.tick.toNat < 128) :
    (xs.map (badDrawCount a s pk S0 S1)).sum * (min S0.length S1.length)^2 ≤
      xs.length * ((S0.length ^ 6656)^2 * (S1.length ^ 6656)^2) := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hc, ht⟩ := ok x List.mem_cons_self
    have tail := ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul, Nat.add_comm (_ * _)]
    refine Nat.add_le_add tail ?_
    unfold badDrawCount
    split
    · simp
    rename_i ne
    let r := ciphertextRowsQ0 a s pk x.u x.w
    let t := ciphertextRowsQ1 a s pk x.u x.w
    have lr : r.length = 6656 := ciphertextRows_length _ _ _ _ _ _ _ _
    have lt : t.length = 6656 := ciphertextRows_length _ _ _ _ _ _ _ _
    have b₀ := pass_le S0 x r
    have b₁ := pass_le S1 x t
    rw [lr] at b₀
    rw [lt] at b₁
    apply count_product b₀ b₁
    have bad := fun both => ne ((wire_eq_admissionEntry_iff_rows_hold a s pk x hc ht).mpr both)
    have low {q : Nat} [PrimeModulus q] (S : List (PField q)) (nd : S.Nodup)
        (rs : List Row) (len : rs.length = 6656) (m : Nat) (le : m ≤ S.length)
        (wrong : ¬ ∀ y ∈ rs, y.Holds q (packedWords x.bs) (FlowOrderAdmission.place x.ord) x.ord.qty.toNat) :
        (passingWire S x rs).length * m ≤ S.length ^ 6656 := by
      obtain ⟨y, hy⟩ := Classical.not_forall.mp wrong
      have mem : y ∈ rs := Classical.byContradiction fun h => hy fun g => absurd g h
      rw [← len]
      exact Nat.le_trans (Nat.mul_le_mul_left _ le)
        (combine_count S nd rs _ _ _ ⟨y, mem, fun e => hy fun _ => e⟩)
    by_cases good : ∀ y ∈ r, y.Holds q0 (packedWords x.bs) (FlowOrderAdmission.place x.ord) x.ord.qty.toNat
    · exact .inr (low S1 h1 t lt _ (Nat.min_le_right _ _) fun e => bad ⟨good, e⟩)
    · exact .inl (low S0 h0 r lr _ (Nat.min_le_left _ _) good)

theorem batch_48_two_draws_suffice : 48 * 2 ^ 116 < q0 * q0 ∧ 48 * 2 ^ 116 < q1 * q1 := by decide

/-- Cartesian product of the two pairs of draws, ordered as on the wire. -/
def fourDraws (u : List (List (PField q0))) (v : List (List (PField q1))) : List WireDraws :=
  u.flatMap fun i => u.flatMap fun j => v.flatMap fun k => v.map fun l => ⟨i,j,k,l⟩

private theorem fourDraws_length (u : List (List (PField q0))) (v : List (List (PField q1))) :
    (fourDraws u v).length = u.length^2 * v.length^2 := by
  unfold fourDraws
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc]
  apply length_flatMap_const
  intro i _
  apply length_flatMap_const
  intro j _
  apply length_flatMap_const
  intro k _
  rw [List.length_map]

open scoped Classical in
noncomputable def badDraws (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (S1 : List (PField q1)) (x : WireFlowOrder) : List WireDraws :=
  if x.matchesEntry a s pk then [] else fourDraws
    (passingWire S0 x (ciphertextRowsQ0 a s pk x.u x.w))
    (passingWire S1 x (ciphertextRowsQ1 a s pk x.u x.w))

theorem badDraws_spec (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (S1 : List (PField q1)) (x : WireFlowOrder) :
    (badDraws a s pk S0 S1 x).length = badDrawCount a s pk S0 S1 x ∧
    ∀ d, d ∈ badDraws a s pk S0 S1 x ↔ WireBadDraw a s pk S0 S1 x d := by
  classical
  unfold badDraws badDrawCount
  split
  · rename_i good; simp [WireBadDraw, good]
  rename_i bad
  refine ⟨fourDraws_length _ _, ?_⟩
  rintro ⟨i,j,k,l⟩
  simp only [fourDraws, List.mem_flatMap, List.mem_map, WireDraws.mk.injEq, WireBadDraw]
  constructor
  · rintro ⟨_, hi, _, hj, _, hk, _, hl, rfl, rfl, rfl, rfl⟩
    exact ⟨bad, hi, hj, hk, hl⟩
  · rintro ⟨_, hi, hj, hk, hl⟩
    exact ⟨_, hi, _, hj, _, hk, _, hl, rfl, rfl, rfl, rfl⟩

/-- At most 48 fixed orders, full residue sets and two draws per prime.
The sum of the individual bad fractions is strictly below 2^(-116).
Converting the count to probability requires uniform independent coordinates
within an order. No independence across orders is needed for this union bound. -/
theorem full_draw_bound (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S0 : List (PField q0)) (h0 : S0.Nodup) (S1 : List (PField q1)) (h1 : S1.Nodup)
    (all0 : S0.length = q0) (all1 : S1.length = q1)
    (xs : List WireFlowOrder) (cap : xs.length ≤ 48) (ok : ∀ x ∈ xs, x.Canonical ∧ x.ord.tick.toNat < 128) :
    (xs.map (badDrawCount a s pk S0 S1)).sum * 2^116 <
      (fourDraws (tuples S0 6656) (tuples S1 6656)).length := by
  rw [fourDraws_length, draw_card, draw_card]
  let n := (S0.length^6656)^2 * (S1.length^6656)^2
  let m := (min S0.length S1.length)^2
  have hm : 48 * 2^116 < m := by
    unfold m
    rw [all0, all1, Nat.min_eq_left (Nat.le_of_lt q0_lt_q1), Nat.pow_two]
    exact batch_48_two_draws_suffice.1
  have pos : 0 < n := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by rw [all0]; decide)))
    (Nat.pow_pos (Nat.pow_pos (by rw [all1]; decide)))
  have b := Nat.le_trans (batch_badDraw_union_count a s pk S0 h0 S1 h1 xs ok) (Nat.mul_le_mul_right n cap)
  apply Nat.lt_of_mul_lt_mul_right (a := m)
  rw [Nat.mul_right_comm]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^116) b)
    (by rw [Nat.mul_comm 48 n, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hm pos)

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

/-- An escrow for one buy lot at tick zero with a funded fee note. These rows
test the quantity. The wire fixture below replaces them with drawn rows. -/
theorem funded_buy : FlowOrderAdmission.AdmittedOf cuts blocks market ladder
    (order.note market) feeCm (chain (List.replicate 4 0#64) words)
    (moduli.map (fun q => (q, row))) order words := by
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
  have ok := funded_buy
  refine ⟨?_, ok, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
    exact ⟨List.length_replicate, List.length_replicate,
      by simp only [row, List.length_cons, List.length_replicate], List.length_replicate⟩
  · exact computed_batch_exact (B := 2) a hs hp (by decide) (market := market) (ladder := ladder)
      (by decide) [(order, words), (order, words)] (by decide) (by decide) (by
        intro x hx
        have e : x = (order, words) := by simpa using hx
        rw [e]
        exact ⟨_, _, _, _, ok⟩) flood hf
  · rw [wide_one]
    rfl

private theorem combined {q : Nat} {xs : List Nat} {at_ qty : Nat} :
    ∀ (rs : List Row) (gs : List Nat), (∀ r ∈ rs, r.Holds q xs at_ qty) →
      (combine gs rs).Holds q xs at_ qty
  | [], _, _ => by simp [Row.Holds, Row.left, combine, weigh_zero]
  | _ :: _, [], _ => by simp [Row.Holds, Row.left, combine, weigh_zero]
  | r :: rs, g :: gs, ok => by
    have h := ok r List.mem_cons_self
    have t := combined rs gs fun y hy => ok y (List.mem_cons_of_mem _ hy)
    unfold Row.Holds at h t ⊢
    rw [FlowOrderCombine.combine_left, Nat.add_mod, Nat.mul_mod, h, t, ← Nat.mul_mod, ← Nat.add_mod]
    rfl

private theorem limbs {q : Nat} (lo : 0 < q) (hi : q < 2^62) (r : Row) (n : Nat) :
    ∃ e : Equation, FlowOrderDraw.Is q e r n := by
  let l := fun x : Nat => BitVec.ofNat 64 (x % q % 2^31)
  let u := fun x : Nat => BitVec.ofNat 64 (x % q / 2^31)
  have part (n : Nat) : (l n).toNat + FlowOrderAdmission.limb * (u n).toNat = n % q := by
    have := Nat.mod_lt n lo
    simp only [l, u, BitVec.toNat_ofNat, FlowOrderAdmission.limb]
    omega
  let tab (n : Nat) (f : Nat → Nat) (g : Nat → Word) := (List.range n).map fun i => g (f i)
  have w (n : Nat) (f : Nat → Nat) (j : Nat) (hj : j < n) :
      FlowOrderDraw.wide (tab n f l) (tab n f u) j % q = f j % q := by
    simp only [tab, FlowOrderDraw.wide, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some, part, Nat.mod_mod]
  refine ⟨⟨tab n r.coef l, tab n r.coef u, tab 256 r.lot l, tab 256 r.lot u,
      l r.side, u r.side⟩, ?_, ?_, ?_⟩
  · exact w n r.coef
  · exact w 256 r.lot
  · simp only [Equation.right, part, Nat.mod_mod]

private def ones (q : Nat) [PrimeModulus q] := List.replicate 6656 (PField.ofNat (q := q) 1)

private theorem draw_exists {q : Nat} [PrimeModulus q] (lo : 0 < q) (hi : q < 2^62)
    (rs : List Row) (len : rs.length = 6656)
    (ok : ∀ r ∈ rs, r.Holds q (packedWords words) (FlowOrderAdmission.place order) order.qty.toNat) :
    ∃ e, linkedDraw [PField.ofNat 1] rs (ones q) e ∧
      e.Holds q (packedWords words) (FlowOrderAdmission.place order) order.qty.toNat := by
  have rep (n : Nat) (a : PField q) : List.replicate n a ∈ tuples [a] n := by
    induction n with
    | zero => simp [tuples]
    | succ n ih =>
      rw [List.replicate_succ, tuples]
      exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self, List.mem_map.mpr ⟨_, ih, rfl⟩⟩
  obtain ⟨e, he⟩ := limbs lo hi (combine ((ones q).map PField.val) rs) 13056
  refine ⟨e, ⟨by rw [len]; exact rep _ _, he⟩, ?_⟩
  rw [← packedWords_length words] at he
  exact (he.holds (FlowOrderDraw.place_lt (o := order) (by decide))).2 (combined rs _ ok)

/-- A funded buy of one lot at tick zero, with four actual nonzero draws at rank 25.
Its two CRT vectors match, so the counted alternative is excluded. -/
theorem wire_admission (a : Fin flowRank → CrtVecFlow) :
    ∃ x d, WireAdmitted market ladder a secret keyError [PField.ofNat 1] [PField.ofNat 1] x d ∧
      ¬ WireBadDraw a secret keyError [PField.ofNat 1] [PField.ofNat 1] x d ∧
      OpensExactly (flowHat secret) [x.toSuperposition secret keyError] flood ∧
      x.ord.schedule.buySteps 0 = 1 := by
  let o := admissionEntry a secret keyError (order, words)
  let x : WireFlowOrder := ⟨order, words, o.u, o.w⟩
  let d : WireDraws := ⟨ones q0, ones q0, ones q1, ones q1⟩
  obtain ⟨_, ok, _⟩ := two_admissions a
  obtain ⟨hr, ht⟩ := admissionEntry_rows_hold a secret keyError order ok.tick words
  obtain ⟨e, le, passE⟩ := draw_exists (q := q0) (by decide) (by decide) _ (ciphertextRows_length _ _ _ _ _ _ _ _) hr
  obtain ⟨f, lf, passF⟩ := draw_exists (q := q1) (by decide) (by decide) _ (ciphertextRows_length _ _ _ _ _ _ _ _) ht
  have canonical : x.Canonical := by
    constructor
    · intro i j
      exact ⟨Nat.mod_lt _ (by decide : 0 < q0), Nat.mod_lt _ (by decide : 0 < q1)⟩
    · intro j
      exact ⟨Nat.mod_lt _ (by decide : 0 < q0), Nat.mod_lt _ (by decide : 0 < q1)⟩
  have link : WireAdmitted market ladder a secret keyError [PField.ofNat 1] [PField.ofNat 1] x d := by
    refine ⟨canonical, order.note market, feeCm, chain (List.replicate 4 0#64) words, e, e, f, f,
      ⟨ok.shaped, ok.note, ok.fee, ok.tick, ok.some_, ok.most, ok.least, ok.funded, ok.count,
       ok.sized, ok.digest, ?_⟩, le, le, lf, lf⟩
    intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact passE
    · exact passE
    · exact passF
    · exact passF
  have good : ¬ WireBadDraw a secret keyError [PField.ofNat 1] [PField.ofNat 1] x d :=
    fun h => h.1 ⟨rfl, rfl⟩
  refine ⟨x,d,link,good,?_,rfl⟩
  rcases admitted_batch_exact (B := 1) a hs hp (by decide) (market := market) (ladder := ladder)
      (S0 := [PField.ofNat 1]) (S1 := [PField.ofNat 1]) (by decide) [(x,d)]
      (Nat.le_refl 1) (by decide) (fun y hy => (List.mem_singleton.mp hy).symm ▸ link) flood hf with
    ⟨_, opened⟩ | ⟨p, hm, bad⟩
  · exact opened
  · obtain rfl := List.mem_singleton.mp hm
    exact absurd bad good

/-- The four quantity-only equations accept one lot. A zero wire sum decodes to zero. -/
#tooth dummy_eqs_unlinked_wire :
    let x : WireFlowOrder := ⟨order, words, fun _ => crtZero, crtZero⟩
    let eqs := moduli.map fun q => (q,row)
    (∀ e ∈ eqs, e.2.Shaped) ∧
    Admitted market ladder (order.note market) feeCm (chain (List.replicate 4 0#64) words) eqs x.ord x.bs ∧
    ¬ OpensExactly (flowHat secret) [x.toSuperposition secret keyError] (fun _ => 0) := by
  intro x eqs
  obtain ⟨shaped, ok, _⟩ := two_admissions (fun _ _ => crtZero)
  refine ⟨shaped, ok, fun h => ?_⟩
  have hz : keyMask (flowHat secret) (fun _ => crtZero) = crtZero := keyMask_sumBatch _ []
  have hd : crtAdd (keyMask (flowHat secret) (fun _ => crtZero)) (encodeIntPoly (fun _ => 0)) = crtZero := by
    rw [hz]; rfl
  have got := congrArg (fun sched : FlowStepSchedule => sched.buySteps 0) h.2
  change (decodeAggregate (crtSub crtZero (crtAdd (keyMask (flowHat secret) (fun _ => crtZero))
    (encodeIntPoly (fun _ => 0))))).buySteps 0 = 1 at got
  rw [hd] at got
  exact absurd got (by decide)

end Rank25Example

#assert_std_axioms keyMask_norm orderNoise_norm dealerBound_sum admission_budget doubled_count_exceeds_residual_budget
  flowOrderNttSat_batch_exact packed_norms admissionEntry_wide computed_batch_exact
  ciphertextRows_length wire_eq_admissionEntry_iff_rows_hold admissionEntry_rows_hold
  admitted_batch_exact batch_badDraw_union_count batch_48_two_draws_suffice
  badDraws_spec full_draw_bound Rank25Example.funded_buy Rank25Example.two_spends Rank25Example.two_admissions Rank25Example.wire_admission Rank25Example.dummy_eqs_unlinked_wire

end PanZk.Pool.FlowCurve
