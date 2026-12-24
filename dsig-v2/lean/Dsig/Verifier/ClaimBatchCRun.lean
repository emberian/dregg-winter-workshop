import Dsig.Verifier.ClaimBatchCDyn

/-! # The compiled claim-batch receiver is the Spine claim batch, and it is sound

`Dsig.Verifier.ClaimBatchC.receive` is what `dsig-slab` runs for the claim batch
(`claim_batch_lean.rs`: `verify_claim_batch_bound_in`, `verify_claim_batch_hidden`). At the
model of `Dsig.Verifier.ClaimBatchCDyn` (a prover strategy `P` and the challenges `γ :: ρ`):

* `receive_model`: for every statement the code takes (`wordsOk`, `countOk`), started on the
  claims' values, the receiver accepts exactly when the compressed rounds of `P` from
  `Σ_i γ^i v_i` along `ρ` end at `e · weightAt γ claims ρ`, `e` the reduced value `P` sends,
  and it ends its scratch list with that weight and `e`: the reduced claim `(ρ, e)`.
* `receive_model_deferred`: the deferred form, started on the claims' values and their given
  tiling weights, accepts exactly when the rounds end at `e · Σ_i γ^i tvs_i`.
* `receive_accepts`: that is `Dsig.Spine.ClaimBatch.batchAccepts` of the claims' linear claims
  on the decoded layout, at the full-form strategy the compressed one stands for
  (`Dsig.Spine.IntMulSound.scStratC`, `stratOf`).
* `receive_sound`: `Dsig.Verifier.ClaimBatchSpec.shape_claim_batch_sound` with its acceptance
  replaced by "`ClaimBatchC.receive` accepts": if one of the claims is false of the logical
  table, the challenge pairs `(γ, ρ)` on which the compiled receiver accepts and the reduced
  claim is nevertheless true are at most `((K - 1) |S| + |S| · 2 nc) · |S|^nc / |S|`. This is
  the soundness of the definition that runs.

Hypotheses and who discharges them: `Char2 F` holds of `GF(2^320)`; `wordsOk` and `countOk` are
the receiver's own first check (a statement that fails them fails the evaluation); `hvs`
(one value per claim) and `hpts` (the point starts with the claims' `K n` coordinates) are how
`claim_batch_lean::receive` lays out its input; `hρ`/`hch` say which challenges the run draws.
`receive_sound` assumes only `Char2`, the receiver's own checks, the input layout, `S.Nodup` and
the false claim. That the Rust operations
compute what the model's do is the contract of `claim_batch_lean.rs` (`ClaimBatchCDyn`'s module
documentation).
-/

namespace Dsig.Verifier.ClaimBatchCRun

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit top
open Dsig.Verifier.ClaimBatchCDyn
open Dsig.Verifier.ClaimBatchCSound (decode claimPoints rhoAt vecN vecN_length wordsOk_facts facts_wf
  claimPoints_length)
open Dsig.Verifier.ClaimBatchSpec (Shape shape_claim_batch_sound)
open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (roundCoeffs scRunC scStratC scRun_stratC)

set_option autoImplicit false

variable {F : Type} [LawfulIntegralDomain F]

/-! ## What the receiver is run against -/

/-- The round messages after `γ`: `P` at the challenges `γ :: pref`, tag `2`. -/
def Qof (env : Env F) (γ : F) (pref : List F) : List F := env.P (γ :: pref) 2

/-- The reduced value the prover sends after `γ :: ρ` (tag `3`). -/
def eOf (env : Env F) (γ : F) (ρ : List F) : F := (env.P (γ :: ρ) 3).getD 0 zero

/-- The claims' plain claims: claim `j`'s point the `n` coordinates of the point from `j n`, its
value `vs_j`. -/
def claimsOf (env : Env F) (K : UInt64) (vs : List F) : List (Claim F) := (claimPoints env.wenv K.toNat).zip vs

/-- The full-form strategy the compressed rounds stand for: the message after `pref` with `c1`
filled in from the claim the compressed rounds reach there (`scStratC`), from `Σ_i γ^i v_i`. -/
def stratOf (env : Env F) (vs : List F) (γ : F) (pref : List F) : UniPoly F :=
  ⟨scStratC (fun p k => env.P (γ :: p) k) 2 2 (rlc γ vs) pref 2⟩

/-- The environment with the challenges `γ :: ρ`. -/
def envAt (env : Env F) (γ : F) (ρ : List F) : Env F := { env with ch := γ :: ρ }

/-! ## Reading the point -/

theorem getD_append_left (a b : List F) (i : Nat) (h : i < a.length) : (a ++ b).getD i zero = a.getD i zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem vecN_append_left (a b : List F) (base : UInt64) (m : Nat) (h : base.toNat + m ≤ a.length)
    (hw : base.toNat + m < 2 ^ 64) : vecN (a ++ b) base m = vecN a base m := by
  have hsz : UInt64.size = 2 ^ 64 := rfl
  unfold vecN
  refine List.map_congr_left (fun u hu => ?_)
  simp only [List.mem_range'] at hu
  have hu' : (base + UInt64.ofNat u).toNat = base.toNat + u := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [hu', getD_append_left _ _ _ (by omega)]

theorem K_mul_n (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64) (hK : countOk K = true) :
    K.toNat < 2 ^ 24 ∧ (env.w 1).toNat ≤ 63 ∧ (env.w 2).toNat ≤ 63 ∧ 6 ≤ (env.w 2).toNat ∧
      (K * env.w 1).toNat = K.toNat * (env.w 1).toNat := by
  rw [wordsOk_model] at hok
  have hf := wordsOk_facts hok
  have hn : (env.w 1).toNat ≤ 63 := hf.n63
  have hnc : (env.w 2).toNat ≤ 63 := hf.nc63
  have hnc6 : 6 ≤ (env.w 2).toNat := hf.nc6
  have hK' : K.toNat < 2 ^ 24 := by
    simp only [countOk, Bool.and_eq_true, pow2] at hK
    have h24 : ((1 : UInt64) <<< 24).toNat = 2 ^ 24 := rfl
    have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true hK.2)
    rw [h24] at this; exact this
  refine ⟨hK', hn, hnc, hnc6, ?_⟩
  have := Nat.mul_le_mul (Nat.le_of_lt hK') hn
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]

/-- The claims' points do not read the challenges. -/
theorem claimPoints_at (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64) (hK : countOk K = true)
    (hpts : env.pts.length = K.toNat * (env.w 1).toNat) (ch : List F) :
    claimPoints { env with ch := ch }.wenv K.toNat = claimPoints env.wenv K.toNat := by
  obtain ⟨hK', hn, -, -, -⟩ := K_mul_n env hok K hK
  have hsz : UInt64.size = 2 ^ 64 := rfl
  show (List.range' 0 K.toNat).map (fun j => vecN (env.pts ++ ch) (UInt64.ofNat j * env.w 1) (env.w 1).toNat)
    = (List.range' 0 K.toNat).map (fun j => vecN (env.pts ++ env.ch) (UInt64.ofNat j * env.w 1) (env.w 1).toNat)
  refine List.map_congr_left (fun j hj => ?_)
  simp only [List.mem_range'] at hj
  have hjK : j + 1 ≤ K.toNat := by omega
  have hm := Nat.mul_le_mul (show j + 1 ≤ 2 ^ 24 by omega) hn
  have hjn : (UInt64.ofNat j * env.w 1).toNat = j * (env.w 1).toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt]
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hle : j * (env.w 1).toNat + (env.w 1).toNat ≤ env.pts.length := by
    have := Nat.mul_le_mul_right (env.w 1).toNat hjK
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [hpts]; exact this
  have hlt : j * (env.w 1).toNat + (env.w 1).toNat < 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rw [vecN_append_left _ _ _ _ (by rw [hjn]; exact hle) (by rw [hjn]; exact hlt),
    vecN_append_left _ _ _ _ (by rw [hjn]; exact hle) (by rw [hjn]; exact hlt)]

/-! ## The words the code takes do not read the point -/

section words

variable {env₁ env₂ : Env F} (hw : env₁.w = env₂.w)
include hw

theorem rd_w (i : UInt64) : rd (Model env₁) i = rd (Model env₂) i := by
  show env₁.w i = env₂.w i; rw [hw]

theorem oA_w : oA (Model env₁) = oA (Model env₂) := by simp only [oA, oP, nSegs, nPieces, rd_w hw]

theorem oP_w : oP (Model env₁) = oP (Model env₂) := by simp only [oP, nSegs, rd_w hw]

theorem axesVarsFrom_w (kEnd k acc : UInt64) :
    axesVarsFrom (Model env₁) kEnd k acc = axesVarsFrom (Model env₂) kEnd k acc := by
  conv => lhs; rw [axesVarsFrom]
  conv => rhs; rw [axesVarsFrom]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_w hw, oA_w hw, axesVarsFrom_w kEnd (k + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt h

theorem axesFreeFrom_w (kEnd k acc : UInt64) :
    axesFreeFrom (Model env₁) kEnd k acc = axesFreeFrom (Model env₂) kEnd k acc := by
  conv => lhs; rw [axesFreeFrom]
  conv => rhs; rw [axesFreeFrom]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_w hw, oA_w hw, axesFreeFrom_w kEnd (k + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt h

/-- **Whether the code takes the words reads only the words**, not the point. -/
theorem wordsOk_w : wordsOk (Model env₁) = wordsOk (Model env₂) := by
  have ha : axisOk (Model env₁) = axisOk (Model env₂) := funext fun a => by simp only [axisOk, rd_w hw, oA_w hw]
  have hp : ∀ v, pieceOk (Model env₁) v = pieceOk (Model env₂) v := fun v => funext fun q => by
    simp only [pieceOk, rd_w hw, oP_w hw, nAxes, ncVars, axesVarsFrom_w hw, axesFreeFrom_w hw]; rfl
  have hs : segOk (Model env₁) = segOk (Model env₂) := funext fun s => by
    simp only [segOk, rd_w hw, nVars, nPieces, hp]; rfl
  simp only [wordsOk, nVars, ncVars, isTiled, nSegs, nPieces, nAxes, rd_w hw, ha, hs]; rfl

end words

/-! ## The run -/

/-- **The compiled receiver at the model.** For a statement the code takes, started on the
claims' values `vs` with the claims' points first on the point and the challenges `γ :: ρ`,
`receive` accepts exactly when the compressed rounds of `P` from `Σ_i γ^i v_i` along `ρ` end at
`e · weightAt γ claims ρ`, and it ends its scratch list with that weight and `e`, having drawn `γ` and `ρ` and nothing more. -/
theorem receive_model_out (h2 : Char2 F) (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : countOk K = true) (vs : List F) (hvs : vs.length = K.toNat) (γ : F) (ρ : List F)
    (hρ : ρ.length = (env.w 2).toNat) (hch : env.ch = γ :: ρ) (hpts : env.pts.length = K.toNat * (env.w 1).toNat) :
    (((receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K false).ok = true
        ↔ scRunC (Qof env γ) 2 [] (rlc γ vs) ρ
            = mul (weightAt γ ((claimsOf env K vs).map (decode env.w).linClaim) ρ) (eOf env γ ρ)) ∧
      ∃ mid, (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K false).s
        = vs ++ mid ++ [weightAt γ ((claimsOf env K vs).map (decode env.w).linClaim) ρ, eOf env γ ρ]) ∧
    (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K false).d = 1 + ρ.length := by
  obtain ⟨hK', hn, hnc, -, hKn⟩ := K_mul_n env hok K hK
  have hsz : UInt64.size = 2 ^ 64 := rfl
  -- the pieces of the run
  have hγ0 : env.ch.getD 0 zero = γ := by rw [hch]; rfl
  have hγ1 : (vs ++ [γ]).getD (UInt64.ofNat vs.length).toNat zero = γ := by
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp
  have hc0 : (rlcGo (H := Model env) ({ s := vs ++ [γ], d := 1, ok := true } : St F) 0 K γ 0
      ClaimBatchC.one ClaimBatchC.zero : F) = rlc γ vs := by
    rw [rlcGo_model _ _ _ _ _ _ _ (UInt64.le_iff_toNat_le.2 (by simp)) (by simp; omega)]
    simp only [zero_def, one_def, UInt64.toNat_zero, Nat.sub_zero, Nat.zero_add, LawfulCommRing.zero_add,
      LawfulCommRing.one_mul]
    congr 1
    rw [← hvs]
    refine List.ext_getElem (by simp) (fun i h1 h2' => ?_)
    simp only [List.length_map, List.length_range'] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
  -- the rounds
  have hr := rounds_model (env := env) h2 (Qof env γ) ρ [] { s := vs ++ [γ, rlc γ vs], d := 1, ok := true } (env.w 2)
    hρ.symm (by simp; omega)
    (fun j hj => by rw [hch]; simp [Nat.add_comm 1 j])
    (fun j hj => by rw [hch, Nat.add_comm 1 j, List.take_succ_cons]; rfl)
  obtain ⟨hd4, hok4, hl4, ⟨mid4, hmid4⟩, hlast4⟩ := hr
  generalize hR : rounds (H := Model env) (env.w 2) ({ s := vs ++ [γ, rlc γ vs], d := 1, ok := true } : St F) = R
    at hd4 hok4 hl4 hmid4 hlast4
  dsimp only at hd4 hok4 hl4 hmid4 hlast4
  simp only [List.length_append, List.length_cons, List.length_nil] at hl4
  have hlast4' : last R.s = scRunC (Qof env γ) 2 [] (rlc γ vs) ρ := by rw [hlast4]; simp [last]
  -- the weight
  have hw := batchWeight_model h2 env hok K hK' vs hvs
  have hx : env.x.getD (K * env.w 1).toNat zero = γ := by
    simp only [Env.x, hch, hKn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpts, Nat.sub_self]; rfl
  have hρx : vecN env.x (rhoAt env.wenv K) (env.w 2).toNat = ρ := by
    have hm := Nat.mul_le_mul (Nat.le_of_lt hK') hn
    have hr1 : (rhoAt env.wenv K).toNat = K.toNat * (env.w 1).toNat + 1 := by
      show (K * env.w 1 + 1).toNat = _
      rw [UInt64.toNat_add, hKn]; simp; omega
    refine List.ext_getElem (by simp [vecN_length, hρ]) (fun u h1 h2' => ?_)
    simp only [vecN_length] at h1
    simp only [vecN, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, Env.x, hch]
    have hu : (rhoAt env.wenv K + UInt64.ofNat u).toNat = K.toNat * (env.w 1).toNat + 1 + u := by
      rw [UInt64.toNat_add, hr1, UInt64.toNat_ofNat_of_lt' (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hu, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpts,
      show K.toNat * (env.w 1).toNat + 1 + u - K.toNat * (env.w 1).toNat = u + 1 by omega]
    simp [List.getElem?_eq_getElem (show u < ρ.length by omega)]
  rw [hx, hρx] at hw
  -- the receiver
  have hcond : (!(wordsOk (Model env) && countOk K)) = false := by simp [hok, hK]
  have hss : vs ++ [γ] ++ [rlc γ vs] = vs ++ [γ, rlc γ vs] := by simp
  have hch' : env.ch.take R.d = γ :: ρ := by rw [hch, hd4, Nat.add_comm 1, List.take_succ_cons, List.take_length]
  unfold receive
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, absorbWord_def, absorbFrom_model, len_def, draw_def, get_def, hγ0,
    hγ1, push_def, Nat.zero_add, hc0, hss, ncVars, rd, word_def, hR, recv_def, assertZero_def, hch',
    show (3 : UInt64).toNat = 3 from rfl, show (1 : UInt64).toNat = 1 from rfl]
  have hlen5 : (UInt64.ofNat R.s.length).toNat = R.s.length := UInt64.toNat_ofNat_of_lt' (by omega)
  have he : (R.s ++ List.map (fun i => (env.P (γ :: ρ) 3).getD i zero) (List.range 1)).getD
      (UInt64.ofNat R.s.length).toNat zero = eOf env γ ρ := by
    rw [hlen5]; simp [List.getD_eq_getElem?_getD, eOf]
  have hc5 : (R.s ++ List.map (fun i => (env.P (γ :: ρ) 3).getD i zero) (List.range 1)).getD
      (UInt64.ofNat R.s.length - 1).toNat zero = scRunC (Qof env γ) 2 [] (rlc γ vs) ρ := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hlen5]; simp; omega)), hlen5]
    rw [← hlast4', last, getD_append_left _ _ _ (by simp; omega)]
    simp
  rw [he, hc5]
  simp only [add_def, mul_def, hw, hok4, Bool.true_and, isZeroB_iff, claimsOf]
  refine ⟨⟨?_, ⟨[γ, rlc γ vs] ++ mid4 ++ [eOf env γ ρ], by rw [hmid4]; simp [eOf]⟩⟩, hd4⟩
  generalize scRunC (Qof env γ) 2 [] (rlc γ vs) ρ = cf
  generalize weightAt γ (List.map (decode env.w).linClaim ((claimPoints env.wenv K.toNat).zip vs)) ρ = W
  generalize eOf env γ ρ = e
  constructor
  · intro h
    have h' := congrArg (fun x => add x (mul e W)) h
    simp only [add_assoc, add_self_char2 h2, add_zero, LawfulCommRing.zero_add] at h'
    rw [h', mul_comm]
  · intro h
    rw [h, mul_comm, add_self_char2 h2]

/-- `receive_model_out` without the count of draws. -/
theorem receive_model (h2 : Char2 F) (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : countOk K = true) (vs : List F) (hvs : vs.length = K.toNat) (γ : F) (ρ : List F)
    (hρ : ρ.length = (env.w 2).toNat) (hch : env.ch = γ :: ρ) (hpts : env.pts.length = K.toNat * (env.w 1).toNat) :
    ((receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K false).ok = true
        ↔ scRunC (Qof env γ) 2 [] (rlc γ vs) ρ
            = mul (weightAt γ ((claimsOf env K vs).map (decode env.w).linClaim) ρ) (eOf env γ ρ)) ∧
      ∃ mid, (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K false).s
        = vs ++ mid ++ [weightAt γ ((claimsOf env K vs).map (decode env.w).linClaim) ρ, eOf env γ ρ] :=
  (receive_model_out h2 env hok K hK vs hvs γ ρ hρ hch hpts).1

/-- **The deferred form at the model.** Started on the claims' values `vs` and their given
tiling weights `tvs`, `receive _ K true` accepts exactly when the compressed rounds from
`Σ_i γ^i v_i` along `ρ` end at `e · Σ_i γ^i tvs_i`, and ends with that weight and `e`: the
batch reduced to `(ρ, e)` with the weights left as claims for the caller to discharge
(`verify_claim_batch_bound_deferred` defers each `(z_i ++ ρ, tvs_i)`). The point is not read. -/
theorem receive_model_deferred (h2 : Char2 F) (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : countOk K = true) (vs tvs : List F) (hvs : vs.length = K.toNat) (htvs : tvs.length = K.toNat)
    (γ : F) (ρ : List F) (hρ : ρ.length = (env.w 2).toNat) (hch : env.ch = γ :: ρ) :
    ((receive (H := Model env) (T := St F) ⟨vs ++ tvs, 0, true⟩ K true).ok = true
        ↔ scRunC (Qof env γ) 2 [] (rlc γ vs) ρ = mul (rlc γ tvs) (eOf env γ ρ)) ∧
      ∃ mid, (receive (H := Model env) (T := St F) ⟨vs ++ tvs, 0, true⟩ K true).s
        = vs ++ tvs ++ mid ++ [rlc γ tvs, eOf env γ ρ] := by
  obtain ⟨hK', hn, hnc, -, -⟩ := K_mul_n env hok K hK
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have hγ0 : env.ch.getD 0 zero = γ := by rw [hch]; rfl
  have hγ1 : (vs ++ tvs ++ [γ]).getD (UInt64.ofNat (vs.length + tvs.length)).toNat zero = γ := by
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp
  have hc0 : (rlcGo (H := Model env) ({ s := vs ++ tvs ++ [γ], d := 1, ok := true } : St F) 0 K γ 0
      ClaimBatchC.one ClaimBatchC.zero : F) = rlc γ vs := by
    rw [rlcGo_model _ _ _ _ _ _ _ (UInt64.le_iff_toNat_le.2 (by simp)) (by simp; omega)]
    simp only [zero_def, one_def, UInt64.toNat_zero, Nat.sub_zero, Nat.zero_add, LawfulCommRing.zero_add,
      LawfulCommRing.one_mul]
    congr 1
    rw [← hvs]
    refine List.ext_getElem (by simp) (fun i h1 h2' => ?_)
    simp only [List.length_map, List.length_range'] at h1
    simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
  have hr := rounds_model (env := env) h2 (Qof env γ) ρ [] { s := vs ++ tvs ++ [γ, rlc γ vs], d := 1, ok := true }
    (env.w 2) hρ.symm (by simp; omega)
    (fun j hj => by rw [hch]; simp [Nat.add_comm 1 j])
    (fun j hj => by rw [hch, Nat.add_comm 1 j, List.take_succ_cons]; rfl)
  obtain ⟨hd4, hok4, hl4, ⟨mid4, hmid4⟩, hlast4⟩ := hr
  generalize hR : rounds (H := Model env) (env.w 2) ({ s := vs ++ tvs ++ [γ, rlc γ vs], d := 1, ok := true } : St F) = R
    at hd4 hok4 hl4 hmid4 hlast4
  dsimp only at hd4 hok4 hl4 hmid4 hlast4
  simp only [List.length_append, List.length_cons, List.length_nil] at hl4
  have hlast4' : last R.s = scRunC (Qof env γ) 2 [] (rlc γ vs) ρ := by rw [hlast4]; simp [last]
  have hcond : (!(wordsOk (Model env) && countOk K)) = false := by simp [hok, hK]
  have hss : vs ++ tvs ++ [γ] ++ [rlc γ vs] = vs ++ tvs ++ [γ, rlc γ vs] := by simp
  have hch' : env.ch.take R.d = γ :: ρ := by rw [hch, hd4, Nat.add_comm 1, List.take_succ_cons, List.take_length]
  unfold receive
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, absorbWord_def, absorbFrom_model, len_def, draw_def, get_def, hγ0,
    List.length_append, hγ1, push_def, Nat.zero_add, hc0, hss, ncVars, rd, word_def, hR, recv_def, assertZero_def, hch',
    show (3 : UInt64).toNat = 3 from rfl, show (1 : UInt64).toNat = 1 from rfl]
  have hlen5 : (UInt64.ofNat R.s.length).toNat = R.s.length := UInt64.toNat_ofNat_of_lt' (by omega)
  have he : (R.s ++ List.map (fun i => (env.P (γ :: ρ) 3).getD i zero) (List.range 1)).getD
      (UInt64.ofNat R.s.length).toNat zero = eOf env γ ρ := by
    rw [hlen5]; simp [List.getD_eq_getElem?_getD, eOf]
  have hc5 : (R.s ++ List.map (fun i => (env.P (γ :: ρ) 3).getD i zero) (List.range 1)).getD
      (UInt64.ofNat R.s.length - 1).toNat zero = scRunC (Qof env γ) 2 [] (rlc γ vs) ρ := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hlen5]; simp; omega)), hlen5]
    rw [← hlast4', last, getD_append_left _ _ _ (by simp; omega)]
    simp
  have hw : (rlcGo (H := Model env)
      ({ s := R.s ++ List.map (fun i => (env.P (γ :: ρ) 3).getD i zero) (List.range 1), d := R.d, ok := true } : St F)
      K K γ 0 ClaimBatchC.one ClaimBatchC.zero : F) = rlc γ tvs := by
    rw [rlcGo_model _ _ _ _ _ _ _ (UInt64.le_iff_toNat_le.2 (by simp)) (by omega)]
    simp only [zero_def, one_def, UInt64.toNat_zero, Nat.sub_zero, LawfulCommRing.zero_add, LawfulCommRing.one_mul]
    congr 1
    refine List.ext_getElem (by simp [htvs]) (fun i h1 h2' => ?_)
    simp only [List.length_map, List.length_range'] at h1
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    have hRi : R.s.getD (K.toNat + i) zero = tvs[i] := by
      rw [hmid4, List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by omega), hvs, show K.toNat + i - K.toNat = i by omega,
        List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      rfl
    rw [getD_append_left _ _ _ (by omega), hRi]
  rw [he, hc5]
  simp only [add_def, mul_def, hw, hok4, Bool.true_and, isZeroB_iff]
  refine ⟨?_, ⟨[γ, rlc γ vs] ++ mid4 ++ [eOf env γ ρ], by rw [hmid4]; simp [eOf]⟩⟩
  generalize scRunC (Qof env γ) 2 [] (rlc γ vs) ρ = cf
  generalize rlc γ tvs = W
  generalize eOf env γ ρ = e
  constructor
  · intro h
    have h' := congrArg (fun x => add x (mul e W)) h
    simp only [add_assoc, add_self_char2 h2, add_zero, LawfulCommRing.zero_add] at h'
    rw [h', mul_comm]
  · intro h
    rw [h, mul_comm, add_self_char2 h2]

/-! ## The Spine claim batch, and soundness -/

section sound

variable [DecidableEq F]

omit [DecidableEq F] in
theorem claimsOf_values (env : Env F) (K : UInt64) (vs : List F) (hvs : vs.length = K.toNat) :
    ((claimsOf env K vs).map (decode env.w).linClaim).map (fun c => c.2) = vs := by
  have hl : (claimPoints env.wenv K.toNat).length = vs.length := by simp [claimPoints, hvs]
  simp only [claimsOf, List.map_map, Function.comp_def, ClaimBatchSpec.Shape.linClaim]
  exact List.map_snd_zip (Nat.le_of_eq hl.symm)

/-- **The compiled receiver is the Spine claim batch.** Its verdict is
`Dsig.Spine.ClaimBatch.batchAccepts` of the claims' linear claims on the decoded layout at
`(γ, ρ)`, against the full-form strategy the compressed messages stand for (`stratOf`) and the
reduced value the prover sends (`eOf`). Hypotheses as `receive_model`'s. -/
theorem receive_accepts (h2 : Char2 F) (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : countOk K = true) (vs : List F) (hvs : vs.length = K.toNat) (γ : F) (ρ : List F)
    (hρ : ρ.length = (env.w 2).toNat) (hch : env.ch = γ :: ρ) (hpts : env.pts.length = K.toNat * (env.w 1).toNat) :
    (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K false).ok
      = batchAccepts ((claimsOf env K vs).map (decode env.w).linClaim) (stratOf env vs) (eOf env) γ ρ := by
  have h := (receive_model h2 env hok K hK vs hvs γ ρ hρ hch hpts).1
  unfold batchAccepts
  rw [claimsOf_values env K vs hvs]
  have hrun := scRun_stratC (fun p k => env.P (γ :: p) k) 2 2 (by omega) (rlc γ vs) ρ [] (rlc γ vs) rfl
  have hs : (stratOf env vs γ) = (fun pref => (⟨scStratC (fun p k => env.P (γ :: p) k) 2 2 (rlc γ vs) pref 2⟩ : UniPoly F)) := rfl
  rw [hs, hrun]
  simp only
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact h

theorem mem_coinPairs_snd {A B : Type} (S₁ : List A) (S₂ : List B) (p : A × B) (h : p ∈ coinPairs S₁ S₂) : p.2 ∈ S₂ := by
  simp only [coinPairs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, b, hb, rfl⟩ := h
  exact hb

/-- **Soundness of the definition that runs.** `ClaimBatchSpec.shape_claim_batch_sound` with its
acceptance replaced by "`ClaimBatchC.receive` accepts": on the words `env.w`, for `K` claims at
the points `env.pts` with the values `vs`, if one of them is false of the logical table
`(decode env.w).logical W`, then among the challenge pairs `(γ, ρ ∈ S^nc)` the ones on which the
compiled receiver, run against the prover strategy `env.P` with the challenges `γ :: ρ`,
accepts and the reduced claim `W~(ρ) = e` is nevertheless true are at most
`((K - 1) |S| + |S| · 2 nc) · |S|^nc / |S|`. Hypotheses: `Char2 F` (true of `GF(2^320)`);
`hok`, `hK`, the receiver's own first check; `hvs`, `hpts`, the input layout of
`claim_batch_lean::receive`; `hS`, the challenges' set has no repeats; `hfalse`, the claim that is
false. Nothing else: the prover strategy `env.P` is arbitrary, and the honest round polynomials
the count goes through are defined and proved in `Dsig.Spine.HonestRounds`. -/
theorem receive_sound (h2 : Char2 F) (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : countOk K = true) (vs : List F) (hvs : vs.length = K.toNat)
    (hpts : env.pts.length = K.toNat * (env.w 1).toNat) (S : List F) (hS : S.Nodup) (W : List Bool → F)
    (hfalse : ∃ c ∈ claimsOf env K vs, ¬ c.Holds ((decode env.w).logical W)) :
    ((coinPairs S (tuples S (env.w 2).toNat)).filter (fun p =>
        (receive (H := Model (envAt env p.1 p.2)) (T := St F) ⟨vs, 0, true⟩ K false).ok
          && decide (mle p.2 W = eOf env p.1 p.2))).length * S.length
      ≤ ((K.toNat - 1) * S.length + S.length * ((env.w 2).toNat * 2)) * S.length ^ (env.w 2).toNat := by
  have hokW : wordsOk (WiringCSound.Model env.wenv) = true := by rw [← wordsOk_model]; exact hok
  have hL := facts_wf (wordsOk_facts hokW)
  have hfil : (coinPairs S (tuples S (env.w 2).toNat)).filter (fun p =>
        (receive (H := Model (envAt env p.1 p.2)) (T := St F) ⟨vs, 0, true⟩ K false).ok
          && decide (mle p.2 W = eOf env p.1 p.2))
      = (coinPairs S (tuples S (env.w 2).toNat)).filter (fun p =>
        batchAccepts ((claimsOf env K vs).map (decode env.w).linClaim) (stratOf env vs) (eOf env) p.1 p.2
          && decide (mle p.2 W = eOf env p.1 p.2)) := by
    refine List.filter_congr (fun p hp => ?_)
    have hρ := mem_tuples_length S _ p.2 (mem_coinPairs_snd _ _ p hp)
    have hok' : wordsOk (Model (envAt env p.1 p.2)) = true := by
      rw [wordsOk_w (env₁ := envAt env p.1 p.2) (env₂ := env) rfl]; exact hok
    rw [receive_accepts h2 (envAt env p.1 p.2) hok' K hK vs hvs p.1 p.2 hρ rfl hpts]
    have hc : claimsOf (envAt env p.1 p.2) K vs = claimsOf env K vs := by
      unfold claimsOf envAt
      rw [claimPoints_at env hok K hK hpts]
    rw [hc]
    rfl
  rw [hfil]
  have hlen : (claimsOf env K vs).length = K.toNat := by simp [claimsOf, claimPoints, hvs]
  have h := shape_claim_batch_sound (decode env.w) hL S hS W (claimsOf env K vs)
    (fun c hc => by
      simp only [claimsOf] at hc
      exact claimPoints_length (env := env.wenv) K.toNat c.1 (List.of_mem_zip hc).1)
    hfalse (stratOf env vs) (eOf env)
  rw [hlen] at h
  exact h

end sound

#assert_std_axioms receive_model_out receive_model receive_model_deferred receive_accepts receive_sound

end Dsig.Verifier.ClaimBatchCRun
