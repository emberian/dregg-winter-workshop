-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCReceivers
import Dsig.Verifier.ClaimBatchCRun

/-! # The claim batch's count in the flat sequence's terms

The batched ending of `FlatC.verify` hands every collected claim to the claim batch and its one reduced
claim to the opening. `BatchLaid` says what the caller's layout is: the runs do not read the claim batch's
challenges, and the claim batch has the words `cw`, a strategy that depends on the runs' challenges, and
its own challenges `γ, ρ`. `batch_counted` is `ClaimBatchCRun.receive_sound`'s bound for the sequence: when
every run accepts and some collected claim is false of the logical table, the claim batch accepts with a
reduced claim that is true of the committed table on at most `(K - 1) + 2 nc` in `|S|` of its challenges, `K`
a bound on the number of claims.

`receivers_batched_sound` joins it to the four receivers (`FlatCReceivers.Laid`): for a circuit and public
words with no witness, the compiled sequence with the claim batch and the opening of its reduced claim
accept together on at most `l (X + K - 1 + 2 nc) / |S| + No / D` of the pairs of challenges and coins. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.FlatFS (Sh)
open Dsig.Verifier.ClaimBatchCRun (eOf envAt claimsOf)
open Dsig.Verifier.ClaimBatchCSound (decode claimPoints vecN)
open Dsig.Spine (coinPairs lsbBits)
open Dsig.Compiler.SlabCircuit (SlabCircuit)

set_option autoImplicit false

theorem tuples_succ_eq {α : Type} (S : List α) (n : Nat) :
    tuples S (1 + n) = (coinPairs S (tuples S n)).map fun p => p.1 :: p.2 := by
  rw [Nat.add_comm]
  show (S.flatMap fun r => (tuples S n).map fun rs => r :: rs) = _
  simp only [coinPairs, List.map_flatMap, List.map_map]
  rfl

variable {F : Type} [LawfulField F]

/-- A table on bit strings as a table on indices of `k` bits, the low bit first. -/
def tabOf (k : Nat) (W : List Bool → F) : Nat → F := fun y => W (lsbBits k y)

/-- A count or words that the claim batch does not take fail it. -/
theorem claimBatch_refuses (env : ClaimBatchCDyn.Env F) (K : UInt64) (s : List F)
    (hok : ¬ (ClaimBatchC.wordsOk (ClaimBatchCDyn.Model env) && ClaimBatchC.countOk K) = true) :
    (ClaimBatchC.receive (H := ClaimBatchCDyn.Model env) (⟨s, 0, true⟩ : ClaimBatchCDyn.St F) K false).ok = false := by
  unfold ClaimBatchC.receive
  have hb : (!(ClaimBatchC.wordsOk (ClaimBatchCDyn.Model env) && ClaimBatchC.countOk K)) = true := by
    rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 hok
  simp only [hb, ↓reduceIte, ClaimBatchCDyn.assertZero_def, ClaimBatchCDyn.one_def, Bool.true_and]
  cases h : ClaimBatchCDyn.isZeroB (one : F)
  · rfl
  · exact absurd ((ClaimBatchCDyn.isZeroB_iff _).1 h) fun e => LawfulIntegralDomain.zero_ne_one e.symm

omit [LawfulField F] in
theorem flat_length (cs : List (List F × F)) (n : Nat) (hl : ∀ c, c ∈ cs → c.1.length = n) :
    (cs.flatMap (·.1)).length = cs.length * n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, hl c List.mem_cons_self, ih fun d hd => hl d (List.mem_cons_of_mem _ hd),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The points of claims of `n` coordinates each, laid end to end, are read back in order. -/
theorem claimsOf_flat (env : ClaimBatchCDyn.Env F) (cs : List (List F × F)) (hn : (env.w 1).toNat ≤ 63)
    (hK : cs.length < 2 ^ 24) (hp : env.pts = cs.flatMap (·.1)) (hl : ∀ c, c ∈ cs → c.1.length = (env.w 1).toNat) :
    claimsOf env (UInt64.ofNat cs.length) (cs.map (·.2)) = cs := by
  have hKn : (UInt64.ofNat cs.length).toNat = cs.length := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  -- entry `u` of claim `j` in the flat list
  have hflat : ∀ (l : List (List F × F)), (∀ c, c ∈ l → c.1.length = (env.w 1).toNat) → ∀ (j u : Nat) (hj : j < l.length),
      u < (env.w 1).toNat → ∀ ch, (l.flatMap (·.1) ++ ch).getD (j * (env.w 1).toNat + u) zero = (l[j]).1.getD u zero := by
    intro l
    induction l with
    | nil => intro _ j u hj; exact absurd hj (Nat.not_lt_zero _)
    | cons c l ih =>
      intro hcl j u hj hu ch
      have hc := hcl c List.mem_cons_self
      cases j with
      | zero =>
        simp only [List.flatMap_cons, List.append_assoc, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      | succ j =>
        have := ih (fun d hd => hcl d (List.mem_cons_of_mem _ hd)) j u (Nat.lt_of_succ_lt_succ hj) hu ch
        simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
        rw [← this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hc, Nat.succ_mul]; omega), hc,
          show (j + 1) * (env.w 1).toNat + u - (env.w 1).toNat = j * (env.w 1).toNat + u by rw [Nat.succ_mul]; omega,
          ← List.getD_eq_getElem?_getD]
  unfold claimsOf
  rw [hKn]
  refine List.ext_getElem (by simp [claimPoints]) fun j h1 h2 => ?_
  have hj : j < cs.length := h2
  rw [List.getElem_zip]
  refine Prod.ext ?_ (by simp)
  simp only [claimPoints, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
  have hm := Nat.mul_le_mul (show j + 1 ≤ 2 ^ 24 by omega) hn
  rw [Nat.succ_mul] at hm
  have hjn : (UInt64.ofNat j * env.wenv.w 1).toNat = j * (env.w 1).toNat := by
    show (UInt64.ofNat j * env.w 1).toNat = _
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' (by show j < 2 ^ 64; omega), Nat.mod_eq_of_lt (by omega)]
  refine List.ext_getElem (by simp [ClaimBatchCSound.vecN_length]; exact (hl _ (List.getElem_mem hj)).symm) fun u h3 h4 => ?_
  have hu : u < (env.w 1).toNat := by rw [hl _ (List.getElem_mem hj)] at h4; exact h4
  simp only [vecN, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
  rw [UInt64.toNat_add, hjn, UInt64.toNat_ofNat_of_lt' (by show u < 2 ^ 64; omega), Nat.mod_eq_of_lt (by omega)]
  show (env.pts ++ env.ch).getD _ zero = _
  rw [hp, hflat cs hl j u hj hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
  rfl

variable [DecidableEq F]

/-- **The claim batch, as the caller lays it out**: after `a` challenges, on the words `cw`, with a strategy
`P` that depends on the runs' challenges, a zero test `z`, and its own challenges `x`. -/
structure BatchLaid (G : Game F) (a : Nat) (cw : UInt64 → UInt64) (z : F → Bool) (hz : ∀ v, z v = true → v = zero)
    (P : List F → List F → Nat → List F) : Prop where
  /-- What the runs do depends on no challenge of the claim batch. -/
  runs : ∀ p x, p.length = a → runs (G.E (p ++ x)) = runs (G.E p)
  words : ∀ p x, p.length = a → (G.E (p ++ x)).cbw = cw
  env : ∀ p x pts, p.length = a → x.length = 1 + (cw 2).toNat → (G.E (p ++ x)).cbEnv pts = ⟨cw, z, hz, pts, P p, x⟩

/-- **The claim batch is counted**, for the logical table and the committed table `W` of its layout, with
its receiver's bound (`ClaimBatchCRun.receive_sound`): `(K - 1) + 2 nc`, `K` a bound on the number of claims
that the runs hand on. -/
theorem batch_counted (h2 : Char2 F) (G : Game F) (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true)
    (hend : (G.E []).w 0 = 1) {a : Nat} {cw : UInt64 → UInt64} {z : F → Bool} {hz : ∀ v, z v = true → v = zero}
    {P : List F → List F → Nat → List F} (h : BatchLaid G a cw z hz P) (S : List F) (hS : S.Nodup) (W : List Bool → F)
    (K : Nat) (hK64 : K < 2 ^ 64) (hK : ∀ p, p ∈ tuples S a → ((runs (G.E p)).flatMap (·.claims)).length ≤ K) :
    BatchCounted G (tabOf (cw 1).toNat ((decode cw).logical W)) (tabOf (cw 2).toNat W) S a (1 + (cw 2).toNat)
      ((K - 1) + 2 * (cw 2).toNat) := by
  refine ⟨fun p x hp => by rw [h.runs p x hp], fun p hp hall hmid => ?_⟩
  have hpl := tuples_length S _ p hp
  generalize hcs : (runs (G.E p)).flatMap (·.claims) = cs
  have hKp : cs.length ≤ K := hcs ▸ hK p hp
  -- some collected claim is false of the logical table
  have hfalse : ∃ c, c ∈ cs ∧ ¬ Twist.mle (tabOf (cw 1).toNat ((decode cw).logical W)) c.1 = c.2 := by
    unfold midAccTrue at hmid
    rw [hall, Bool.true_and, hcs] at hmid
    unfold holdsAll at hmid
    obtain ⟨c, hc, hne⟩ := List.all_eq_false.1 hmid
    exact ⟨c, hc, fun he => hne (decide_eq_true he)⟩
  let env : ClaimBatchCDyn.Env F := ⟨cw, z, hz, cs.flatMap (·.1), P p, []⟩
  let vs : List F := cs.map (·.2)
  let KU : UInt64 := UInt64.ofNat cs.length
  -- the sequence's verdict on the claim batch's challenges
  have hacc : ∀ x, x.length = 1 + (cw 2).toNat → redAccTrue G (tabOf (cw 2).toNat W) (p ++ x) = true →
      (∀ c, c ∈ cs → c.1.length = (cw 1).toNat) ∧
      (ClaimBatchC.receive (H := ClaimBatchCDyn.Model { env with ch := x }) (⟨vs, 0, true⟩ : ClaimBatchCDyn.St F) KU false).ok
        = true ∧
      Twist.mle (tabOf (cw 2).toNat W) (reducedOf { env with ch := x }
          (ClaimBatchC.receive (H := ClaimBatchCDyn.Model { env with ch := x }) (⟨vs, 0, true⟩ : ClaimBatchCDyn.St F) KU false)).1 =
        (reducedOf { env with ch := x }
          (ClaimBatchC.receive (H := ClaimBatchCDyn.Model { env with ch := x }) (⟨vs, 0, true⟩ : ClaimBatchCDyn.St F) KU false)).2 := by
    intro x hx ha
    obtain ⟨-, -, -, hb⟩ := verify_spec (G.E (p ++ x)) (hok _)
    obtain ⟨hokv, hred⟩ := hb (by rw [G.hw]; exact hend)
    unfold redAccTrue at ha
    rw [Bool.and_eq_true, hokv] at ha
    obtain ⟨ha1, ha2⟩ := ha
    simp only [Bool.and_eq_true, h.runs p x hpl, hcs] at ha1 hred
    obtain ⟨⟨-, hpk⟩, hbo⟩ := ha1
    rw [(hred hpk).2, h.env p x _ hpl hx] at ha2
    have hst : (batchRun (G.E (p ++ x)) cs).st =
        ClaimBatchC.receive (H := ClaimBatchCDyn.Model { env with ch := x }) (⟨vs, 0, true⟩ : ClaimBatchCDyn.St F) KU false := by
      unfold batchRun
      rw [FlatFS.claimBatch_st, h.env p x _ hpl hx]
    rw [hst] at hbo ha2
    refine ⟨fun c hc => ?_, hbo, of_decide_eq_true ha2⟩
    have := List.all_eq_true.1 hpk c hc
    rw [h.words p x hpl] at this
    exact eq_of_beq this
  -- a statement the receiver does not take, or points of another length, accept nothing
  by_cases hgood : (∀ c, c ∈ cs → c.1.length = (cw 1).toNat) ∧
      (ClaimBatchC.wordsOk (ClaimBatchCDyn.Model env) && ClaimBatchC.countOk KU) = true
  case neg =>
    have hnil : ((tuples S (1 + (cw 2).toNat)).filter fun x => redAccTrue G (tabOf (cw 2).toNat W) (p ++ x)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx ha => hgood ?_
      obtain ⟨h1, h3, -⟩ := hacc x (tuples_length S _ x hx) ha
      refine ⟨h1, Classical.byContradiction fun hno => ?_⟩
      have hw : ClaimBatchC.wordsOk (ClaimBatchCDyn.Model { env with ch := x }) =
          ClaimBatchC.wordsOk (ClaimBatchCDyn.Model env) := ClaimBatchCRun.wordsOk_w rfl
      rw [claimBatch_refuses _ KU vs (by rw [hw]; exact hno)] at h3
      cases h3
    rw [hnil]; simp
  obtain ⟨hlen, hwc⟩ := hgood
  rw [Bool.and_eq_true] at hwc
  have hKn : KU.toNat = cs.length := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  obtain ⟨hK24, hn, -, -, -⟩ := ClaimBatchCRun.K_mul_n env hwc.1 KU hwc.2
  rw [hKn] at hK24
  have hclaims : claimsOf env KU vs = cs := claimsOf_flat env cs hn hK24 rfl hlen
  have hvs : vs.length = KU.toNat := by rw [hKn]; simp [vs]
  have hpts : env.pts.length = KU.toNat * (env.w 1).toNat := by
    rw [hKn]
    exact flat_length cs _ hlen
  have hf2 : ∃ c ∈ claimsOf env KU vs, ¬ Dsig.Spine.Claim.Holds ((decode env.w).logical W) c := by
    obtain ⟨c, hc, hne⟩ := hfalse
    refine ⟨c, hclaims ▸ hc, fun hh => hne ?_⟩
    unfold Dsig.Spine.Claim.Holds at hh
    rw [Dsig.Spine.ClaimBatch.mle_eq_twist, hlen c hc] at hh
    exact hh
  have hcount := ClaimBatchCRun.receive_sound h2 env hwc.1 KU hwc.2 vs hvs hpts S hS W hf2
  -- the sequence's count is over the same pairs
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_trans hcount ?_)
  · rw [tuples_succ_eq, List.filter_map, List.length_map]
    refine length_filter_mono _ _ _ fun q hq ha => ?_
    have hρ : q.2.length = (cw 2).toNat := by
      have := ClaimBatchCRun.mem_coinPairs_snd S (tuples S (cw 2).toNat) q hq
      exact tuples_length S _ _ this
    obtain ⟨-, h3, h4⟩ := hacc (q.1 :: q.2) (by rw [List.length_cons, hρ, Nat.add_comm]) ha
    have hw' : ClaimBatchC.wordsOk (ClaimBatchCDyn.Model (envAt env q.1 q.2)) = true := by
      rw [ClaimBatchCRun.wordsOk_w (env₁ := envAt env q.1 q.2) (env₂ := env) rfl]; exact hwc.1
    obtain ⟨⟨-, mid, hs⟩, hd⟩ := ClaimBatchCRun.receive_model_out h2 (envAt env q.1 q.2) hw' KU hwc.2 vs hvs q.1 q.2 hρ rfl hpts
    have he : ({ env with ch := q.1 :: q.2 } : ClaimBatchCDyn.Env F) = envAt env q.1 q.2 := rfl
    rw [he] at h3 h4
    simp only [reducedOf] at h4
    rw [hd, hs] at h4
    have hdr : (drawnOf (envAt env q.1 q.2).ch (1 + q.2.length)).drop 1 = q.2 := by
      rw [show (envAt env q.1 q.2).ch = q.1 :: q.2 from rfl, drawnOf_full _ _ (by rw [List.length_cons, Nat.add_comm])]
      rfl
    rw [hdr] at h4
    rw [Bool.and_eq_true]
    refine ⟨h3, decide_eq_true ?_⟩
    rw [Dsig.Spine.ClaimBatch.mle_eq_twist, hρ]
    refine h4.trans ?_
    simp only [List.getD_eq_getElem?_getD]
    simp
    rfl
  · rw [hKn, Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc (_ + _)]
    refine Nat.mul_le_mul_right _ ?_
    show (cs.length - 1) * S.length + S.length * ((cw 2).toNat * 2) ≤ _
    rw [Nat.add_mul, Nat.mul_comm S.length, Nat.mul_comm (cw 2).toNat]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

/-! ## Then the opening of the reduced claim -/

variable {CF : Dsig.BinField.ChallengeField} [DecidableEq CF.E]

/-- **What the compiled sequence with the claim batch, and the opening of its reduced claim, accept.** As
`receivers_sound`, for the batched ending (`hend`): every run is a run of one of the four receivers on the
first `N` challenges, the claim batch is laid out on the words `cw` (`hbatch`) and takes at most `K` claims
(`hK`). The committed word's member tables are `W m`; the logical table that the layout reads from one of
them holds the bits `t m` (`hbits`). If the runs' relations on the bits of one member give a witness
(`hplan`) and there is none, then the sequence and the opening `openAcc` of the reduced claim both accept on
at most `l (X + K - 1 + 2 nc) / |S| + No / D` of the pairs of challenges and opening coins. -/
theorem receivers_batched_sound (pins : Dsig.Compiler.ArxPinned.Pinned CF) (G : Game CF.E)
    (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true) (hend : (G.E []).w 0 = 1) (S : List CF.E) (hS : S.Nodup)
    (N X : Nat) (a n b : Nat → Nat) (hN : ∀ j, j < G.nRuns → a j + n j + b j = N)
    (laid : ∀ j, j < G.nRuns → Laid pins G (a j) (n j) j) (hX : ∀ j hj, (laid j hj).err ≤ X)
    {cw : UInt64 → UInt64} {z : CF.E → Bool} {hz : ∀ v, z v = true → v = zero}
    {P : List CF.E → List CF.E → Nat → List CF.E} (hbatch : BatchLaid G N cw z hz P)
    (K : Nat) (hK64 : K < 2 ^ 64) (hK : ∀ p, p ∈ tuples S N → ((runs (G.E p)).flatMap (·.claims)).length ≤ K)
    {M Ω : Type} (members : List M) (W : M → List Bool → CF.E) (t : M → Nat → Bool)
    (hbits : ∀ m, m ∈ members → tabOf (cw 1).toNat ((decode cw).logical (W m)) = bitsTab (t m))
    (circuit : SlabCircuit) (pub : List (BitVec 64))
    (hplan : ∀ m, m ∈ members → (∀ j hj, (laid j hj).Rel (t m)) → ∃ w, circuit.Sat pub w)
    (Ωs : List Ω) (openAcc : List CF.E × CF.E → Ω → Bool) (No D : Nat)
    (hopen : ∀ r : List CF.E × CF.E, (∀ m, m ∈ members → ¬ Twist.mle (tabOf (cw 2).toNat (W m)) r.1 = r.2) →
      (Ωs.filter (openAcc r)).length * D ≤ No * Ωs.length)
    (hunsat : ¬ ∃ w, circuit.Sat pub w) :
    ((coinPairs (tuples S (N + (1 + (cw 2).toNat))) Ωs).filter fun p =>
        (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).ok &&
          match (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).reduced with
          | some r => openAcc r p.2
          | none => false).length * (D * S.length)
      ≤ (members.length * (X + ((K - 1) + 2 * (cw 2).toNat)) * D + No * S.length) *
          (S.length ^ (N + (1 + (cw 2).toNat)) * Ωs.length) := by
  refine open_count (tuples S (N + (1 + (cw 2).toNat))) S.length _ (Dsig.Spine.length_tuples_eq S _) members
    (fun m c => redAccTrue G (tabOf (cw 2).toNat (W m)) c) _ (fun m hm => ?_) Ωs _ No D (fun c _ hbad => ?_)
  · have hex : ∃ j hj, ¬ (laid j hj).Rel (t m) := Classical.byContradiction fun hno =>
      hunsat (hplan m hm fun j hj => Classical.byContradiction fun hr => hno ⟨j, hj, hr⟩)
    obtain ⟨j, hj, hr⟩ := hex
    have hrun := ((laid j hj).counted hj (t m) S hS hr).mono (hX j hj)
    have hb := batch_counted CF.char2 G hok hend hbatch S hS (W m) K hK64 hK
    rw [hbits m hm, ← hN j hj] at hb
    have h := flat_batched_count G hok hend _ _ S j (a j) (n j) (b j) _ X _ hj hrun hb
    rwa [hN j hj] at h
  · cases hv : (FlatC.verify (T := MTk (G.E c)) FlatSt.init).ok with
    | false =>
      simp only [hv, Bool.false_and]
      rw [filter_false_length]; simp
    | true =>
      cases hrd : (FlatC.verify (T := MTk (G.E c)) FlatSt.init).reduced with
      | none =>
        simp only [hv, hrd, Bool.and_false]
        rw [filter_false_length]; simp
      | some r =>
        simp only [hv, hrd, Bool.true_and]
        refine hopen r fun m hm he => ?_
        have := hbad m hm
        unfold redAccTrue at this
        rw [hv, hrd, Bool.true_and] at this
        exact (of_decide_eq_false this) he

#assert_std_axioms tuples_succ_eq claimsOf_flat batch_counted receivers_batched_sound

end Dsig.Verifier.FlatCSound
