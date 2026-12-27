import Dsig.Verifier.BinPcsCWcVerify
import Dsig.Spine.UniformZkCoins
import Dsig.Spine.OpeningFs
import Dsig.Spine.PermutationWorlds

/-!
# Counting executions of the ZKU1 byte verifier

A strategy outputs bytes, and the verifier replays them under the same
permutation. The projection to the interactive experiment must account
for multiplicity. An injection of successful worlds into *distinct*
transcripts would be too strong, while membership alone says nothing
about the distribution. We charge the largest fiber relative to uniform.

All permutations contributing a given transcript use a common comparison
relation for authenticated reads. Thus a separate interactive bound for
each fixed permutation cannot be mistaken for a bound on the diagonal.
-/

namespace Dsig.Spine.UniformZkByteCount

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir
open Dsig.Spine.UniformZkByteVerify Dsig.Spine.UniformZkCoins
open Dsig.Spine.UniformZkVerifySound (UniformPlanSpec QueryRelation Zku1StmtCoin Zku1OpenCoin
  verifyWithQuery zku1CoinSpace zku1SoundnessBound unsat_with_reweight)
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabPiopSound (SlabPlan)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row Destination)

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option exponentiation.threshold 2048

/-- The smallest integer upper bound on the ratio of a fiber's size to
its size under uniform sampling. Count the input list with repetitions.
This gives a deterministic statistic even for a biased projection. -/
def concentration {X Y : Type} (worlds : List X) (coins : List Y) (rel : Y → X → Bool) : Nat :=
  (coins.map fun y =>
    ((worlds.filter (rel y)).length * coins.length + worlds.length - 1) / worlds.length).foldr Nat.max 0

theorem concentration_le {X Y : Type} (worlds : List X) (hw : 0 < worlds.length)
    (coins : List Y) (rel : Y → X → Bool) (K : Nat) :
    concentration worlds coins rel ≤ K ↔
      ∀ y ∈ coins, (worlds.filter (rel y)).length * coins.length ≤ K * worlds.length := by
  have ceil (n : Nat) : (n + worlds.length - 1) / worlds.length ≤ K ↔ n ≤ K * worlds.length := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw, Nat.succ_mul]
    omega
  have gen (ys : List Y) :
      (ys.map fun y =>
        ((worlds.filter (rel y)).length * coins.length + worlds.length - 1) / worlds.length).foldr Nat.max 0 ≤ K ↔
        ∀ y ∈ ys, (worlds.filter (rel y)).length * coins.length ≤ K * worlds.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.foldr_cons, Nat.max_le, List.forall_mem_cons, ceil, ih]
  exact gen coins

/-- Two distinct worlds hitting a single coin cost a factor two.
Giving the missing bit both completions restores the uniform count.
A point-mass model for an unused tail coordinate fails this check. -/
theorem completion_example :
    concentration [false, true] [false, true] (fun y _ => y == false) = 2 ∧
    concentration (coinPairs [false, true] [false, true]) [false, true]
      (fun y p => y == p.2) = 1 := by decide

/-- Transfer a count by summing the sizes of fibers over the accepting
coins. Repeated occurrences in either finite space are retained. -/
theorem count_transfer {X Y : Type} (worlds : List X) (coins : List Y)
    (real : X → Bool) (ideal : Y → Bool) (rel : Y → X → Bool) (K : Nat)
    (support : ∀ x ∈ worlds, real x = true → ∃ y ∈ coins, ideal y = true ∧ rel y x = true)
    (cap : ∀ y ∈ coins, (worlds.filter (rel y)).length * coins.length ≤ K * worlds.length) :
    (worlds.filter real).length * coins.length ≤
      (coins.filter ideal).length * (K * worlds.length) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Twist.length_filter_mono _ _ _ ?_))
    (length_filter_any_mul_le worlds (coins.filter ideal) rel _ _
      (fun y hy => cap y (List.mem_filter.mp hy).1))
  intro x hx acc
  obtain ⟨y, hy, ok, hxy⟩ := support x hx acc
  exact List.any_eq_true.mpr ⟨y, List.mem_filter.mpr ⟨hy, ok⟩, hxy⟩

theorem share_transfer {X Y : Type} (worlds : List X) (coins : List Y)
    (hw : 0 < worlds.length) (hc : 0 < coins.length)
    (real : X → Bool) (ideal : Y → Bool) (rel : Y → X → Bool) (K : Nat) (ε : Frac)
    (support : ∀ x ∈ worlds, real x = true → ∃ y ∈ coins, ideal y = true ∧ rel y x = true)
    (cap : ∀ y ∈ coins, (worlds.filter (rel y)).length * coins.length ≤ K * worlds.length)
    (bound : Frac.ofDiv (coins.filter ideal).length coins.length ≤ ε) :
    Frac.ofDiv (worlds.filter real).length worlds.length ≤ (K : Frac) * ε := by
  have h := count_transfer worlds coins real ideal rel K support cap
  rw [Frac.ofDiv, dite_eq_left hc, Frac.le_def] at bound
  rw [Frac.ofDiv, dite_eq_left hw, Frac.le_def]
  change (coins.filter ideal).length * ε.den ≤ ε.num * coins.length at bound
  change (worlds.filter real).length * (1 * ε.den) ≤ K * ε.num * worlds.length
  rw [Nat.one_mul]
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ = (worlds.filter real).length * coins.length * ε.den := by ac_rfl
    _ ≤ (coins.filter ideal).length * (K * worlds.length) * ε.den := Nat.mul_le_mul_right _ h
    _ = (coins.filter ideal).length * ε.den * (K * worlds.length) := by ac_rfl
    _ ≤ ε.num * coins.length * (K * worlds.length) := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

/-- The distribution on executions is unchanged when every execution
is repeated with all completions of a nonempty padding space. -/
theorem padded_transfer {X Y Z : Type} (worlds : List X) (coins : List Y) (pads : List Z)
    (hw : 0 < worlds.length) (hc : 0 < coins.length) (hp : 0 < pads.length)
    (real : X → Bool) (ideal : Y → Bool) (rel : Y → X × Z → Bool) (K : Nat) (ε : Frac)
    (support : ∀ x ∈ worlds, real x = true → ∀ z ∈ pads, ∃ y ∈ coins, ideal y = true ∧ rel y (x,z) = true)
    (cap : ∀ y ∈ coins, ((coinPairs worlds pads).filter (rel y)).length * coins.length ≤
      K * (coinPairs worlds pads).length)
    (bound : Frac.ofDiv (coins.filter ideal).length coins.length ≤ ε) :
    Frac.ofDiv (worlds.filter real).length worlds.length ≤ (K : Frac) * ε := by
  have count := OpeningFs.count_prod worlds pads real (fun _ => true)
  simp only [Bool.and_true] at count
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at count
  have pos : 0 < (coinPairs worlds pads).length := by
    rw [length_coinPairs]
    exact Nat.mul_pos hw hp
  have h := share_transfer (coinPairs worlds pads) coins pos hc (fun p => real p.1)
    ideal rel K ε (by
      intro x hx h
      obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha'
      exact support a ha h z hz) cap bound
  rw [Frac.ofDiv, dite_eq_left pos, Frac.le_def] at h
  rw [Frac.ofDiv, dite_eq_left hw, Frac.le_def]
  dsimp only at h ⊢
  rw [count, length_coinPairs, Nat.mul_right_comm _ pads.length, ← Nat.mul_assoc _ worlds.length] at h
  exact Nat.le_of_mul_le_mul_right h hp

abbrev World := List KeccakState
abbrev Joint := Zku1StmtCoin × Zku1OpenCoin

/-- Actual executable decision on the bytes produced after forward and
inverse queries, with the permutation also used for the verifier calls. -/
def runBytes (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (p pinv : KeccakState → KeccakState) :=
  @verifyUniformSlabZkWith (Permutation.of p) c pubIo ByteArray.empty none dest (A.run p pinv).1

theorem runBytes_keccak (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (pinv : KeccakState → KeccakState) :
    (runBytes c pubIo dest A keccakP12 pinv).isOk =
      verifyUniformSlabZkBytes c pubIo dest (A.run keccakP12 pinv).1 := by
  unfold runBytes
  rw [← Dsig.Emit.Duplex.keccak_eq_of]
  rfl

def joint [Permutation] (v : Zku1Verified) : Joint :=
  (v.replay.coin, openingCoin v.plan.row v.wire.opening.pcs v.tPcs)

def runAt (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (σ : World) :=
  runBytes c pubIo dest A (ofOrdering σ) (ofOrderingInv σ)

/-- The population used to measure coin concentration includes all
executions that reach the PCS, even when the PCS subsequently rejects. -/
def beforeAt (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (σ : World) :=
  @prepareUniformSlabZk (Permutation.of (ofOrdering σ)) c pubIo ByteArray.empty none dest
    (A.run (ofOrdering σ) (ofOrderingInv σ)).1

theorem before_of_run {c : SlabCircuit} {pubIo : Array UInt64} {dest : Destination}
    {A : Strategy ByteArray} {σ : World} {v : Zku1Verified}
    (h : runAt c pubIo dest A σ = .ok v) : beforeAt c pubIo dest A σ = .ok v := by
  unfold runAt runBytes at h
  unfold beforeAt
  exact ((@verified_iff_prepared (Permutation.of (ofOrdering σ)) c pubIo ByteArray.empty
    none dest _ v).mp h).1

open Classical in
/-- Pool the authenticated reads for a statement coin under the permutations
that reach it. The comparison theorem needs one affine-fold bound for this
union. A bound on each member separately would not suffice. -/
noncomputable def reads (worlds : List World) (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (cs : Zku1StmtCoin) : QueryRelation :=
  fun η α rs fin qs => decide (∃ σ ∈ worlds, ∃ v,
    beforeAt c pubIo dest A σ = .ok v ∧ v.replay.coin = cs ∧
    @baseFoldOf (Permutation.of (ofOrdering σ)) (.turboShake v.plan.row.target.digestBytes)
      v.plan.row v.wire.opening.root v.wire.opening.pcs η α rs fin qs = true)

def compareAt (F : StatementFamily) (bank : Nat → E) (u : UniformPlanSpec)
    (query : Zku1StmtCoin → QueryRelation) : Joint → Bool :=
  verifyWithQuery u query F.claims F.proof F.andP (fun _ _ => ⟨[]⟩) (fun _ _ => ⟨[]⟩)
    (fun γ => unmask bank (F.publicDiff γ)) (fun τ ρ => unmask bank (F.gate τ ρ))
    (fun _ _ => zero) (fun _ _ => zero) (fun cs => bankClaim (F.wc cs))
    (fun cs => bankWeight (F.claims cs) (F.wc cs))

def completed [Permutation] (v : Zku1Verified) (ys : List E) : Joint :=
  (v.replay.coin, completeOpen v.plan.row (joint v).2 ys)

private theorem compare_complete [Permutation] (F : StatementFamily) (bank : Nat → E)
    (v : Zku1Verified) (q : Zku1StmtCoin → QueryRelation) (ys : List E) :
    compareAt F bank v.plan.toUniformPlanSpec q (completed v ys) =
    compareAt F bank v.plan.toUniformPlanSpec q (joint v) := by
  simp only [compareAt, verifyWithQuery, completed, joint, UniformPlanConfig.toUniformPlanSpec,
    pow_complete]
  rfl

noncomputable def pads (r : Row) := Twist.tuples BinExt320.elems r.finalVars

theorem pads_pos (r : Row) : 0 < (pads r).length := by
  rw [pads, length_tuples_eq, BinExt320.length_elems]
  exact Nat.pow_pos (Nat.two_pow_pos _)

open Classical in
noncomputable def fiber (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (y : Joint) (p : World × List E) : Bool :=
  match beforeAt c pubIo dest A p.1 with
  | .error _ => false
  | .ok v => decide (@completed (Permutation.of (ofOrdering p.1)) v p.2 = y)

private theorem compare_mono [Permutation] (F : StatementFamily) (bank : Nat → E)
    (v : Zku1Verified) (query : Zku1StmtCoin → QueryRelation)
    (hp : F.proof v.replay.coin = v.wire.opening.pcs)
    (h : ∀ η α rs fin qs, baseFoldOf (.turboShake v.plan.row.target.digestBytes)
         v.plan.row v.wire.opening.root v.wire.opening.pcs η α rs fin qs = true →
       query v.replay.coin η α rs fin qs = true)
    (acc : F.accept bank v (v.replay.coin, openingCoin v.plan.row v.wire.opening.pcs v.tPcs) = true) :
    compareAt F bank v.plan.toUniformPlanSpec query (joint v) = true := by
  simp only [compareAt, StatementFamily.accept, UniformZkVerifySound.zku1VerifyAtWords,
    verifyWithQuery, UniformZkVerifySound.powWithQuery,
    binPcsVerifyAt, joint, hp, Bool.and_eq_true] at acc ⊢
  exact ⟨acc.1, acc.2.1, acc.2.2.1, h _ _ _ _ _ acc.2.2.2⟩

private theorem pooled {worlds : List World} {c : SlabCircuit} {pubIo : Array UInt64}
    {dest : Destination} {A : Strategy ByteArray} {σ : World} {v : Zku1Verified}
    (hs : σ ∈ worlds) (h : runAt c pubIo dest A σ = .ok v) :
    ∀ η α rs fin qs, @baseFoldOf (Permutation.of (ofOrdering σ))
      (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root v.wire.opening.pcs
      η α rs fin qs = true → reads worlds c pubIo dest A v.replay.coin η α rs fin qs = true := by
  intro η α rs fin qs he
  unfold reads
  simp only [decide_eq_true_eq]
  exact ⟨σ, hs, v, before_of_run h, rfl, he⟩

private theorem runAt_eq (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (σ : World) :
    runAt c pubIo dest A σ =
      @verifyUniformSlabZkWith (Permutation.of (ofOrdering σ)) c pubIo ByteArray.empty none dest
        (A.run (ofOrdering σ) (ofOrderingInv σ)).1 := rfl

/-- An actual successful byte execution gives an accepting comparison
coin, including the optional folded word and the live transcript. -/
theorem compare_run {worlds : List World} {c : SlabCircuit} {pubIo : Array UInt64} {dest : Destination}
    {A : Strategy ByteArray} {σ : World} {v : Zku1Verified} {F : StatementFamily} {bank : Nat → E}
    (hs : σ ∈ worlds) (h : runAt c pubIo dest A σ = .ok v)
    (hb : BankHolds bank v.replay.queries) (hf : F.Follows v bank) :
    compareAt F bank v.plan.toUniformPlanSpec (reads worlds c pubIo dest A)
      (@joint (Permutation.of (ofOrdering σ)) v) = true := by
  have pool := pooled hs h
  rw [runAt_eq] at h
  exact @compare_mono (Permutation.of (ofOrdering σ)) F bank v (reads worlds c pubIo dest A)
    hf.proof pool (@verifyUniformSlabZkWith_accept_at (Permutation.of (ofOrdering σ))
      c pubIo dest _ v bank F h hb hf)

open OpeningHonest (deployedMember deployedFold honestMembers_deployed)
open Dsig.Verifier.BinPcsCWcVerify (deployedWordMember deployedWordMember_honest idx_lt_of_wcBad)

/-- Rebuild the honest sum-check for this batch, preserving the commitment
and the deployed final polynomial. In particular the optional mask-bank
claim can change with the statement coins. -/
def reweight (r : Row) (F : StatementFamily) (cs : Zku1StmtCoin)
    (m : BinPcsMember bin320) : BinPcsMember bin320 :=
  match F.wc cs with
  | none => deployedMember r m.wTable (F.claims cs)
  | some wc => deployedWordMember r m.wTable (F.claims cs) wc

theorem reweight_honest (r : Row) (hr : r.shapeOk = true) (F : StatementFamily)
    (lens : ∀ cs, ∀ cl ∈ F.claims cs, cl.1.length = 6 + r.shape.wordVars)
    (valid : ∀ cs, wcBad r (F.claims cs).length (F.wc cs) = false)
    (cs : Zku1StmtCoin) (m : BinPcsMember bin320) :
    (reweight r F cs m).wTable = m.wTable ∧
    (reweight r F cs m).trueFinal = deployedFold r m.wTable ∧
    (reweight r F cs m).Honest r.shape (F.claims cs) (bankClaim (F.wc cs))
      (finalEvalOf r.finalVars) (bankWeight (F.claims cs) (F.wc cs)) := by
  have fv := Nat.le_of_lt (OpeningFs.shape_facts r hr).2.2.1
  have hw := valid cs
  unfold reweight
  cases h : F.wc cs with
  | none =>
    exact ⟨rfl, rfl, (honestMembers_deployed r fv m.wTable (F.claims cs) (lens cs)).1⟩
  | some wc =>
    rw [h] at hw
    exact ⟨rfl, rfl, deployedWordMember_honest r fv _ (lens cs) wc
      (idx_lt_of_wcBad r _ wc hw) m.wTable⟩

/-- An unsatisfiable slab has bounded byte acceptance under the actual
permutation experiment, for a fixed plan and comparison family.

The cap measures the concentration of the strategy's joint coins. The
remaining obligations are agreement with that family, the sparse bank,
binding of the two terminal values, and the affine-fold hypotheses on the
pooled reads. No premise lower-bounds the share of any accepting coins. -/
theorem byte_unsat_le (worlds : List World) (hw : 0 < worlds.length) (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (u : UniformPlanSpec) (valid : u.Valid)
    (P : SlabPlan) (F : StatementFamily) (bank : Nat → E)
    (members : List (BinPcsMember bin320)) (K : Nat) (shape : u.row.shapeOk = true)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (hCapacity : ∀ cs, (F.claims cs).length + wordCount (bankClaim (F.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ cs, ∀ cl ∈ F.claims cs, cl.1.length = 6 + u.row.shape.wordVars)
    (bind : F.Binds bank u P c (pubIoToBitVecs pubIo) members)
    (wordOk : ∀ cs, wcBad u.row (F.claims cs).length (F.wc cs) = false)
    (folds : ∀ m ∈ members, m.trueFinal = OpeningHonest.deployedFold u.row m.wTable)
    (bf : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (reads worlds c pubIo dest A cs η α) (members.map BinPcsMember.trueFinal) False)
    (align : ∀ σ ∈ worlds, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = u ∧ BankHolds bank v.replay.queries ∧ F.Follows v bank)
    (cap : let coins := zku1CoinSpace u.row (grindCount u.row) (circuitRowVars c) 0 0
           let samples := coinPairs worlds (pads u.row)
           ∀ y ∈ coins, (samples.filter (fiber c pubIo dest A y)).length *
             coins.length ≤ K * samples.length)
    (unsat : ¬ ∃ w, c.Sat (pubIoToBitVecs pubIo) w) :
    Frac.ofDiv (worlds.filter fun σ => (runAt c pubIo dest A σ).isOk).length worlds.length ≤
      (K : Frac) * zku1SoundnessBound u.row members.length
        (pubIoToBitVecs pubIo).length (circuitRowVars c) 0 0 := by
  let real := fun σ => (runAt c pubIo dest A σ).isOk
  let coins := zku1CoinSpace u.row (grindCount u.row) (circuitRowVars c) 0 0
  let ideal := compareAt F bank u (reads worlds c pubIo dest A)
  have support : ∀ σ ∈ worlds, real σ = true → ∀ ys ∈ pads u.row,
      ∃ y ∈ coins, ideal y = true ∧ fiber c pubIo dest A y (σ,ys) = true := by
    intro σ hs yes ys _
    unfold real at yes
    cases h : runAt c pubIo dest A σ with
    | error e => rw [h] at yes; cases yes
    | ok v =>
      obtain ⟨hu, hb, hf⟩ := align σ hs v h
      refine ⟨@completed (Permutation.of (ofOrdering σ)) v ys, ?_, ?_, ?_⟩
      · have sh : v.plan.row.shapeOk = true := by rw [← hu] at shape; exact shape
        have ok := h
        rw [runAt_eq] at ok
        have eqs := @verifyUniformSlabZkWith_equations (Permutation.of (ofOrdering σ))
          c pubIo ByteArray.empty none dest _ v bank ok hb
        unfold coins
        rw [← hu]
        exact @joint_mem (Permutation.of (ofOrdering σ)) v _ bank sh eqs.1 ys
      · unfold ideal
        rw [← hu]
        exact (@compare_complete (Permutation.of (ofOrdering σ)) F bank v
          (reads worlds c pubIo dest A) ys).trans (compare_run hs h hb hf)
      · simp only [fiber, before_of_run h, decide_eq_true_eq]
  by_cases someRun : ∃ σ ∈ worlds, real σ = true
  · obtain ⟨σ, hs, yes⟩ := someRun
    have hp := pads_pos u.row
    obtain ⟨zs, hz⟩ : ∃ zs, zs ∈ pads u.row := ⟨(pads u.row)[0], List.getElem_mem hp⟩
    obtain ⟨y, hy, _⟩ := support σ hs yes zs hz
    have hc := List.length_pos_of_mem hy
    refine padded_transfer worlds coins (pads u.row) hw hc (pads_pos u.row) real ideal
      (fiber c pubIo dest A) K _ support cap ?_
    unfold real at yes
    cases h : runAt c pubIo dest A σ with
    | error e => rw [h] at yes; cases yes
    | ok v =>
      obtain ⟨_, hb, _⟩ := align σ hs v h
      rw [runAt_eq] at h
      have len := @verifyUniformSlabZkWith_pubIoLen (Permutation.of (ofOrdering σ)) c pubIo
        ByteArray.empty none dest _ v h
      obtain ⟨_, hm, hsh⟩ := @verifyUniformSlabZkWith_equations (Permutation.of (ofOrdering σ))
        c pubIo ByteArray.empty none dest _ v bank h hb
      exact unsat_with_reweight u valid c P _ len _ hRows 0 (by simp [hm])
        0 (by simp [UniformZkVerifySound.shoutCheckCount, hsh]) (grindCount u.row) (Nat.two_pow_pos _) F.claims F.proof F.andP
        (fun _ _ => ⟨[]⟩) (fun _ _ => ⟨[]⟩) (fun γ => unmask bank (F.publicDiff γ))
        (fun τ ρ => unmask bank (F.gate τ ρ)) (fun _ _ => zero) (fun _ _ => zero)
        lens False (fun h => h) members (reads worlds c pubIo dest A) bf
        (fun cs => bankClaim (F.wc cs)) (fun cs => bankWeight (F.claims cs) (F.wc cs))
        hCapacity (supported_binding hm hsh bind) (reweight u.row F)
        (fun cs m hm => by
          obtain ⟨tab, fin, honest⟩ := reweight_honest u.row shape F lens wordOk cs m
          exact ⟨tab, fin.trans (folds m hm).symm, honest⟩) (fun _ _ sat => unsat ⟨_, sat⟩)
  · rw [List.filter_eq_nil_iff.mpr (fun σ hs yes => someRun ⟨σ, hs, yes⟩), List.length_nil,
      Frac.ofDiv, dite_eq_left hw, Frac.le_def]
    simp

/-- The permutation sample used by OpeningFs, including multiplicities. -/
theorem permFrac_isOk (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) :
    permFrac (fun p pinv => (runBytes c pubIo dest A p pinv).isOk = true) =
      Frac.ofDiv ((orderings allStates).filter fun σ => (runAt c pubIo dest A σ).isOk).length
        (orderings allStates).length := by
  unfold permFrac
  rw [List.countP_eq_length_filter]
  apply congrArg (fun n => Frac.ofDiv n (orderings allStates).length)
  apply congrArg List.length
  apply List.filter_congr
  intro σ _
  apply Bool.eq_iff_iff.mpr
  simp only [runAt, decide_eq_true_eq]

/-- Use a canonical list of close words. Their folds are independent of
the statement, while their honest sum-check data are built by reweight. -/
noncomputable def decoded (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (x : Nat → GF2_64) : List (BinPcsMember bin320) :=
  (OpeningFs.closeWords r hr hp x).map fun w => deployedMember r w []

theorem decoded_bound (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (x : Nat → GF2_64) :
    (decoded r hr hp x).length ≤ r.shape.listBound := by
  rw [decoded, List.length_map]
  exact (OpeningFs.closeWords_decodes r hr hp x).1

private theorem scaled_mono (r : Row) (K m n len rows : Nat) (h : m ≤ n) :
    (K : Frac) * zku1SoundnessBound r m len rows 0 0 ≤
    (K : Frac) * zku1SoundnessBound r n len rows 0 0 := by
  let cost := len * 64 + 4 * (rows + 6) + 3 * 0 + 3 * 0
  let D := 2 ^ r.openingBits
  let q := 2 ^ 320
  change K * (1 * q + m * cost * D) * (1 * (D * q)) ≤
    K * (1 * q + n * cost * D) * (1 * (D * q))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _))

/-- The random-permutation corollary with no coin-membership, multiplicity
or interactive success hypothesis. The concentration is a statistic of
the executions reaching the PCS. A numerical security level additionally
requires a bound on that statistic for the chosen class of strategies. -/
theorem perm_unsat_le (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (u : UniformPlanSpec) (valid : u.Valid)
    (P : SlabPlan) (F : StatementFamily) (bank : Nat → E)
    (shape : u.row.shapeOk = true) (hp : u.row.shape.proximity.isSome = true)
    (x : Nat → GF2_64)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (hCapacity : ∀ cs, (F.claims cs).length + wordCount (bankClaim (F.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ cs, ∀ cl ∈ F.claims cs, cl.1.length = 6 + u.row.shape.wordVars)
    (bind : F.Binds bank u P c (pubIoToBitVecs pubIo) (decoded u.row shape hp x))
    (wordOk : ∀ cs, wcBad u.row (F.claims cs).length (F.wc cs) = false)
    (bf : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (reads (orderings allStates) c pubIo dest A cs η α) ((decoded u.row shape hp x).map BinPcsMember.trueFinal) False)
    (align : ∀ σ ∈ orderings allStates, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = u ∧ BankHolds bank v.replay.queries ∧ F.Follows v bank)
    (unsat : ¬ ∃ w, c.Sat (pubIoToBitVecs pubIo) w) :
    let coins := zku1CoinSpace u.row (grindCount u.row) (circuitRowVars c) 0 0
    let samples := coinPairs (orderings allStates) (pads u.row)
    let K := concentration samples coins (fiber c pubIo dest A)
    permFrac (fun p inv => (runBytes c pubIo dest A p inv).isOk = true) ≤
      (K : Frac) * zku1SoundnessBound u.row u.row.shape.listBound
        (pubIoToBitVecs pubIo).length (circuitRowVars c) 0 0 := by
  intro coins samples K
  rw [permFrac_isOk]
  have pos : 0 < samples.length := by
    rw [length_coinPairs]
    exact Nat.mul_pos (orderings_pos _) (pads_pos _)
  let members := decoded u.row shape hp x
  have folds : ∀ m ∈ members, m.trueFinal = deployedFold u.row m.wTable := by
    intro m hm
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
    rfl
  exact Frac.le_trans
    (byte_unsat_le _ (orderings_pos _) c pubIo dest A u valid P F bank members K shape
      hRows hCapacity lens bind wordOk folds bf align
      ((concentration_le samples pos coins (fiber c pubIo dest A) K).mp (Nat.le_refl _)) unsat)
    (scaled_mono u.row K _ _ _ _ (decoded_bound u.row shape hp x))

/-- A set of runs that can use one comparison family. Different plans,
banks or answers to the same statement challenges can use different parts. -/
structure Part where
  worlds : List World
  plan : UniformPlanSpec
  lowering : SlabPlan
  family : StatementFamily
  bank : Nat → E
  members : List (BinPcsMember bin320)

noncomputable def Part.factor (b : Part) (c : SlabCircuit) (pubIo : Array UInt64)
    (dest : Destination) (A : Strategy ByteArray) :=
  concentration (coinPairs b.worlds (pads b.plan.row))
    (zku1CoinSpace b.plan.row (grindCount b.plan.row) (circuitRowVars c) 0 0)
    (fiber c pubIo dest A)

noncomputable def Part.budget (b : Part) (c : SlabCircuit) (pubIo : Array UInt64)
    (dest : Destination) (A : Strategy ByteArray) : Nat :=
  let ε := (b.factor c pubIo dest A : Frac) * zku1SoundnessBound b.plan.row b.members.length
    (pubIoToBitVecs pubIo).length (circuitRowVars c) 0 0
  min b.worlds.length (ε.num * b.worlds.length / ε.den)

open Classical in
noncomputable def outsideCount {X : Type} (xs covered : List X) : Nat :=
  (xs.filter fun x => decide (x ∉ covered)).length

open Classical in
theorem covered_count {X B : Type} (xs : List X) (nd : xs.Nodup)
    (parts : List B) (group : B → List X) (budget : B → Nat) (ok : X → Bool)
    (localBound : ∀ b ∈ parts, ((group b).filter ok).length ≤ budget b) :
    (xs.filter ok).length ≤ outsideCount xs (parts.flatMap group) +
      (parts.map budget).sum := by
  classical
  unfold outsideCount
  let outside := xs.filter fun x => decide (x ∉ parts.flatMap group)
  have cover : xs.filter ok ⊆ outside ++ (parts.flatMap group).filter ok := by
    intro x hx
    obtain ⟨hx, h⟩ := List.mem_filter.mp hx
    apply List.mem_append.mpr
    by_cases hg : x ∈ parts.flatMap group
    · exact .inr (List.mem_filter.mpr ⟨hg, h⟩)
    · exact .inl (List.mem_filter.mpr ⟨hx, decide_eq_true hg⟩)
  refine Nat.le_trans ((nd.sublist List.filter_sublist).length_le_of_subset cover) ?_
  rw [List.length_append]
  apply Nat.add_le_add_left
  clear cover outside
  induction parts with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (localBound b (by simp)) (ih fun x hx => localBound x (by simp [hx]))

theorem share_mono {n a b : Nat} (hn : 0 < n) (h : a ≤ b) :
    Frac.ofDiv a n ≤ Frac.ofDiv b n := by
  simp only [Frac.ofDiv, dite_eq_left hn, Frac.le_def]
  exact Nat.mul_le_mul_right _ h

/-- Count one comparison class before adding the different classes'
integer budgets. -/
theorem Part.count (b : Part) (c : SlabCircuit) (pubIo : Array UInt64)
    (dest : Destination) (A : Strategy ByteArray)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (valid : b.plan.Valid ∧ b.plan.row.shapeOk = true)
    (capacity : ∀ cs, (b.family.claims cs).length +
      wordCount (bankClaim (b.family.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ cs, ∀ cl ∈ b.family.claims cs, cl.1.length = 6 + b.plan.row.shape.wordVars)
    (bind : b.family.Binds b.bank b.plan b.lowering c (pubIoToBitVecs pubIo) b.members)
    (wordOk : ∀ cs, wcBad b.plan.row (b.family.claims cs).length (b.family.wc cs) = false)
    (folds : ∀ m ∈ b.members, m.trueFinal = deployedFold b.plan.row m.wTable)
    (bf : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 b.plan.row.shape
      (reads b.worlds c pubIo dest A cs η α) (b.members.map BinPcsMember.trueFinal) False)
    (align : ∀ σ ∈ b.worlds, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = b.plan ∧ BankHolds b.bank v.replay.queries ∧ b.family.Follows v b.bank)
    (unsat : ¬ ∃ w, c.Sat (pubIoToBitVecs pubIo) w) :
    (b.worlds.filter fun σ => (runAt c pubIo dest A σ).isOk).length ≤
      b.budget c pubIo dest A := by
  apply Nat.le_min.mpr
  refine ⟨List.length_filter_le _ _, ?_⟩
  by_cases pos : 0 < b.worlds.length
  · have hs : 0 < (coinPairs b.worlds (pads b.plan.row)).length := by
      rw [length_coinPairs]; exact Nat.mul_pos pos (pads_pos _)
    have h := byte_unsat_le b.worlds pos c pubIo dest A b.plan valid.1 b.lowering
      b.family b.bank b.members (b.factor c pubIo dest A) valid.2 hRows
      capacity lens bind wordOk folds bf align
      ((concentration_le _ hs _ _ _).mp (Nat.le_refl _)) unsat
    rw [Frac.ofDiv, dite_eq_left pos, Frac.le_def] at h
    exact (Nat.le_div_iff_mul_le (Frac.pos _)).mpr h
  · have hz : b.worlds = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hz]

/-- Adaptive families. Count each part with its own normalized experiment
and charge uncovered permutations in full. Overlap only increases the bound.
The grouping can depend on the observed bytes. A singleton part pays for
the resulting concentration, so choosing one family per execution cannot
justify a uniform-coin bound. -/
theorem perm_parts_le (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (parts : List Part)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (valid : ∀ b ∈ parts, b.plan.Valid ∧ b.plan.row.shapeOk = true)
    (capacity : ∀ b ∈ parts, ∀ cs, (b.family.claims cs).length +
      wordCount (bankClaim (b.family.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ b ∈ parts, ∀ cs, ∀ cl ∈ b.family.claims cs, cl.1.length = 6 + b.plan.row.shape.wordVars)
    (bind : ∀ b ∈ parts, b.family.Binds b.bank b.plan b.lowering c (pubIoToBitVecs pubIo) b.members)
    (wordOk : ∀ b ∈ parts, ∀ cs, wcBad b.plan.row (b.family.claims cs).length (b.family.wc cs) = false)
    (folds : ∀ b ∈ parts, ∀ m ∈ b.members, m.trueFinal = deployedFold b.plan.row m.wTable)
    (bf : ∀ b ∈ parts, ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 b.plan.row.shape
      (reads b.worlds c pubIo dest A cs η α) (b.members.map BinPcsMember.trueFinal) False)
    (align : ∀ b ∈ parts, ∀ σ ∈ b.worlds, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = b.plan ∧ BankHolds b.bank v.replay.queries ∧ b.family.Follows v b.bank)
    (unsat : ¬ ∃ w, c.Sat (pubIoToBitVecs pubIo) w) :
    let worlds := orderings allStates
    let uncovered := outsideCount worlds (parts.flatMap Part.worlds)
    permFrac (fun p inv => (runBytes c pubIo dest A p inv).isOk = true) ≤
      Frac.ofDiv (uncovered + (parts.map fun b => b.budget c pubIo dest A).sum) worlds.length := by
  intro worlds uncovered
  rw [permFrac_isOk]
  have hw : 0 < worlds.length := orderings_pos _
  have hlocal : ∀ b ∈ parts, (b.worlds.filter fun σ => (runAt c pubIo dest A σ).isOk).length ≤
      b.budget c pubIo dest A := by
    intro b hb
    exact b.count c pubIo dest A hRows (valid b hb) (capacity b hb) (lens b hb) (bind b hb)
      (wordOk b hb) (folds b hb) (bf b hb) (align b hb) unsat
  have cnt := covered_count worlds (nodup_orderings allStates_nodup) parts Part.worlds
    (fun b => b.budget c pubIo dest A) (fun σ => (runAt c pubIo dest A σ).isOk) hlocal
  exact share_mono hw cnt

#assert_std_axioms Part.count reweight_honest completion_example perm_parts_le concentration_le perm_unsat_le count_transfer share_transfer padded_transfer runBytes_keccak compare_run byte_unsat_le permFrac_isOk
end Dsig.Spine.UniformZkByteCount
