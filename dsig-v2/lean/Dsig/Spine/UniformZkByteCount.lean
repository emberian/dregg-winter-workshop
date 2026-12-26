import Dsig.Spine.UniformZkByteVerify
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
open Dsig.Spine.UniformZkByteVerify
open Dsig.Spine.UniformZkVerifySound (UniformPlanSpec QueryRelation Zku1StmtCoin Zku1OpenCoin
  verifyWithQuery zku1CoinSpace zku1SoundnessBound unsat_with_query)
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabPiopSound (SlabPlan)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row Destination)

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option exponentiation.threshold 2048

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

open Classical in
noncomputable def fiber (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (y : Joint) (σ : World) : Bool :=
  match runAt c pubIo dest A σ with
  | .error _ => false
  | .ok v => decide (@joint (Permutation.of (ofOrdering σ)) v = y)

open Classical in
/-- Pool the authenticated reads for a statement coin under the permutations
that reach it. The comparison theorem needs one affine-fold bound for this
union. A bound on each member separately would not suffice. -/
noncomputable def reads (worlds : List World) (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (cs : Zku1StmtCoin) : QueryRelation :=
  fun η α rs fin qs => decide (∃ σ ∈ worlds, ∃ v,
    runAt c pubIo dest A σ = .ok v ∧ v.replay.coin = cs ∧
    @baseFoldOf (Permutation.of (ofOrdering σ)) (.turboShake v.plan.row.target.digestBytes)
      v.plan.row v.wire.opening.root v.wire.opening.pcs η α rs fin qs = true)

def compareAt (F : StatementFamily) (bank : Nat → E) (u : UniformPlanSpec)
    (query : Zku1StmtCoin → QueryRelation) : Joint → Bool :=
  verifyWithQuery u query F.claims F.proof F.andP (fun _ _ => ⟨[]⟩) (fun _ _ => ⟨[]⟩)
    (fun γ => unmask bank (F.publicDiff γ)) (fun τ ρ => unmask bank (F.gate τ ρ))
    (fun _ _ => zero) (fun _ _ => zero) (fun cs => bankClaim (F.wc cs))
    (fun cs => bankWeight (F.claims cs) (F.wc cs))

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
  exact ⟨σ, hs, v, h, rfl, he⟩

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

/-- An unsatisfiable slab has bounded byte acceptance under the actual
permutation experiment, for a fixed plan and comparison family.

The cap measures the concentration of the strategy's joint coins. The
remaining obligations are agreement with that family, the sparse bank,
binding of the two terminal values, and the affine-fold hypotheses on the
pooled reads. No premise lower-bounds the share of any accepting coins. -/
theorem byte_unsat_le (worlds : List World) (hw : 0 < worlds.length) (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (A : Strategy ByteArray) (u : UniformPlanSpec) (valid : u.Valid)
    (P : SlabPlan) (F : StatementFamily) (bank : Nat → E)
    (members : List (BinPcsMember bin320)) (N K : Nat) (hN : 0 < N)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (hCapacity : ∀ cs, (F.claims cs).length + wordCount (bankClaim (F.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ cs, ∀ cl ∈ F.claims cs, cl.1.length = 6 + u.row.shape.wordVars)
    (bind : F.Binds bank u P c (pubIoToBitVecs pubIo) members)
    (honest : ∀ cs, ∀ m ∈ members,
      m.Honest u.row.shape (F.claims cs) (bankClaim (F.wc cs))
        (finalEvalOf u.row.finalVars) (bankWeight (F.claims cs) (F.wc cs)))
    (bf : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (reads worlds c pubIo dest A cs η α) (members.map BinPcsMember.trueFinal) False)
    (align : ∀ σ ∈ worlds, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = u ∧ BankHolds bank v.replay.queries ∧ F.Follows v bank ∧
      @joint (Permutation.of (ofOrdering σ)) v ∈ zku1CoinSpace u.row N (circuitRowVars c) 0 0)
    (cap : let coins := zku1CoinSpace u.row N (circuitRowVars c) 0 0
           ∀ y ∈ coins, (worlds.filter (fiber c pubIo dest A y)).length *
             coins.length ≤ K * worlds.length)
    (unsat : ¬ ∃ w, c.Sat (pubIoToBitVecs pubIo) w) :
    Frac.ofDiv (worlds.filter fun σ => (runAt c pubIo dest A σ).isOk).length worlds.length ≤
      (K : Frac) * zku1SoundnessBound u.row members.length
        (pubIoToBitVecs pubIo).length (circuitRowVars c) 0 0 := by
  let real := fun σ => (runAt c pubIo dest A σ).isOk
  let coins := zku1CoinSpace u.row N (circuitRowVars c) 0 0
  let ideal := compareAt F bank u (reads worlds c pubIo dest A)
  have support : ∀ σ ∈ worlds, real σ = true →
      ∃ y ∈ coins, ideal y = true ∧ fiber c pubIo dest A y σ = true := by
    intro σ hs yes
    unfold real at yes
    cases h : runAt c pubIo dest A σ with
    | error e => rw [h] at yes; cases yes
    | ok v =>
      obtain ⟨hu, hb, hf, mem⟩ := align σ hs v h
      refine ⟨_, mem, ?_, ?_⟩
      · unfold ideal
        rw [← hu]
        exact compare_run hs h hb hf
      · simp only [fiber, h, decide_eq_true_eq]
  by_cases someRun : ∃ σ ∈ worlds, real σ = true
  · obtain ⟨σ, hs, yes⟩ := someRun
    obtain ⟨y, hy, _⟩ := support σ hs yes
    have hc := List.length_pos_of_mem hy
    refine share_transfer worlds coins hw hc real ideal (fiber c pubIo dest A) K _ support cap ?_
    unfold real at yes
    cases h : runAt c pubIo dest A σ with
    | error e => rw [h] at yes; cases yes
    | ok v =>
      obtain ⟨_, hb, _, _⟩ := align σ hs v h
      rw [runAt_eq] at h
      have len := @verifyUniformSlabZkWith_pubIoLen (Permutation.of (ofOrdering σ)) c pubIo
        ByteArray.empty none dest _ v h
      obtain ⟨_, hm, hsh⟩ := @verifyUniformSlabZkWith_equations (Permutation.of (ofOrdering σ))
        c pubIo ByteArray.empty none dest _ v bank h hb
      exact unsat_with_query u valid c P _ len _ hRows 0 (by simp [hm])
        0 (by simp [UniformZkVerifySound.shoutCheckCount, hsh]) N hN F.claims F.proof F.andP
        (fun _ _ => ⟨[]⟩) (fun _ _ => ⟨[]⟩) (fun γ => unmask bank (F.publicDiff γ))
        (fun τ ρ => unmask bank (F.gate τ ρ)) (fun _ _ => zero) (fun _ _ => zero)
        lens False (fun h => h) members (reads worlds c pubIo dest A) bf
        (fun cs => bankClaim (F.wc cs)) (fun cs => bankWeight (F.claims cs) (F.wc cs))
        hCapacity (supported_binding hm hsh bind) honest (fun _ _ sat => unsat ⟨_, sat⟩)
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

#assert_std_axioms count_transfer share_transfer runBytes_keccak compare_run byte_unsat_le permFrac_isOk
end Dsig.Spine.UniformZkByteCount
