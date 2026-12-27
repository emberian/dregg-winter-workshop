import Dsig.Spine.UniformZkFoldedBank

/-!
# Count the sparse bank exceptions in the actual byte experiment

Keep runs with a consistent bank in the statement-and-opening count.
For each listed query array on which the bank disagrees, charge the
pre-PCS multiplicity of each possible fold challenge, times at most
the residual degree. Every remaining bad-bank acceptance is charged
explicitly. In particular, the argument assumes neither individual bank
equations nor a correct folded word on an accepted execution.
-/

namespace Dsig.Spine.UniformZkBankCount

open Dsig.BinField Dsig.Piop Dsig.Emit
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify Dsig.Spine.UniformZkByteCodec
open Dsig.Spine.UniformZkByteVerify Dsig.Spine.UniformZkByteCount
open Dsig.Spine.UniformZkFoldedBank
open Dsig.Spine.FiatShamir hiding World
open Dsig.Compiler.SlabCircuit
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row Destination)
open Classical

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1024

abbrev Queries := Array SparseQuery
abbrev Trial := World → Except Zku1Err Zku1Verified

/-- Use the state before the fold, with the permutation of this very world. -/
def draw (σ : World) (v : Zku1Verified) : E :=
  (@Transcript.challengeExt (Permutation.of (ofOrdering σ)) v.replay.beforeFold).1

noncomputable def consistent (pre : Trial) (b : Part) (σ : World) : Bool :=
  match pre σ with
  | .error _ => true
  | .ok v => decide (BankHolds b.bank v.replay.queries)

noncomputable def kept (pre : Trial) (b : Part) : Part :=
  { b with worlds := b.worlds.filter (consistent pre b) }

/-- A missing word, a wrong value, or a bank with no corresponding
member keeps the execution in the residual count. -/
def HasWord (b : Part) (v : Zku1Verified) : Prop :=
  ∃ wc, v.codeWordClaim = some wc ∧ ∃ m ∈ b.members,
    bankAt v.plan v.reserved m.wTable = b.bank ∧ wc.value = wordTrue m.wTable wc.terms

noncomputable def residual (run : Trial) (b : Part) (arrays : List Queries) (σ : World) : Bool :=
  match run σ with
  | .error _ => false
  | .ok v => decide (¬ BankHolds b.bank v.replay.queries ∧
      ¬ (v.replay.queries ∈ arrays ∧ HasWord b v))

noncomputable def atDraw (pre : Trial) (qs : Queries) (x : E) (σ : World) : Bool :=
  match pre σ with
  | .error _ => false
  | .ok v => decide (v.replay.queries = qs ∧ draw σ v = x)

noncomputable def root (b : Part) (qs : Queries) (x : E) : Bool :=
  decide (¬ BankHolds b.bank qs) && sparseTest b.bank qs x

theorem root_count (b : Part) (qs : Queries) :
    (BinExt320.elems.filter (root b qs)).length ≤ qs.size - 1 := by
  by_cases h : BankHolds b.bank qs
  · have empty : BinExt320.elems.filter (root b qs) = [] := List.filter_eq_nil_iff.mpr
      (fun x _ => by simp [root, h])
    rw [empty]; exact Nat.zero_le _
  · have eq : root b qs = sparseTest b.bank qs := by
      funext x
      simp [root, h]
    rw [eq]
    exact Nat.le_of_not_gt fun many => h (bankHolds_of_count _ BinExt320.nodup_elems many)

noncomputable def rootCharge (pre : Trial) (b : Part) (qs : Queries) : Nat :=
  let k := concentration b.worlds BinExt320.elems (atDraw pre qs)
  (qs.size - 1) * (k * b.worlds.length) / BinExt320.elems.length

noncomputable def hit (pre : Trial) (b : Part) (qs : Queries) (σ : World) : Bool :=
  match pre σ with
  | .error _ => false
  | .ok v => decide (v.replay.queries = qs) && root b qs (draw σ v)

private theorem projected_hit (pre : Trial) (b : Part) (qs : Queries) (σ : World)
    (h : hit pre b qs σ = true) :
    ∃ x ∈ BinExt320.elems, root b qs x = true ∧ atDraw pre qs x σ = true := by
  unfold hit at h
  cases hv : pre σ with
  | error => rw [hv] at h; cases h
  | ok v =>
    rw [hv] at h
    obtain ⟨eq, test⟩ := (Bool.and_eq_true _ _).mp h
    refine ⟨draw σ v, BinExt320.mem_elems _, test, ?_⟩
    simp only [atDraw, hv, decide_eq_true_eq]
    exact ⟨of_decide_eq_true eq, True.intro⟩

theorem hit_count (pre : Trial) (b : Part) (qs : Queries) :
    (b.worlds.filter (hit pre b qs)).length ≤ rootCharge pre b qs := by
  by_cases pos : 0 < b.worlds.length
  · let k := concentration b.worlds BinExt320.elems (atDraw pre qs)
    have cap := (concentration_le b.worlds pos BinExt320.elems (atDraw pre qs) k).mp (Nat.le_refl _)
    have h := count_transfer b.worlds BinExt320.elems (hit pre b qs) (root b qs)
      (atDraw pre qs) k (fun σ _ => projected_hit pre b qs σ) cap
    have he : 0 < BinExt320.elems.length := by rw [BinExt320.length_elems]; exact Nat.two_pow_pos _
    exact (Nat.le_div_iff_mul_le he).mpr
      (Nat.le_trans h (Nat.mul_le_mul_right _ (root_count b qs)))
  · have hz : b.worlds = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hz]

private theorem any_count (pre : Trial) (b : Part) (arrays : List Queries) :
    (b.worlds.filter fun σ => arrays.any fun qs => hit pre b qs σ).length ≤
      (arrays.map (rootCharge pre b)).sum := by
  induction arrays with
  | nil => simp
  | cons qs rest ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (Dsig.Spine.length_filter_or_le _ _ _) (Nat.add_le_add (hit_count pre b qs) ih)

section
variable (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination) (A : Strategy ByteArray)

private theorem account (b : Part) (arrays : List Queries) (σ : World)
    (yes : (runAt c pubIo dest A σ).isOk = true) :
    let pre := beforeAt c pubIo dest A
    consistent pre b σ = true ∨ residual (runAt c pubIo dest A) b arrays σ = true ∨
      (arrays.any fun qs => hit pre b qs σ) = true := by
  intro pre
  cases h : runAt c pubIo dest A σ with
  | error => rw [h] at yes; cases yes
  | ok v =>
    have hv : pre σ = .ok v := before_of_run h
    by_cases bank : BankHolds b.bank v.replay.queries
    · exact .inl (by simp [consistent, hv, bank])
    right
    by_cases covered : v.replay.queries ∈ arrays ∧ HasWord b v
    · obtain ⟨listed, wc, live, m, _, same, hw⟩ := covered
      letI := Permutation.of (ofOrdering σ)
      have ok : verifyUniformSlabZkWith c pubIo ByteArray.empty none dest
        (A.run (ofOrdering σ) (ofOrderingInv σ)).1 = .ok v := h
      have folded := (verifyUniformSlabZkWith_folded ok).1
      rw [live] at folded
      have test := sparse_of_folded _ _ _ _ _ m.wTable folded hw
      rw [same] at test
      apply Or.inr
      refine List.any_eq_true.mpr ⟨v.replay.queries, listed, ?_⟩
      unfold hit
      rw [hv]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl,
        (Bool.and_eq_true _ _).mpr ⟨decide_eq_true bank, test⟩⟩
    · exact .inl (by simp only [residual, h, decide_eq_true_eq]; exact ⟨bank, covered⟩)

noncomputable def budget (b : Part) (arrays : List Queries) :=
  let pre := beforeAt c pubIo dest A
  let run := runAt c pubIo dest A
  (kept pre b).budget c pubIo dest A +
    ((b.worlds.filter (residual run b arrays)).length + (arrays.map (rootCharge pre b)).sum)

private theorem count_of_kept (b : Part) (arrays : List Queries)
    (ok : let g := kept (beforeAt c pubIo dest A) b
          (g.worlds.filter fun σ => (runAt c pubIo dest A σ).isOk).length ≤ g.budget c pubIo dest A) :
    (b.worlds.filter fun σ => (runAt c pubIo dest A σ).isOk).length ≤ budget c pubIo dest A b arrays := by
  let pre := beforeAt c pubIo dest A
  let run := runAt c pubIo dest A
  let good := fun σ => consistent pre b σ && (run σ).isOk
  let bad := residual run b arrays
  let roots := fun σ => arrays.any fun qs => hit pre b qs σ
  have hg : (b.worlds.filter good).length ≤ (kept pre b).budget c pubIo dest A := by
    change ((b.worlds.filter (consistent pre b)).filter fun σ => (run σ).isOk).length ≤ _ at ok
    rw [List.filter_filter] at ok
    simpa only [good, Bool.and_comm] using ok
  have sub := Twist.length_filter_mono b.worlds (fun σ => (run σ).isOk)
    (fun σ => good σ || (bad σ || roots σ)) (by
      intro σ _ yes
      rcases account c pubIo dest A b arrays σ yes with h | h
      · exact (Bool.or_eq_true _ _).mpr (.inl ((Bool.and_eq_true _ _).mpr ⟨h, yes⟩))
      · exact (Bool.or_eq_true _ _).mpr (.inr ((Bool.or_eq_true _ _).mpr h)))
  refine Nat.le_trans sub (Nat.le_trans (Dsig.Spine.length_filter_or_le _ good (fun σ => bad σ || roots σ))
    (Nat.add_le_add hg ?_))
  exact Nat.le_trans (Dsig.Spine.length_filter_or_le _ bad roots)
    (Nat.add_le_add (Nat.le_refl _) (any_count pre b arrays))

/-- Across all permutations, charge uncovered worlds, then for each
part the ordinary byte budget on its consistent bank executions, the
explicit residual on missing or unverified folded words and query arrays,
and the sparse polynomial roots with their measured multiplicity. -/
theorem perm_bank_le (parts : List Part) (arrays : Part → List Queries)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (valid : ∀ b ∈ parts, b.plan.Valid ∧ b.plan.row.shapeOk = true)
    (capacity : ∀ b ∈ parts, ∀ cs, (b.family.claims cs).length +
      wordCount (bankClaim (b.family.wc cs)) ≤ Row.maxClaims)
    (lens : ∀ b ∈ parts, ∀ cs, ∀ cl ∈ b.family.claims cs, cl.1.length = 6 + b.plan.row.shape.wordVars)
    (bind : ∀ b ∈ parts, b.family.Binds b.bank b.plan b.lowering c (pubIoToBitVecs pubIo) b.members)
    (wordOk : ∀ b ∈ parts, ∀ cs, wcBad b.plan.row (b.family.claims cs).length (b.family.wc cs) = false)
    (folds : ∀ b ∈ parts, ∀ m ∈ b.members, m.trueFinal = OpeningHonest.deployedFold b.plan.row m.wTable)
    (bf : ∀ b ∈ parts, ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 b.plan.row.shape
      (reads (kept (beforeAt c pubIo dest A) b).worlds c pubIo dest A cs η α)
      (b.members.map BinPcsMember.trueFinal) False)
    (align : ∀ b ∈ parts, ∀ σ ∈ b.worlds, ∀ v, runAt c pubIo dest A σ = .ok v →
      v.plan.toUniformPlanSpec = b.plan ∧ b.family.Follows v b.bank)
    (unsat : ¬ ∃ w, c.Sat (pubIoToBitVecs pubIo) w) :
    let worlds := orderings allStates
    let uncovered := outsideCount worlds (parts.flatMap Part.worlds)
    permFrac (fun p inv => (runBytes c pubIo dest A p inv).isOk = true) ≤
      Frac.ofDiv (uncovered + (parts.map fun b => budget c pubIo dest A b (arrays b)).sum)
        worlds.length := by
  intro worlds uncovered
  rw [permFrac_isOk]
  refine share_mono (orderings_pos _) (covered_count worlds (nodup_orderings allStates_nodup)
    parts Part.worlds (fun b => budget c pubIo dest A b (arrays b))
      (fun σ => (runAt c pubIo dest A σ).isOk) ?_)
  intro b hb
  refine count_of_kept c pubIo dest A b (arrays b) ?_
  intro g
  refine g.count c pubIo dest A hRows (valid b hb) (capacity b hb) (lens b hb)
    (bind b hb) (wordOk b hb) (folds b hb) (bf b hb) ?_ unsat
  intro σ hs v h
  obtain ⟨inPart, check⟩ := List.mem_filter.mp hs
  obtain ⟨plan, follows⟩ := align b hb σ inPart v h
  simp only [consistent, before_of_run h, decide_eq_true_eq] at check
  exact ⟨plan, check, follows⟩

end

#assert_std_axioms hit_count root_count perm_bank_le
end Dsig.Spine.UniformZkBankCount
