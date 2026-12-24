import Dsig.Verifier.FlatCModel
import Dsig.Spine.Batch
import Dsig.Piop.TwistMleAlgebra
import Dsig.Compiler.SlabCircuit
import Dsig.Tactics.StdAxioms

/-! # The flat sequence, composed: runs, then the opening

`Dsig.Spine.spine_sound` takes each coprocessor's contract as an implication "its claims are true
of the table, so its relation holds". The receivers' theorems are not implications: each bounds the
challenges on which its receiver accepts with true claims while its relation is false. This module
is the composition for contracts of that form, over the sequence that runs
(`Dsig.Verifier.FlatC.verify`, at the model of `Dsig.Verifier.FlatCModel`): every run on one
transcript, the claims collected, then the opening on them (ending `0`, what
`dsig-slab` `verify_transparent_at` runs for a plan with no lookups and no Keccak-f calls), or the
claim batch on them and the opening on its reduced claim (ending `1`).

It is the interactive statement: the challenges are counted over `S^N`, the prover's messages in
each run a function of every challenge drawn before them.

* `count_at`: the counting rule. If, for every value of the `a` challenges before it, a run accepts
  with true claims on at most `X |S|^n / |S|` of its own `n` challenges, the event holds on at most
  `X |S|^(a + n + b) / |S|` of all the challenges. One run whose relation is false bounds the whole
  sequence; the bound is that run's, not a sum over the runs.
* `Game`: the flat environment at every challenge tuple, with the statement's words fixed.
* `RunCounted G T S j a n X`: run `j` is counted for the table `T`, in the sequence's own terms (its
  verdict `RunOut.ok` and the claims `FlatC.claim` collects from it).
* `flat_count`: with a counted run, `FlatC.verify` accepts at the model with every collected claim
  true of `T` on at most `X |S|^N / |S|` of the tuples.
* `BatchCounted`, `flat_batched_count`: the batched ending. With a counted run and a counted claim
  batch, `FlatC.verify` accepts with a reduced claim true of the committed table `W` on at most
  `(X + Y) |S|^N / |S|` of the tuples (`count_compose`: either every collected claim is true of the
  logical table, the runs' count, or one is false, the claim batch's).
* `open_count`: the step from a counted sequence to the opening, for any ending.
* `flat_opening_count`: the opening after the directly opened ending. The committed word has a list of member tables
  (`Dsig.Spine.BinPcsMember`; one when the word decodes uniquely). If every member has a counted
  run, and the opening accepts claims that every member fails on at most `No / D` of its coins,
  the pairs on which the sequence accepts and the opening accepts its claims are at most
  `l X / |S| + No / D` of all pairs.
* `flat_sound`: the same from a statement. `Rel j T` is run `j`'s relation on a table; if the
  relations of every run on a member table give a witness of the circuit (`hplan`) and a run whose
  relation fails on a member is counted (`hrun`), then for a circuit with no witness the bound of
  `flat_opening_count` holds.

## What is proved, and what is not

The counting rules (`count_at`, `any_count`, `open_count`) are unconditional. `count_at` and
`open_count` (which uses `any_count`) each have an `example` on a small instance where the
hypotheses hold and the count is computed.

`flat_count`, `flat_batched_count`, `flat_opening_count` and `flat_sound` are conditional on the
hypotheses below. `Dsig.Verifier.FlatCCount` discharges `RunCounted` for a run of word rows, at the
layout its caller writes, and applies `flat_count` to a sequence of one such run for every statement
and strategy (`rows_sequence`). No instance of `BatchCounted`, `hplan` or `hopen` exists yet.

## The hypotheses, and who would discharge each

* `RunCounted` (per run). Its count is the receiver's theorem
  (`WordRowsCRunSound.receive_sound_lanes`, `IntMulCReceiveSound.receive_count`,
  `ArxCPosSound.receive_sound_full`, `WiringCRunSound.receive_sound`) at the environment the
  earlier challenges fix, linked to the sequence's terms: that `FlatCModel.runOf`'s scratch list
  ends in the value the theorem calls the returned claim, that it drew the theorem's number of
  challenges, and that the run's claim descriptors (seven words per claim, written by Rust
  `flat_run`) name that claim at the segment's selector. For word rows this is
  `FlatCCount.wordRows_counted`, for the wiring `FlatCCountWiring.wiring_counted`, for the multiplier
  `FlatCCountIntMul.intMul_counted` and for the hash prover `FlatCCountArx.arx_counted`: what is left
  to a caller is that its descriptor has the layout those name (`WordRowsRun`, `WiringRun`,
  `IntMulRun`, `ArxRun`), which Rust writes. `FlatCReceivers.receivers_sound` is `flat_sound`
  with every run one of the four: `hplan` and `hopen` are what it still assumes.
* `BatchCounted`. Its count is `ClaimBatchCRun.receive_sound` at the environment the runs'
  challenges fix (`T` the logical table `(decode w).logical W` of the committed `W`); the link is
  that `FlatCModel.batchRun` starts on the collected claims' values and points (it does, by
  `FlatCModel.verify_spec`) and that `reducedOf` is the claim that theorem calls reduced.
* `hplan` (per circuit). The plan (`LoadedSlabCircuit::build_plan_in`) is Rust. In Lean there are
  `SlabCircuit.wordSys` (the word system the loader builds), `WordRowsSplit.split_false` and the
  model `SlabPiopSound` of an older plan; no theorem takes the four receivers' relations on the
  layout's segments to `SlabCircuit.Sat`.
* `hopen`. `BinPcsVerify.verify_opening_sound` (through `BinPcsCVerify.verifyBoundC_model` for the
  compiled verifier), whose own hypotheses are `CWYZ26_AffineBaseFoldSound` and no Merkle
  collision, with `Dsig.Spine.ClaimBatch.mle_eq_twist` between the two forms of a table.

Not here: Fiat-Shamir. The word-row, wiring and claim-batch theorems are counts over whole
challenge tuples, not round-by-round bounds, and the transform hypothesis in the tree
(`OpeningFs.RbrFiatShamir`) is stated for the opening's rounds alone. Nor the hiding ending
(`FlatCHidModel.verify_hid_spec` reduces it to the batched one except on an event of the fold's
challenge), nor the statement from a circuit for the batched ending (it is `open_count` after
`flat_batched_count`, as `flat_sound` is after `flat_count`). -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Spine (coinPairs two_stage_weighted_le length_tuples_eq length_filter_or_le)
open Dsig.Compiler.SlabCircuit (SlabCircuit)

set_option autoImplicit false

/-! ## The counting rule -/

section rule

variable {α : Type}

theorem filter_false_length (L : List α) : (L.filter fun _ => false).length = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ _ => simp

/-- **One counted run bounds the sequence.** `acc p x`: the run accepts with true claims on its
own challenges `x` after the earlier challenges `p`. If for every `p ∈ S^a` that holds on at most
`X |S|^n / |S|` of the `x ∈ S^n`, then over all `a + n + b` challenges it holds on at most
`X |S|^(a + n + b) / |S|`. -/
theorem count_at (S : List α) (a n b X : Nat) (acc : List α → List α → Bool)
    (h : ∀ p, p ∈ tuples S a → ((tuples S n).filter (acc p)).length * S.length ≤ X * S.length ^ n) :
    ((tuples S (a + n + b)).filter fun c => acc (c.take a) ((c.drop a).take n)).length * S.length
      ≤ X * S.length ^ (a + n + b) := by
  have h1 : ((tuples S (a + n)).filter fun c => acc (c.take a) ((c.drop a).take n)).length * S.length
      ≤ (0 + X) * S.length ^ (a + n) := by
    refine count_compose S a n 0 X (fun _ => false) _ (by rw [filter_false_length]; simp)
      (fun p hp _ => ?_)
    have hpl : p.length = a := tuples_length S a p hp
    refine Nat.le_trans (Nat.le_of_eq ?_) (h p hp)
    congr 2
    apply List.filter_congr
    intro s hs
    have hsl : s.length = n := tuples_length S n s hs
    rw [List.take_append_of_le_length (Nat.le_of_eq hpl.symm), List.take_of_length_le (Nat.le_of_eq hpl),
      List.drop_append_of_le_length (Nat.le_of_eq hpl.symm), List.drop_of_length_le (Nat.le_of_eq hpl),
      List.nil_append, List.take_of_length_le (Nat.le_of_eq hsl)]
  have h2 := count_compose S (a + n) b (0 + X) 0
    (fun c => acc (c.take a) ((c.drop a).take n))
    (fun c => acc (c.take a) ((c.drop a).take n)) h1 (fun p hp hA => by
      have hpl : p.length = a + n := tuples_length S _ p hp
      have e : ∀ s : List α, acc ((p ++ s).take a) (((p ++ s).drop a).take n) = false := by
        intro s
        rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        exact hA
      rw [List.filter_congr (fun s _ => e s), filter_false_length]
      simp)
  simpa using h2

/-- A union over a list of events, each counted. -/
theorem any_count {β M : Type} (L : List β) (ms : List M) (f : M → β → Bool) (K B : Nat)
    (h : ∀ m, m ∈ ms → (L.filter (f m)).length * K ≤ B) :
    (L.filter fun c => ms.any fun m => f m c).length * K ≤ ms.length * B := by
  induction ms with
  | nil => simp [filter_false_length]
  | cons m ms ih =>
    have h1 := h m List.mem_cons_self
    have h2 := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hor : (L.filter fun c => (m :: ms).any fun m => f m c).length
        ≤ (L.filter (f m)).length + (L.filter fun c => ms.any fun m => f m c).length := by
      simp only [List.any_cons]
      exact length_filter_or_le L _ _
    calc (L.filter fun c => (m :: ms).any fun m => f m c).length * K
        ≤ ((L.filter (f m)).length + (L.filter fun c => ms.any fun m => f m c).length) * K :=
          Nat.mul_le_mul_right _ hor
      _ = (L.filter (f m)).length * K + (L.filter fun c => ms.any fun m => f m c).length * K :=
          Nat.add_mul _ _ _
      _ ≤ B + ms.length * B := Nat.add_le_add h1 h2
      _ = (m :: ms).length * B := by rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **A counted sequence, then the opening.** `L` the sequence's challenge tuples (`P` of them),
`good m c`: the sequence accepts at `c` and what it hands the opening is true of member `m`'s
table, on at most `Z P / K` of `L` for each member (`hgood`); `acc (c, ω)`: the sequence and the
opening both accept. If, at every `c` where no member is good, the opening accepts on at most
`No / D` of its coins (`hacc`), then both accept on at most `l Z / K + No / D` of the pairs. -/
theorem open_count {β M Ω : Type} (L : List β) (K P : Nat) (hL : L.length = P) (members : List M)
    (good : M → β → Bool) (Z : Nat)
    (hgood : ∀ m, m ∈ members → (L.filter (good m)).length * K ≤ Z * P)
    (Ωs : List Ω) (acc : β × Ω → Bool) (No D : Nat)
    (hacc : ∀ c, c ∈ L → (∀ m, m ∈ members → good m c = false) →
      (Ωs.filter fun ω => acc (c, ω)).length * D ≤ No * Ωs.length) :
    ((coinPairs L Ωs).filter acc).length * (D * K)
      ≤ (members.length * Z * D + No * K) * (P * Ωs.length) := by
  have hB := any_count L members good K (Z * P) hgood
  have h := two_stage_weighted_le L Ωs (fun c => members.any fun m => good m c) acc
    (L.filter fun c => members.any fun m => good m c).length No D (Nat.le_refl _)
    (fun c hc hbad => hacc c hc fun m hm => by
      cases hg : good m c with
      | false => rfl
      | true =>
        have : (members.any fun m => good m c) = true := List.any_eq_true.mpr ⟨m, hm, hg⟩
        rw [this] at hbad
        cases hbad)
  rw [hL] at h
  calc ((coinPairs L Ωs).filter acc).length * (D * K)
      = (((coinPairs L Ωs).filter acc).length * D) * K := by rw [Nat.mul_assoc]
    _ ≤ (((L.filter fun c => members.any fun m => good m c).length * D + P * No) * Ωs.length) * K :=
        Nat.mul_le_mul_right _ h
    _ = ((L.filter fun c => members.any fun m => good m c).length * K * D + P * No * K) * Ωs.length := by
        simp only [Nat.add_mul]; ac_rfl
    _ ≤ (members.length * (Z * P) * D + P * No * K) * Ωs.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _)
    _ = (members.length * Z * D + No * K) * (P * Ωs.length) := by
        simp only [Nat.add_mul]; ac_rfl

/-- `open_count` on a small instance, every hypothesis by evaluation: four challenge values, the
sequence good at one; four opening coins, the opening accepting what it should not at one. The
rule gives `1/4 + 1/4` of the sixteen pairs. -/
example : ((coinPairs (List.range 4) (List.range 4)).filter fun p => p.1 == 0 || p.2 == 0).length * (4 * 4)
    ≤ (1 * 1 * 4 + 1 * 4) * (4 * 4) :=
  open_count (List.range 4) 4 4 (by decide) [()] (fun _ c => c == 0) 1 (by decide) (List.range 4)
    (fun p => p.1 == 0 || p.2 == 0) 1 4 (by decide)

/-- On that instance seven of the sixteen pairs accept; the rule's eight counts the pair where both
events hold twice. -/
example : ((coinPairs (List.range 4) (List.range 4)).filter fun p => p.1 == 0 || p.2 == 0).length = 7 := by
  decide

/-- `count_at`'s bound is attained: over `S = {false, true}` with one challenge before, one of the
run's own and one after, a run that accepts on exactly one of its two challenges gives exactly
`1 · |S|^3 / |S|` tuples. -/
example : ((tuples [false, true] (1 + 1 + 1)).filter fun c => (c.drop 1).take 1 == [true]).length * 2
    = 1 * 2 ^ (1 + 1 + 1) := by decide

end rule

/-! ## The flat sequence as a game on the challenges -/

section flat

variable {F : Type} [LawfulField F]

/-- **The flat sequence's environment at every challenge tuple.** `E c` gives each run its
statement words, its prover's messages and its challenges when the whole proof's challenges are
`c`; the flat statement's words do not depend on `c`. (A prover strategy and the slicing of `c`
into the runs' challenges make one: run `k`'s environment at `c` has the challenges of `c` from
its offset on and the messages the strategy sends after the challenges before that offset.) -/
structure Game (F : Type) [LawfulField F] where
  E : List F → FlatEnv F
  hw : ∀ c, (E c).w = (E []).w

/-- The number of runs (flat word `2`). -/
def Game.nRuns (G : Game F) : Nat := (idx 0 ((G.E []).w 2)).length

theorem Game.runs_length (G : Game F) (c : List F) : (runs (G.E c)).length = G.nRuns := by
  simp only [runs, List.length_map, Game.nRuns, G.hw c]

variable [DecidableEq F]

/-- Every claim of the list is true of the table `T`: its value is `T`'s multilinear extension at
its point. -/
def holdsAll (T : Nat → F) (cs : List (List F × F)) : Bool :=
  cs.all fun cl => decide (Twist.mle T cl.1 = cl.2)

/-- Run `j` accepts at the challenges `c` and every claim collected from it is true of `T`. -/
noncomputable def runAccTrue (G : Game F) (T : Nat → F) (c : List F) (j : Nat) : Bool :=
  match (runs (G.E c))[j]? with
  | some rr => rr.out.ok && holdsAll T rr.claims
  | none => false

/-- The flat verifier accepts at the challenges `c` and every collected claim is true of `T`. -/
noncomputable def accTrue (G : Game F) (T : Nat → F) (c : List F) : Bool :=
  (FlatC.verify (T := MTk (G.E c)) FlatSt.init).ok &&
    holdsAll T (FlatC.verify (T := MTk (G.E c)) FlatSt.init).claims

/-- **Run `j` is counted for the table `T`**, with `a` challenges before it and `n` of its own:
what it does depends on no later challenge, and for every value `p` of the earlier challenges, it
accepts with every claim collected from it true of `T` on at most `X |S|^n / |S|` of its own
challenges `x ∈ S^n`.

Discharged, when run `j`'s relation fails on `T`, by its receiver's soundness theorem at the
environment `p` fixes, together with the link from the run's collected claims to the claim that
theorem returns (the module documentation names what that link needs). -/
def RunCounted (G : Game F) (T : Nat → F) (S : List F) (j a n X : Nat) : Prop :=
  (∀ p x y : List F, p.length = a → x.length = n →
    runAccTrue G T (p ++ x ++ y) j = runAccTrue G T (p ++ x) j) ∧
  ∀ p, p ∈ tuples S a →
    ((tuples S n).filter fun x => runAccTrue G T (p ++ x) j).length * S.length ≤ X * S.length ^ n

/-- Every run accepts at the challenges `c` and every collected claim is true of `T` (what
`accTrue` is when the claims are opened directly, and the first half of the batched ending). -/
noncomputable def midAccTrue (G : Game F) (T : Nat → F) (c : List F) : Bool :=
  (runs (G.E c)).all (·.out.ok) && holdsAll T ((runs (G.E c)).flatMap (·.claims))

/-- Every run accepted with every collected claim true: run `j` accepted with its own true. -/
theorem mid_run (G : Game F) (T : Nat → F) (c : List F) (j : Nat) (hj : j < G.nRuns)
    (h : midAccTrue G T c = true) : runAccTrue G T c j = true := by
  have hjl : j < (runs (G.E c)).length := by rw [G.runs_length]; exact hj
  unfold midAccTrue at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hall, hcs⟩ := h
  have hmem := List.getElem_mem hjl
  unfold runAccTrue
  rw [List.getElem?_eq_getElem hjl]
  simp only [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mp hall _ hmem, ?_⟩
  unfold holdsAll at hcs ⊢
  rw [List.all_eq_true] at hcs ⊢
  intro cl hclm
  exact hcs cl (List.mem_flatMap.mpr ⟨_, hmem, hclm⟩)

/-- **The runs with a counted one.** If run `j` is counted for `T`, the challenge tuples on which
every run accepts and every collected claim is true of `T` are at most `X |S|^(a + n + b) / |S|`. -/
theorem mid_count (G : Game F) (T : Nat → F) (S : List F) (j a n b X : Nat) (hj : j < G.nRuns)
    (hrun : RunCounted G T S j a n X) :
    ((tuples S (a + n + b)).filter (midAccTrue G T)).length * S.length ≤ X * S.length ^ (a + n + b) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun c hc hacc => ?_))
    (count_at S a n b X (fun p x => runAccTrue G T (p ++ x) j) hrun.2)
  have hl : c.length = a + n + b := tuples_length S _ c hc
  have h := mid_run G T c j hj hacc
  have e : c.take a ++ (c.drop a).take n ++ (c.drop a).drop n = c := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hloc := hrun.1 (c.take a) ((c.drop a).take n) ((c.drop a).drop n)
    (by rw [List.length_take]; omega) (by rw [List.length_take, List.length_drop]; omega)
  rw [e] at hloc
  rw [← hloc]
  exact h

/-- An accepted sequence (not the batched ending) with every claim true has every run accepted and
every collected claim true. -/
theorem accTrue_mid (G : Game F) (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true)
    (hend : (G.E []).w 0 ≠ 1) (T : Nat → F) (c : List F) (h : accTrue G T c = true) :
    midAccTrue G T c = true := by
  have hend' : (G.E c).w 0 ≠ 1 := by rw [G.hw c]; exact hend
  obtain ⟨-, hcl, h0, -⟩ := verify_spec (G.E c) (hok c)
  obtain ⟨-, hokv, -⟩ := h0 hend'
  unfold accTrue at h
  rw [Bool.and_eq_true, hokv, hcl, Bool.and_eq_true] at h
  unfold midAccTrue
  rw [Bool.and_eq_true]
  exact ⟨h.1.1, h.2⟩

/-- **The flat sequence with a counted run.** On words the sequence runs (`hok`, the compiled
`wordsOk`, which `verify` checks itself) and not the batched ending (`hend`), if run `j` is counted
for `T`, the challenge tuples on which `FlatC.verify` accepts at the model and every claim it
collected is true of `T` are at most `X |S|^(a + n + b) / |S|`. -/
theorem flat_count (G : Game F) (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true)
    (hend : (G.E []).w 0 ≠ 1) (T : Nat → F) (S : List F) (j a n b X : Nat) (hj : j < G.nRuns)
    (hrun : RunCounted G T S j a n X) :
    ((tuples S (a + n + b)).filter (accTrue G T)).length * S.length ≤ X * S.length ^ (a + n + b) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun c _ hacc =>
    accTrue_mid G hok hend T c hacc)) (mid_count G T S j a n b X hj hrun)

/-! ## The batched ending -/

/-- The flat verifier accepts at the challenges `c` and the reduced claim its claim batch hands to
the opening is true of the committed table `W`. -/
noncomputable def redAccTrue (G : Game F) (W : Nat → F) (c : List F) : Bool :=
  (FlatC.verify (T := MTk (G.E c)) FlatSt.init).ok &&
    match (FlatC.verify (T := MTk (G.E c)) FlatSt.init).reduced with
    | some r => decide (Twist.mle W r.1 = r.2)
    | none => false

/-- **The claim batch is counted**, with `a` challenges before it (the runs') and `nb` of its own,
for the logical table `T` and the committed table `W`: what the runs do depends on none of its
challenges, and for every value `p` of the runs' challenges at which every run accepts and some
collected claim is false of `T`, the sequence accepts with a reduced claim true of `W` on at most
`Y |S|^nb / |S|` of the claim batch's challenges.

Discharged by `ClaimBatchCRun.receive_sound` at the environment `p` fixes (the module
documentation names the link). -/
def BatchCounted (G : Game F) (T W : Nat → F) (S : List F) (a nb Y : Nat) : Prop :=
  (∀ p x : List F, p.length = a →
    (runs (G.E (p ++ x))).all (·.out.ok) = (runs (G.E p)).all (·.out.ok)) ∧
  ∀ p, p ∈ tuples S a → (runs (G.E p)).all (·.out.ok) = true → midAccTrue G T p = false →
    ((tuples S nb).filter fun x => redAccTrue G W (p ++ x)).length * S.length ≤ Y * S.length ^ nb

/-- **The batched flat sequence with a counted run and a counted claim batch.** On words the
sequence runs with the batched ending (`hend`), the challenge tuples (the runs', then the claim
batch's) on which `FlatC.verify` accepts at the model and its reduced claim is true of `W` are at
most `(X + Y) |S|^N / |S|`. -/
theorem flat_batched_count (G : Game F) (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true)
    (hend : (G.E []).w 0 = 1) (T W : Nat → F) (S : List F) (j a n b nb X Y : Nat) (hj : j < G.nRuns)
    (hrun : RunCounted G T S j a n X) (hbatch : BatchCounted G T W S (a + n + b) nb Y) :
    ((tuples S (a + n + b + nb)).filter (redAccTrue G W)).length * S.length
      ≤ (X + Y) * S.length ^ (a + n + b + nb) := by
  refine count_compose S (a + n + b) nb X Y (midAccTrue G T) (redAccTrue G W)
    (mid_count G T S j a n b X hj hrun) (fun p hp hA => ?_)
  have hpl : p.length = a + n + b := tuples_length S _ p hp
  cases hall : (runs (G.E p)).all (·.out.ok) with
  | true => exact hbatch.2 p hp hall hA
  | false =>
    have e : ∀ x : List F, redAccTrue G W (p ++ x) = false := by
      intro x
      have h1 := hbatch.1 p x hpl
      obtain ⟨-, -, -, hb⟩ := verify_spec (G.E (p ++ x)) (hok _)
      have hokv := (hb (by rw [G.hw]; exact hend)).1
      unfold redAccTrue
      rw [hokv, h1, hall]
      rfl
    rw [List.filter_congr (fun x _ => e x), filter_false_length]
    simp

/-! ## Then the opening -/

/-- **The flat sequence, then the opening** (claims opened directly). The committed word's member
tables are `tab m` for `m ∈ members`. If every member has a counted run (`hruns`: its relation
fails there), and the opening, on claims that every member fails, accepts on at most `No / D` of
its coins `Ωs` (`hopen`), then the pairs of challenges and opening coins on which the sequence
accepts at the model and the opening accepts the claims it collected are at most
`(l X / |S| + No / D)` of the `|S|^N |Ωs|` pairs, `l` the number of members and `X` a bound on
every run's numerator. -/
theorem flat_opening_count (G : Game F) (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true)
    (hend : (G.E []).w 0 ≠ 1) (S : List F) (N X : Nat) {M Ω : Type} (members : List M)
    (tab : M → Nat → F)
    (hruns : ∀ m, m ∈ members → ∃ j a n b, a + n + b = N ∧ j < G.nRuns ∧ RunCounted G (tab m) S j a n X)
    (Ωs : List Ω) (openAcc : List (List F × F) → Ω → Bool) (No D : Nat)
    (hopen : ∀ cs, (∀ m, m ∈ members → holdsAll (tab m) cs = false) →
      (Ωs.filter (openAcc cs)).length * D ≤ No * Ωs.length) :
    ((coinPairs (tuples S N) Ωs).filter fun p =>
        (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).ok &&
          openAcc (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).claims p.2).length * (D * S.length)
      ≤ (members.length * X * D + No * S.length) * (S.length ^ N * Ωs.length) := by
  refine open_count (tuples S N) S.length (S.length ^ N) (length_tuples_eq S N) members
    (fun m c => accTrue G (tab m) c) X (fun m hm => ?_) Ωs _ No D (fun c _ hbad => ?_)
  · obtain ⟨j, a, n, b, hN, hj, hrun⟩ := hruns m hm
    subst hN
    exact flat_count G hok hend (tab m) S j a n b X hj hrun
  · cases hv : (FlatC.verify (T := MTk (G.E c)) FlatSt.init).ok with
    | false =>
      simp only [hv, Bool.false_and]
      rw [filter_false_length]
      simp
    | true =>
      simp only [hv, Bool.true_and]
      refine hopen (FlatC.verify (T := MTk (G.E c)) FlatSt.init).claims fun m hm => ?_
      have hm' := hbad m hm
      unfold accTrue at hm'
      rw [hv, Bool.true_and] at hm'
      exact hm'

/-- **From a circuit with no witness.** `Rel j T` is run `j`'s relation on the table `T`. If on
every member table the relations of all runs give a witness of the circuit (`hplan`), and a run
whose relation fails on a member is counted there (`hrun`), then for a circuit and public words
with no witness the flat sequence and the opening accept together on at most
`(l X / |S| + No / D)` of the pairs of challenges and opening coins.

`hplan` is the plan's correctness, `hrun` the receivers' theorems in the sequence's terms, `hopen`
the opening's theorem; the module documentation says where each stands. -/
theorem flat_sound (G : Game F) (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true)
    (hend : (G.E []).w 0 ≠ 1) (S : List F) (N X : Nat) {M Ω : Type} (members : List M)
    (tab : M → Nat → F) (circuit : SlabCircuit) (pub : List (BitVec 64))
    (Rel : Nat → (Nat → F) → Prop)
    (hplan : ∀ m, m ∈ members → (∀ j, j < G.nRuns → Rel j (tab m)) → ∃ w, circuit.Sat pub w)
    (hrun : ∀ m, m ∈ members → ∀ j, j < G.nRuns → ¬ Rel j (tab m) →
      ∃ a n b, a + n + b = N ∧ RunCounted G (tab m) S j a n X)
    (Ωs : List Ω) (openAcc : List (List F × F) → Ω → Bool) (No D : Nat)
    (hopen : ∀ cs, (∀ m, m ∈ members → holdsAll (tab m) cs = false) →
      (Ωs.filter (openAcc cs)).length * D ≤ No * Ωs.length)
    (hunsat : ¬ ∃ w, circuit.Sat pub w) :
    ((coinPairs (tuples S N) Ωs).filter fun p =>
        (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).ok &&
          openAcc (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).claims p.2).length * (D * S.length)
      ≤ (members.length * X * D + No * S.length) * (S.length ^ N * Ωs.length) := by
  refine flat_opening_count G hok hend S N X members tab (fun m hm => ?_) Ωs openAcc No D hopen
  have hex : ∃ j, j < G.nRuns ∧ ¬ Rel j (tab m) := Classical.byContradiction fun hno =>
    hunsat (hplan m hm fun j hj => Classical.byContradiction fun hr => hno ⟨j, hj, hr⟩)
  obtain ⟨j, hj, hr⟩ := hex
  obtain ⟨a, n, b, hN, hc⟩ := hrun m hm j hj hr
  exact ⟨j, a, n, b, hN, hj, hc⟩

end flat

#assert_std_axioms count_at any_count open_count mid_run mid_count accTrue_mid flat_count flat_batched_count
  flat_opening_count flat_sound

end Dsig.Verifier.FlatCSound
