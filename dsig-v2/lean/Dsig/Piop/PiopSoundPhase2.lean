/-
# `Dsig.Piop.PiopSoundPhase2` — `piop_sound` for a descriptor with a second phase

A two-phase run (`zk.rs`, `ZkCommitted::draw_phase2`): the first-phase columns `C1` are bound,
the verifier draws the second-phase challenge `c`, the second-phase public columns are its
function `pub2 c` and the prover binds second-phase committed columns `C2 c`, which may depend on
`c` in any way; then the PIOP runs on the statement at `c` (`SatAt`). Here a run is the challenge
`c` followed by the challenges of `verify` on that statement, the prover's messages being any
function of every challenge drawn before them, `c` included (`RunGood2`).

`piop_sound_phase2`: for every `C1` (fixed before `c`) and every `C2` (a function of `c`),
the accepting runs whose claims hold on the merged columns number at most
`piopErr d / |S| + #{c ∈ S | SatAt c} / |S|` of all runs. In words: a run accepts with probability
at most the PIOP's error plus the probability that the drawn challenge is one at which the
committed first phase extends to a satisfying assignment. `piop_extract_phase2` is the
knowledge form: more accepting runs than `piopErr d / |S|` give challenges at which `C1` extends.
-/
import Dsig.Piop.PiopSoundSat
import Dsig.Ir.SecondPhase

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist

set_option autoImplicit false

section Phase2

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor)

/-- **A two-phase run.** The first challenge is the second-phase challenge `c`; the rest is a run
of `verify` on the statement at `c` (public columns `phaseMerge d pub (pub2 c)`) whose claims hold
on the committed columns `phaseMerge d C1 (C2 c)`, against the prover whose messages see `c`. -/
def RunGood2 (pub C1 : TableAssignment) (pub2 C2 : F → TableAssignment) : List F → Bool
  | [] => false
  | c :: u => RunGood ι (fun pre k => P (c :: pre) k) d (phaseMerge d pub (pub2 c))
      (phaseMerge d C1 (C2 c)) [] u

/-- `Σ_{c ∈ L} f c ≤ |L| A + #{c ∈ L | p c} B` when each `f c` is at most `B` where `p` holds and
`A` elsewhere. -/
theorem sum_le_split (L : List F) (f : F → Nat) (p : F → Bool) (A B : Nat)
    (h : ∀ c ∈ L, f c ≤ if p c then B else A) :
    (L.map f).sum ≤ L.length * A + (L.filter p).length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    have hL := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    cases hp : p a
    · rw [hp] at ha; simp only [Bool.false_eq_true, ite_false] at ha ⊢
      rw [Nat.add_mul]; omega
    · rw [hp] at ha; simp only [ite_true, List.length_cons] at ha ⊢
      rw [Nat.add_mul, Nat.add_mul]; omega

theorem sum_map_mul_right (L : List F) (g : F → Nat) (k : Nat) :
    (L.map g).sum * k = (L.map (fun c => g c * k)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.add_mul, ih]

/-- **Soundness of a two-phase run against `SatAt`.** For a descriptor `validateDescriptor`
accepts, any first-phase public and committed columns `pub`, `C1` (fixed before the challenge),
any second-phase public columns `pub2` and committed columns `C2` (functions of the challenge)
and any prover `P`: the runs on `1 + numChallenges d` challenges from `S` that accept with every
claim holding on the merged columns number at most `piopErr d · |S|^n` plus `|S|^n` for each
challenge `c ∈ S` at which `SatAt d pub pub2 C1 C2 c` holds (`n = numChallenges d`; the statement
bounds that count times `|S|`). -/
theorem piop_sound_phase2 (hι : FpHom ι) (hval : validateDescriptor d = .ok ()) (S : List F)
    (hS : S.Nodup) (pub C1 : TableAssignment) (pub2 C2 : F → TableAssignment) :
    ((tuples S (numChallenges d + 1)).filter (RunGood2 ι P d pub C1 pub2 C2)).length * S.length
      ≤ piopErr d * S.length ^ (numChallenges d + 1)
        + (S.filter (fun c => decide (SatAt d pub pub2 C1 C2 c))).length
          * S.length ^ (numChallenges d + 1) := by
  -- The runs that start with `c` are the runs of `verify` on the statement at `c`.
  have hsplit : ((tuples S (numChallenges d + 1)).filter (RunGood2 ι P d pub C1 pub2 C2)).length
      = (S.map (fun c => ((tuples S (numChallenges d)).filter (RunGood ι (fun pre k => P (c :: pre) k) d
          (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) [])).length)).sum := by
    show ((S.flatMap (fun r => (tuples S (numChallenges d)).map (fun rs => r :: rs))).filter _).length = _
    rw [length_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [List.filter_map, List.length_map]
    rfl
  have hbound : ∀ c ∈ S,
      ((tuples S (numChallenges d)).filter (RunGood ι (fun pre k => P (c :: pre) k) d
          (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) [])).length * S.length
        ≤ if decide (SatAt d pub pub2 C1 C2 c) then S.length ^ (numChallenges d + 1)
          else piopErr d * S.length ^ numChallenges d := by
    intro c _
    by_cases hsat : SatAt d pub pub2 C1 C2 c
    · rw [if_pos (decide_eq_true hsat), Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (filter_tuples_le S _ (numChallenges d))
    · rw [if_neg (by simpa using hsat)]
      exact piop_sound ι (fun pre k => P (c :: pre) k) d _ _ hι hval S hS hsat
  rw [hsplit, sum_map_mul_right]
  refine Nat.le_trans (sum_le_split S _ (fun c => decide (SatAt d pub pub2 C1 C2 c)) _ _ hbound) ?_
  refine Nat.le_of_eq ?_
  rw [Nat.pow_succ]
  ac_rfl

/-- **The knowledge form.** If more than a `piopErr d / |S|` fraction of the two-phase runs
accept with every claim holding on the merged columns, then at some challenge `c ∈ S` the
first-phase columns `C1`, merged with `C2 c` and `pub2 c`, satisfy the descriptor; more
precisely, the challenges at which they do number more than `K` whenever the accepting runs
exceed `piopErr d / |S| + K / |S|`. -/
theorem piop_extract_phase2 (hι : FpHom ι) (hval : validateDescriptor d = .ok ()) (S : List F)
    (hS : S.Nodup) (pub C1 : TableAssignment) (pub2 C2 : F → TableAssignment) (K : Nat)
    (hmany : (piopErr d + K) * S.length ^ (numChallenges d + 1)
      < ((tuples S (numChallenges d + 1)).filter (RunGood2 ι P d pub C1 pub2 C2)).length * S.length) :
    K < (S.filter (fun c => decide (SatAt d pub pub2 C1 C2 c))).length := by
  have h := piop_sound_phase2 ι P d hι hval S hS pub C1 pub2 C2
  refine Nat.lt_of_not_le (fun hle => Nat.not_le.mpr hmany (Nat.le_trans h ?_))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _

end Phase2

end Dsig.Piop.Verifier
