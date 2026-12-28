-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBodyFull
import SolanaLift.Whole.RecordedWeightBatches
import SolanaLift.Whole.RecordedWeightBatchesState
import SolanaLift.Whole.RecordedWeightEmitA
import SolanaLift.Whole.RecordedWeightEmitB
import SolanaLift.Whole.RecordedWeightEmitC
import SolanaLift.Whole.RecordedWeightEmitD
import SolanaLift.Whole.RecordedWeightEmitE
import Dsig.Tooth

/-!
# Equality of the emitted weight with the reference schedule (`Weight.actual = Weight.expected`)

Combines:
- `startState_frontValues` (`RecordedWeightState`)
- `coordinates_at` (`RecordedPoint`)
- `startState_batchState` (`RecordedWeightBatchesState`)
- `step_weightBodyG` (`RecordedWeightBodyFull`)
- `cubeL_val` and `batchL_val` (`RecordedWeightBatches`)
- `Weigh.truthsH_closed` (`OpenWeight`)

The equality uses alignment, column bounds, loaded roots and the verifier's
layout checks. With installation and accepted facts, the final product check
then rules out a weight mismatch.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist RowsSpec
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.OpenSpec (Lay threesOf cubeL batchL noBatch roomOf oodAt gAt)
open SolanaLift.LastProof.Front (rowN hashN readN wireN)
open SolanaLift.LastProof.Sections (pubAt weightAddr)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Static layout and program equality for `ClosingFrame.Listed p` -/

attribute [local irreducible] mainG CutTrace.Fast.mainG fastPair fastBodySteps bodySteps

private theorem listed_fastPair {p : Plan} (hp : ClosingFrame.Listed p) (name : List UInt64) :
    fastPair p name = (fastBodySteps p ++ closeBodyL p (bAtOf p), closeN p (bAtOf p) + 192 * threesOf p) := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  generalize p.cols = cols
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases cols with | none => exact fastPair6 name | some ab => exact fastPair6c ab.1 ab.2 name
  · cases cols with | none => exact fastPair7 name | some ab => exact fastPair7c ab.1 ab.2 name
  · cases cols with | none => exact fastPair8 name | some ab => exact fastPair8c ab.1 ab.2 name
  · cases cols with | none => exact fastPair9 name | some ab => exact fastPair9c ab.1 ab.2 name
  · cases cols with | none => exact fastPair10 name | some ab => exact fastPair10c ab.1 ab.2 name
  · cases cols with | none => exact fastPair17 name | some ab => exact fastPair17c ab.1 ab.2 name
  · cases cols with | none => exact fastPair18 name | some ab => exact fastPair18c ab.1 ab.2 name
  · cases cols with | none => exact fastPair19 name | some ab => exact fastPair19c ab.1 ab.2 name

private theorem emittedOf_eq_body_close {p : Plan} (hp : ClosingFrame.Listed p) (name : List UInt64) :
    (fastPair p name).1 = bodySteps p ++ closeBodyL p (bAtOf p) := by
  rw [bodySteps_eq_fastBodySteps]
  exact congrArg Prod.fst (listed_fastPair hp name)

private theorem listed_fast_ends {p : Plan} (hp : ClosingFrame.Listed p) (name : List UInt64) :
    ((CutTrace.Fast.mainG p name rootTable.size).run { marks := false, partsAt := fParts p }).1.2 =
      closeN p (bAtOf p) + 192 * threesOf p := by
  have h := congrArg Prod.snd (listed_fastPair hp name)
  unfold fastPair at h
  exact h

private theorem listed_env_ends {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) :
    (envOf p cap false).ends = closeN p (bAtOf p) + 192 * threesOf p := by
  unfold envOf built
  let b0 : Build := { marks := false, partsAt := fParts p }
  have h := CutTrace.same_mainG p (circuitName p cap) rootTable.size b0
  rw [show CutTrace.rev b0 = b0 by rfl] at h
  have h1 := congrArg (fun x => x.1.2) h
  change ((mainG p (circuitName p cap) rootTable.size).run b0).1.2 = _
  rw [← h1]
  exact listed_fast_ends hp (circuitName p cap)

/-- Static layout bounds for every `ClosingFrame.Listed p`. -/
private def listedLayoutOk (p : Plan) : Bool :=
  let o := openedOf p
  let B := bAtOf p
  let w := B + 48 * p.n + 24 * 13
  let N := closeN p B
  let L := layoutOf p
  decide (5 ≤ p.k) &&
  decide (6 ≤ p.k) &&
  decide (1 ≤ p.nch) &&
  decide (p.nch ≤ 12) &&
  (List.range p.nch).all (fun i => decide (2 * i < p.k + 5)) &&
  decide (pubAt p + 24 ≤ o.x) &&
  decide (o.x + 24 * p.n ≤ o.spare.1) &&
  decide (o.spare.1 + 24 * o.spare.2 ≤ B) &&
  decide (24 ≤ o.spare.1) &&
  decide (Sections.EndCheck.weight p = w) &&
  decide (cellsN + 48 ≤ N) &&
  (List.range (p.rounds.length - 1)).all (fun i =>
    decide (o.spare.1 + 24 * o.spare.2 ≤ roomOf p L i) &&
    decide (roomOf p L i ≤ oodAt p L i) &&
    decide (roomOf p L i + 8 * (p.rounds[i]!).t ≤ gAt p L i) &&
    decide (oodAt p L i + 24 ≤ gAt p L i) &&
    decide (gAt p L i + 24 ≤ B) &&
    decide (p.bound 1 ≤ p.bound (i + 1)) &&
    decide (p.bound (i + 1) ≤ p.n))

set_option maxRecDepth 25000 in
private theorem listed_layoutOk {p : Plan} (hp : ClosingFrame.Listed p) : listedLayoutOk p = true := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  change listedLayoutOk { q with cols := p.cols } = true
  generalize p.cols = cols
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨a, b⟩ <;> kernel_rfl

private def NoPart (b : Build) : Prop :=
  b.steps.toList.all (fun st => !st.isPart) = true

private theorem keeps_noPart_put {st : Step} (h : st.isPart = false) : KeepsG NoPart (put st) :=
  ⟨fun b hb => by
    unfold NoPart at hb ⊢
    change (b.steps.push st).toList.all (fun s => !s.isPart) = true
    rw [Array.toList_push, List.all_append]
    simp [hb, h]⟩

private theorem keeps_noPart_room {n : Nat} : KeepsG NoPart (room n) :=
  ⟨fun _ hb => hb⟩

private theorem keeps_noPart_copy {d a : Nat} : KeepsG NoPart (copyTo d a) :=
  keeps_noPart_put rfl

private theorem keeps_noPart_mul {d a c : Nat} : KeepsG NoPart (mulTo d a c) :=
  keeps_ite (keeps_noPart_put rfl) (keeps_noPart_put rfl)

private theorem keeps_noPart_add {d a c : Nat} : KeepsG NoPart (addTo d a c) :=
  keeps_noPart_put rfl

private theorem keeps_noPart_sub {d a c : Nat} : KeepsG NoPart (subTo d a c) :=
  keeps_noPart_put rfl

private theorem keeps_noPart_mulAdd {d a c : Nat} : KeepsG NoPart (mulAddTo d a c) :=
  keeps_noPart_put rfl

private theorem keeps_noPart_fMulNew {a c : Nat} : KeepsG NoPart (fMulNew a c) :=
  keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure

private theorem keeps_noPart_fSubNew {a c : Nat} : KeepsG NoPart (fSubNew a c) :=
  keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_sub fun _ => keeps_pure

private theorem keeps_noPart_eqTableNew {x n : Nat} : KeepsG NoPart (eqTableNew x n) :=
  keeps_bind keeps_noPart_room fun _ => keeps_bind (keeps_noPart_put rfl) fun _ => keeps_pure

private theorem keeps_noPart_dotNew {a c n : Nat} : KeepsG NoPart (dotNew a c n) :=
  keeps_bind keeps_noPart_room fun _ => keeps_bind (keeps_noPart_put rfl) fun _ => keeps_pure

private theorem keeps_noPart_eqOf {o a c n : Nat} : KeepsG NoPart (eqOf o a c n) := by
  unfold eqOf
  refine keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mul fun _ =>
      keeps_bind keeps_noPart_add fun _ => keeps_bind keeps_noPart_sub fun _ =>
      keeps_bind keeps_noPart_sub fun _ => keeps_bind keeps_noPart_add fun _ =>
      keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ => keeps_pure

private theorem keeps_noPart_shiftTableG {o n0 cnt : Nat} {a : Nat → Option Nat} {c : Nat → Nat} :
    KeepsG NoPart (shiftTableG o n0 cnt a c) := by
  unfold shiftTableG
  refine keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun i _ => ?_) fun _ => keeps_pure
  cases a i
  · exact keeps_bind keeps_noPart_sub fun _ => keeps_bind keeps_noPart_copy fun _ =>
      keeps_bind keeps_noPart_copy fun _ => keeps_pure
  · exact keeps_bind keeps_noPart_mul fun _ => keeps_bind keeps_noPart_sub fun _ =>
      keeps_bind keeps_noPart_sub fun _ => keeps_bind keeps_noPart_sub fun _ =>
      keeps_bind keeps_noPart_sub fun _ => keeps_bind keeps_noPart_add fun _ => keeps_pure

private theorem keeps_noPart_shiftTo {p : Plan} {o n0 f t amt cnt : Nat} :
    KeepsG NoPart (shiftTo p o n0 f t amt cnt) :=
  keeps_bind keeps_noPart_copy fun _ => keeps_bind keeps_noPart_copy fun _ => keeps_noPart_put rfl

private theorem keeps_noPart_withRooms {α : Type} {g : Gen α} (h : KeepsG NoPart g) :
    KeepsG NoPart (withRooms g) := ⟨fun b hb => h.run b hb⟩

private theorem keeps_noPart_withRoomsAt {α : Type} {g : Gen α} {a n : Nat} (h : KeepsG NoPart g) :
    KeepsG NoPart (withRoomsAt a n g) := by
  refine ⟨fun b hb => ?_⟩
  unfold withRoomsAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have h1 := h.run { b with next := a } hb
  rcases e : StateT.run g { b with next := a } with ⟨x, t⟩
  rw [e] at h1
  dsimp only
  split
  · exact h1
  · exact h.run b hb

private theorem keeps_noPart_hashWeightsG (p : Plan) (one naught gamma x xb blocks zh kappa : Nat) :
    KeepsG NoPart (hashWeightsG p one naught gamma x xb blocks zh kappa) := by
  unfold hashWeightsG
  refine keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_room fun _ =>
    keeps_bind keeps_noPart_shiftTableG fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_shiftTo fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_shiftTo fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_fSubNew fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_sub fun _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_sub fun _ =>
    keeps_bind keeps_noPart_fMulNew fun _ => keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_eqOf fun _ => keeps_bind keeps_noPart_eqOf fun _ =>
    keeps_bind keeps_noPart_eqTableNew fun _ =>
    keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_copy fun _ =>
      keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_add fun _ => keeps_pure) fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_copy fun _ =>
      keeps_ite (keeps_bind keeps_noPart_add fun _ => keeps_pure) keeps_pure) fun _ =>
    keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind (keeps_noPart_put rfl) fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_room fun _ =>
    keeps_bind keeps_noPart_copy fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_shiftTableG fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_list fun ⟨turn, _⟩ _ =>
      keeps_ite (keeps_bind keeps_noPart_mul fun _ => keeps_pure)
        (keeps_bind keeps_noPart_shiftTo fun _ => keeps_bind keeps_noPart_add fun _ =>
          keeps_ite (keeps_bind keeps_noPart_copy fun _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure)
            (keeps_bind keeps_noPart_mul fun _ => keeps_pure))) fun _ =>
    keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_copy fun _ =>
      keeps_bind keeps_noPart_mulAdd fun _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_dotNew fun _ =>
    keeps_bind keeps_noPart_room fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind (keeps_noPart_put rfl) fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_eqTableNew fun _ => keeps_bind keeps_noPart_eqTableNew fun _ =>
    keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind (keeps_forIn_list fun _ _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_mul fun _ => keeps_bind keeps_noPart_copy fun _ =>
    keeps_bind (keeps_forIn_list fun _ _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_shiftTableG fun _ => keeps_bind keeps_noPart_shiftTo fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ => keeps_bind keeps_noPart_eqOf fun _ =>
    keeps_bind keeps_noPart_mul fun _ => keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_fMulNew fun _ => keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ => keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ => keeps_bind keeps_noPart_mul fun _ =>
    keeps_bind keeps_noPart_mul fun _ => keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_fMulNew fun _ => keeps_bind keeps_noPart_add fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ => keeps_bind keeps_noPart_mul fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
    keeps_bind keeps_noPart_fMulNew fun _ => keeps_bind keeps_noPart_mul fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_fMulNew fun _ => keeps_bind keeps_noPart_mulAdd fun _ =>
    keeps_bind keeps_noPart_mulAdd fun _ => ?_
  cases p.cols
  · exact keeps_bind keeps_pure fun _ => keeps_pure
  · exact keeps_bind keeps_noPart_eqTableNew fun _ =>
      keeps_bind keeps_noPart_room fun _ => keeps_bind keeps_noPart_copy fun _ =>
      keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure) fun _ =>
      keeps_bind (keeps_bind keeps_noPart_eqOf fun _ => keeps_bind keeps_noPart_fMulNew fun _ =>
        keeps_bind keeps_noPart_eqOf fun _ => keeps_bind keeps_noPart_mul fun _ =>
        keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ => keeps_pure) fun _ =>
      keeps_bind keeps_noPart_mulAdd fun _ =>
      keeps_bind (keeps_bind keeps_noPart_eqOf fun _ => keeps_bind keeps_noPart_fMulNew fun _ =>
        keeps_bind keeps_noPart_eqOf fun _ => keeps_bind keeps_noPart_mul fun _ =>
        keeps_bind (keeps_forIn_range fun _ _ => keeps_bind keeps_noPart_mul fun _ => keeps_pure) fun _ => keeps_pure) fun _ =>
      keeps_bind keeps_noPart_mulAdd fun _ => keeps_pure

attribute [local irreducible] hashWeightsG

private theorem noPart_hash_tail (p : Plan) (o : Opened) (B : Nat) (bx : Build) :
    let w := B + 48 * p.n + 24 * 13
    let afterA := w + 24 * (118 + 4 * p.nch)
    let g : Gen Unit := withRoomsAt o.spare.1 o.spare.2 do
      let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B (w + 168) (hashN p) (hashN p + 24 * p.n)
      mulTo afterA afterA (pubAt p)
      mulTo afterA afterA (pubAt p)
      mulAddTo w reads afterA
    ((g.run { bx with steps := #[] }).2.steps.toList).all (fun st => !st.isPart) = true :=
  (keeps_noPart_withRoomsAt
    (keeps_bind (keeps_noPart_hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B (B + 48 * p.n + 24 * 13 + 168) (hashN p) (hashN p + 24 * p.n)) fun _ =>
      keeps_bind keeps_noPart_mul fun _ => keeps_bind keeps_noPart_mul fun _ => keeps_noPart_mulAdd)).run
    { bx with steps := #[] } rfl

/-! ## Evaluating `closeBodyL` (cubes + batches) -/

/-- Run all `threesOf p` cubes in `closeBodyL`. -/
private theorem step_allCubes (E : Env) (I : Bytes) (w : Nat) (p : Plan) (B N : Nat) (s : VSt)
    (xs : List Ext) (hlen : xs.length = p.n)
    (hxb : ∀ i, ∀ hi : i < p.n,
      s.elts (B + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
      s.elts (B + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))))
    (hBN : B + 48 * p.n ≤ N) (hw : w + 24 ≤ N) :
    let steps := (List.range (threesOf p)).flatMap fun j => cubeL p B N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j
    let s' := afterSteps E I s steps
    (∀ j, j < threesOf p → ∀ m, m < 8 →
      s'.elts (N + 192 * j + 24 * m) = some (cubeVal xs (p.n - 3 * (threesOf p - j)) m)) ∧
    KeptOut N (N + 24 * (12 * threesOf p)) s s' ∧
    inputs E I w steps s = [] := by
  have haux : ∀ k, k ≤ threesOf p →
      let steps := (List.range k).flatMap fun j => cubeL p B N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j
      let s' := afterSteps E I s steps
      (∀ j, j < k → ∀ m, m < 8 →
        s'.elts (N + 192 * j + 24 * m) = some (cubeVal xs (p.n - 3 * (threesOf p - j)) m)) ∧
      KeptOut N (N + 24 * (12 * threesOf p)) s s' ∧
      inputs E I w steps s = [] := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, keptOut_refl _ _ _, rfl⟩
    | succ k ih =>
      obtain ⟨hprev_c, hprev_k, hprev_i⟩ := ih (by omega)
      let st_k := (List.range k).flatMap fun j => cubeL p B N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j
      let sk := afterSteps E I s st_k
      have hxb_k : ∀ i, ∀ hi : i < p.n,
          sk.elts (B + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
          sk.elts (B + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))) :=
        fun i hi => ⟨(hprev_k.1 _ (by omega)).trans (hxb i hi).1, (hprev_k.1 _ (by omega)).trans (hxb i hi).2⟩
      have hstep := cubeL_val E I w p B N (N + 24 * (8 * threesOf p) + 24 * 4 * k) k sk xs hlen (by omega)
        hxb_k hBN (by omega) hw
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, afterSteps_append, inputs_append']
      refine ⟨?_, ?_, ?_⟩
      · intro j hj m hm
        by_cases hjk : j < k
        · exact (hstep.2.1.1 _ (by omega)).trans (hprev_c j hjk m hm)
        · have : j = k := by omega
          subst this; exact hstep.1 m hm
      · exact keptOut_trans hprev_k (keptOut_mono (by omega) (by omega) hstep.2.1)
      · rw [hprev_i, hstep.2.2]; rfl
  exact haux (threesOf p) (Nat.le_refl _)

/-- Run all `p.rounds.length - 1` opening batches in `closeBodyL`. -/
private theorem step_allBatches (E : Env) (I : Bytes) (w : Nat) (p : Plan) (cap : ByteArray)
    (B N : Nat) (s : VSt) (xs : List Ext)
    (hlen : xs.length = p.n)
    (hends : E.ends = N + 192 * threesOf p)
    (h1 : s.elts cellsN = some one ∧ cellsN + 24 ≤ w)
    (h0 : s.elts (cellsN + 24) = some zero ∧ cellsN + 48 ≤ w)
    (hxb : ∀ i, ∀ hi : i < p.n,
      s.elts (B + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
      s.elts (B + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))))
    (hcubes : ∀ j, j < threesOf p → ∀ m, m < 8 →
      s.elts (N + 192 * j + 24 * m) = some (cubeVal xs (p.n - 3 * (threesOf p - j)) m))
    (hbs : BatchState p cap I s)
    (hord : B + 48 * p.n ≤ w ∧ w + 24 ≤ N)
    (hbl : ∀ i, i + 1 < p.rounds.length →
      let L := layoutOf p
      roomOf p L i + 8 * (p.rounds[i]!).t ≤ w ∧ oodAt p L i + 24 ≤ w ∧ gAt p L i + 24 ≤ w ∧
      p.bound 1 ≤ p.bound (i + 1) ∧ p.bound (i + 1) ≤ p.n) :
    let o := openedOf p
    let steps := (List.range o.batches.length).flatMap fun j =>
      batchL p (cellsN + 24) cellsN B w N (o.batches.getD j noBatch)
        (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j)
    inputs E I w steps s =
      (points p (circuitName p cap) I).batches.map fun bt =>
        (.batch, Opening.batchTerm bt.1 (bt.2.2.1.map fun y => Opening.eqPow y (xs.drop bt.2.2.2))
          (Opening.eqPow bt.2.1 (xs.drop bt.2.2.2))) := by
  let o := openedOf p
  let M0 := N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p)
  have hob_len : o.batches.length = p.rounds.length - 1 := by simp [o, openedOf]
  have haux : ∀ k, k ≤ p.rounds.length - 1 →
      let steps := (List.range k).flatMap fun j =>
        batchL p (cellsN + 24) cellsN B w N (o.batches.getD j noBatch) (M0 + 24 * 6 * j)
      let sk := afterSteps E I s steps
      (∀ z, (z + 24 ≤ w ∨ w + 24 ≤ z) → z + 24 ≤ M0 → sk.elts z = s.elts z) ∧
      (∀ z, z + 8 ≤ w → sk.wds z = s.wds z) ∧
      inputs E I w steps s =
        ((points p (circuitName p cap) I).batches.take k).map fun bt =>
          (.batch, Opening.batchTerm bt.1 (bt.2.2.1.map fun y => Opening.eqPow y (xs.drop bt.2.2.2))
            (Opening.eqPow bt.2.1 (xs.drop bt.2.2.2))) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hke, hkw, hki⟩ := ih (by omega)
      have hk_lt : k + 1 < p.rounds.length := by omega
      let st_k := (List.range k).flatMap fun j =>
        batchL p (cellsN + 24) cellsN B w N (o.batches.getD j noBatch) (M0 + 24 * 6 * j)
      let sk := afterSteps E I s st_k
      let bt_code := o.batches.getD k noBatch
      have hbt_code : bt_code = ⟨gAt p (layoutOf p) k, oodAt p (layoutOf p) k, roomOf p (layoutOf p) k,
          (p.rounds[k]!).t, p.bound (k + 1)⟩ := by
        simp only [bt_code, o, openedOf, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by omega : k < p.rounds.length - 1), Option.map_some, Option.getD_some]
      have hpts_addr : bt_code.points = roomOf p (layoutOf p) k := congrArg (·.points) hbt_code
      have hpts_cnt : bt_code.count = (p.rounds[k]!).t := congrArg (·.count) hbt_code
      obtain ⟨hbi, hsg, hsood, hptlen, hstart, hpts_ex⟩ := hbs.batches k hk_lt
      let bs := (points p (circuitName p cap) I).batches
      let bt := bs[k]'hbi
      -- Extract the list of Nat word values `pts_nat` from `hpts_ex`
      have hchoose : ∀ q, ∃ y, (q < (p.rounds[k]!).t →
          s.wds (roomOf p (layoutOf p) k + 8 * q) = some y ∧ (natToRing y : Ext) = bt.2.2.1.getD q zero) := fun q => by
        by_cases hq : q < (p.rounds[k]!).t
        · obtain ⟨y, hy1, hy2⟩ := hpts_ex q hq; exact ⟨y, fun _ => ⟨hy1, hy2⟩⟩
        · exact ⟨0, fun h => (hq h).elim⟩
      let pts_nat := (List.range (p.rounds[k]!).t).map fun q => Classical.choose (hchoose q)
      have hpts_len : pts_nat.length = (p.rounds[k]!).t := by
        simp only [pts_nat, List.length_map, List.length_range]
      have hpts_spec : ∀ q (hq : q < (p.rounds[k]!).t),
          s.wds (roomOf p (layoutOf p) k + 8 * q) = some (pts_nat[q]'(by omega)) ∧
          (natToRing (pts_nat[q]'(by omega)) : Ext) = bt.2.2.1.getD q zero := fun q hq => by
        simp only [pts_nat, List.getElem_map, List.getElem_range]
        exact Classical.choose_spec (hchoose q) hq
      have hbl_k := hbl k hk_lt
      have hstep := batchL_val E I w p (cellsN + 24) cellsN B N (M0 + 24 * 6 * k) bt_code sk xs bt.1 bt.2.1 pts_nat
        hlen hends (by rw [hbt_code]; exact hbl_k.2.2.2.1) (by rw [hbt_code]; exact hbl_k.2.2.2.2)
        (by rw [hpts_cnt, hpts_len])
        ((hke _ (by omega) (by unfold M0; omega)).trans h0.1)
        ((hke _ (by omega) (by unfold M0; omega)).trans h1.1)
        (by rw [hbt_code]; dsimp only; exact (hke _ (by omega) (by unfold M0; omega)).trans hsg)
        (by rw [hbt_code]; dsimp only; exact (hke _ (by omega) (by unfold M0; omega)).trans hsood)
        (fun q hq => by
          rw [hpts_addr]
          have hq' : q < (p.rounds[k]!).t := hpts_cnt ▸ hq
          exact (hkw _ (by omega)).trans (hpts_spec q hq').1)
        (fun i hi => ⟨(hke _ (by omega) (by unfold M0; omega)).trans (hxb i hi).1,
                      (hke _ (by omega) (by unfold M0; omega)).trans (hxb i hi).2⟩)
        (fun j hj m hm => (hke _ (by omega) (by unfold M0; omega)).trans (hcubes j hj m hm))
        (by unfold M0; omega) (by rw [hbt_code]; dsimp only; unfold M0; omega)
        (by rw [hbt_code]; dsimp only; unfold M0; omega) (by rw [hbt_code]; dsimp only; unfold M0; omega)
        (by unfold M0; omega) (by unfold M0; omega) (by unfold M0; omega)
      have hws_eq : pts_nat.map (fun y => Opening.eqPow (natToRing y) (xs.drop bt_code.start)) =
          bt.2.2.1.map (fun y => Opening.eqPow y (xs.drop bt.2.2.2)) := by
        rw [hbt_code]; dsimp only; rw [← hstart]
        apply List.ext_getElem (by rw [List.length_map, hpts_len, List.length_map, hptlen])
        intro q hq1 _
        simp only [List.getElem_map]
        have hq : q < (p.rounds[k]!).t := by rw [List.length_map, hpts_len] at hq1; exact hq1
        have hring := (hpts_spec q hq).2
        have hbt_q : q < bt.2.2.1.length := by change q < (points p (circuitName p cap) I).batches[k].2.2.1.length; rw [hptlen]; exact hq
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbt_q] at hring
        exact congrArg (Opening.eqPow · (xs.drop bt.2.2.2)) hring
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, afterSteps_append, inputs_append']
      refine ⟨?_, ?_, ?_⟩
      · intro z hzw hzM
        exact (hstep.1 z hzw (by omega)).trans (hke z hzw hzM)
      · intro z hzw
        exact (hstep.2.1 z (by omega) (by unfold M0; omega)).trans (hkw z hzw)
      · rw [hki, hstep.2.2, hws_eq, show bt_code.start = bt.2.2.2 by rw [hbt_code]; exact hstart.symm,
            List.take_succ_eq_append_getElem hbi, List.map_append, List.map_singleton]
  have hfin := haux (p.rounds.length - 1) (Nat.le_refl _)
  have htake : (points p (circuitName p cap) I).batches.take (p.rounds.length - 1) = (points p (circuitName p cap) I).batches := by
    rw [← hbs.len, List.take_length]
  rw [htake] at hfin
  dsimp only
  rw [hob_len]
  exact hfin.2.2

/-! ## Main Theorem: `Weight.actual = Weight.expected` and `no_weight_mismatch` -/

attribute [local irreducible] mainSteps runV beforeClose envOf built weightBodyG weightAddr inputWeight

/-- Every input to the weight accumulator matches the reference schedule for `ClosingFrame.Listed p`. -/
theorem weight_actual_eq_expected_listed {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (roots : LoadedRoots I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    Weight.actual p cap I = Weight.expected p (circuitName p cap) I := by
  let name := circuitName p cap
  let E := envOf p cap false
  let s := startState p cap I
  let o := openedOf p
  let B := bAtOf p
  let w := B + 48 * p.n + 24 * 13
  let N := closeN p B
  let c := Front.coins p name I
  let S := splitOf p name I
  let u := points p name I
  have hok_lay := listed_layoutOk hp
  simp only [listedLayoutOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok_lay
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk5, hk6⟩, hnch1⟩, hnch12⟩, hnch_fit⟩, hx_lo⟩, hsp1⟩, hsp2⟩, hsp24⟩, hw_eq⟩, hcellN⟩, hbl_raw⟩ := hok_lay
  -- Precompute pure arithmetic bounds before heavy proof terms enter the context
  have hcell_pub : cellsN + 48 ≤ pubAt p := by
    have : cellsN = heap + 128 := rfl; have : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
    have : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl; have : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
    have : wireN p = readN p + 24 * (p.k + 9) := rfl; have : pubAt p = wireN p + 24 * (p.k + 9) := rfl; omega
  have hBN : B + 48 * p.n ≤ N := by unfold N closeN; omega
  have hwN : w + 24 ≤ N := by unfold N closeN w; omega
  have hBw : B + 48 * p.n ≤ w := by unfold w; omega
  have hcell_w1 : cellsN + 24 ≤ w := by unfold w; omega
  have hcell_w0 : cellsN + 48 ≤ w := by unfold w; omega
  have hcell_sp1 : cellsN + 24 ≤ o.spare.1 ∨ o.spare.1 + 24 * o.spare.2 ≤ cellsN := .inl (by unfold o; omega)
  have hcell_B1 : cellsN + 24 ≤ B ∨ closeN p B + 24 * hashWeightRooms p ≤ cellsN := .inl (by omega)
  have hcell_N1 : cellsN + 24 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ cellsN := .inl (by omega)
  have hcell_sp0 : cellsN + 24 + 24 ≤ o.spare.1 ∨ o.spare.1 + 24 * o.spare.2 ≤ cellsN + 24 := .inl (by unfold o; omega)
  have hcell_B0 : cellsN + 24 + 24 ≤ B ∨ closeN p B + 24 * hashWeightRooms p ≤ cellsN + 24 := .inl (by omega)
  have hcell_N0 : cellsN + 24 + 24 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ cellsN + 24 := .inl (by omega)
  have hxb_N : ∀ i, i < p.n →
      (B + 48 * i + 24 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ B + 48 * i) ∧
      (B + 48 * i + 24 + 24 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ B + 48 * i + 24) := fun i hi =>
    ⟨.inl (by unfold N closeN; omega), .inl (by unfold N closeN; omega)⟩
  have hbl_bat : ∀ i, i + 1 < p.rounds.length →
      let L := layoutOf p
      roomOf p L i + 8 * (p.rounds[i]!).t ≤ w ∧ oodAt p L i + 24 ≤ w ∧ gAt p L i + 24 ≤ w ∧
      p.bound 1 ≤ p.bound (i + 1) ∧ p.bound (i + 1) ≤ p.n := fun i hi => by
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hrm_g⟩, hood_g⟩, hg_B⟩, hb1⟩, hbn⟩ := hbl_raw i (by omega)
    exact ⟨by unfold w; omega, by unfold w; omega, by unfold w; omega, hb1, hbn⟩
  have hbl_kept : ∀ i, i + 1 < p.rounds.length →
      let L := layoutOf p
      (gAt p L i + 24 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ gAt p L i) ∧
      (gAt p L i + 24 ≤ o.spare.1 ∨ o.spare.1 + 24 * o.spare.2 ≤ gAt p L i) ∧
      (gAt p L i + 24 ≤ B ∨ closeN p B + 24 * hashWeightRooms p ≤ gAt p L i) ∧
      (oodAt p L i + 24 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ oodAt p L i) ∧
      (oodAt p L i + 24 ≤ o.spare.1 ∨ o.spare.1 + 24 * o.spare.2 ≤ oodAt p L i) ∧
      (oodAt p L i + 24 ≤ B ∨ closeN p B + 24 * hashWeightRooms p ≤ oodAt p L i) ∧
      ∀ q, q < (p.rounds[i]!).t →
        (roomOf p L i + 8 * q + 8 ≤ N ∨ N + 24 * (12 * threesOf p) ≤ roomOf p L i + 8 * q) ∧
        (roomOf p L i + 8 * q + 8 ≤ o.spare.1 ∨ o.spare.1 + 24 * o.spare.2 ≤ roomOf p L i + 8 * q) ∧
        (roomOf p L i + 8 * q + 8 ≤ B ∨ closeN p B + 24 * hashWeightRooms p ≤ roomOf p L i + 8 * q) := fun i hi => by
    obtain ⟨⟨⟨⟨⟨⟨hsp_rm, hrm_ood⟩, hrm_g⟩, hood_g⟩, hg_B⟩, _⟩, _⟩ := hbl_raw i (by omega)
    exact ⟨.inl (by unfold N closeN; omega), .inr (by unfold o; omega), .inl (by omega),
           .inl (by unfold N closeN; omega), .inr (by unfold o; omega), .inl (by omega),
           fun q hq => ⟨.inl (by unfold N closeN; omega), .inr (by unfold o; omega), .inl (by omega)⟩⟩
  have hlen_u := (point_sizes_listed hp name I).1
  let X : Weigh.Pt Ext := ⟨u.alpha.take 5, (u.alpha.drop 5).take 6, (u.alpha.drop 5).drop 6⟩
  have hXall : X.all = u.alpha := by simp only [X, Weigh.Pt.all, List.take_append_drop]
  have hwX : X.w.length = 5 := by dsimp only [X]; rw [List.length_take, hlen_u]; unfold Plan.n; omega
  have hpX : X.p.length = 6 := by dsimp only [X]; rw [List.length_take, List.length_drop, hlen_u]; unfold Plan.n; omega
  have hrX : X.r.length = p.k := by dsimp only [X]; rw [List.length_drop, List.length_drop, hlen_u]; unfold Plan.n; omega
  have hfv : FrontValues p name I s := startState_frontValues hp cap I
  have hbs : BatchState p cap I s := startState_batchState hp cap I roots ok
  have hcoords : ∀ i, ∀ h : i < p.n, s.elts (o.x + 24 * i) = some (X.all[i]'(by rw [hXall, hlen_u]; exact h)) := fun i hi => by
    have hc := coordinates_at_listed hp cap I (fun _ _ => []) zero i hi
      (by change i < (points p name I).alpha.length; rw [hlen_u]; exact hi)
    have hidx : (points p name I).alpha[i]'(by rw [hlen_u]; exact hi) =
        X.all[i]'(by rw [hXall, hlen_u]; exact hi) := by
      simp only [hXall]; rfl
    exact hc.trans (congrArg some hidx)
  -- Step 1: evaluate weightBodyG from startState
  let b0 : Build := { next := B, marks := false, partsAt := fParts p }
  have hbody := step_weightBodyG E I p o name (b := b0) (s := s) (X := X)
    hk5 (fun _ => hk6) hnch1 hnch12 hnch_fit hwX hpX hrX
    hx_lo ⟨hsp1, hsp2⟩ hsp24 hfv hcoords
    (fun bx _ _ => noPart_hash_tail p o B bx)
  unfold wpG at hbody
  obtain ⟨t_body, hs_body, hn_body, _, hxb_body, hkb_body, hi_body⟩ := hbody
  have ht_body_eq : primitiveSteps t_body = bodySteps p := by
    unfold bodySteps
    exact congrArg primitiveSteps hs_body.symm
  rw [ht_body_eq] at hxb_body hkb_body hi_body
  let s1 := afterSteps E I s (bodySteps p)
  -- Step 2: evaluate all cubes in closeBodyL
  have hcb := step_allCubes E I w p B N s1 X.all (by rw [hXall, hlen_u]) hxb_body hBN hwN
  let cubeSteps := (List.range (threesOf p)).flatMap fun j => cubeL p B N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j
  let s2 := afterSteps E I s1 cubeSteps
  -- Step 3: evaluate all batches in closeBodyL
  have h1_s2 : s2.elts cellsN = some one :=
    (hcb.2.1.1 _ hcell_N1).trans ((hkb_body.1 _ hcell_sp1 hcell_B1).trans hfv.one)
  have h0_s2 : s2.elts (cellsN + 24) = some zero :=
    (hcb.2.1.1 _ hcell_N0).trans ((hkb_body.1 _ hcell_sp0 hcell_B0).trans hfv.naught)
  have hxb_s2 : ∀ i, ∀ hi : i < p.n,
      s2.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by rw [hXall, hlen_u]; exact hi))) ∧
      s2.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by rw [hXall, hlen_u]; exact hi))
        (CommRingOps.sub one (X.all[i]'(by rw [hXall, hlen_u]; exact hi)))) :=
    fun i hi => ⟨(hcb.2.1.1 _ (hxb_N i hi).1).trans (hxb_body i hi).1,
                 (hcb.2.1.1 _ (hxb_N i hi).2).trans (hxb_body i hi).2⟩
  have hbs_s2 : BatchState p cap I s2 :=
    ⟨hbs.len, fun i hi =>
      let ⟨hbi, hsg, hsood, hptl, hst, hpts⟩ := hbs.batches i hi
      let ⟨hgN, hgSp, hgB, hoN, hoSp, hoB, hqK⟩ := hbl_kept i hi
      ⟨hbi,
        (hcb.2.1.1 _ hgN).trans ((hkb_body.1 _ hgSp hgB).trans hsg),
        (hcb.2.1.1 _ hoN).trans ((hkb_body.1 _ hoSp hoB).trans hsood),
        hptl, hst, fun q hq =>
          let ⟨y, hy, hring⟩ := hpts q hq
          let ⟨hqN, hqSp, hqB⟩ := hqK q hq
          ⟨y, (hcb.2.1.2 _ hqN).trans ((hkb_body.2 _ hqSp hqB).trans hy), hring⟩⟩⟩
  have hbat := step_allBatches E I w p cap B N s2 X.all (by rw [hXall, hlen_u]) (listed_env_ends hp cap)
    ⟨h1_s2, hcell_w1⟩ ⟨h0_s2, hcell_w0⟩
    hxb_s2 hcb.1 hbs_s2 ⟨hBw, hwN⟩ hbl_bat
  -- Step 4: assemble Weight.actual = Weight.expected!
  have haddr : weightAddr p cap = w := by
    have lay := ClosingFrame.layout p hp
    rw [Sections.weightAddr_eq p cap lay, Sections.sentAddr_eq p cap lay]
    exact hw_eq
  have htruths : Dsig.LastProof.truthsH p.k p.nch (eqTab u.alpha) p.cols c = Weigh.closedH p.k p.nch p.cols c X S := by
    rw [← hXall]
    exact Weigh.truthsH_closed (Front.fits p (ClosingFrame.layout p hp) name I bounds) X hwX hpX hrX S
      (by simp [Front.coins, coinsXi]) aligned
  unfold Weight.actual Weight.expected
  rw [haddr, program_eq_fastPair, emittedOf_eq_body_close hp name]
  dsimp only [closeBodyL]
  rw [inputs_append', inputs_append', hi_body, hcb.2.2, List.nil_append, hbat, hXall, htruths]
  rfl

theorem weight_actual_eq_expected {p : Plan} (hp : MultiPlan p) (cap : ByteArray) (I : Bytes)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (roots : LoadedRoots I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    Weight.actual p cap I = Weight.expected p (circuitName p cap) I :=
  weight_actual_eq_expected_listed (listed_of_multi hp) cap I bounds aligned roots ok

/-- No listed accepted verifier run can have a weight mismatch! -/
theorem no_weight_mismatch_listed {p : Plan} (hp : ClosingFrame.Listed p) {cap : ByteArray} {I : Bytes}
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    ¬ WeightMismatch p cap I := by
  intro ⟨_, ne⟩
  have heq := weight_actual_eq_expected_listed hp cap I bounds aligned loaded.roots ok
  have hval : (beforeClose p cap I).val (weightAddr p cap) = inputWeight p (circuitName p cap) I := by
    rw [← actual_val_listed hp cap I, heq, expected_val_listed hp bounds aligned]
  have hpres : ((beforeClose p cap I).elts (weightAddr p cap)).isSome = true :=
    (emitted_product (ClosingFrame.layout p hp) ok hf).1.2.1
  have read : (beforeClose p cap I).elts (weightAddr p cap) =
      some ((beforeClose p cap I).val (weightAddr p cap)) := by
    unfold VSt.val
    generalize (beforeClose p cap I).elts (weightAddr p cap) = opt at hpres ⊢
    cases opt with
    | none => contradiction
    | some _ => rfl
  exact ne (read.trans (congrArg some hval))

theorem no_weight_mismatch {p : Plan} (hp : MultiPlan p) {cap : ByteArray} {I : Bytes}
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    ¬ WeightMismatch p cap I :=
  no_weight_mismatch_listed (listed_of_multi hp) bounds aligned loaded ok hf

/-- Every accepted listed verifier run with installed commitment and defined reads
either exhibits a query collision or produces an accepting oracle transcript. -/
theorem listed_decoded_of_facts {p : Plan} (hp : ClosingFrame.Listed p) {cap : ByteArray} {I : Bytes}
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    collisionAt p cap I ∨ decoded p cap I := by
  by_cases hcol : collisionAt p cap I
  · exact .inl hcol
  · exact .inr ((listed_decoded_iff hp bounds aligned loaded ok hf hcol).mpr
      (no_weight_mismatch_listed hp bounds aligned loaded ok hf))

theorem multi_decoded_of_facts {p : Plan} (hp : MultiPlan p) {cap : ByteArray} {I : Bytes}
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    collisionAt p cap I ∨ decoded p cap I :=
  listed_decoded_of_facts (listed_of_multi hp) bounds aligned loaded ok hf

/-- A missing weight makes the final product check impossible. -/
#tooth tooth_missing_weight : ∀ {p : Plan}, ClosingFrame.Listed p → ∀ (cap : ByteArray) (I : Bytes),
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts →
    (beforeClose p cap I).elts (weightAddr p cap) ≠ none := by
  intro p hp cap I ok hf missing
  have he : ((beforeClose p cap I).elts (weightAddr p cap)).isSome = true :=
    (emitted_product (ClosingFrame.layout p hp) ok hf).1.2.1
  rw [missing] at he
  cases he

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.tooth_missing_weight
  SolanaLift.LastProof.OpeningRun.Weight.weight_actual_eq_expected_listed
  SolanaLift.LastProof.OpeningRun.Weight.weight_actual_eq_expected
  SolanaLift.LastProof.OpeningRun.Weight.no_weight_mismatch_listed
  SolanaLift.LastProof.OpeningRun.Weight.no_weight_mismatch
  SolanaLift.LastProof.OpeningRun.Weight.listed_decoded_of_facts
  SolanaLift.LastProof.OpeningRun.Weight.multi_decoded_of_facts
