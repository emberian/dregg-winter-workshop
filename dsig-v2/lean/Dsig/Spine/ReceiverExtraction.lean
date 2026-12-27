import Dsig.Spine.OpeningReceiver
import Dsig.Piop.TwistWideChar2

/-! # Extraction at the two receiver boundaries

The pointer link returns three point claims. Its failure event is on the very
root, claims and query log of the accepted opening. Twist instead batches the
four word values before opening lane claims. Fix the prefix through the second
sum-check and count continuations of that same prefix.
-/

namespace Dsig.Spine.OpeningReceiver

open Dsig.Piop Dsig.BinField
open Dsig.Piop.PointerLink.One
open Dsig.Spine.FiatShamir
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-- The lifted target, host and pointer reads all refer to the same opening.
`placed_of_list` discharges placement by inspecting the bounded decoded list. -/
theorem pointerClaims_of_opening {r : Row} {A : Strategy Output} {p inv : Perm}
    {L : Shape} {T : Tables} {P : Prover E} {a b c : List Bool} {u : List E}
    (placed : Placed r A (pointerReads L T P a b c u) p inv)
    (ok : Accepts p r (A.run p inv).1) (clear : ¬ OpeningFs.FsEvent r A p inv) :
    V.ClaimsHold L T P u := by
  have h := reads_of_not_false placed ok clear
  simp only [pointerReads, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at h
  exact h

/-- Run the existing twelve reductions or exhibit precisely the opening
event charged by `opening_fs_sound_of_proximity`. -/
theorem pointerChain_or_opening_event {r : Row} {A : Strategy Output} {p inv : Perm}
    {L : Shape} {T : Tables} {P : Prover E} {a b c : List Bool} {u : List E}
    (g : E) (G : List E) (valid : L.Valid) (len : u.length = L.N)
    (out : V.Claims E) (run : V.verifyIn L P Twist.binNode u = some out)
    (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (listed : ∀ d ∈ pointerReads L T P a b c u, d.claim ∈ (A.run p inv).1.claims ∧
      d.point.length + d.sel.length = 6 + r.shape.wordVars ∧
      (OpeningFs.closeWords r hr hp
        (OpeningExtract.extract0 r.target.digestBytes r (A.run p inv).2 (A.run p inv).1.root)).all
        d.matchesTable = true)
    (ok : Accepts p r (A.run p inv).1) :
    (chain L T Twist.binNode g G).accepts (finalOut L T) (enc P) ((), ()) u = true ∨
      OpeningFs.FsEvent r A p inv := by
  by_cases err : OpeningFs.FsEvent r A p inv
  · exact .inr err
  · have placed := placed_of_list r hr hp A (pointerReads L T P a b c u) p inv listed
    have accepted := (V.verifyIn_accepts L P Twist.binNode Twist.binExt_char2 u out run).1
    exact .inl (chain_accepts L T Twist.binNode g G P u valid len accepted
      (pointerClaims_of_opening placed ok err))

#assert_std_axioms pointerClaims_of_opening pointerChain_or_opening_event

end Dsig.Spine.OpeningReceiver

namespace Dsig.Piop.Twist.Wide.V

open Dsig.BinField CommRingOps

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Four random batching scalars and six rounds of degree two. Only the
*returned* claims enter this count. No direct evaluations of the three
unbatched words are supplied. -/
theorem stage3_of_lane_batch {R : Type} [LawfulField R] [DecidableEq R]
    (I : WInst R) (P : WProver R) (S : List R) (nd : S.Nodup)
    (node : Nat → R) (n0 : node 0 = zero) (n1 : node 1 = one)
    (nodes : NodesDistinct node (I.cs.length + 3)) (lanes : I.lw.length = 6)
    (p : List R) (hp : p ∈ tuples S I.a3)
    (many : 16 * S.length ^ 10 < ((tuples S 10).filter fun s =>
      decide (G5 I P node (p ++ s))).length * S.length) :
    G3 I P node p := by
  apply Classical.byContradiction
  intro bad
  have failed : decide (G3 I P node p) = false := decide_eq_false bad
  have bound := count_compose S 4 6 4 12
    (fun s => decide (G4 I P node (p ++ s)))
    (fun s => decide (G5 I P node (p ++ s)))
    (stage4 I P node S nd p hp failed) (by
      intro s hs h
      have mem : p ++ s ∈ tuples S I.a4 :=
        PointerLink.One.mem_tuples_append S s 4 hs I.a3 p hp
      simp only [← List.append_assoc]
      exact stage5 I P node S nd n0 n1 nodes lanes (p ++ s) mem h)
  exact Nat.not_le.mpr many bound

/-- The Rust formulas over the deployed field. Subtract every accepting
continuation with a false output claim before applying the lane bound. -/
theorem words_of_rust_batch (I : WInst BinExt320) (P : WProver BinExt320)
    (hd : I.cs.length + 3 ≤ 2 ^ 64) (lanes : I.lw = rustLaneWeights)
    (p : List BinExt320) (hp : p ∈ tuples BinExt320.elems I.a3)
    (many :
      let space := tuples BinExt320.elems 10
      let ok := fun s => decide (AcceptsRs I P binNode (p ++ s))
      let miss := fun s => ok s && !decide (ClaimsHoldRs I P (p ++ s))
      16 * (2 ^ 320) ^ 10 + (space.filter miss).length * 2 ^ 320 <
        (space.filter ok).length * 2 ^ 320) :
    WordsOk I P p := by
  let space := tuples BinExt320.elems 10
  let ok := fun s => decide (AcceptsRs I P binNode (p ++ s))
  let miss := fun s => ok s && !decide (ClaimsHoldRs I P (p ++ s))
  let good := fun s => decide (G5 I P binNode (p ++ s))
  have nd : NodesDistinct binNode (max (I.cs.length + 3) 4) := binNode_distinct _ (by omega)
  have sub := length_filter_mono space ok (fun s => good s || miss s) (by
    intro s _ hs
    apply (Bool.or_eq_true _ _).mpr
    by_cases h : ClaimsHoldRs I P (p ++ s)
    · exact .inl (decide_eq_true ⟨(acceptsRs_iff I P binNode binExt_char2 nd _).mp
        (of_decide_eq_true hs), (claimsHoldRs_iff I P binExt_char2 _).mp h⟩)
    · exact .inr (by simp only [miss, hs, decide_eq_false h, Bool.not_false, Bool.and_self]))
  have count := Nat.mul_le_mul_right (2 ^ 320)
    (Nat.le_trans sub (Dsig.Spine.length_filter_or_le space good miss))
  rw [Nat.add_mul] at count
  refine (stage3_of_lane_batch I P _ BinExt320.nodup_elems binNode binNode_zero binNode_one
    (binNode_distinct _ hd) (by rw [lanes]; rfl) p hp ?_).2.1
  rw [BinExt320.length_elems]
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le many count)

/-- Return to the actual prefix used by the first sum-check. Both the word
and address link values there are fixed before the lane challenges. -/
theorem batched_eq_of_lane_batch {R : Type} [LawfulField R] [DecidableEq R]
    (I : WInst R) (P : WProver R) (S : List R) (nd : S.Nodup)
    (node : Nat → R) (n0 : node 0 = zero) (n1 : node 1 = one)
    (nodes : NodesDistinct node (I.cs.length + 3)) (lanes : I.lw.length = 6)
    (u v : List R) (hu : u.length = I.a1) (hp : u ++ v ∈ tuples S I.a3)
    (many : 16 * S.length ^ 10 < ((tuples S 10).filter fun s =>
      decide (G5 I P node (u ++ v ++ s))).length * S.length)
    (orth : checkOrthL I P u = true) :
    linComb (mle (I.data.pad I.data.RD) (u.take (I.τ + (I.cs.sum + I.cs.sum))))
        (I.data.tabs.map (fun t => mle t (u.take (I.τ + (I.cs.sum + I.cs.sum)))))
        (u.drop (I.τ + (I.cs.sum + I.cs.sum)))
      = sub (claim1 I P u) (cubeSum (mainTermsW I.cs (rp I u) (rho I u) (sigma I u)
          (batch I u) I.C I.data.vt) (I.cs.sum + I.τ)) := by
  obtain ⟨_, words, links, _⟩ := stage3_of_lane_batch I P S nd node n0 n1 nodes lanes _ hp many
  have enough : I.o1 ≤ u.length := by rw [hu]; exact Nat.le_add_right _ _
  rw [wordsOk_app I P u v enough] at words
  rw [linksOk_app I P u v enough] at links
  exact batched_eq_of_check I P u hu words orth links

#assert_std_axioms stage3_of_lane_batch words_of_rust_batch batched_eq_of_lane_batch

end Dsig.Piop.Twist.Wide.V
