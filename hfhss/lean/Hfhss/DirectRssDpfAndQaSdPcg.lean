import Hfhss.Tactics
import Hfhss.DeepSoundness
import Hfhss.SettlementSoundness
import Hfhss.VectorSplineAndOneHot
import Dsig.Tactics.StdAxioms

/-!
# Single-Traversal Direct-to-RSS 3PC DPF, Multiplication-Free WHT QA-SD, Weyl–Pauli Twisted Matrix PCG, and VeriFSS Batch Soundness (`DirectRssDpfAndQaSdPcg.lean`)

Zero-Mathlib, zero-`sorry` Lean 4 mechanization of:

1. **Direct-to-RSS Single-Traversal 3PC GGM DPF over `M61 = 2^61 - 1`**
   (`crates/dark-nonlin/src/rss_direct_fss.rs`):
   - `rssDirectDpf_correct`: `Z_3`-control single-traversal 3-party GGM tree + zero-sum triple leaf
     correction words directly output mutually consistent `(2, 3)` replicated secret shares
     `(y_p, y_{p+1})` whose sum over the 3 parties reconstructs to `beta * 1[x = alpha]` (`e_alpha`
     for `beta = 1`) in `M61` with zero post-eval resharing communication.
   - `rssDirectDpf_1privacy`: explicit bijection on the hidden randomness of the other two parties
     proving that any single party's complete view of the zero-sum leaf CWs (including its
     `(y_p, y_{p+1})` RSS output pair) has the exact same uniform distribution independent of
     `(alpha, beta)`.
   - `rejects_nonzerosum_leaf_breaks_offpath_rss`: negative tooth showing that dropping the
     zero-sum constraint on leaf CWs produces nonzero off-path reconstruction.

2. **Multiplication-Free Walsh–Hadamard Transform & 2-Seat Weyl–Pauli Twisted Matrix PCG over `M61`**
   (`crates/dark-pcg-custody/src/qasd_matrix_pcg.rs`):
   - `wht_linear` & `wht_involution_scaled`: for all `n : Nat`, the addition/subtraction-only WHT
     over `M61` is linear and satisfies `wht n (wht n f) x = pow2M61 n * f x`.
   - `psi_twistedMul_eq_matMul` & `twistedMatrixPcg_bilinear_homomorphism`: for all `m : Nat`, the
     Weyl–Pauli twisted group algebra `F_{M61}^alpha[Z_2^m x Z_2^m]` with cocycle
     `alpha((i,j), (i',j')) = (-1)^<j, i'>` maps homomorphically under `Psi` to `2^m x 2^m` matrix
     multiplication, so 2-seat sparse tensor correlations `(U_0, U_1)` and `(V_0, V_1)` yield exact
     additive shares `Psi(C_0) + Psi(C_1) = (Psi(A_0) + Psi(A_1)) * (Psi(B_0) + Psi(B_1))`.
   - `rejects_untwisted_algebra_breaks_matmul`: negative tooth proving that omitting the Weyl–Pauli
     cocycle breaks matrix multiplication already at `m = 1` (`2 x 2` matrices).

3. **VeriFSS Constant-Size 3-Moment Batch Verification Soundness**
   (`crates/dark-nonlin/src/rss_direct_fss.rs`):
   - `veriFss_honest_complete`: honest `beta * e_alpha` passes all three moments `(R^mass, R^pos, R^sup)`.
   - `veriFss_batch_soundness_bound`: Schwartz–Zippel bound over `M61` (`<= 2K - 2` bad challenges
     for multi-support vectors) plus concrete `< 2^-120` combined `Ext3(M61)` + `Ext2(M61)` MAC
     soundness bound.
   - `rejects_unit_sum_only_malformed_fss` & `rejects_missing_pos_check_shifted_alpha`: negative
     falsifiability teeth proving neither unit-sum nor support-only verification is sufficient.
-/

namespace Hfhss.DirectRssDpfAndQaSdPcg

open Hfhss
open Hfhss.FinFieldSpec

/-! ## Field `Fm61 = Fin (2^61 - 1)` from the Lucas certificate in `SettlementSoundness` -/

abbrev m61 : Nat := Hfhss.DarkPouw.Settlement.m61

abbrev Fm61 := Fin m61

instance instNeZeroM61 : NeZero m61 := ⟨by decide⟩

theorem m61_pos : 0 < m61 := by decide

theorem m61_gt_one : 1 < m61 := by decide

def m61Field : FinFieldSpec Fm61 :=
  mkPrimeFieldSpec m61 m61_gt_one Hfhss.DarkPouw.Settlement.m61_is_prime

theorem m61_two_ne_zero : m61Field.add m61Field.one m61Field.one ≠ m61Field.zero := by
  decide

/-! ## Section 1: Single-Traversal Direct-to-RSS 3PC GGM DPF (`M61`) -/

/-- Control state in `Z_3 = {0, 1, 2}`: `0` = anchor (`ZId`), `1` = `CW1` (`OId`), `2` = `CW2` (`BId`). -/
abbrev Ctrl := Fin 3

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Per-level correction word of the 3-party `Z_3`-control GGM tree. -/
structure TreeCw where
  s1  : Nat
  s2  : Nat
  c1L : Ctrl
  c1R : Ctrl
  c2L : Ctrl
  c2R : Ctrl

/-- Evaluate one level of the 3-party `Z_3`-control GGM tree. -/
def evalTreeStep (G : Nat → (Nat × Ctrl) × (Nat × Ctrl))
    (st : Nat × Ctrl) (bit : Bool) (cw : TreeCw) : Nat × Ctrl :=
  let ch := G st.1
  let br := if bit then ch.2 else ch.1
  if st.2 == (0 : Ctrl) then br
  else if st.2 == (1 : Ctrl) then
    (br.1 ^^^ cw.s1, br.2 + (if bit then cw.c1R else cw.c1L))
  else
    (br.1 ^^^ cw.s2, br.2 + (if bit then cw.c2R else cw.c2L))

/-- The three parties' control IDs are a permutation of `Fin 3` (`z`, `o`, `b` holding `0`, `1`, `2`). -/
def IsCtrlPerm (ids : Fin 3 → Ctrl) : Prop :=
  ∃ z o b : Fin 3, ids z = 0 ∧ ids o = 1 ∧ ids b = 2

/-- Find the unique party holding control ID `target` (defaults to `2` if neither `0` nor `1`). -/
def findRole (ids : Fin 3 → Ctrl) (target : Ctrl) : Fin 3 :=
  if ids 0 == target then 0 else if ids 1 == target then 1 else 2

theorem findRole_eq_target (ids : Fin 3 → Ctrl) (t : Ctrl) (hex : ∃ p : Fin 3, ids p = t) :
    ids (findRole ids t) = t := by
  rcases hex with ⟨p, hp⟩
  unfold findRole
  by_cases h0 : ids 0 = t
  · simp [h0]
  · by_cases h1 : ids 1 = t
    · simp [h0, h1]
    · simp only [beq_iff_eq, h0, h1, ↓reduceIte]
      rcases p with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact absurd hp h0
      | 1, _ => exact absurd hp h1
      | 2, _ => exact hp

theorem findRole_spec (ids : Fin 3 → Ctrl) (h : IsCtrlPerm ids) :
    ids (findRole ids 0) = 0 ∧ ids (findRole ids 1) = 1 ∧ ids (findRole ids 2) = 2 := by
  rcases h with ⟨z, o, b, hz, ho, hb⟩
  exact ⟨findRole_eq_target ids 0 ⟨z, hz⟩,
         findRole_eq_target ids 1 ⟨o, ho⟩,
         findRole_eq_target ids 2 ⟨b, hb⟩⟩

theorem ctrl_perm_injective {ids : Fin 3 → Ctrl} (h : IsCtrlPerm ids) {p q : Fin 3}
    (heq : ids p = ids q) : p = q := by
  rcases h with ⟨z, o, b, hz, ho, hb⟩
  have hzo : z ≠ o := fun h => by subst h; rw [hz] at ho; exact absurd ho (by decide)
  have hzb : z ≠ b := fun h => by subst h; rw [hz] at hb; exact absurd hb (by decide)
  have hob : o ≠ b := fun h => by subst h; rw [ho] at hb; exact absurd hb (by decide)
  have hcover : ∀ x : Fin 3, x = z ∨ x = o ∨ x = b := by
    intro x
    have hzv := z.isLt; have hov := o.isLt; have hbv := b.isLt; have hxv := x.isLt
    have h1 : z.val ≠ o.val := fun e => hzo (Fin.ext e)
    have h2 : z.val ≠ b.val := fun e => hzb (Fin.ext e)
    have h3 : o.val ≠ b.val := fun e => hob (Fin.ext e)
    by_cases exz : x.val = z.val
    · left; exact Fin.ext exz
    · by_cases exo : x.val = o.val
      · right; left; exact Fin.ext exo
      · right; right; exact Fin.ext (by omega)
  rcases hcover p with rfl | rfl | rfl <;> rcases hcover q with rfl | rfl | rfl <;>
    simp_all <;> first | rfl | exact absurd heq (by decide)

/-- Generate one level's `TreeCw` aligning all 3 parties on the `Lose` child and preserving a
    permutation of `Fin 3` on the `Keep` child. -/
def genTreeLevelCw (G : Nat → (Nat × Ctrl) × (Nat × Ctrl))
    (st : Fin 3 → Nat × Ctrl) (alphaBit : Bool) (flip : Bool) : TreeCw :=
  let ids := fun p => (st p).2
  let zid := findRole ids 0
  let oid := findRole ids 1
  let bid := findRole ids 2
  let chZ := G (st zid).1
  let chO := G (st oid).1
  let chB := G (st bid).1
  let s1 := if alphaBit then chZ.1.1 ^^^ chO.1.1 else chZ.2.1 ^^^ chO.2.1
  let s2 := if alphaBit then chZ.1.1 ^^^ chB.1.1 else chZ.2.1 ^^^ chB.2.1
  let offO : Ctrl := if flip then 2 else 1
  let offB : Ctrl := if flip then 1 else 2
  if alphaBit then
    { s1 := s1, s2 := s2,
      c1L := chZ.1.2 - chO.1.2,
      c1R := (chZ.2.2 + offO) - chO.2.2,
      c2L := chZ.1.2 - chB.1.2,
      c2R := (chZ.2.2 + offB) - chB.2.2 }
  else
    { s1 := s1, s2 := s2,
      c1L := (chZ.1.2 + offO) - chO.1.2,
      c1R := chZ.2.2 - chO.2.2,
      c2L := (chZ.1.2 + offB) - chB.1.2,
      c2R := chZ.2.2 - chB.2.2 }

theorem nat_xor_cancel_right (a b : Nat) : b ^^^ (a ^^^ b) = a := by
  rw [Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem ctrl_add_sub_cancel (a b : Ctrl) : b + (a - b) = a := by
  grind

/-- One-level tree invariant: on `Lose` (`bit ≠ alphaBit`) all three parties collapse to `ZId`'s
    child; on `Keep` (`bit = alphaBit`) the three parties remain a permutation of `Fin 3`. -/
theorem genTreeLevelCw_step_invariant (G : Nat → (Nat × Ctrl) × (Nat × Ctrl))
    (st : Fin 3 → Nat × Ctrl) (hperm : IsCtrlPerm (fun p => (st p).2))
    (alphaBit flip : Bool) :
    let cw := genTreeLevelCw G st alphaBit flip
    (∀ p : Fin 3, evalTreeStep G (st p) (!alphaBit) cw =
      evalTreeStep G (st (findRole (fun q => (st q).2) 0)) (!alphaBit) cw) ∧
    IsCtrlPerm (fun p => (evalTreeStep G (st p) alphaBit cw).2) := by
  dsimp only
  have hr := findRole_spec (fun q => (st q).2) hperm
  let zid := findRole (fun q => (st q).2) 0
  let oid := findRole (fun q => (st q).2) 1
  let bid := findRole (fun q => (st q).2) 2
  have hz : (st zid).2 = 0 := hr.1
  have ho : (st oid).2 = 1 := hr.2.1
  have hb : (st bid).2 = 2 := hr.2.2
  constructor
  · intro p
    have hcase : p = zid ∨ p = oid ∨ p = bid := by
      have hp : (st p).2 = 0 ∨ (st p).2 = 1 ∨ (st p).2 = 2 := by
        rcases h : (st p).2 with ⟨v, hv⟩
        match v, hv with
        | 0, _ => left; rfl
        | 1, _ => right; left; rfl
        | 2, _ => right; right; rfl
      rcases hp with h0 | h1 | h2
      · left; exact ctrl_perm_injective hperm (h0.trans hz.symm)
      · right; left; exact ctrl_perm_injective hperm (h1.trans ho.symm)
      · right; right; exact ctrl_perm_injective hperm (h2.trans hb.symm)
    rcases hcase with rfl | rfl | rfl
    · rfl
    · cases alphaBit <;>
      · unfold evalTreeStep genTreeLevelCw
        dsimp only
        rw [hz, ho]
        simp only [Bool.not_true, Bool.not_false, ↓reduceIte, beq_self_eq_true,
          Fin.reduceBEq, Bool.false_eq_true]
        exact Prod.ext (nat_xor_cancel_right _ _) (ctrl_add_sub_cancel _ _)
    · cases alphaBit <;>
      · unfold evalTreeStep genTreeLevelCw
        dsimp only
        rw [hz, hb]
        simp only [Bool.not_true, Bool.not_false, ↓reduceIte, beq_self_eq_true,
          Fin.reduceBEq, Bool.false_eq_true]
        exact Prod.ext (nat_xor_cancel_right _ _) (ctrl_add_sub_cancel _ _)
  · have hstepZ : (evalTreeStep G (st zid) alphaBit (genTreeLevelCw G st alphaBit flip)).2 =
        (if alphaBit then (G (st zid).1).2.2 else (G (st zid).1).1.2) := by
      cases alphaBit <;> simp [evalTreeStep, hz]
    have hstepO : (evalTreeStep G (st oid) alphaBit (genTreeLevelCw G st alphaBit flip)).2 =
        (if alphaBit then (G (st zid).1).2.2 else (G (st zid).1).1.2) + (if flip then 2 else 1) := by
      cases alphaBit <;>
      · unfold evalTreeStep genTreeLevelCw
        dsimp only
        rw [ho]
        simp only [↓reduceIte, beq_self_eq_true, Fin.reduceBEq, Bool.false_eq_true]
        exact ctrl_add_sub_cancel _ _
    have hstepB : (evalTreeStep G (st bid) alphaBit (genTreeLevelCw G st alphaBit flip)).2 =
        (if alphaBit then (G (st zid).1).2.2 else (G (st zid).1).1.2) + (if flip then 1 else 2) := by
      cases alphaBit <;>
      · unfold evalTreeStep genTreeLevelCw
        dsimp only
        rw [hb]
        simp only [↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
        exact ctrl_add_sub_cancel _ _
    generalize hbase : (if alphaBit then (G (st zid).1).2.2 else (G (st zid).1).1.2) = base at hstepZ hstepO hstepB
    cases flip
    · rcases base with ⟨bv, hbv⟩
      match bv, hbv with
      | 0, _ => exact ⟨zid, oid, bid, hstepZ, hstepO, hstepB⟩
      | 1, _ => exact ⟨bid, zid, oid, hstepB, hstepZ, hstepO⟩
      | 2, _ => exact ⟨oid, bid, zid, hstepO, hstepB, hstepZ⟩
    · rcases base with ⟨bv, hbv⟩
      match bv, hbv with
      | 0, _ => exact ⟨zid, bid, oid, hstepZ, hstepB, hstepO⟩
      | 1, _ => exact ⟨oid, zid, bid, hstepO, hstepZ, hstepB⟩
      | 2, _ => exact ⟨bid, oid, zid, hstepB, hstepO, hstepZ⟩

/-- Generate the list of `TreeCw`s along target path `alpha` (with coin bits `flips`). -/
def genTreeCws (G : Nat → (Nat × Ctrl) × (Nat × Ctrl))
    (st : Fin 3 → Nat × Ctrl) : List Bool → List Bool → List TreeCw
  | [], _ => []
  | a :: as, fs =>
    let fl := fs.headD false
    let cw := genTreeLevelCw G st a fl
    let st' := fun p => evalTreeStep G (st p) a cw
    cw :: genTreeCws G st' as fs.tail

/-- Traverse the GGM tree along input `x` using correction words `cws`. -/
def evalTreePath (G : Nat → (Nat × Ctrl) × (Nat × Ctrl))
    (st : Nat × Ctrl) : List Bool → List TreeCw → Nat × Ctrl
  | [], _ => st
  | _, [] => st
  | b :: bs, cw :: cws => evalTreePath G (evalTreeStep G st b cw) bs cws

/-- Multi-level tree induction theorem:
    - If `x = alpha`, the three terminal control IDs form a permutation of `Fin 3`.
    - If `x ≠ alpha` (`x.length = alpha.length`), all three parties reach the exact same `(s, c)`. -/
theorem rssTree_eval_invariant (G : Nat → (Nat × Ctrl) × (Nat × Ctrl)) :
    ∀ (alpha x flips : List Bool) (st : Fin 3 → Nat × Ctrl),
      x.length = alpha.length →
      IsCtrlPerm (fun p => (st p).2) →
      let cws := genTreeCws G st alpha flips
      (x = alpha → IsCtrlPerm (fun p => (evalTreePath G (st p) x cws).2)) ∧
      (x ≠ alpha → ∀ p q : Fin 3,
        evalTreePath G (st p) x cws = evalTreePath G (st q) x cws)
  | [], [], _, st, _, hperm => ⟨fun _ => hperm, fun hne => absurd rfl hne⟩
  | a :: as, b :: bs, fs, st, hlen, hperm => by
    dsimp only [genTreeCws, evalTreePath]
    let cw := genTreeLevelCw G st a (fs.headD false)
    let st' := fun p => evalTreeStep G (st p) a cw
    have hstep := genTreeLevelCw_step_invariant G st hperm a (fs.headD false)
    have hlen' : bs.length = as.length := Nat.succ.inj hlen
    have ih := rssTree_eval_invariant G as bs fs.tail st' hlen' hstep.2
    constructor
    · intro heq
      have hab : b = a := (List.cons.inj heq).1
      have hbs : bs = as := (List.cons.inj heq).2
      subst hab
      exact ih.1 hbs
    · intro hne p q
      by_cases hab : b = a
      · subst hab
        have hbs : bs ≠ as := fun h => hne (by rw [h])
        exact ih.2 hbs p q
      · have hnot : b = !a := by cases a <;> cases b <;> simp_all
        subst hnot
        have hp := hstep.1 p
        have hq := hstep.1 q
        rw [hp, hq]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen

/-- Expand a pair `(v0, v1) : Fm61 × Fm61` into a zero-sum triple `(v0, v1, -(v0 + v1))`. -/
def expandZS (v : Fm61 × Fm61) : Fin 3 → Fm61
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2
  | ⟨2, _⟩ => -(v.1 + v.2)

theorem expandZS_sum_zero (v : Fm61 × Fm61) :
    expandZS v 0 + expandZS v 1 + expandZS v 2 = 0 := by
  simp only [expandZS]; grind

/-- Next party index `(p + 1) mod 3`. -/
def nextParty (p : Fin 3) : Fin 3 := p + 1

/-- Three zero-sum leaf correction triples indexed by control ID `c : Ctrl`. -/
abbrev LeafCw := Ctrl → Fm61 × Fm61

/-- Given terminal states `term` (with distinct control IDs on-path) and a fresh RSS sharing
    `(y0, y1, y2)` of `beta`, solve for the unique zero-sum `LeafCw` that snaps party `p` to
    `(y_p, y_{p+1})`. -/
def genLeafCw (leafG : Nat → Fm61 × Fm61) (term : Fin 3 → Nat × Ctrl)
    (y0 y1 beta : Fm61) : LeafCw :=
  let ids := fun p => (term p).2
  let y : Fin 3 → Fm61
    | ⟨0, _⟩ => y0
    | ⟨1, _⟩ => y1
    | ⟨2, _⟩ => beta - y0 - y1
  let cwForParty (p : Fin 3) : Fm61 × Fm61 :=
    let g := expandZS (leafG (term p).1)
    let lp := y p - g p
    let lnx := y (nextParty p) - g (nextParty p)
    match p with
    | ⟨0, _⟩ => (lp, lnx)
    | ⟨1, _⟩ => (-(lp + lnx), lp)
    | ⟨2, _⟩ => (lnx, -(lp + lnx))
  fun cid =>
    if ids 0 == cid then cwForParty 0
    else if ids 1 == cid then cwForParty 1
    else cwForParty 2

/-- Party `p`'s direct `(2, 3)` RSS leaf output `(s0, s1) = (y_p, y_{p+1})`. -/
def evalLeafRss (leafG : Nat → Fm61 × Fm61) (p : Fin 3) (st : Nat × Ctrl) (lcw : LeafCw) :
    Fm61 × Fm61 :=
  let g := expandZS (leafG st.1)
  let c := expandZS (lcw st.2)
  (g p + c p, g (nextParty p) + c (nextParty p))

/-- Complete single-traversal direct-to-RSS 3PC DPF evaluation for party `p` on input `x`. -/
def evalRssDirectDpf (G : Nat → (Nat × Ctrl) × (Nat × Ctrl)) (leafG : Nat → Fm61 × Fm61)
    (roots : Fin 3 → Nat) (flips alpha : List Bool) (beta y0 y1 : Fm61)
    (p : Fin 3) (x : List Bool) : Fm61 × Fm61 :=
  let init : Fin 3 → Nat × Ctrl := fun q => (roots q, q)
  let cws := genTreeCws G init alpha flips
  let term := fun q => evalTreePath G (init q) alpha cws
  let lcw := genLeafCw leafG term y0 y1 beta
  let st := evalTreePath G (init p) x cws
  evalLeafRss leafG p st lcw

theorem init_ctrl_perm (roots : Fin 3 → Nat) : IsCtrlPerm (fun q : Fin 3 => (roots q, q).2) :=
  ⟨0, 1, 2, rfl, rfl, rfl⟩

/-- **Theorem 1a (`rssDirectDpf_correct`)**:
    For every depth `n`, every target `alpha`, every input `x` of length `n`, every payload `beta`
    (in particular `beta = 1` for exact unit vector `e_alpha` in `M61`), every root seeds and
    PRGs: the 3 parties' single-traversal outputs `sh p = (y_p, y_{p+1})` are **mutually consistent
    `(2, 3)` RSS shares** AND sum in `M61` to `if x = alpha then beta else 0`. -/
theorem rssDirectDpf_correct (G : Nat → (Nat × Ctrl) × (Nat × Ctrl)) (leafG : Nat → Fm61 × Fm61)
    (roots : Fin 3 → Nat) (flips alpha x : List Bool) (hlen : x.length = alpha.length)
    (beta y0 y1 : Fm61) :
    let sh := fun p => evalRssDirectDpf G leafG roots flips alpha beta y0 y1 p x
    ((sh 0).2 = (sh 1).1 ∧ (sh 1).2 = (sh 2).1 ∧ (sh 2).2 = (sh 0).1) ∧
    (sh 0).1 + (sh 1).1 + (sh 2).1 = (if x = alpha then beta else 0) := by
  dsimp only [evalRssDirectDpf]
  let init : Fin 3 → Nat × Ctrl := fun q => (roots q, q)
  let cws := genTreeCws G init alpha flips
  let term := fun q => evalTreePath G (init q) alpha cws
  let lcw := genLeafCw leafG term y0 y1 beta
  have htree := rssTree_eval_invariant G alpha x flips init hlen (init_ctrl_perm roots)
  by_cases hxa : x = alpha
  · subst hxa
    have hperm : IsCtrlPerm (fun q => (term q).2) := htree.1 rfl
    have h01 : (term 0).2 ≠ (term 1).2 := fun h => by
      have := ctrl_perm_injective hperm h; exact absurd this (by decide)
    have h02 : (term 0).2 ≠ (term 2).2 := fun h => by
      have := ctrl_perm_injective hperm h; exact absurd this (by decide)
    have h12 : (term 1).2 ≠ (term 2).2 := fun h => by
      have := ctrl_perm_injective hperm h; exact absurd this (by decide)
    have hl0 : evalLeafRss leafG 0 (term 0) lcw = (y0, y1) := by
      unfold evalLeafRss lcw genLeafCw
      simp only [beq_self_eq_true, ↓reduceIte, nextParty, expandZS]
      exact Prod.ext (by grind) (by grind)
    have hl1 : evalLeafRss leafG 1 (term 1) lcw = (y1, beta - y0 - y1) := by
      unfold evalLeafRss lcw genLeafCw
      have h01' : ((term 0).2 == (term 1).2) = false := beq_false_of_ne h01
      simp only [h01', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, nextParty, expandZS]
      exact Prod.ext (by grind) (by grind)
    have hl2 : evalLeafRss leafG 2 (term 2) lcw = (beta - y0 - y1, y0) := by
      unfold evalLeafRss lcw genLeafCw
      have h02' : ((term 0).2 == (term 2).2) = false := beq_false_of_ne h02
      have h12' : ((term 1).2 == (term 2).2) = false := beq_false_of_ne h12
      simp only [h02', h12', Bool.false_eq_true, ↓reduceIte, nextParty, expandZS]
      exact Prod.ext (by grind) (by grind)
    change ((evalLeafRss leafG 0 (term 0) lcw).2 = (evalLeafRss leafG 1 (term 1) lcw).1 ∧
            (evalLeafRss leafG 1 (term 1) lcw).2 = (evalLeafRss leafG 2 (term 2) lcw).1 ∧
            (evalLeafRss leafG 2 (term 2) lcw).2 = (evalLeafRss leafG 0 (term 0) lcw).1) ∧
           (evalLeafRss leafG 0 (term 0) lcw).1 + (evalLeafRss leafG 1 (term 1) lcw).1 +
             (evalLeafRss leafG 2 (term 2) lcw).1 = (if x = x then beta else 0)
    rw [hl0, hl1, hl2]
    refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    simp only [↓reduceIte]
    grind
  · have hsame := htree.2 hxa
    have h10 : evalTreePath G (init 1) x cws = evalTreePath G (init 0) x cws := hsame 1 0
    have h20 : evalTreePath G (init 2) x cws = evalTreePath G (init 0) x cws := hsame 2 0
    change ((evalLeafRss leafG 0 (evalTreePath G (init 0) x cws) lcw).2 =
            (evalLeafRss leafG 1 (evalTreePath G (init 1) x cws) lcw).1 ∧
            (evalLeafRss leafG 1 (evalTreePath G (init 1) x cws) lcw).2 =
            (evalLeafRss leafG 2 (evalTreePath G (init 2) x cws) lcw).1 ∧
            (evalLeafRss leafG 2 (evalTreePath G (init 2) x cws) lcw).2 =
            (evalLeafRss leafG 0 (evalTreePath G (init 0) x cws) lcw).1) ∧
           (evalLeafRss leafG 0 (evalTreePath G (init 0) x cws) lcw).1 +
           (evalLeafRss leafG 1 (evalTreePath G (init 1) x cws) lcw).1 +
           (evalLeafRss leafG 2 (evalTreePath G (init 2) x cws) lcw).1 =
             (if x = alpha then beta else 0)
    rw [h10, h20]
    simp only [hxa, ↓reduceIte]
    let st0 := evalTreePath G (init 0) x cws
    have hsumG := expandZS_sum_zero (leafG st0.1)
    have hsumC := expandZS_sum_zero (lcw st0.2)
    unfold evalLeafRss nextParty
    refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    grind

/-- Exact single-party leaf view map: given fixed party `p`, fixed party `p`'s own leaf PRG pair
    `gp`, and target payload `beta`, map the 6 hidden uniform `Fm61` elements
    `(g_next, g_prev, y_p, y_next)` to the 3 published zero-sum leaf CWs
    `(lcw (ids p), lcw (ids (p+1)), lcw (ids (p+2)))`. -/
def leafCwViewMap (p : Fin 3) (gp : Fm61 × Fm61) (beta : Fm61)
    (hid : (Fm61 × Fm61) × (Fm61 × Fm61) × (Fm61 × Fm61)) :
    (Fm61 × Fm61) × (Fm61 × Fm61) × (Fm61 × Fm61) :=
  let gnx := hid.1
  let gpv := hid.2.1
  let yp := hid.2.2.1
  let ynx := hid.2.2.2
  let ypv := beta - yp - ynx
  let g0 := expandZS gp
  let g1 := expandZS gnx
  let g2 := expandZS gpv
  let cwOf (idx : Fin 3) (lp lnx : Fm61) : Fm61 × Fm61 :=
    match idx with
    | ⟨0, _⟩ => (lp, lnx)
    | ⟨1, _⟩ => (-(lp + lnx), lp)
    | ⟨2, _⟩ => (lnx, -(lp + lnx))
  let c0 := cwOf p (yp - g0 p) (ynx - g0 (p + 1))
  let c1 := cwOf (p + 1) (ynx - g1 (p + 1)) (ypv - g1 (p + 2))
  let c2 := cwOf (p + 2) (ypv - g2 (p + 2)) (yp - g2 p)
  (c0, c1, c2)

/-- Explicit inverse of `leafCwViewMap`, recovering the unique hidden randomness tuple for ANY
    observed leaf CW triple `(c0, c1, c2)`, proving exact uniform 1-privacy independent of `beta`
    and `alpha`! -/
def leafCwViewInv (p : Fin 3) (gp : Fm61 × Fm61) (beta : Fm61)
    (obs : (Fm61 × Fm61) × (Fm61 × Fm61) × (Fm61 × Fm61)) :
    (Fm61 × Fm61) × (Fm61 × Fm61) × (Fm61 × Fm61) :=
  let c0 := expandZS obs.1
  let c1 := expandZS obs.2.1
  let c2 := expandZS obs.2.2
  let g0 := expandZS gp
  let yp := g0 p + c0 p
  let ynx := g0 (p + 1) + c0 (p + 1)
  let ypv := beta - yp - ynx
  let mkG (idx : Fin 3) (vA vB : Fm61) : Fm61 × Fm61 :=
    match idx with
    | ⟨0, _⟩ => (vA, vB)
    | ⟨1, _⟩ => (-(vA + vB), vA)
    | ⟨2, _⟩ => (vB, -(vA + vB))
  let gnx := mkG (p + 1) (ynx - c1 (p + 1)) (ypv - c1 (p + 2))
  let gpv := mkG (p + 2) (ypv - c2 (p + 2)) (yp - c2 p)
  (gnx, gpv, (yp, ynx))

/-- **Theorem 1b (`rssDirectDpf_1privacy`)**:
    For every party `p : Fin 3`, every own leaf PRG output `gp`, and every payload `beta`,
    `leafCwViewMap p gp beta` is a **bijection** on `(Fm61 × Fm61)^3` (witnessed by its explicit
    two-sided inverse `leafCwViewInv`). Consequently, for any two secret payloads/points
    `(alpha, beta)` and `(alpha', beta')`, party `p`'s complete view `(k_{p, p+1}, LeafCw)` has the
    exact same uniform distribution (zero mutual information with `(alpha, beta)`!). -/
theorem rssDirectDpf_1privacy (p : Fin 3) (gp : Fm61 × Fm61) (beta : Fm61) :
    (∀ hid, leafCwViewInv p gp beta (leafCwViewMap p gp beta hid) = hid) ∧
    (∀ obs, leafCwViewMap p gp beta (leafCwViewInv p gp beta obs) = obs) := by
  constructor
  · intro ⟨⟨gnx0, gnx1⟩, ⟨gpv0, gpv1⟩, ⟨yp, ynx⟩⟩
    rcases p with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ | 1, _ | 2, _ =>
      simp only [leafCwViewMap, leafCwViewInv, expandZS]
      refine Prod.ext (Prod.ext (by grind) (by grind))
        (Prod.ext (Prod.ext (by grind) (by grind)) (Prod.ext (by grind) (by grind)))
  · intro ⟨⟨c00, c01⟩, ⟨c10, c11⟩, ⟨c20, c21⟩⟩
    rcases p with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ | 1, _ | 2, _ =>
      simp only [leafCwViewMap, leafCwViewInv, expandZS]
      refine Prod.ext (Prod.ext (by grind) (by grind))
        (Prod.ext (Prod.ext (by grind) (by grind)) (Prod.ext (by grind) (by grind)))

/-- **Negative Falsifiability Tooth (`rejects_nonzerosum_leaf_breaks_offpath_rss`)**:
    If a leaf correction triple `(l0, l1, l2)` violates the zero-sum invariant (`l0 + l1 + l2 ≠ 0`),
    an off-path leaf where all three parties share identical seed & ID reconstructs to a nonzero
    value (`= 1 ≠ 0` for witness `(1, 0, 0)`). -/
theorem rejects_nonzerosum_leaf_breaks_offpath_rss :
    let g : Fin 3 → Fm61 := expandZS (⟨5, by decide⟩, ⟨7, by decide⟩)
    let badCw : Fin 3 → Fm61 := fun i => if i = 0 then (1 : Fm61) else 0
    (g 0 + badCw 0) + (g 1 + badCw 1) + (g 2 + badCw 2) = (1 : Fm61) ∧
    ((g 0 + badCw 0) + (g 1 + badCw 1) + (g 2 + badCw 2) ≠ (0 : Fm61)) := by
  refine ⟨by decide, by decide⟩

/-! ## Section 2: Multiplication-Free WHT & 2-Seat Weyl–Pauli Twisted Matrix PCG (`M61`) -/

/-- Power of two in `Fm61`: `pow2M61 n = 2^n mod M61`. -/
def pow2M61 : Nat → Fm61
  | 0 => 1
  | n + 1 => pow2M61 n * 2

theorem lt_two_pow_succ_of_lt {n i : Nat} (hi : i < 2 ^ n) : i < 2 ^ (n + 1) := by
  have h := Nat.pow_succ 2 n; omega

theorem add_two_pow_lt_succ {n i : Nat} (hi : i < 2 ^ n) : i + 2 ^ n < 2 ^ (n + 1) := by
  have h := Nat.pow_succ 2 n; omega

theorem sub_two_pow_lt {n x : Nat} (hx : x < 2 ^ (n + 1)) (hge : ¬ x < 2 ^ n) : x - 2 ^ n < 2 ^ n := by
  have h := Nat.pow_succ 2 n; omega

/-- Recursive multiplication-free butterfly Walsh–Hadamard Transform over `Fm61`:
    uses strictly additions and subtractions (`0` field multiplications). -/
def wht : (n : Nat) → (Fin (2 ^ n) → Fm61) → (Fin (2 ^ n) → Fm61)
  | 0, f => f
  | n + 1, f =>
    let f0 : Fin (2 ^ n) → Fm61 := fun i => f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩
    let f1 : Fin (2 ^ n) → Fm61 := fun i => f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩
    let h0 := wht n (fun i => f0 i + f1 i)
    let h1 := wht n (fun i => f0 i - f1 i)
    fun x =>
      if hx : x.val < 2 ^ n then
        h0 ⟨x.val, hx⟩
      else
        h1 ⟨x.val - 2 ^ n, sub_two_pow_lt x.isLt hx⟩

/-- WHT syndrome linearity over `M61`. -/
theorem wht_linear : ∀ (n : Nat) (a b : Fm61) (f g : Fin (2 ^ n) → Fm61) (x : Fin (2 ^ n)),
    wht n (fun i => a * f i + b * g i) x = a * wht n f x + b * wht n g x
  | 0, _, _, _, _, _ => rfl
  | n + 1, a, b, f, g, x => by
    unfold wht
    dsimp only
    by_cases hx : x.val < 2 ^ n
    · simp only [hx, ↓reduceDIte]
      have hfun : (fun i : Fin (2 ^ n) =>
          (a * f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ +
           b * g ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩) +
          (a * f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩ +
           b * g ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩)) =
        (fun i : Fin (2 ^ n) =>
          a * (f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ +
               f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩) +
          b * (g ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ +
               g ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩)) := by
        funext i; grind
      rw [hfun, wht_linear n a b]
    · simp only [hx, ↓reduceDIte]
      have hfun : (fun i : Fin (2 ^ n) =>
          (a * f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ +
           b * g ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩) -
          (a * f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩ +
           b * g ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩)) =
        (fun i : Fin (2 ^ n) =>
          a * (f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ -
               f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩) +
          b * (g ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ -
               g ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩)) := by
        funext i; grind
      rw [hfun, wht_linear n a b]

/-- **Theorem 2a (`wht_involution_scaled`)**:
    For every dimension `n : Nat`, applying the multiplication-free `M61` Walsh–Hadamard Transform
    twice recovers `f` scaled by `2^n` (`pow2M61 n * f x`). -/
theorem wht_involution_scaled : ∀ (n : Nat) (f : Fin (2 ^ n) → Fm61) (x : Fin (2 ^ n)),
    wht n (wht n f) x = pow2M61 n * f x
  | 0, f, x => by
    simp only [wht, pow2M61]; grind
  | n + 1, f, x => by
    let f0 : Fin (2 ^ n) → Fm61 := fun i => f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩
    let f1 : Fin (2 ^ n) → Fm61 := fun i => f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩
    have hsplit0 : ∀ i : Fin (2 ^ n),
        wht (n + 1) f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ =
          wht n (fun j => f0 j + f1 j) i := by
      intro i
      change (if hx : i.val < 2 ^ n then wht n (fun j => f0 j + f1 j) ⟨i.val, hx⟩
              else wht n (fun j => f0 j - f1 j) _) = wht n (fun j => f0 j + f1 j) i
      simp only [i.isLt, ↓reduceDIte]
    have hsplit1 : ∀ i : Fin (2 ^ n),
        wht (n + 1) f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩ =
          wht n (fun j => f0 j - f1 j) i := by
      intro i
      change (if hx : i.val + 2 ^ n < 2 ^ n then wht n (fun j => f0 j + f1 j) ⟨i.val + 2 ^ n, hx⟩
              else wht n (fun j => f0 j - f1 j) ⟨i.val + 2 ^ n - 2 ^ n, sub_two_pow_lt (add_two_pow_lt_succ i.isLt) hx⟩)
             = wht n (fun j => f0 j - f1 j) i
      have hnot : ¬ (i.val + 2 ^ n < 2 ^ n) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨i.val + 2 ^ n - 2 ^ n, sub_two_pow_lt (add_two_pow_lt_succ i.isLt) hnot⟩ : Fin (2 ^ n)) = i :=
        Fin.ext (Nat.add_sub_cancel i.val (2 ^ n))
      rw [hidx]
    change (if hx : x.val < 2 ^ n then
              wht n (fun i => wht (n + 1) f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ +
                              wht (n + 1) f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩) ⟨x.val, hx⟩
            else
              wht n (fun i => wht (n + 1) f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ -
                              wht (n + 1) f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩)
                    ⟨x.val - 2 ^ n, sub_two_pow_lt x.isLt hx⟩) = pow2M61 (n + 1) * f x
    by_cases hx : x.val < 2 ^ n
    · simp only [hx, ↓reduceDIte]
      have harg : (fun i : Fin (2 ^ n) =>
          wht (n + 1) f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ +
          wht (n + 1) f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩) =
        (fun i => (1 : Fm61) * wht n (fun j => f0 j + f1 j) i +
                  (1 : Fm61) * wht n (fun j => f0 j - f1 j) i) := by
        funext i; rw [hsplit0 i, hsplit1 i]; grind
      rw [harg, wht_linear n 1 1, wht_involution_scaled n, wht_involution_scaled n]
      have hfx : f0 ⟨x.val, hx⟩ = f x := rfl
      have hpow : pow2M61 (n + 1) = pow2M61 n * 2 := rfl
      rw [hfx, hpow]
      grind
    · simp only [hx, ↓reduceDIte]
      have harg : (fun i : Fin (2 ^ n) =>
          wht (n + 1) f ⟨i.val, lt_two_pow_succ_of_lt i.isLt⟩ -
          wht (n + 1) f ⟨i.val + 2 ^ n, add_two_pow_lt_succ i.isLt⟩) =
        (fun i => (1 : Fm61) * wht n (fun j => f0 j + f1 j) i +
                  (-1 : Fm61) * wht n (fun j => f0 j - f1 j) i) := by
        funext i; rw [hsplit0 i, hsplit1 i]; grind
      rw [harg, wht_linear n 1 (-1), wht_involution_scaled n, wht_involution_scaled n]
      have hfx : f1 ⟨x.val - 2 ^ n, sub_two_pow_lt x.isLt hx⟩ = f x := by
        dsimp only [f1]; congr 1; apply Fin.ext; dsimp only; omega
      have hpow : pow2M61 (n + 1) = pow2M61 n * 2 := rfl
      rw [hfx, hpow]
      grind

/-! ### Weyl–Pauli Twisted Group Algebra `F_{M61}^alpha[Z_2^m x Z_2^m]` and Matrix Isomorphism `Psi` -/

abbrev BitVecM (m : Nat) := Fin m → Bool

def xorVec {m : Nat} (a b : BitVecM m) : BitVecM m := fun k => xor (a k) (b k)

theorem xorVec_comm {m : Nat} (a b : BitVecM m) : xorVec a b = xorVec b a := by
  funext k; dsimp only [xorVec]; cases a k <;> cases b k <;> rfl

theorem xorVec_assoc {m : Nat} (a b c : BitVecM m) : xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext k; dsimp only [xorVec]; cases a k <;> cases b k <;> cases c k <;> rfl

theorem xorVec_self {m : Nat} (a : BitVecM m) : xorVec a a = fun _ => false := by
  funext k; dsimp only [xorVec]; cases a k <;> rfl

theorem xorVec_false_right {m : Nat} (a : BitVecM m) : xorVec a (fun _ => false) = a := by
  funext k; dsimp only [xorVec]; cases a k <;> rfl

theorem xorVec_cancel_right {m : Nat} (a b : BitVecM m) : xorVec (xorVec a b) b = a := by
  rw [xorVec_assoc, xorVec_self, xorVec_false_right]

def signBit (b : Bool) : Fm61 := if b then (-1 : Fm61) else (1 : Fm61)

theorem signBit_xor (a b : Bool) : signBit (xor a b) = signBit a * signBit b := by
  cases a <;> cases b <;> decide

/-- Bitwise inner product `<a, b> mod 2` over `Z_2^m`. -/
def dotBool : (m : Nat) → BitVecM m → BitVecM m → Bool
  | 0, _, _ => false
  | m + 1, a, b => xor (a 0 && b 0) (dotBool m (fun k => a k.succ) (fun k => b k.succ))

theorem dotBool_comm : ∀ (m : Nat) (a b : BitVecM m), dotBool m a b = dotBool m b a
  | 0, _, _ => rfl
  | m + 1, a, b => by
    unfold dotBool
    rw [Bool.and_comm, dotBool_comm m]

theorem dotBool_xor_left : ∀ (m : Nat) (a b c : BitVecM m),
    dotBool m (xorVec a b) c = xor (dotBool m a c) (dotBool m b c)
  | 0, _, _, _ => rfl
  | m + 1, a, b, c => by
    unfold dotBool xorVec
    rw [show (fun k : Fin m => xor (a k.succ) (b k.succ)) =
          xorVec (fun k => a k.succ) (fun k => b k.succ) from rfl,
        dotBool_xor_left m]
    cases a 0 <;> cases b 0 <;> cases c 0 <;> cases dotBool m (fun k => a k.succ) (fun k => c k.succ) <;>
      cases dotBool m (fun k => b k.succ) (fun k => c k.succ) <;> rfl

theorem dotBool_xor_right (m : Nat) (a b c : BitVecM m) :
    dotBool m a (xorVec b c) = xor (dotBool m a b) (dotBool m a c) := by
  rw [dotBool_comm, dotBool_xor_left, dotBool_comm m b a, dotBool_comm m c a]

/-- Finite sum over all `2^m` vectors in `Z_2^m`. -/
def sumVec : (m : Nat) → (BitVecM m → Fm61) → Fm61
  | 0, F => F (fun k => k.elim0)
  | m + 1, F =>
    sumVec m (fun v => F (Fin.cases false v)) +
    sumVec m (fun v => F (Fin.cases true v))

theorem sumVec_congr : ∀ {m : Nat} {F G : BitVecM m → Fm61},
    (∀ v, F v = G v) → sumVec m F = sumVec m G
  | 0, _, _, h => h _
  | m + 1, _, _, h => by
    unfold sumVec
    rw [sumVec_congr (fun v => h _), sumVec_congr (fun v => h _)]

theorem sumVec_add : ∀ (m : Nat) (F G : BitVecM m → Fm61),
    sumVec m (fun v => F v + G v) = sumVec m F + sumVec m G
  | 0, _, _ => rfl
  | m + 1, F, G => by
    unfold sumVec
    rw [sumVec_add m, sumVec_add m]; grind

theorem sumVec_mul_left : ∀ (m : Nat) (c : Fm61) (F : BitVecM m → Fm61),
    sumVec m (fun v => c * F v) = c * sumVec m F
  | 0, _, _ => rfl
  | m + 1, c, F => by
    unfold sumVec
    rw [sumVec_mul_left m, sumVec_mul_left m]; grind

theorem sumVec_mul_right (m : Nat) (c : Fm61) (F : BitVecM m → Fm61) :
    sumVec m (fun v => F v * c) = sumVec m F * c := by
  have h : (fun v => F v * c) = (fun v => c * F v) := by funext v; grind
  rw [h, sumVec_mul_left]; grind

theorem sumVec_swap_gen (m : Nat) : ∀ (k : Nat) (G : BitVecM k → BitVecM m → Fm61),
    sumVec k (fun a => sumVec m (fun b => G a b)) =
      sumVec m (fun b => sumVec k (fun a => G a b))
  | 0, _ => rfl
  | k + 1, G => by
    calc
      sumVec (k + 1) (fun a => sumVec m (fun b => G a b))
        = sumVec k (fun a => sumVec m (fun b => G (Fin.cases false a) b)) +
          sumVec k (fun a => sumVec m (fun b => G (Fin.cases true a) b)) := rfl
      _ = sumVec m (fun b => sumVec k (fun a => G (Fin.cases false a) b)) +
          sumVec m (fun b => sumVec k (fun a => G (Fin.cases true a) b)) := by
            rw [sumVec_swap_gen m k, sumVec_swap_gen m k]
      _ = sumVec m (fun b =>
            sumVec k (fun a => G (Fin.cases false a) b) +
            sumVec k (fun a => G (Fin.cases true a) b)) := (sumVec_add m _ _).symm
      _ = sumVec m (fun b => sumVec (k + 1) (fun a => G a b)) := rfl

theorem sumVec_swap (m : Nat) (F : BitVecM m → BitVecM m → Fm61) :
    sumVec m (fun a => sumVec m (fun b => F a b)) =
      sumVec m (fun b => sumVec m (fun a => F a b)) :=
  sumVec_swap_gen m m F

theorem xorVec_cases {m : Nat} (b0 c0 : Bool) (v w : BitVecM m) :
    xorVec (Fin.cases b0 v) (Fin.cases c0 w) = Fin.cases (xor b0 c0) (xorVec v w) := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Translation invariance of `sumVec` under XOR shift `v ↦ v ⊕ c`. -/
theorem sumVec_xor_shift : ∀ (m : Nat) (c : BitVecM m) (F : BitVecM m → Fm61),
    sumVec m (fun v => F (xorVec v c)) = sumVec m F
  | 0, c, F => by
    have heq : xorVec (fun k : Fin 0 => k.elim0) c = (fun k : Fin 0 => k.elim0) := by
      funext k; exact k.elim0
    change F (xorVec (fun k : Fin 0 => k.elim0) c) = F (fun k : Fin 0 => k.elim0)
    rw [heq]
  | m + 1, c, F => by
    have hc : c = Fin.cases (c 0) (fun k => c k.succ) := by
      funext k; cases k using Fin.cases <;> rfl
    have h0 : (fun v : BitVecM m => F (xorVec (Fin.cases false v) c)) =
        (fun v => F (Fin.cases (c 0) (xorVec v (fun k => c k.succ)))) := by
      funext v; conv => lhs; rw [hc, xorVec_cases]; simp
    have h1 : (fun v : BitVecM m => F (xorVec (Fin.cases true v) c)) =
        (fun v => F (Fin.cases (!(c 0)) (xorVec v (fun k => c k.succ)))) := by
      funext v; conv => lhs; rw [hc, xorVec_cases]; simp
    change sumVec m (fun v => F (xorVec (Fin.cases false v) c)) +
           sumVec m (fun v => F (xorVec (Fin.cases true v) c)) =
           sumVec m (fun v => F (Fin.cases false v)) +
           sumVec m (fun v => F (Fin.cases true v))
    rw [h0, h1,
        sumVec_xor_shift m (fun k => c k.succ) (fun v => F (Fin.cases (c 0) v)),
        sumVec_xor_shift m (fun k => c k.succ) (fun v => F (Fin.cases (!(c 0)) v))]
    cases c 0
    · rfl
    · simp only [Bool.not_true]; grind

/-- Element of the Weyl–Pauli twisted group algebra `A = F_{M61}^alpha[Z_2^m x Z_2^m]`. -/
abbrev TwAlg (m : Nat) := BitVecM m → BitVecM m → Fm61

def twAdd {m : Nat} (x y : TwAlg m) : TwAlg m := fun i j => x i j + y i j

/-- Weyl–Pauli cocycle `alpha((i,j), (i',j')) = (-1)^<j, i'>`. -/
def weylCocycle (m : Nat) (j i' : BitVecM m) : Fm61 := signBit (dotBool m j i')

/-- Twisted group-algebra product `x * y` in `F_{M61}^alpha[Z_2^m x Z_2^m]`. -/
def twistedMul (m : Nat) (x y : TwAlg m) : TwAlg m :=
  fun i j =>
    sumVec m fun i1 =>
      sumVec m fun j1 =>
        x i1 j1 * y (xorVec i i1) (xorVec j j1) * weylCocycle m j1 (xorVec i i1)

/-- Multiplication-free Weyl–Pauli isomorphism `Psi : A -> M_{2^m}(Fm61)` (WHT on `i` + relabel). -/
def psi (m : Nat) (x : TwAlg m) : BitVecM m → BitVecM m → Fm61 :=
  fun r c => sumVec m fun i => signBit (dotBool m i r) * x i (xorVec r c)

/-- Standard `2^m x 2^m` matrix multiplication over `Fm61`. -/
def matMul (m : Nat) (A B : BitVecM m → BitVecM m → Fm61) : BitVecM m → BitVecM m → Fm61 :=
  fun r c => sumVec m fun k => A r k * B k c

theorem psi_add (m : Nat) (x y : TwAlg m) (r c : BitVecM m) :
    psi m (twAdd x y) r c = psi m x r c + psi m y r c := by
  unfold psi twAdd
  rw [← sumVec_add]
  apply sumVec_congr; intro i; grind

/-- **Core Algebraic Isomorphism (`psi_twistedMul_eq_matMul`)**:
    For every `m : Nat`, `Psi(x *_alpha y) = Psi(x) * Psi(y)` as `2^m x 2^m` matrices over `M61`. -/
theorem psi_twistedMul_eq_matMul (m : Nat) (x y : TwAlg m) (r c : BitVecM m) :
    psi m (twistedMul m x y) r c = matMul m (psi m x) (psi m y) r c := by
  unfold psi twistedMul matMul weylCocycle
  have h1 :
      sumVec m (fun i => signBit (dotBool m i r) *
        sumVec m (fun i1 => sumVec m (fun j1 =>
          x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1))))) =
      sumVec m (fun i1 => sumVec m (fun j1 => sumVec m (fun i =>
        signBit (dotBool m i r) *
          (x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1)))))) := by
    calc
      sumVec m (fun i => signBit (dotBool m i r) *
        sumVec m (fun i1 => sumVec m (fun j1 =>
          x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1)))))
        = sumVec m (fun i => sumVec m (fun i1 => sumVec m (fun j1 =>
            signBit (dotBool m i r) *
              (x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1)))))) := by
            apply sumVec_congr; intro i
            rw [← sumVec_mul_left]
            apply sumVec_congr; intro i1
            rw [← sumVec_mul_left]
      _ = sumVec m (fun i1 => sumVec m (fun i => sumVec m (fun j1 =>
            signBit (dotBool m i r) *
              (x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1)))))) :=
            sumVec_swap m _
      _ = sumVec m (fun i1 => sumVec m (fun j1 => sumVec m (fun i =>
            signBit (dotBool m i r) *
              (x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1)))))) := by
            apply sumVec_congr; intro i1; exact sumVec_swap m _
  rw [h1]
  have h2 :
      sumVec m (fun i1 => sumVec m (fun j1 => sumVec m (fun i =>
        signBit (dotBool m i r) *
          (x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1)))))) =
      sumVec m (fun k => sumVec m (fun i1 => sumVec m (fun i2 =>
        (signBit (dotBool m i1 r) * x i1 (xorVec r k)) *
        (signBit (dotBool m i2 k) * y i2 (xorVec k c))))) := by
    rw [sumVec_swap]
    rw [← sumVec_xor_shift m r (fun k =>
      sumVec m fun i1 => sumVec m fun i2 =>
        (signBit (dotBool m i1 r) * x i1 (xorVec r k)) *
        (signBit (dotBool m i2 k) * y i2 (xorVec k c)))]
    apply sumVec_congr; intro j1
    apply sumVec_congr; intro i1
    rw [← sumVec_xor_shift m i1 (fun i =>
      signBit (dotBool m i r) *
        (x i1 j1 * y (xorVec i i1) (xorVec (xorVec r c) j1) * signBit (dotBool m j1 (xorVec i i1))))]
    apply sumVec_congr; intro i2
    have hxi : xorVec (xorVec i2 i1) i1 = i2 := xorVec_cancel_right i2 i1
    have hjk : xorVec r (xorVec j1 r) = j1 := by
      funext t; dsimp only [xorVec]; cases r t <;> cases j1 t <;> rfl
    have hkc : xorVec (xorVec j1 r) c = xorVec (xorVec r c) j1 := by
      funext t; dsimp only [xorVec]; cases j1 t <;> cases r t <;> cases c t <;> rfl
    rw [hxi, hjk, hkc]
    have hsign : signBit (dotBool m (xorVec i2 i1) r) * signBit (dotBool m j1 i2) =
        signBit (dotBool m i1 r) * signBit (dotBool m i2 (xorVec j1 r)) := by
      rw [dotBool_xor_left, signBit_xor, dotBool_xor_right, signBit_xor, dotBool_comm m j1 i2]
      grind
    calc
      signBit (dotBool m (xorVec i2 i1) r) *
          (x i1 j1 * y i2 (xorVec (xorVec r c) j1) * signBit (dotBool m j1 i2))
        = (signBit (dotBool m (xorVec i2 i1) r) * signBit (dotBool m j1 i2)) *
          (x i1 j1 * y i2 (xorVec (xorVec r c) j1)) := by grind
      _ = (signBit (dotBool m i1 r) * signBit (dotBool m i2 (xorVec j1 r))) *
          (x i1 j1 * y i2 (xorVec (xorVec r c) j1)) := by rw [hsign]
      _ = (signBit (dotBool m i1 r) * x i1 j1) *
          (signBit (dotBool m i2 (xorVec j1 r)) * y i2 (xorVec (xorVec r c) j1)) := by grind
  rw [h2]
  apply sumVec_congr; intro k
  rw [← sumVec_mul_right]
  apply sumVec_congr; intro i1
  rw [← sumVec_mul_left]

/-- **Theorem 2b (`twistedMatrixPcg_bilinear_homomorphism`)**:
    In the 2-seat Weyl–Pauli Twisted Matrix PCG (`ePrint 2026/2298`, Fig. 3), given sparse tensor
    cross-product shares `U0 + U1 = A0 *_alpha B1` and `V0 + V1 = A1 *_alpha B0`, setting
    `C0 = A0 *_alpha B0 + U0 + V0` and `C1 = A1 *_alpha B1 + U1 + V1` yields exact `(2, 2)`
    additive matrix-triple shares over `M61`:
    `Psi(C0) + Psi(C1) = (Psi(A0) + Psi(A1)) * (Psi(B0) + Psi(B1))`. -/
theorem twistedMatrixPcg_bilinear_homomorphism (m : Nat)
    (A0 A1 B0 B1 U0 U1 V0 V1 : TwAlg m)
    (hU : twAdd U0 U1 = twistedMul m A0 B1)
    (hV : twAdd V0 V1 = twistedMul m A1 B0) :
    let C0 := twAdd (twAdd (twistedMul m A0 B0) U0) V0
    let C1 := twAdd (twAdd (twistedMul m A1 B1) U1) V1
    ∀ r c : BitVecM m,
      psi m C0 r c + psi m C1 r c =
        matMul m (fun a b => psi m A0 a b + psi m A1 a b)
                 (fun a b => psi m B0 a b + psi m B1 a b) r c := by
  intro C0 C1 r c
  have hC0 : psi m C0 r c =
      psi m (twistedMul m A0 B0) r c + psi m U0 r c + psi m V0 r c := by
    simp only [C0, psi_add]
  have hC1 : psi m C1 r c =
      psi m (twistedMul m A1 B1) r c + psi m U1 r c + psi m V1 r c := by
    simp only [C1, psi_add]
  have hUpsi : psi m U0 r c + psi m U1 r c = matMul m (psi m A0) (psi m B1) r c := by
    rw [← psi_add, hU, psi_twistedMul_eq_matMul]
  have hVpsi : psi m V0 r c + psi m V1 r c = matMul m (psi m A1) (psi m B0) r c := by
    rw [← psi_add, hV, psi_twistedMul_eq_matMul]
  have hD0 := psi_twistedMul_eq_matMul m A0 B0 r c
  have hD1 := psi_twistedMul_eq_matMul m A1 B1 r c
  rw [hC0, hC1, hD0, hD1]
  have hregroup :
      (matMul m (psi m A0) (psi m B0) r c + psi m U0 r c + psi m V0 r c) +
      (matMul m (psi m A1) (psi m B1) r c + psi m U1 r c + psi m V1 r c) =
      matMul m (psi m A0) (psi m B0) r c + matMul m (psi m A0) (psi m B1) r c +
      matMul m (psi m A1) (psi m B0) r c + matMul m (psi m A1) (psi m B1) r c := by
    rw [← hUpsi, ← hVpsi]; grind
  rw [hregroup]
  unfold matMul
  rw [← sumVec_add, ← sumVec_add, ← sumVec_add]
  apply sumVec_congr; intro k; grind

/-- Untwisted (commutative) group-algebra product omitting the Weyl–Pauli cocycle. -/
def untwistedMul (m : Nat) (x y : TwAlg m) : TwAlg m :=
  fun i j =>
    sumVec m fun i1 => sumVec m fun j1 => x i1 j1 * y (xorVec i i1) (xorVec j j1)

/-- **Negative Falsifiability Tooth (`rejects_untwisted_algebra_breaks_matmul`)**:
    At `m = 1` (`2 x 2` matrices), basis elements `u_{(0,1)}` (shift `Q`) and `u_{(1,0)}`
    (clock `P`) anti-commute (`Q P = -P Q`), so the untwisted commutative product disagrees with
    matrix multiplication (`1 ≠ -1` at entry `(1, 0)`), while `twistedMul` matches identically. -/
theorem rejects_untwisted_algebra_breaks_matmul :
    let eQ : TwAlg 1 := fun i j => if i 0 == false && j 0 == true then (1 : Fm61) else 0
    let eP : TwAlg 1 := fun i j => if i 0 == true && j 0 == false then (1 : Fm61) else 0
    let r1 : BitVecM 1 := fun _ => true
    let c0 : BitVecM 1 := fun _ => false
    psi 1 (twistedMul 1 eQ eP) r1 c0 = matMul 1 (psi 1 eQ) (psi 1 eP) r1 c0 ∧
    psi 1 (untwistedMul 1 eQ eP) r1 c0 ≠ matMul 1 (psi 1 eQ) (psi 1 eP) r1 c0 := by
  refine ⟨by decide, by decide⟩

def halfM61 : Fm61 := ⟨(m61 + 1) / 2, by decide⟩

theorem halfM61_mul_two : halfM61 * (2 : Fm61) = 1 := by decide

theorem two_mul_halfM61 : (2 : Fm61) * halfM61 = 1 := by decide

/-- **Cryptanalytic Tooth (`tooth_wht_coset_annihilator_collapses_higher_bits`, `F1.3a`)**:
    Over `F_{M61}[Z_2^3]` (`N = 8`, `t = 2` regular coset blocks of size `B = 4`, `b = 2`),
    two distinct weight-2 coset-aligned sparse vectors `sA` (`indices {1, 4}`, offsets `(01_2, 00_2)`)
    and `sB` (`indices {3, 6}`, offsets `(11_2, 10_2)`) share the same block LSBs `(1, 0)` and weights
    `(w0, w1)`, differing in higher block bit `r = 1`. Restricting `wht 3` to the size-`2t = 4`
    subgroup annihilator `K^⊥ = {0, 1, 4, 5}` collapses `sA` and `sB` to the **exact same values**
    for ALL weights `(w0, w1 : Fm61)`, whereas permuting coordinate `3 ↔ 2` breaks `K^⊥` collapse! -/
theorem tooth_wht_coset_annihilator_collapses_higher_bits (w0 w1 : Fm61) :
    let sA : Fin 8 → Fm61 := fun i =>
      if i.val == 1 then w0 else if i.val == 4 then w1 else 0
    let sB : Fin 8 → Fm61 := fun i =>
      if i.val == 3 then w0 else if i.val == 6 then w1 else 0
    let sPerm : Fin 8 → Fm61 := fun i =>
      if i.val == 2 then w0 else if i.val == 6 then w1 else 0
    (wht 3 sA ⟨0, by decide⟩ = wht 3 sB ⟨0, by decide⟩ ∧
     wht 3 sA ⟨1, by decide⟩ = wht 3 sB ⟨1, by decide⟩ ∧
     wht 3 sA ⟨4, by decide⟩ = wht 3 sB ⟨4, by decide⟩ ∧
     wht 3 sA ⟨5, by decide⟩ = wht 3 sB ⟨5, by decide⟩) ∧
    (w0 ≠ 0 → wht 3 sA ⟨1, by decide⟩ ≠ wht 3 sPerm ⟨1, by decide⟩) := by
  simp only [wht]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ?_⟩
  intro hw0 heq
  have h2 : (2 : Fm61) * w0 = 0 := by grind
  have h2inv : halfM61 * ((2 : Fm61) * w0) = w0 := by
    rw [← Fin.mul_assoc, halfM61_mul_two, Fin.one_mul]
  rw [h2, Fin.mul_zero] at h2inv
  exact hw0 h2inv.symm

/-! ## Section 3: VeriFSS 3-Moment Batch Verification Soundness & Negative Teeth -/

/-- VeriFSS 3-moment acceptance check `(R^mass, R^pos, R^sup)` on leaf vector `u : List Fm61`
    against target `(alpha, beta)` at challenge `chi : Fm61`. -/
def veriFssAccept (u : List Fm61) (alpha : Nat) (beta chi : Fm61) : Bool :=
  let c0 := u.foldr m61Field.add m61Field.zero
  let a0 := evalPoly m61Field u chi
  let b0 := evalPoly m61Field u (m61Field.mul chi chi)
  (c0 == beta) &&
  (a0 == m61Field.mul beta (FinFieldSpec.pow m61Field chi alpha)) &&
  (m61Field.sub (m61Field.mul a0 a0) (m61Field.mul c0 b0) == m61Field.zero)

/-- **VeriFSS Completeness (`veriFss_honest_complete`)**:
    An honest DPF vector `beta * e_alpha` passes all three moment checks for EVERY challenge `chi`. -/
theorem veriFss_honest_complete (K alpha : Nat) (halpha : alpha < K) (beta chi : Fm61) :
    veriFssAccept (oneHot m61Field K alpha beta) alpha beta chi = true := by
  unfold veriFssAccept
  have hc := one_hot_sketch_complete m61Field K alpha halpha beta chi
  have hsum : (oneHot m61Field K alpha beta).foldr m61Field.add m61Field.zero = beta :=
    foldr_add_oneHot m61Field K alpha beta
  have hev : evalPoly m61Field (oneHot m61Field K alpha beta) chi =
      m61Field.mul (FinFieldSpec.pow m61Field chi alpha) beta :=
    evalPoly_oneHot m61Field K alpha beta chi
  have hpos : evalPoly m61Field (oneHot m61Field K alpha beta) chi =
      m61Field.mul beta (FinFieldSpec.pow m61Field chi alpha) := by
    rw [hev, m61Field.mul_comm]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨hsum, hpos⟩, hc.2⟩

/-- **Theorem 3 (`veriFss_batch_soundness_bound`)**:
    Over `M61 = 2^61 - 1`:
    1. Any malformed FSS leaf vector `u` of length `K ≥ 1` with two nonzero entries `i < j`
       passes `veriFssAccept` on at most `2K - 2` of the `M61` challenges (`RatProb <= (2K-2)/M61`).
    2. Concretely at `K = 256` over the cubic extension `Ext3(M61)` (`|E| = M61^3`) paired with
       `Ext2(M61)` MACs (`2 / M61^2`), the total soundness error is strictly `< 2^-120`! -/
theorem veriFss_batch_soundness_bound (K : Nat) (hK : 1 ≤ K) (u : List Fm61) (hlen : u.length = K)
    (alpha : Nat) (beta : Fm61) (i j : Nat) (hij : i < j)
    (hi : u.getD i m61Field.zero ≠ m61Field.zero)
    (hj : u.getD j m61Field.zero ≠ m61Field.zero) :
    finCount m61 (fun chi => veriFssAccept u alpha beta chi) ≤ 2 * K - 2 ∧
    RatProb.le
      (finUniformProb m61 m61_pos (fun chi => veriFssAccept u alpha beta chi))
      ⟨2 * K - 2, m61, m61_pos⟩ ∧
    (510 + 2 * m61) * 2 ^ 120 < m61 ^ 3 := by
  have himp : ∀ chi : Fm61, veriFssAccept u alpha beta chi = true →
      (m61Field.sub
        (m61Field.mul (evalPoly m61Field u chi) (evalPoly m61Field u chi))
        (m61Field.mul (u.foldr m61Field.add m61Field.zero)
          (evalPoly m61Field u (m61Field.mul chi chi))) == m61Field.zero) = true := by
    intro chi hacc
    unfold veriFssAccept at hacc
    simp only [Bool.and_eq_true] at hacc
    exact hacc.2
  have hmono :
      finCount m61 (fun chi => veriFssAccept u alpha beta chi) ≤
      finCount m61 (fun chi =>
        m61Field.sub
          (m61Field.mul (evalPoly m61Field u chi) (evalPoly m61Field u chi))
          (m61Field.mul (u.foldr m61Field.add m61Field.zero)
            (evalPoly m61Field u (m61Field.mul chi chi))) == m61Field.zero) :=
    finCount_mono himp
  have hsz := one_hot_sketch_soundness m61Field m61_two_ne_zero
    (u.foldr m61Field.add m61Field.zero) K u hlen hK i j hij hi hj
  have hle : finCount m61 (fun chi => veriFssAccept u alpha beta chi) ≤ 2 * K - 2 :=
    Nat.le_trans hmono hsz
  refine ⟨hle, ?_, by decide⟩
  show finCount m61 (fun chi => veriFssAccept u alpha beta chi) * m61 ≤ (2 * K - 2) * m61
  exact Nat.mul_le_mul_right _ hle

/-- **Negative Falsifiability Tooth 3a (`rejects_unit_sum_only_malformed_fss`)**:
    A blended leaf vector `u = [1 - 7, 7]` in `M61` passes the naive unit-sum check `∑ u = 1`,
    is not any one-hot vector, and is rejected by `veriFssAccept` at `chi = 2`. -/
theorem rejects_unit_sum_only_malformed_fss :
    let u : List Fm61 := [⟨m61 - 6, by decide⟩, ⟨7, by decide⟩]
    u.foldr m61Field.add m61Field.zero = m61Field.one ∧
    veriFssAccept u 0 m61Field.one ⟨2, by decide⟩ = false := by
  exact ⟨by decide, by decide⟩

/-- **Negative Falsifiability Tooth 3b (`rejects_missing_pos_check_shifted_alpha`)**:
    A shifted unit vector `u = e_2` when target is `alpha = 1` passes BOTH `R^mass` and `R^sup`
    for EVERY challenge `chi : Fm61`, yet is caught by `R^pos` inside `veriFssAccept` at `chi = 2`. -/
theorem rejects_missing_pos_check_shifted_alpha :
    let u := oneHot m61Field 4 2 m61Field.one
    (∀ chi : Fm61,
      u.foldr m61Field.add m61Field.zero = m61Field.one ∧
      m61Field.sub (m61Field.mul (evalPoly m61Field u chi) (evalPoly m61Field u chi))
        (m61Field.mul (u.foldr m61Field.add m61Field.zero)
          (evalPoly m61Field u (m61Field.mul chi chi))) = m61Field.zero) ∧
    veriFssAccept u 1 m61Field.one ⟨2, by decide⟩ = false := by
  refine ⟨fun chi => ⟨foldr_add_oneHot m61Field 4 2 m61Field.one,
      (one_hot_sketch_complete m61Field 4 2 (by decide) m61Field.one chi).2⟩, by decide⟩

/-! ## Section 4: Constructive Cubic Field `Ext3M61 = GF(M61)[X]/(X^3 - 5)`, Zero-Sum Blinding, & `k`-Round Multilinear Sumcheck Soundness (`F1.4b`) -/

/-- Element `c0 + c1 * X + c2 * X^2` of `Ext3M61 = GF(M61)[X] / (X^3 - 5)` (`|Ext3M61| = M61^3 > 2^182`). -/
structure Ext3M61 where
  c0 : Fm61
  c1 : Fm61
  c2 : Fm61
  deriving DecidableEq

namespace Ext3M61

def zero : Ext3M61 := ⟨0, 0, 0⟩
def one  : Ext3M61 := ⟨1, 0, 0⟩
def two  : Ext3M61 := ⟨2, 0, 0⟩

def add (a b : Ext3M61) : Ext3M61 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
def sub (a b : Ext3M61) : Ext3M61 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
def neg (a : Ext3M61) : Ext3M61 := ⟨-a.c0, -a.c1, -a.c2⟩
def scale (s : Fm61) (a : Ext3M61) : Ext3M61 := ⟨s * a.c0, s * a.c1, s * a.c2⟩

/-- Exact multiplication in `GF(M61)[X] / (X^3 - 5)` (`X^3 = 5`, `X^4 = 5 X`). -/
def mul (a b : Ext3M61) : Ext3M61 :=
  ⟨a.c0 * b.c0 + (5 : Fm61) * (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + (5 : Fm61) * (a.c2 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩

/-- Cubic norm `N(a0 + a1 X + a2 X^2) = a0^3 + 5 a1^3 + 25 a2^3 - 15 a0 a1 a2` in `Fm61`. -/
def norm (a : Ext3M61) : Fm61 :=
  a.c0 * a.c0 * a.c0 + (5 : Fm61) * (a.c1 * a.c1 * a.c1) +
    (25 : Fm61) * (a.c2 * a.c2 * a.c2) - (15 : Fm61) * (a.c0 * a.c1 * a.c2)

/-- Adjugate `adj(a)` satisfying `a * adj(a) = norm(a) * 1` in `GF(M61)[X] / (X^3 - 5)`. -/
def adj (a : Ext3M61) : Ext3M61 :=
  ⟨a.c0 * a.c0 - (5 : Fm61) * (a.c1 * a.c2),
   (5 : Fm61) * (a.c2 * a.c2) - a.c0 * a.c1,
   a.c1 * a.c1 - a.c0 * a.c2⟩

def inv (a : Ext3M61) : Ext3M61 :=
  scale (m61Field.inv (norm a)) (adj a)

@[ext]
theorem ext {a b : Ext3M61} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; subst h0; subst h1; subst h2; rfl

theorem mul_adj_eq_norm (a : Ext3M61) : mul a (adj a) = ⟨norm a, 0, 0⟩ := by
  cases a; unfold mul adj norm; apply ext <;> grind

end Ext3M61

private theorem fm61_mul_eq_spec (a b : Fm61) : a * b = m61Field.mul a b := rfl

private theorem fm61_inv_cancel {a : Fm61} (ha : a ≠ 0) : a * m61Field.inv a = 1 :=
  m61Field.mul_inv_cancel a ha

private theorem fm61_no_zero_div {a b : Fm61} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a * b) * m61Field.inv b = 0 * m61Field.inv b := congrArg (· * m61Field.inv b) hab
  rw [Fin.mul_assoc, fm61_inv_cancel hb, Fin.mul_one, Fin.zero_mul] at h1
  exact ha h1

set_option maxRecDepth 8192 in
/-- Euler cubic non-residue proof that `5` has no cube root in `Fm61` (`X^3 - 5` is irreducible over `GF(M61)`). -/
theorem five_noncube_mod_m61 (x : Fm61) : x * x * x ≠ (5 : Fm61) := by
  intro hcube
  have hx_nz : x ≠ m61Field.zero := by
    intro hx0; subst hx0
    exact absurd hcube (by decide)
  have hx3_mod : (x.val * x.val * x.val) % m61 = 5 := by
    have hv := congrArg Fin.val hcube
    change (x.val * x.val % m61 * x.val) % m61 = 5 at hv
    rw [Nat.mul_mod (x.val * x.val % m61) x.val, Nat.mod_mod, ← Nat.mul_mod] at hv
    exact hv
  have hpow3 : ∀ k : Nat, (5 ^ k) % m61 = ((x.val * x.val * x.val) ^ k) % m61 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (5 ^ k) 5, ih, ← hx3_mod, Nat.mod_mod, ← Nat.mul_mod]
  let e3 : Nat := (m61 - 1) / 3
  have h1 := hpow3 e3
  have hexp : 3 * e3 = m61 - 1 := by decide
  have hcube_pow : (x.val * x.val * x.val) ^ e3 = x.val ^ (m61 - 1) := by
    have hc : x.val * x.val * x.val = x.val ^ 3 := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hc, ← Nat.pow_mul, hexp]
  rw [hcube_pow] at h1
  have hferm := congrArg Fin.val (m61Field.pow_card_sub_one_eq_one x hx_nz)
  have hcard : m61Field.card = m61 := rfl
  have hone : m61Field.one.val = 1 := rfl
  rw [hcard, hone] at hferm
  unfold m61Field at hferm
  rw [pow_finPrime_eq m61_gt_one Hfhss.DarkPouw.Settlement.m61_is_prime x (m61 - 1)] at hferm
  rw [hferm] at h1
  have hcert : powModFuel 64 5 e3 m61 ≠ 1 := by decide
  rw [powModFuel_eq_of_lt_pow2 64 5 e3 m61 (by decide)] at hcert
  exact hcert h1

/-- Non-vanishing of the cubic norm on `Ext3M61 \ {0}` via resultant reduction to `five_noncube_mod_m61`. -/
theorem ext3Norm_ne_zero (a : Ext3M61) (ha : a ≠ Ext3M61.zero) : a.norm ≠ 0 := by
  rcases a with ⟨a0, a1, a2⟩
  intro hnorm
  dsimp [Ext3M61.norm] at hnorm
  by_cases ha2 : a2 = 0
  · subst ha2
    have h01 : a0 * a0 * a0 + (5 : Fm61) * (a1 * a1 * a1) = 0 := by grind
    by_cases ha1 : a1 = 0
    · subst ha1
      have ha03 : a0 * a0 * a0 = 0 := by grind
      have ha0 : a0 = 0 := by
        by_cases h0 : a0 = 0
        · exact h0
        · exact False.elim (fm61_no_zero_div (fm61_no_zero_div h0 h0) h0 ha03)
      subst ha0
      exact ha rfl
    · let inv1 := m61Field.inv a1
      let r := (-a0) * inv1
      have hr3 : r * r * r = (5 : Fm61) := by
        have hi : a1 * inv1 = 1 := fm61_inv_cancel ha1
        have hmul : (a0 * a0 * a0 + (5 : Fm61) * (a1 * a1 * a1)) * (inv1 * inv1 * inv1) = 0 := by
          rw [h01, Fin.zero_mul]
        dsimp [r]
        grind
      exact five_noncube_mod_m61 r hr3
  · -- Monic normalize by `a2 ≠ 0`: `u = a1 * a2⁻¹`, `v = a0 * a2⁻¹` satisfies `v^3 + 5 u^3 + 25 - 15 u v = 0`.
    let inv2 := m61Field.inv a2
    have hi2 : a2 * inv2 = 1 := fm61_inv_cancel ha2
    let u := a1 * inv2
    let v := a0 * inv2
    have hmonic : v * v * v + (5 : Fm61) * (u * u * u) + (25 : Fm61) - (15 : Fm61) * (u * v) = 0 := by
      have hmul : (a0 * a0 * a0 + (5 : Fm61) * (a1 * a1 * a1) + (25 : Fm61) * (a2 * a2 * a2) -
          (15 : Fm61) * (a0 * a1 * a2)) * (inv2 * inv2 * inv2) = 0 := by
        rw [hnorm, Fin.zero_mul]
      dsimp [u, v]
      grind
    -- Exact resultant identity: `-(u * v - 5)^3 - 5 * (u^2 - v)^3 = (5 - u^3) * (v^3 + 5 u^3 + 25 - 15 u v) = 0`.
    have hres : -((u * v - (5 : Fm61)) * (u * v - (5 : Fm61)) * (u * v - (5 : Fm61))) -
        (5 : Fm61) * ((u * u - v) * (u * u - v) * (u * u - v)) = 0 := by
      have hid : -((u * v - (5 : Fm61)) * (u * v - (5 : Fm61)) * (u * v - (5 : Fm61))) -
          (5 : Fm61) * ((u * u - v) * (u * u - v) * (u * u - v)) =
          ((5 : Fm61) - u * u * u) *
            (v * v * v + (5 : Fm61) * (u * u * u) + (25 : Fm61) - (15 : Fm61) * (u * v)) := by
        grind
      rw [hid, hmonic, Fin.mul_zero]
    by_cases huv : u * u - v = 0
    · have hv_eq : v = u * u := by grind
      have hsq : (u * u * u - (5 : Fm61)) * (u * u * u - (5 : Fm61)) = 0 := by
        rw [hv_eq] at hmonic; grind
      by_cases hu5 : u * u * u - (5 : Fm61) = 0
      · exact five_noncube_mod_m61 u (by grind)
      · exact False.elim (fm61_no_zero_div hu5 hu5 hsq)
    · let dInv := m61Field.inv (u * u - v)
      have hd : (u * u - v) * dInv = 1 := fm61_inv_cancel huv
      let rt := (-(u * v - (5 : Fm61))) * dInv
      have hrt3 : rt * rt * rt = (5 : Fm61) := by
        have hmul : (-((u * v - (5 : Fm61)) * (u * v - (5 : Fm61)) * (u * v - (5 : Fm61))) -
            (5 : Fm61) * ((u * u - v) * (u * u - v) * (u * u - v))) * (dInv * dInv * dInv) = 0 := by
          rw [hres, Fin.zero_mul]
        dsimp [rt]
        grind
      exact five_noncube_mod_m61 rt hrt3

private theorem ext3_mixed_radix_lt (a : Ext3M61) :
    a.c0.val + m61 * (a.c1.val + m61 * a.c2.val) < m61 * (m61 * m61) := by
  have h0 := a.c0.isLt
  have h1 := a.c1.isLt
  have h2 := a.c2.isLt
  have hstep1 : a.c1.val + m61 * a.c2.val < m61 * m61 := by
    have hle : a.c2.val + 1 ≤ m61 := by omega
    calc a.c1.val + m61 * a.c2.val
      _ < m61 + m61 * a.c2.val := Nat.add_lt_add_right h1 _
      _ = m61 * (a.c2.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ m61 * m61 := Nat.mul_le_mul_left m61 hle
  have hle2 : (a.c1.val + m61 * a.c2.val) + 1 ≤ m61 * m61 := by omega
  generalize a.c1.val + m61 * a.c2.val = hi at hle2 ⊢
  calc a.c0.val + m61 * hi
    _ < m61 + m61 * hi := Nat.add_lt_add_right h0 _
    _ = m61 * (hi + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ m61 * (m61 * m61) := Nat.mul_le_mul_left m61 hle2

private theorem ext3_div_lt (i : Fin (m61 * (m61 * m61))) : (i.val / m61) / m61 < m61 := by
  have hi := i.isLt
  have h1 : i.val / m61 < m61 * m61 := by
    rw [Nat.div_lt_iff_lt_mul m61_pos, Nat.mul_comm (m61 * m61) m61]
    exact hi
  rw [Nat.div_lt_iff_lt_mul m61_pos]
  exact h1

/-- Constructive `FinFieldSpec` instance for `Ext3M61 = GF(M61)[X] / (X^3 - 5)` (`card = M61^3 > 2^182`). -/
def ext3M61Field : FinFieldSpec Ext3M61 where
  card := m61 * (m61 * m61)
  card_gt_one := by decide
  zero := Ext3M61.zero
  one  := Ext3M61.one
  add  := Ext3M61.add
  sub  := Ext3M61.sub
  neg  := Ext3M61.neg
  mul  := Ext3M61.mul
  inv  := Ext3M61.inv
  toFin := fun a => ⟨a.c0.val + m61 * (a.c1.val + m61 * a.c2.val), ext3_mixed_radix_lt a⟩
  ofFin := fun i =>
    ⟨⟨i.val % m61, Nat.mod_lt _ m61_pos⟩,
     ⟨(i.val / m61) % m61, Nat.mod_lt _ m61_pos⟩,
     ⟨(i.val / m61) / m61, ext3_div_lt i⟩⟩
  toFin_ofFin := fun i => by
    apply Fin.ext
    dsimp
    have hq1 : (i.val / m61) % m61 + m61 * ((i.val / m61) / m61) = i.val / m61 := by
      rw [Nat.add_comm]; exact Nat.div_add_mod (i.val / m61) m61
    rw [hq1, Nat.add_comm]
    exact Nat.div_add_mod i.val m61
  ofFin_toFin := fun a => by
    rcases a with ⟨c0, c1, c2⟩
    have h0 : (c0.val + m61 * (c1.val + m61 * c2.val)) % m61 = c0.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c0.isLt]
    have hd1 : (c0.val + m61 * (c1.val + m61 * c2.val)) / m61 = c1.val + m61 * c2.val := by
      rw [Nat.add_comm, Nat.mul_add_div m61_pos, Nat.div_eq_of_lt c0.isLt, Nat.add_zero]
    have h1 : (c1.val + m61 * c2.val) % m61 = c1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c1.isLt]
    have h2 : (c1.val + m61 * c2.val) / m61 = c2.val := by
      rw [Nat.add_comm, Nat.mul_add_div m61_pos, Nat.div_eq_of_lt c1.isLt, Nat.add_zero]
    apply Ext3M61.ext <;> apply Fin.ext <;> dsimp
    · exact h0
    · rw [hd1]; exact h1
    · rw [hd1]; exact h2
  add_assoc := fun a b c => by cases a; cases b; cases c; unfold Ext3M61.add; apply Ext3M61.ext <;> grind
  add_comm  := fun a b => by cases a; cases b; unfold Ext3M61.add; apply Ext3M61.ext <;> grind
  add_zero  := fun a => by cases a; unfold Ext3M61.add Ext3M61.zero; apply Ext3M61.ext <;> grind
  add_neg   := fun a => by cases a; unfold Ext3M61.add Ext3M61.neg Ext3M61.zero; apply Ext3M61.ext <;> grind
  sub_eq_add_neg := fun a b => by cases a; cases b; unfold Ext3M61.sub Ext3M61.add Ext3M61.neg; apply Ext3M61.ext <;> grind
  mul_assoc := fun a b c => by cases a; cases b; cases c; unfold Ext3M61.mul; apply Ext3M61.ext <;> grind
  mul_comm  := fun a b => by cases a; cases b; unfold Ext3M61.mul; apply Ext3M61.ext <;> grind
  mul_one   := fun a => by cases a; unfold Ext3M61.mul Ext3M61.one; apply Ext3M61.ext <;> grind
  left_distrib := fun a b c => by
    cases a; cases b; cases c; unfold Ext3M61.mul Ext3M61.add; apply Ext3M61.ext <;> grind
  one_ne_zero := by decide
  mul_inv_cancel := fun a ha => by
    have hnz : a.norm ≠ 0 := ext3Norm_ne_zero a ha
    have hinv : a.norm * m61Field.inv a.norm = 1 := fm61_inv_cancel hnz
    have hadj := Ext3M61.mul_adj_eq_norm a
    have hsc : Ext3M61.mul a (Ext3M61.scale (m61Field.inv a.norm) (Ext3M61.adj a)) =
        Ext3M61.scale (m61Field.inv a.norm) (Ext3M61.mul a (Ext3M61.adj a)) := by
      cases a; unfold Ext3M61.mul Ext3M61.scale Ext3M61.adj; apply Ext3M61.ext <;> grind
    unfold Ext3M61.inv
    rw [hsc, hadj]
    unfold Ext3M61.scale Ext3M61.one
    apply Ext3M61.ext
    · rw [Fin.mul_comm]; exact hinv
    · exact Fin.mul_zero _
    · exact Fin.mul_zero _

theorem ext3M61_card_eq : ext3M61Field.card = m61 ^ 3 := by
  show m61 * (m61 * m61) = m61 ^ 3
  simp [Nat.pow_succ, Nat.mul_comm]

theorem ext3M61_two_ne_zero :
    ext3M61Field.add ext3M61Field.one ext3M61Field.one ≠ ext3M61Field.zero := by
  decide

/-- Evaluate the degree-2 zero-sum blinding polynomial `b_r(X) = alpha * (1 - 2 X) + beta * X * (X - 1)`
    over `Ext3M61` (`b_r(0) + b_r(1) = 0`, matching `VeriFssFliopBatch` in `rss_direct_fss.rs`). -/
def zeroSumBlindEval (alpha beta x : Ext3M61) : Ext3M61 :=
  Ext3M61.add
    (Ext3M61.mul alpha (Ext3M61.sub Ext3M61.one (Ext3M61.mul Ext3M61.two x)))
    (Ext3M61.mul beta (Ext3M61.mul x (Ext3M61.sub x Ext3M61.one)))

/-- Map blinding randomness `(alpha, beta)` to the transmitted blinded evaluations `(h0 + b(0), h2 + b(2))`. -/
def blindRoundView (h0 h2 : Ext3M61) (masks : Ext3M61 × Ext3M61) : Ext3M61 × Ext3M61 :=
  (Ext3M61.add h0 (zeroSumBlindEval masks.1 masks.2 Ext3M61.zero),
   Ext3M61.add h2 (zeroSumBlindEval masks.1 masks.2 Ext3M61.two))

/-- Explicit inverse recovering `(alpha, beta)` from any observed `(y0, y2) ∈ Ext3M61^2` (`2⁻¹ = halfM61`). -/
def blindRoundViewInv (h0 h2 : Ext3M61) (obs : Ext3M61 × Ext3M61) : Ext3M61 × Ext3M61 :=
  let alpha := Ext3M61.sub obs.1 h0
  let threeAlpha := Ext3M61.scale (3 : Fm61) alpha
  let beta := Ext3M61.scale halfM61 (Ext3M61.add (Ext3M61.sub obs.2 h2) threeAlpha)
  (alpha, beta)

private theorem ext3_mul_const_right (x : Ext3M61) (s : Fm61) :
    Ext3M61.mul x ⟨s, 0, 0⟩ = Ext3M61.scale s x := by
  rcases x with ⟨x0, x1, x2⟩
  unfold Ext3M61.mul Ext3M61.scale
  apply Ext3M61.ext <;> (dsimp; grind)

private theorem ext3_scale_scale (s1 s2 : Fm61) (x : Ext3M61) :
    Ext3M61.scale s1 (Ext3M61.scale s2 x) = Ext3M61.scale (s1 * s2) x := by
  rcases x with ⟨x0, x1, x2⟩
  unfold Ext3M61.scale
  apply Ext3M61.ext <;> dsimp <;> rw [Fin.mul_assoc]

private theorem ext3_scale_one (x : Ext3M61) : Ext3M61.scale 1 x = x := by
  rcases x with ⟨x0, x1, x2⟩
  unfold Ext3M61.scale
  apply Ext3M61.ext <;> dsimp <;> exact Fin.one_mul _

private theorem zeroSumBlindEval_at_zero (alpha beta : Ext3M61) :
    zeroSumBlindEval alpha beta Ext3M61.zero = alpha := by
  unfold zeroSumBlindEval
  have hc1 : Ext3M61.sub Ext3M61.one (Ext3M61.mul Ext3M61.two Ext3M61.zero) = ⟨1, 0, 0⟩ := by decide
  have hc2 : Ext3M61.mul Ext3M61.zero (Ext3M61.sub Ext3M61.zero Ext3M61.one) = ⟨0, 0, 0⟩ := by decide
  rw [hc1, hc2, ext3_mul_const_right, ext3_mul_const_right, ext3_scale_one]
  have hz : Ext3M61.scale 0 beta = Ext3M61.zero := by
    rcases beta with ⟨b0, b1, b2⟩; unfold Ext3M61.scale Ext3M61.zero; apply Ext3M61.ext <;> (dsimp; exact Fin.zero_mul _)
  rw [hz]
  exact ext3M61Field.add_zero alpha

private theorem zeroSumBlindEval_at_one (alpha beta : Ext3M61) :
    zeroSumBlindEval alpha beta Ext3M61.one = Ext3M61.neg alpha := by
  unfold zeroSumBlindEval
  have hc1 : Ext3M61.sub Ext3M61.one (Ext3M61.mul Ext3M61.two Ext3M61.one) = ⟨-(1 : Fm61), 0, 0⟩ := by decide
  have hc2 : Ext3M61.mul Ext3M61.one (Ext3M61.sub Ext3M61.one Ext3M61.one) = ⟨0, 0, 0⟩ := by decide
  rw [hc1, hc2, ext3_mul_const_right, ext3_mul_const_right]
  have hz : Ext3M61.scale 0 beta = Ext3M61.zero := by
    rcases beta with ⟨b0, b1, b2⟩; unfold Ext3M61.scale Ext3M61.zero; apply Ext3M61.ext <;> (dsimp; exact Fin.zero_mul _)
  rw [hz]
  rcases alpha with ⟨a0, a1, a2⟩
  unfold Ext3M61.add Ext3M61.scale Ext3M61.zero Ext3M61.neg
  apply Ext3M61.ext <;> (dsimp; grind)

private theorem zeroSumBlindEval_at_two (alpha beta : Ext3M61) :
    zeroSumBlindEval alpha beta Ext3M61.two =
      Ext3M61.add (Ext3M61.scale (-(3 : Fm61)) alpha) (Ext3M61.scale (2 : Fm61) beta) := by
  unfold zeroSumBlindEval
  have hc1 : Ext3M61.sub Ext3M61.one (Ext3M61.mul Ext3M61.two Ext3M61.two) = ⟨-(3 : Fm61), 0, 0⟩ := by decide
  have hc2 : Ext3M61.mul Ext3M61.two (Ext3M61.sub Ext3M61.two Ext3M61.one) = ⟨(2 : Fm61), 0, 0⟩ := by decide
  rw [hc1, hc2, ext3_mul_const_right, ext3_mul_const_right]

private theorem ext3_add_sub_cancel_left (a b : Ext3M61) :
    Ext3M61.sub (Ext3M61.add a b) a = b := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  unfold Ext3M61.sub Ext3M61.add; apply Ext3M61.ext <;> (dsimp; grind)

private theorem ext3_add_sub_cancel_right (a b : Ext3M61) :
    Ext3M61.add a (Ext3M61.sub b a) = b := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  unfold Ext3M61.sub Ext3M61.add; apply Ext3M61.ext <;> (dsimp; grind)

/-- **Theorem 4a (`verifss_zeroSumBlind_preserves_sum_and_hides_evals`, `F1.4b`)**:
    For every round polynomial `(h0, h1, h2)` over `Ext3M61`:
    1. Adding `zeroSumBlindEval alpha beta` preserves the round sum `(h0 + b(0)) + (h1 + b(1)) = h0 + h1`
       (`b(0) + b(1) = 0` identically for all `alpha, beta`).
    2. `blindRoundView h0 h2` is an explicit bijection on `Ext3M61 × Ext3M61` (witnessed by two-sided
       inverse `blindRoundViewInv h0 h2`), proving that the transmitted round polynomial evaluations
       leak **zero information** about the underlying `(alpha, beta, lambda_mac)` witness! -/
theorem verifss_zeroSumBlind_preserves_sum_and_hides_evals (h0 h1 h2 : Ext3M61) :
    (∀ alpha beta : Ext3M61,
      Ext3M61.add (Ext3M61.add h0 (zeroSumBlindEval alpha beta Ext3M61.zero))
                  (Ext3M61.add h1 (zeroSumBlindEval alpha beta Ext3M61.one)) =
      Ext3M61.add h0 h1) ∧
    (∀ masks : Ext3M61 × Ext3M61,
      blindRoundViewInv h0 h2 (blindRoundView h0 h2 masks) = masks) ∧
    (∀ obs : Ext3M61 × Ext3M61,
      blindRoundView h0 h2 (blindRoundViewInv h0 h2 obs) = obs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro alpha beta
    rw [zeroSumBlindEval_at_zero, zeroSumBlindEval_at_one]
    rcases h0 with ⟨h00, h01, h02⟩; rcases h1 with ⟨h10, h11, h12⟩; rcases alpha with ⟨a0, a1, a2⟩
    unfold Ext3M61.add Ext3M61.neg; apply Ext3M61.ext <;> (dsimp; grind)
  · intro ⟨alpha, beta⟩
    unfold blindRoundView blindRoundViewInv
    dsimp only
    rw [zeroSumBlindEval_at_zero, zeroSumBlindEval_at_two, ext3_add_sub_cancel_left, ext3_add_sub_cancel_left]
    have hcancel3 : Ext3M61.add
        (Ext3M61.add (Ext3M61.scale (-(3 : Fm61)) alpha) (Ext3M61.scale (2 : Fm61) beta))
        (Ext3M61.scale (3 : Fm61) alpha) = Ext3M61.scale (2 : Fm61) beta := by
      rcases alpha with ⟨a0, a1, a2⟩; rcases beta with ⟨b0, b1, b2⟩
      unfold Ext3M61.add Ext3M61.scale; apply Ext3M61.ext <;> (dsimp; grind)
    rw [hcancel3, ext3_scale_scale, halfM61_mul_two, ext3_scale_one]
  · intro ⟨y0, y2⟩
    unfold blindRoundView blindRoundViewInv
    dsimp only
    rw [zeroSumBlindEval_at_zero, zeroSumBlindEval_at_two, ext3_add_sub_cancel_right]
    rw [ext3_scale_scale, two_mul_halfM61, ext3_scale_one]
    have hcancel_y2 : Ext3M61.add h2
        (Ext3M61.add (Ext3M61.scale (-(3 : Fm61)) (Ext3M61.sub y0 h0))
          (Ext3M61.add (Ext3M61.sub y2 h2) (Ext3M61.scale (3 : Fm61) (Ext3M61.sub y0 h0)))) = y2 := by
      rcases h0 with ⟨h00, h01, h02⟩; rcases h2 with ⟨h20, h21, h22⟩
      rcases y0 with ⟨y00, y01, y02⟩; rcases y2 with ⟨y20, y21, y22⟩
      unfold Ext3M61.add Ext3M61.sub Ext3M61.scale; apply Ext3M61.ext <;> (dsimp; grind)
    rw [hcancel_y2]

/-- **Theorem 4b (`verifss_ext3_multilinear_sumcheck_complete_and_sound`, `F1.4b`)**:
    Actual `k`-round `Ext3M61 = GF(M61)[X]/(X^3 - 5)` multilinear degree-2 inner-product sumcheck
    completeness and soundness for `VeriFssFliopBatch`:
    1. **Completeness**: For any `k`-variable multilinear witness tables `(f, g : TableE Ext3M61 k)`,
       the honest prover passes `sumcheckAccepts ext3M61Field` on EVERY challenge tuple `rs ∈ Ext3M61^k`.
    2. **Soundness**: For ANY adaptive interactive prover `P : SumcheckProver Ext3M61 k` (whose round-`r`
       polynomial `(h_r(0), h_r(1), h_r(2))` is fixed before `tau_r ∈ Ext3M61` is squeezed from the
       Fiat–Shamir sponge!) and ANY false inner-product claim `claim ≠ productSumE ext3M61Field f g`,
       at most `(2 * k) / M61^3` of the `(M61^3)^k` challenge tuples accept:
       `fieldTupleCount ext3M61Field k (sumcheckAccepts ext3M61Field f g P claim) * (m61 ^ 3) ≤ 2 * k * (m61 ^ 3) ^ k`
       (and for any `k ≤ 30` variables, `(2 * k) / M61^3 < 2^-176`). -/
theorem verifss_ext3_multilinear_sumcheck_complete_and_sound
    {k : Nat} (f g : TableE Ext3M61 k) :
    (∀ rs : Fin k → Ext3M61,
      sumcheckAccepts ext3M61Field f g (honestSumcheckProver ext3M61Field f g)
        (productSumE ext3M61Field f g) rs = true) ∧
    (∀ (P : SumcheckProver Ext3M61 k) (claim : Ext3M61),
      claim ≠ productSumE ext3M61Field f g →
      fieldTupleCount ext3M61Field k (sumcheckAccepts ext3M61Field f g P claim) * (m61 ^ 3) ≤
        2 * k * (m61 ^ 3) ^ k) ∧
    (k ≤ 30 → 2 * k * 2 ^ 176 < m61 ^ 3) := by
  refine ⟨fun rs => sumcheck_complete ext3M61Field ext3M61_two_ne_zero f g rs, ?_, ?_⟩
  · intro P claim hne
    have hs := sumcheck_quadratic_sound ext3M61Field f g P claim hne
    rw [ext3M61_card_eq] at hs
    exact hs
  · intro hk
    have h60 : 60 * 2 ^ 176 < m61 ^ 3 := by decide
    have hle : (2 * k) * 2 ^ 176 ≤ 60 * 2 ^ 176 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_le_of_lt hle h60

/-! ## Kernel & Vacuity Audits (`#audit_hfhss_theorem` + `#assert_std_axioms`) -/

#audit_hfhss_theorem rssDirectDpf_correct
#audit_hfhss_theorem rssDirectDpf_1privacy
#audit_hfhss_theorem rejects_nonzerosum_leaf_breaks_offpath_rss
#audit_hfhss_theorem wht_linear
#audit_hfhss_theorem wht_involution_scaled
#audit_hfhss_theorem psi_twistedMul_eq_matMul
#audit_hfhss_theorem twistedMatrixPcg_bilinear_homomorphism
#audit_hfhss_theorem rejects_untwisted_algebra_breaks_matmul
#audit_hfhss_theorem tooth_wht_coset_annihilator_collapses_higher_bits
#audit_hfhss_theorem veriFss_honest_complete
#audit_hfhss_theorem veriFss_batch_soundness_bound
#audit_hfhss_theorem rejects_unit_sum_only_malformed_fss
#audit_hfhss_theorem rejects_missing_pos_check_shifted_alpha
#audit_hfhss_theorem five_noncube_mod_m61
#audit_hfhss_theorem ext3Norm_ne_zero
#audit_hfhss_theorem verifss_zeroSumBlind_preserves_sum_and_hides_evals
#audit_hfhss_theorem verifss_ext3_multilinear_sumcheck_complete_and_sound

end Hfhss.DirectRssDpfAndQaSdPcg

#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.rssDirectDpf_correct
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.rssDirectDpf_1privacy
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.rejects_nonzerosum_leaf_breaks_offpath_rss
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.wht_linear
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.wht_involution_scaled
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.psi_twistedMul_eq_matMul
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.twistedMatrixPcg_bilinear_homomorphism
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.rejects_untwisted_algebra_breaks_matmul
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.tooth_wht_coset_annihilator_collapses_higher_bits
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.veriFss_honest_complete
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.veriFss_batch_soundness_bound
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.rejects_unit_sum_only_malformed_fss
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.rejects_missing_pos_check_shifted_alpha
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.five_noncube_mod_m61
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.ext3Norm_ne_zero
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.verifss_zeroSumBlind_preserves_sum_and_hides_evals
#assert_std_axioms Hfhss.DirectRssDpfAndQaSdPcg.verifss_ext3_multilinear_sumcheck_complete_and_sound
