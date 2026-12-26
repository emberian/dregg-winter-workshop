import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.SlabGadgets

/-! # `Dsig.Logic.WfsDualRank` — `WFS-DualRank-Sound` Well-Founded Datalog `Reasons` & `SLBC v2` Emitter

Formalizes Van Gelder–Ross–Schlipf 3-valued Well-Founded Semantics (`WFS(P) = (T*, F*, U*)`) for
ground normal Datalog programs (`H(r) <- B+(r), ~B-(r)`) and proves **`wfs_dualRank_iff`**
(Theorem `WFS-DualRank-Sound`):

1. **Exact Dual-Rank Characterization (`wfs_dualRank_iff`)**:
   Two unsigned 64-bit rank columns `(sigma, ellS : Nat → BitVec 64)` checked strictly via the
   single-row characteristic-2 **`Borrow64Eq`** gadget (`((a ^^^ b) &&& (b ^^^ (c <<< 1))) ^^^
   (c <<< 1) ^^^ c = 0#64`) across four local constraints — `(WFS-T-Rank)`, `(WFS-F-Unfounded)`,
   `(WFS-Closed)`, and `(WFS-S-Rank)` — uniquely characterize `WFS(P)` with zero modular wraparound!
2. **Anti-Spoofing Falsifiers**:
   - `falsifier_clark_circular_spoof_rejected`: rejects circular Clark-completion spoofing
     `admin(A) <-> admin(B)` (`T = {A, B}`) AND unfounded hiding-in-`U` spoofing (`U = {A, B}`);
   - `falsifier_even_neg_cycle_2val_spoof_rejected`: rejects 2-valued partial-fixpoint spoofing
     (`T = {a}, F = {b}` or `T = {b}, F = {a}`) on `a <- ~b, b <- ~a`.
3. **Parametric Single-Source `SLBC v2` Circuit Emitter (`emitWfsDualRankCircuit`)**:
   - Emits a compact `SLBC v2` `SlabCircuit` placing all per-atom well-formedness, disjointness,
     masks, and `SelfShout` support queries inside a single `UniformRowBlock`, paired with flat
     per-rule `Borrow64Eq` and closure constraints;
   - Proves `emitWfsDualRankCircuit_wf` (`SlabCircuit.WF`), `emitWfsDualRankCircuit_sound`,
     `circuit_rejects_clark_circular_spoof`, and `circuit_rejects_even_neg_cycle_2val_spoof`,
     together with `buildWfsDualRankWitness`.
-/

namespace Dsig.Logic.WfsDualRank

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Ground Normal Datalog Programs & Van Gelder–Ross–Schlipf 3-Valued WFS -/

/-- A ground normal Datalog rule `head <- pos, ~neg`. Unconditional facts have `pos = []`, `neg = []`. -/
structure GroundRule where
  head : Nat
  pos : List Nat
  neg : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- A finite ground normal Datalog program over atoms `0 .. numAtoms - 1`. -/
structure GroundProgram where
  numAtoms : Nat
  rules : List GroundRule
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness: `0 < numAtoms < 2^32` and all rule atoms lie strictly below `numAtoms`. -/
def GroundProgram.WF (P : GroundProgram) : Prop :=
  0 < P.numAtoms ∧ P.numAtoms < 2 ^ 32 ∧
  ∀ r ∈ P.rules,
    r.head < P.numAtoms ∧
    (∀ b ∈ r.pos, b < P.numAtoms) ∧
    (∀ c ∈ r.neg, c < P.numAtoms)

/-- Boolean subset of atoms. -/
abbrev AtomSet := Nat → Bool

def SubSet (A B : AtomSet) : Prop := ∀ a, A a = true → B a = true
def SameSet (A B : AtomSet) : Prop := ∀ a, A a = B a

/-- 3-valued truth assignment of an atom under `WFS(P) = (T*, F*, U*)`. -/
inductive WfsVal where
  | trueVal
  | falseVal
  | undefVal
  deriving DecidableEq, Repr

/-- Immediate true consequence operator `T_P(T, F)`. -/
def tpOp (P : GroundProgram) (T F : AtomSet) (a : Nat) : Bool :=
  decide (a < P.numAtoms) &&
    P.rules.any fun r => (r.head == a) && r.pos.all T && r.neg.all F

/-- Immediate consequence operator `T_{P^J}(I)` of the Gelfond–Lifschitz reduct `P^J`. -/
def reductTp (P : GroundProgram) (J I : AtomSet) (a : Nat) : Bool :=
  decide (a < P.numAtoms) &&
    P.rules.any fun r => (r.head == a) && r.pos.all I && r.neg.all (fun c => !J c)

theorem tpOp_iff {P : GroundProgram} {T F : AtomSet} {a : Nat} :
    tpOp P T F a = true ↔
      a < P.numAtoms ∧
      ∃ r ∈ P.rules, r.head = a ∧ (∀ b ∈ r.pos, T b = true) ∧ (∀ c ∈ r.neg, F c = true) := by
  simp only [tpOp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨ha, r, hr, ⟨hhead, hpos⟩, hneg⟩; exact ⟨ha, r, hr, hhead, hpos, hneg⟩
  · rintro ⟨ha, r, hr, hhead, hpos, hneg⟩; exact ⟨ha, r, hr, ⟨hhead, hpos⟩, hneg⟩

theorem reductTp_iff {P : GroundProgram} {J I : AtomSet} {a : Nat} :
    reductTp P J I a = true ↔
      a < P.numAtoms ∧
      ∃ r ∈ P.rules, r.head = a ∧ (∀ b ∈ r.pos, I b = true) ∧ (∀ c ∈ r.neg, J c = false) := by
  simp only [reductTp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨ha, r, hr, ⟨hhead, hpos⟩, hneg⟩; exact ⟨ha, r, hr, hhead, hpos, hneg⟩
  · rintro ⟨ha, r, hr, hhead, hpos, hneg⟩; exact ⟨ha, r, hr, ⟨hhead, hpos⟩, hneg⟩

theorem tpOp_mono (P : GroundProgram) {T T' F F' : AtomSet}
    (hT : SubSet T T') (hF : SubSet F F') : SubSet (tpOp P T F) (tpOp P T' F') := by
  intro a ha
  rw [tpOp_iff] at ha ⊢
  rcases ha with ⟨hlt, r, hr, hh, hp, hn⟩
  exact ⟨hlt, r, hr, hh, fun b hb => hT b (hp b hb), fun c hc => hF c (hn c hc)⟩

theorem reductTp_mono (P : GroundProgram) {J J' I I' : AtomSet}
    (hJ : SubSet J' J) (hI : SubSet I I') : SubSet (reductTp P J I) (reductTp P J' I') := by
  intro a ha
  rw [reductTp_iff] at ha ⊢
  rcases ha with ⟨hlt, r, hr, hh, hp, hn⟩
  refine ⟨hlt, r, hr, hh, fun b hb => hI b (hp b hb), fun c hc => ?_⟩
  cases hJc' : J' c
  · rfl
  · have := hJ c hJc'; rw [hn c hc] at this; cases this

theorem reductTp_congr (P : GroundProgram) {J J' I I' : AtomSet}
    (hJ : SameSet J J') (hI : SameSet I I') : SameSet (reductTp P J I) (reductTp P J' I') := by
  intro a
  have h1 : J = J' := funext hJ
  have h2 : I = I' := funext hI
  subst h1 h2; rfl

/-- Positive-Horn stages of `P^J` starting from `∅`. -/
def reductStage (P : GroundProgram) (J : AtomSet) : Nat → AtomSet
  | 0, _ => false
  | k + 1, a => reductTp P J (reductStage P J k) a

theorem reductStage_step (P : GroundProgram) (J : AtomSet) :
    ∀ k, SubSet (reductStage P J k) (reductStage P J (k + 1))
  | 0, _, h => Bool.noConfusion h
  | k + 1, a, h => reductTp_mono P (fun _ x => x) (reductStage_step P J k) a h

theorem reductStage_mono_le (P : GroundProgram) (J : AtomSet) {m n : Nat} (h : m ≤ n) :
    SubSet (reductStage P J m) (reductStage P J n) := by
  induction h with
  | refl => exact fun _ ha => ha
  | step _ ih => exact fun a ha => reductStage_step P J _ a (ih a ha)

theorem reductStage_anti (P : GroundProgram) {J J' : AtomSet} (hJ : SubSet J' J) :
    ∀ k, SubSet (reductStage P J k) (reductStage P J' k)
  | 0, _, h => h
  | k + 1, a, h => reductTp_mono P hJ (reductStage_anti P hJ k) a h

theorem reductStage_congr (P : GroundProgram) {J J' : AtomSet} (hJ : SameSet J J') :
    ∀ k, SameSet (reductStage P J k) (reductStage P J' k)
  | 0, _ => rfl
  | k + 1, a => reductTp_congr P hJ (reductStage_congr P hJ k) a

theorem reductStage_bounded (P : GroundProgram) (J : AtomSet) :
    ∀ k a, reductStage P J k a = true → a < P.numAtoms
  | 0, _, h => Bool.noConfusion h
  | _ + 1, _, h => (reductTp_iff.mp h).1

/-! ### Finite-Domain Monotone Stabilization (`countTrue`) -/

private def countTrue (N : Nat) (I : AtomSet) : Nat :=
  ((List.range N).filter I).length

private theorem filter_len_le {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have hTail := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filter_len_lt {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hStrict : ∃ x ∈ l, p x = false ∧ q x = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => rcases hStrict with ⟨_, hx, _⟩; cases hx
  | cons a xs ih =>
    have hTail : ∀ x ∈ xs, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    rcases hStrict with ⟨x, hx, hpx, hqx⟩
    rcases List.mem_cons.mp hx with rfl | hxTail
    · have hle := filter_len_le xs p q hTail
      simp [hpx, hqx]; omega
    · have hlt := ih hTail ⟨x, hxTail, hpx, hqx⟩
      have ha := h a List.mem_cons_self
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem countTrue_le_N (N : Nat) (I : AtomSet) : countTrue N I ≤ N := by
  unfold countTrue
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

private theorem countTrue_disjoint_sum_le (N : Nat) (A B : AtomSet)
    (hDisj : ∀ a < N, ¬ (A a = true ∧ B a = true)) :
    countTrue N A + countTrue N B ≤ N := by
  unfold countTrue
  suffices ∀ l : List Nat, (∀ x ∈ l, ¬ (A x = true ∧ B x = true)) →
      (l.filter A).length + (l.filter B).length ≤ l.length from
    Nat.le_trans (this (List.range N) (fun x hx => hDisj x (List.mem_range.mp hx)))
      (Nat.le_of_eq List.length_range)
  intro l
  induction l with
  | nil => intro _; simp
  | cons a xs ih =>
    intro hd
    have hTail := ih (fun x hx => hd x (List.mem_cons_of_mem a hx))
    have ha := hd a List.mem_cons_self
    cases hA : A a <;> cases hB : B a <;> simp_all <;> omega

private theorem rising_stabilizes (N : Nat) (f : Nat → AtomSet)
    (hStep : ∀ k, SubSet (f k) (f (k + 1)))
    (hBnd : ∀ k a, f k a = true → a < N)
    (hCongr : ∀ k, SameSet (f k) (f (k + 1)) → SameSet (f (k + 1)) (f (k + 2))) :
    SameSet (f N) (f (N + 1)) := by
  have hInc : ∀ k, (∀ j < k, ¬ SameSet (f j) (f (j + 1))) → k ≤ countTrue N (f k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hNo
      have hk := ih (fun j hj => hNo j (by omega))
      have hNe := hNo k (Nat.lt_succ_self k)
      have hEx : ∃ i ∈ List.range N, f k i = false ∧ f (k + 1) i = true := by
        apply Classical.byContradiction
        intro hNot
        apply hNe
        intro a
        cases h1 : f k a with
        | true => exact (hStep k a h1).symm
        | false =>
          cases h2 : f (k + 1) a with
          | false => rfl
          | true =>
            exact False.elim (hNot ⟨a, List.mem_range.mpr (hBnd (k + 1) a h2), h1, h2⟩)
      have hLt : countTrue N (f k) < countTrue N (f (k + 1)) :=
        filter_len_lt (List.range N) _ _ (fun i _ hi => hStep k i hi) hEx
      omega
  have hExists : ∃ j ≤ N, SameSet (f j) (f (j + 1)) := by
    apply Classical.byContradiction
    intro hNot
    have hGe := hInc (N + 1) (fun j hj hS => hNot ⟨j, by omega, hS⟩)
    have hLe := countTrue_le_N N (f (N + 1))
    omega
  obtain ⟨j, hjLe, hjEq⟩ := hExists
  have hStay : ∀ d, SameSet (f (j + d)) (f (j + d + 1)) := by
    intro d
    induction d with
    | zero => simpa using hjEq
    | succ d ih => simpa [Nat.add_assoc] using hCongr (j + d) ih
  have hEqN : j + (N - j) = N := by omega
  simpa [hEqN] using hStay (N - j)

/-- **`Γ_P(J)`**: least Herbrand model `LM(P^J)` of the Gelfond–Lifschitz reduct `P^J`. -/
def gamma (P : GroundProgram) (J : AtomSet) : AtomSet :=
  reductStage P J P.numAtoms

theorem gamma_fix (P : GroundProgram) (J : AtomSet) :
    SameSet (reductTp P J (gamma P J)) (gamma P J) := by
  have hStab := rising_stabilizes P.numAtoms (reductStage P J)
    (reductStage_step P J) (reductStage_bounded P J)
    (fun k hk => reductTp_congr P (fun _ => rfl) hk)
  intro a
  exact (hStab a).symm

theorem gamma_least (P : GroundProgram) (J M : AtomSet)
    (hClosed : SubSet (reductTp P J M) M) : SubSet (gamma P J) M := by
  have hAll : ∀ k, SubSet (reductStage P J k) M := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih => exact fun a ha => hClosed a (reductTp_mono P (fun _ x => x) ih a ha)
  exact hAll P.numAtoms

theorem gamma_anti (P : GroundProgram) {J J' : AtomSet} (hJ : SubSet J' J) :
    SubSet (gamma P J) (gamma P J') :=
  reductStage_anti P hJ P.numAtoms

theorem gamma_congr (P : GroundProgram) {J J' : AtomSet} (hJ : SameSet J J') :
    SameSet (gamma P J) (gamma P J') :=
  reductStage_congr P hJ P.numAtoms

theorem gamma_bounded (P : GroundProgram) (J : AtomSet) {a : Nat} (ha : gamma P J a = true) :
    a < P.numAtoms :=
  reductStage_bounded P J P.numAtoms a ha

theorem reductStage_sub_gamma (P : GroundProgram) (J : AtomSet) :
    ∀ k, SubSet (reductStage P J k) (gamma P J)
  | 0, _, h => Bool.noConfusion h
  | k + 1, a, ha => (gamma_fix P J a) ▸ reductTp_mono P (fun _ x => x) (reductStage_sub_gamma P J k) a ha

/-! ### Unfounded Sets (`IsUnfoundedSet`) & Well-Founded Semantics `WFS(P)` -/

/-- Van Gelder–Ross–Schlipf unfounded set of `P` with respect to partial interpretation `(T, F)`. -/
def IsUnfoundedSet (P : GroundProgram) (T F X : AtomSet) : Prop :=
  ∀ a, X a = true →
    a < P.numAtoms ∧
    ∀ r ∈ P.rules, r.head = a →
      (∃ b ∈ r.pos, F b = true ∨ X b = true) ∨ (∃ c ∈ r.neg, T c = true)

/-- Complement of `Γ_P(T)` inside `At(P) = {0 .. numAtoms - 1}`: the greatest unfounded set `U_P(T, F)`. -/
def complGamma (P : GroundProgram) (T : AtomSet) (a : Nat) : Bool :=
  decide (a < P.numAtoms) && !gamma P T a

theorem complGamma_iff {P : GroundProgram} {T : AtomSet} {a : Nat} :
    complGamma P T a = true ↔ a < P.numAtoms ∧ gamma P T a = false := by
  simp [complGamma]

/-- Greatest unfounded set theorem: when `P.WF` and `F ∩ Γ_P(T) = ∅`, `complGamma P T` is the
    unique greatest unfounded set of `P` w.r.t. `(T, F)`. -/
theorem greatestUnfounded_spec {P : GroundProgram} (hWf : P.WF) (T F : AtomSet)
    (hFDisj : ∀ a, F a = true → gamma P T a = false) :
    IsUnfoundedSet P T F (complGamma P T) ∧
    ∀ X, IsUnfoundedSet P T F X → SubSet X (complGamma P T) := by
  constructor
  · intro a ha
    obtain ⟨hlt, hNotG⟩ := complGamma_iff.mp ha
    refine ⟨hlt, fun r hr hHead => ?_⟩
    apply Classical.byContradiction
    intro hNo
    have hPos : ∀ b ∈ r.pos, gamma P T b = true := by
      intro b hb
      cases hg : gamma P T b with
      | true => rfl
      | false =>
        have hbLt : b < P.numAtoms := (hWf.2.2 r hr).2.1 b hb
        exact False.elim (hNo (Or.inl ⟨b, hb, Or.inr (complGamma_iff.mpr ⟨hbLt, hg⟩)⟩))
    have hNeg : ∀ c ∈ r.neg, T c = false := by
      intro c hc
      cases ht : T c with
      | false => rfl
      | true => exact False.elim (hNo (Or.inr ⟨c, hc, ht⟩))
    have hIn : reductTp P T (gamma P T) a = true := reductTp_iff.mpr ⟨hlt, r, hr, hHead, hPos, hNeg⟩
    rw [gamma_fix P T a] at hIn
    rw [hNotG] at hIn; cases hIn
  · intro X hX a ha
    have hlt := (hX a ha).1
    refine complGamma_iff.mpr ⟨hlt, ?_⟩
    let M : AtomSet := fun x => gamma P T x && !X x
    have hClosed : SubSet (reductTp P T M) M := by
      intro y hy
      rcases reductTp_iff.mp hy with ⟨hyLt, r, hr, hHead, hPos, hNeg⟩
      have hPosG : ∀ b ∈ r.pos, gamma P T b = true := fun b hb => (Bool.and_eq_true _ _ |>.mp (hPos b hb)).1
      have hInG : gamma P T y = true := by
        rw [← gamma_fix P T y]; exact reductTp_iff.mpr ⟨hyLt, r, hr, hHead, hPosG, hNeg⟩
      cases hXy : X y with
      | false => simp [M, hInG, hXy]
      | true =>
        rcases (hX y hXy).2 r hr hHead with ⟨b, hb, hF | hXb⟩ | ⟨c, hc, hTc⟩
        · have hGb := hPosG b hb
          rw [hFDisj b hF] at hGb; cases hGb
        · have hNotXb := (Bool.and_eq_true _ _ |>.mp (hPos b hb)).2
          simp [hXb] at hNotXb
        · rw [hNeg c hc] at hTc; cases hTc
    have hSub : SubSet (gamma P T) M := gamma_least P T M hClosed
    cases hg : gamma P T a with
    | false => rfl
    | true =>
      have hMa := hSub a hg
      simp [M, ha] at hMa

/-- Iterative VGRS well-founded operator `W_P^k(∅, ∅) = (T_k, F_k)`:
    `T_{k+1} = T_P(T_k, F_k)`, `F_{k+1} = At(P) \ Γ_P(T_k)`. -/
def wfsIter (P : GroundProgram) : Nat → AtomSet × AtomSet
  | 0 => (fun _ => false, fun _ => false)
  | k + 1 =>
    let prev := wfsIter P k
    (tpOp P prev.1 prev.2, complGamma P prev.1)

theorem wfsIter_mono_step (P : GroundProgram) :
    ∀ k, SubSet (wfsIter P k).1 (wfsIter P (k + 1)).1 ∧
         SubSet (wfsIter P k).2 (wfsIter P (k + 1)).2
  | 0 => ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
  | k + 1 => by
    obtain ⟨hT, hF⟩ := wfsIter_mono_step P k
    refine ⟨tpOp_mono P hT hF, fun a ha => ?_⟩
    obtain ⟨hlt, hNotG⟩ := complGamma_iff.mp ha
    refine complGamma_iff.mpr ⟨hlt, ?_⟩
    cases hg : gamma P (wfsIter P (k + 1)).1 a with
    | false => rfl
    | true =>
      have := gamma_anti P hT a hg
      rw [hNotG] at this; cases this

theorem wfsIter_mono_le (P : GroundProgram) {m n : Nat} (h : m ≤ n) :
    SubSet (wfsIter P m).1 (wfsIter P n).1 ∧ SubSet (wfsIter P m).2 (wfsIter P n).2 := by
  induction h with
  | refl => exact ⟨fun _ x => x, fun _ x => x⟩
  | @step k _ ih =>
    have hs := wfsIter_mono_step P k
    exact ⟨fun a ha => hs.1 a (ih.1 a ha), fun a ha => hs.2 a (ih.2 a ha)⟩

theorem wfsIter_bounded (P : GroundProgram) :
    ∀ k a, ((wfsIter P k).1 a = true → a < P.numAtoms) ∧
           ((wfsIter P k).2 a = true → a < P.numAtoms)
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | _ + 1, _ => ⟨fun h => (tpOp_iff.mp h).1, fun h => (complGamma_iff.mp h).1⟩

/-- Key consistency invariant: `T_k ⊆ Γ_P(T_j)` for ALL `k, j` (proved by strong induction on `k + j`). -/
theorem wfsIter_T_sub_gamma_all (P : GroundProgram) :
    ∀ s k j, k + j = s → SubSet (wfsIter P k).1 (gamma P (wfsIter P j).1) := by
  intro s
  refine Nat.strongRecOn (motive := fun s => ∀ k j, k + j = s → SubSet (wfsIter P k).1 (gamma P (wfsIter P j).1)) s ?_
  intro s ih k j hSum a ha
  cases k with
  | zero => cases ha
  | succ k' =>
    rcases tpOp_iff.mp ha with ⟨hlt, r, hr, hHead, hPos, hNeg⟩
    rw [← gamma_fix P (wfsIter P j).1 a]
    refine reductTp_iff.mpr ⟨hlt, r, hr, hHead, ?_, ?_⟩
    · intro b hb
      exact ih (k' + j) (by omega) k' j rfl b (hPos b hb)
    · intro c hc
      have hFc := hNeg c hc
      cases k' with
      | zero => cases hFc
      | succ k'' =>
        have hNotG := (complGamma_iff.mp hFc).2
        cases hTj : (wfsIter P j).1 c with
        | false => rfl
        | true =>
          have hInG := ih (j + k'') (by omega) j k'' rfl c hTj
          rw [hNotG] at hInG; cases hInG

theorem wfsIter_disjoint (P : GroundProgram) (k a : Nat) :
    ¬ ((wfsIter P k).1 a = true ∧ (wfsIter P k).2 a = true) := by
  rintro ⟨hT, hF⟩
  cases k with
  | zero => cases hT
  | succ k' =>
    have hNotG := (complGamma_iff.mp hF).2
    have hInG := wfsIter_T_sub_gamma_all P (k' + 1 + k') (k' + 1) k' rfl a hT
    rw [hNotG] at hInG; cases hInG

private theorem wfsIter_congr_step (P : GroundProgram) (k : Nat)
    (hT : SameSet (wfsIter P k).1 (wfsIter P (k + 1)).1)
    (hF : SameSet (wfsIter P k).2 (wfsIter P (k + 1)).2) :
    SameSet (wfsIter P (k + 1)).1 (wfsIter P (k + 2)).1 ∧
    SameSet (wfsIter P (k + 1)).2 (wfsIter P (k + 2)).2 := by
  have hTeq : (wfsIter P k).1 = (wfsIter P (k + 1)).1 := funext hT
  have hFeq : (wfsIter P k).2 = (wfsIter P (k + 1)).2 := funext hF
  refine ⟨fun a => ?_, fun a => ?_⟩
  · change tpOp P (wfsIter P k).1 (wfsIter P k).2 a = tpOp P (wfsIter P (k + 1)).1 (wfsIter P (k + 1)).2 a
    rw [hTeq, hFeq]
  · change complGamma P (wfsIter P k).1 a = complGamma P (wfsIter P (k + 1)).1 a
    rw [hTeq]

theorem wfsIter_stabilizes (P : GroundProgram) :
    SameSet (wfsIter P P.numAtoms).1 (wfsIter P (P.numAtoms + 1)).1 ∧
    SameSet (wfsIter P P.numAtoms).2 (wfsIter P (P.numAtoms + 1)).2 := by
  let N := P.numAtoms
  have hInc : ∀ k,
      (∀ j < k, ¬ (SameSet (wfsIter P j).1 (wfsIter P (j + 1)).1 ∧
                   SameSet (wfsIter P j).2 (wfsIter P (j + 1)).2)) →
      k ≤ countTrue N (wfsIter P k).1 + countTrue N (wfsIter P k).2 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hNo
      have hk := ih (fun j hj => hNo j (by omega))
      have hNe := hNo k (Nat.lt_succ_self k)
      have hLe1 : countTrue N (wfsIter P k).1 ≤ countTrue N (wfsIter P (k + 1)).1 :=
        filter_len_le (List.range N) _ _ (fun i _ hi => (wfsIter_mono_step P k).1 i hi)
      have hLe2 : countTrue N (wfsIter P k).2 ≤ countTrue N (wfsIter P (k + 1)).2 :=
        filter_len_le (List.range N) _ _ (fun i _ hi => (wfsIter_mono_step P k).2 i hi)
      have hStrict : countTrue N (wfsIter P k).1 < countTrue N (wfsIter P (k + 1)).1 ∨
                     countTrue N (wfsIter P k).2 < countTrue N (wfsIter P (k + 1)).2 := by
        apply Classical.byContradiction
        intro hNot
        apply hNe
        have hNot1 : ¬ countTrue N (wfsIter P k).1 < countTrue N (wfsIter P (k + 1)).1 :=
          fun h => hNot (Or.inl h)
        have hNot2 : ¬ countTrue N (wfsIter P k).2 < countTrue N (wfsIter P (k + 1)).2 :=
          fun h => hNot (Or.inr h)
        refine ⟨fun a => ?_, fun a => ?_⟩
        · cases h1 : (wfsIter P k).1 a with
          | true => exact ((wfsIter_mono_step P k).1 a h1).symm
          | false =>
            cases h2 : (wfsIter P (k + 1)).1 a with
            | false => rfl
            | true =>
              have hlt := filter_len_lt (List.range N) (wfsIter P k).1 (wfsIter P (k + 1)).1
                (fun i _ hi => (wfsIter_mono_step P k).1 i hi)
                ⟨a, List.mem_range.mpr ((wfsIter_bounded P (k + 1) a).1 h2), h1, h2⟩
              exact False.elim (hNot1 hlt)
        · cases h1 : (wfsIter P k).2 a with
          | true => exact ((wfsIter_mono_step P k).2 a h1).symm
          | false =>
            cases h2 : (wfsIter P (k + 1)).2 a with
            | false => rfl
            | true =>
              have hlt := filter_len_lt (List.range N) (wfsIter P k).2 (wfsIter P (k + 1)).2
                (fun i _ hi => (wfsIter_mono_step P k).2 i hi)
                ⟨a, List.mem_range.mpr ((wfsIter_bounded P (k + 1) a).2 h2), h1, h2⟩
              exact False.elim (hNot2 hlt)
      omega
  have hExists : ∃ j ≤ N,
      SameSet (wfsIter P j).1 (wfsIter P (j + 1)).1 ∧
      SameSet (wfsIter P j).2 (wfsIter P (j + 1)).2 := by
    apply Classical.byContradiction
    intro hNot
    have hGe := hInc (N + 1) (fun j hj hS => hNot ⟨j, by omega, hS⟩)
    have hLe := countTrue_disjoint_sum_le N (wfsIter P (N + 1)).1 (wfsIter P (N + 1)).2
      (fun a _ => wfsIter_disjoint P (N + 1) a)
    omega
  obtain ⟨j, hjLe, hjEq⟩ := hExists
  have hStay : ∀ d,
      SameSet (wfsIter P (j + d)).1 (wfsIter P (j + d + 1)).1 ∧
      SameSet (wfsIter P (j + d)).2 (wfsIter P (j + d + 1)).2 := by
    intro d
    induction d with
    | zero => simpa using hjEq
    | succ d ih => simpa [Nat.add_assoc] using wfsIter_congr_step P (j + d) ih.1 ih.2
  have hEqN : j + (N - j) = N := by omega
  simpa [hEqN] using hStay (N - j)

/-- True atoms `T*` of the unique well-founded model `WFS(P)`. -/
def wfsT (P : GroundProgram) : AtomSet := (wfsIter P P.numAtoms).1

/-- False (unfounded) atoms `F*` of the unique well-founded model `WFS(P)`. -/
def wfsF (P : GroundProgram) : AtomSet := (wfsIter P P.numAtoms).2

/-- Undefined atoms `U* = At(P) \ (T* ∪ F*)` of the unique well-founded model `WFS(P)`. -/
def wfsU (P : GroundProgram) (a : Nat) : Bool :=
  decide (a < P.numAtoms) && !wfsT P a && !wfsF P a

/-- 3-valued classification `WFS(P)` for atom `a`. -/
def wfsValOf (P : GroundProgram) (a : Nat) : WfsVal :=
  if wfsT P a then .trueVal else if wfsF P a then .falseVal else .undefVal

theorem wfs_fix_T (P : GroundProgram) : SameSet (tpOp P (wfsT P) (wfsF P)) (wfsT P) :=
  fun a => ((wfsIter_stabilizes P).1 a).symm

theorem wfs_fix_F (P : GroundProgram) : SameSet (complGamma P (wfsT P)) (wfsF P) :=
  fun a => ((wfsIter_stabilizes P).2 a).symm

theorem wfs_disjoint (P : GroundProgram) (a : Nat) : ¬ (wfsT P a = true ∧ wfsF P a = true) :=
  wfsIter_disjoint P P.numAtoms a

theorem wfs_bounded_T (P : GroundProgram) {a : Nat} (h : wfsT P a = true) : a < P.numAtoms :=
  (wfsIter_bounded P P.numAtoms a).1 h

theorem wfs_bounded_F (P : GroundProgram) {a : Nat} (h : wfsF P a = true) : a < P.numAtoms :=
  (wfsIter_bounded P P.numAtoms a).2 h

/-! ## 2. Single-Row Characteristic-2 `Borrow64Eq` Gadget (Zero Modular Wraparound!) -/

/-- Single-row characteristic-2 64-bit unsigned subtraction borrow chain:
    `((a ^^^ b) &&& (b ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64`.
    Bit `i` of `c` is the exact borrow-out of bit `i` in `a - b`, so `(c >>> 63) = 1#64 ↔ a <_{u64} b`
    and `(c >>> 63) = 0#64 ↔ b ≤_{u64} a`! -/
def borrow64Eq (a b c : BitVec 64) : Prop :=
  ((a ^^^ b) &&& (b ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64

/-- Emit one `SlabAndRow` enforcing `borrow64Eq (a.eval w) (b.eval w) (w c)`. -/
def borrow64Row (a b : SlabLin) (c : Nat) : SlabAndRow :=
  let cShl := SlabLin.shift c (.sll 1)
  ⟨a.xor b, b.xor cShl, cShl.xor (SlabLin.word c)⟩

theorem borrow64Row_sat_iff (a b : SlabLin) (c : Nat) (w : Nat → BitVec 64) :
    (borrow64Row a b c).Sat w ↔ borrow64Eq (a.eval w) (b.eval w) (w c) := by
  simp only [borrow64Row, borrow64Eq, SlabAndRow.Sat, eval_xor, eval_shift, eval_word,
    eval_sll 1 _ (by decide), show (1 : UInt8).toNat = 1 from rfl, BitVec.xor_assoc]

/-- Exact bit-by-bit borrow recurrence for `a - b`: `borrowSpec a b k` is true iff
    `a.toNat % 2^k < b.toNat % 2^k`. -/
private def borrowSpec (a b : BitVec 64) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let bin := borrowSpec a b i
    let ai := a.getLsbD i
    let bi := b.getLsbD i
    bin ^^ ((ai ^^ bi) && (bi ^^ bin))

private theorem borrow_step_arith (ai bi bin : Bool) (aLo bLo M : Nat)
    (ha : aLo < M) (hb : bLo < M) (hbin : bin = decide (aLo < bLo)) :
    (bin ^^ ((ai ^^ bi) && (bi ^^ bin))) =
      decide (aLo + ai.toNat * M < bLo + bi.toNat * M) := by
  subst hbin
  by_cases hlt : aLo < bLo <;> cases ai <;> cases bi <;> simp [hlt] <;> omega

private theorem nat_mod_two_pow_succ (x i : Nat) :
    x % 2 ^ (i + 1) = x % 2 ^ i + ((x / 2 ^ i) % 2) * 2 ^ i := by
  have h1 : x = 2 ^ i * (x / 2 ^ i) + x % 2 ^ i := (Nat.div_add_mod x (2 ^ i)).symm
  have h2 : x / 2 ^ i = 2 * ((x / 2 ^ i) / 2) + (x / 2 ^ i) % 2 := (Nat.div_add_mod _ 2).symm
  have hPow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have hPos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hRem : x % 2 ^ i < 2 ^ i := Nat.mod_lt x hPos
  have hBit : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hBound : x % 2 ^ i + ((x / 2 ^ i) % 2) * 2 ^ i < 2 ^ (i + 1) := by
    rw [hPow]
    have hMul : ((x / 2 ^ i) % 2) * 2 ^ i ≤ 2 ^ i := by
      have hLe : (x / 2 ^ i) % 2 ≤ 1 := by omega
      simpa using Nat.mul_le_mul_right (2 ^ i) hLe
    omega
  have hEq : x = (x % 2 ^ i + ((x / 2 ^ i) % 2) * 2 ^ i) + ((x / 2 ^ i) / 2) * 2 ^ (i + 1) := by
    rw [hPow]
    calc x = 2 ^ i * (x / 2 ^ i) + x % 2 ^ i := h1
      _ = 2 ^ i * (2 * ((x / 2 ^ i) / 2) + (x / 2 ^ i) % 2) + x % 2 ^ i := by rw [← h2]
      _ = (x % 2 ^ i + ((x / 2 ^ i) % 2) * 2 ^ i) + ((x / 2 ^ i) / 2) * (2 ^ i * 2) := by
        rw [Nat.mul_add, Nat.mul_comm (2 ^ i) ((x / 2 ^ i) % 2), Nat.mul_comm ((x / 2 ^ i) / 2) (2 ^ i * 2),
          Nat.mul_assoc]
        omega
  have hMod := congrArg (· % 2 ^ (i + 1)) hEq
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hBound] at hMod
  exact hMod

private theorem borrowSpec_iff_mod_lt (a b : BitVec 64) :
    ∀ k ≤ 64, borrowSpec a b k = decide (a.toNat % 2 ^ k < b.toNat % 2 ^ k)
  | 0, _ => by simp [borrowSpec, Nat.mod_one]
  | i + 1, hi => by
    have ih := borrowSpec_iff_mod_lt a b i (by omega)
    have hModA : a.toNat % 2 ^ (i + 1) = a.toNat % 2 ^ i + (a.getLsbD i).toNat * 2 ^ i := by
      rw [nat_mod_two_pow_succ, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have : (a.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hbit : (a.toNat / 2 ^ i) % 2 == 1 <;> simp_all <;> omega
    have hModB : b.toNat % 2 ^ (i + 1) = b.toNat % 2 ^ i + (b.getLsbD i).toNat * 2 ^ i := by
      rw [nat_mod_two_pow_succ, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have : (b.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hbit : (b.toNat / 2 ^ i) % 2 == 1 <;> simp_all <;> omega
    simp only [borrowSpec]
    rw [hModA, hModB]
    exact borrow_step_arith (a.getLsbD i) (b.getLsbD i) (borrowSpec a b i)
      (a.toNat % 2 ^ i) (b.toNat % 2 ^ i) (2 ^ i)
      (Nat.mod_lt _ (Nat.two_pow_pos i)) (Nat.mod_lt _ (Nat.two_pow_pos i)) ih

private theorem bool_borrow_step (ai bi ci bin : Bool)
    (h : (((ai ^^ bi) && (bi ^^ bin)) ^^ bin ^^ ci) = false) :
    ci = (bin ^^ ((ai ^^ bi) && (bi ^^ bin))) := by
  revert h; cases ai <;> cases bi <;> cases ci <;> cases bin <;> decide

private theorem bool_borrow_step_self (ai bi bin : Bool) :
    (((ai ^^ bi) && (bi ^^ bin)) ^^ bin ^^ (bin ^^ ((ai ^^ bi) && (bi ^^ bin)))) = false := by
  cases ai <;> cases bi <;> cases bin <;> decide

private theorem borrow64Eq_bits {a b c : BitVec 64} (h : borrow64Eq a b c) :
    ∀ i < 64, c.getLsbD i = borrowSpec a b (i + 1) := by
  have hbit : ∀ i < 64,
      (((a.getLsbD i ^^ b.getLsbD i) && (b.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^
        (c <<< 1).getLsbD i ^^ c.getLsbD i) = false := by
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hi
    exact hi
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hbit 0 (by decide)
    rw [shl1_bit_zero] at h0
    exact bool_borrow_step _ _ _ false h0
  | succ j ih =>
    intro hj
    have hPrev := ih (by omega)
    have hStep := hbit (j + 1) hj
    rw [shl1_bit_succ c j hj, hPrev] at hStep
    exact bool_borrow_step _ _ _ (borrowSpec a b (j + 1)) hStep

private theorem shr63_eq_of_getLsbD (c : BitVec 64) :
    c >>> 63 = if c.getLsbD 63 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i with
  | zero =>
    rw [shr63_bit_zero]
    cases c.getLsbD 63 <;> decide
  | succ j =>
    rw [shr63_bit_succ]
    cases c.getLsbD 63
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [hdiv]

theorem borrow64Eq_topBit {a b c : BitVec 64} (h : borrow64Eq a b c) :
    c >>> 63 = if a.toNat < b.toNat then 1#64 else 0#64 := by
  rw [shr63_eq_of_getLsbD, borrow64Eq_bits h 63 (by decide),
    borrowSpec_iff_mod_lt a b 64 (Nat.le_refl _),
    Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  by_cases hlt : a.toNat < b.toNat <;> simp [hlt]

theorem borrow64Eq_lt_iff {a b c : BitVec 64} (h : borrow64Eq a b c) :
    c >>> 63 = 1#64 ↔ a.toNat < b.toNat := by
  rw [borrow64Eq_topBit h]
  by_cases hlt : a.toNat < b.toNat <;> simp [hlt]

theorem borrow64Eq_le_iff {a b c : BitVec 64} (h : borrow64Eq b a c) :
    c >>> 63 = 0#64 ↔ a.toNat ≤ b.toNat := by
  rw [borrow64Eq_topBit h]
  by_cases hlt : b.toNat < a.toNat
  · simp only [hlt, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide, false_iff]; omega
  · simp only [hlt, ↓reduceIte, true_iff]; omega

/-- Computable 64-bit borrow witness generator for `a - b`. -/
def computeBorrow64 (a b : BitVec 64) : BitVec 64 :=
  (List.range 64).foldl (fun acc i =>
    if borrowSpec a b (i + 1) then acc ||| (1#64 <<< i) else acc) 0#64

private theorem computeBorrow64_getLsbD (a b : BitVec 64) :
    ∀ k ≤ 64, ∀ i < 64,
      ((List.range k).foldl (fun acc j =>
        if borrowSpec a b (j + 1) then acc ||| (1#64 <<< j) else acc) 0#64).getLsbD i =
        if i < k then borrowSpec a b (i + 1) else false
  | 0, _, i, _ => by simp
  | k + 1, hk, i, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := computeBorrow64_getLsbD a b k (by omega) i hi
    have h1shl : (1#64 <<< k : BitVec 64).getLsbD i = decide (i = k) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hlt : i < k
      · simp [hi, hlt, show i ≠ k by omega]
      · by_cases heq : i = k
        · subst heq; simp [hi]
        · have hdiv : 1 / 2 ^ (i - k) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hi, hlt, heq, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    by_cases hbs : borrowSpec a b (k + 1) = true
    · simp only [hbs, ↓reduceIte, BitVec.getLsbD_or, ih, h1shl]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega, show i ≠ k by omega]
      · by_cases heq : i = k
        · subst heq; simp [hbs]
        · simp [hlt, heq, show ¬ (i < k + 1) by omega]
    · simp only [hbs, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · by_cases heq : i = k
        · subst heq; simp [hbs]
        · simp [hlt, show ¬ (i < k + 1) by omega]

theorem computeBorrow64_spec (a b : BitVec 64) : borrow64Eq a b (computeBorrow64 a b) := by
  unfold borrow64Eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hGet : ∀ j < 64, (computeBorrow64 a b).getLsbD j = borrowSpec a b (j + 1) := by
    intro j hj
    simpa [computeBorrow64, hj] using computeBorrow64_getLsbD a b 64 (Nat.le_refl _) j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hGet i hi]
  cases i with
  | zero =>
    rw [shl1_bit_zero]
    exact bool_borrow_step_self _ _ false
  | succ j =>
    rw [shl1_bit_succ _ j hi, hGet j (by omega)]
    exact bool_borrow_step_self _ _ (borrowSpec a b (j + 1))

/-! ## 3. Theorem `WFS-DualRank-Sound` (`wfs_dualRank_iff`) & Anti-Spoofing Falsifiers -/

/-- Exact four local `BitVec 64` `Borrow64Eq` constraints of Theorem `WFS-DualRank-Sound`:
    `(WFS-T-Rank)`, `(WFS-F-Unfounded)`, `(WFS-Closed)`, and `(WFS-S-Rank)`. -/
structure DualRankCert (P : GroundProgram) (t f : AtomSet)
    (sigma ellS : Nat → BitVec 64) : Prop where
  bounded_t : ∀ a, t a = true → a < P.numAtoms
  bounded_f : ∀ a, f a = true → a < P.numAtoms
  disjoint : ∀ a, a < P.numAtoms → ¬ (t a = true ∧ f a = true)
  /-- `(WFS-T-Rank)`: strict `<_{u64}` via `Borrow64Eq` on BOTH positive and negative premises! -/
  t_rank : ∀ a, t a = true →
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ b ∈ r.pos, t b = true ∧ ∃ c, borrow64Eq (sigma b) (sigma a) c ∧ c >>> 63 = 1#64) ∧
      (∀ c ∈ r.neg, f c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma a) d ∧ d >>> 63 = 1#64)
  /-- `(WFS-F-Unfounded)`: stage-bounded blocking literal on every rule for `a ∈ F`! -/
  f_unfounded : ∀ a, f a = true → ∀ r ∈ P.rules, r.head = a →
    (∃ b ∈ r.pos, f b = true ∧ ∃ c, borrow64Eq (sigma a) (sigma b) c ∧ c >>> 63 = 0#64) ∨
    (∃ c ∈ r.neg, t c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma a) d ∧ d >>> 63 = 1#64)
  /-- `(WFS-Closed)` (a): `T_P(T, F) ⊆ T`. -/
  closed_t : ∀ r ∈ P.rules,
    (∀ b ∈ r.pos, t b = true) → (∀ c ∈ r.neg, f c = true) → t r.head = true
  /-- `(WFS-Closed)` (b): `S = At(P) \ F` is closed under `P^T`. -/
  closed_s : ∀ r ∈ P.rules,
    (∀ b ∈ r.pos, f b = false) → (∀ c ∈ r.neg, t c = false) → f r.head = false
  /-- `(WFS-S-Rank)`: positive-Horn level ranking `ellS` for `S = T ∪ U` in `P^T`. -/
  s_rank : ∀ a, a < P.numAtoms → f a = false →
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ c ∈ r.neg, t c = false) ∧
      (∀ b ∈ r.pos, f b = false ∧ ∃ d, borrow64Eq (ellS b) (ellS a) d ∧ d >>> 63 = 1#64)

/-- Soundness direction: any valid `DualRankCert` forces `(t, f) = (T*, F*) = WFS(P)` uniquely! -/
theorem dualRank_sound {P : GroundProgram} (hWf : P.WF) {t f : AtomSet}
    {sigma ellS : Nat → BitVec 64} (hCert : DualRankCert P t f sigma ellS) :
    SameSet t (wfsT P) ∧ SameSet f (wfsF P) := by
  -- Part 1: `(t, f) ⊆ (T*, F*)` by strong induction on `k = (sigma a).toNat`.
  have hSubStar : ∀ k,
      (∀ a, t a = true → (sigma a).toNat = k → wfsT P a = true) ∧
      (∀ a, f a = true → (sigma a).toNat ≤ k → wfsF P a = true) := by
    intro k
    refine Nat.strongRecOn (motive := fun k =>
      (∀ a, t a = true → (sigma a).toNat = k → wfsT P a = true) ∧
      (∀ a, f a = true → (sigma a).toNat ≤ k → wfsF P a = true)) k ?_
    intro k ih
    constructor
    · intro a hTa hSigA
      rcases hCert.t_rank a hTa with ⟨r, hr, hHead, hPos, hNeg⟩
      rw [← wfs_fix_T P a]
      refine tpOp_iff.mpr ⟨hCert.bounded_t a hTa, r, hr, hHead, ?_, ?_⟩
      · intro b hb
        obtain ⟨hTb, c, hBor, hTop⟩ := hPos b hb
        have hLt : (sigma b).toNat < (sigma a).toNat := (borrow64Eq_lt_iff hBor).mp hTop
        exact (ih (sigma b).toNat (by omega)).1 b hTb rfl
      · intro c hc
        obtain ⟨hFc, d, hBor, hTop⟩ := hNeg c hc
        have hLt : (sigma c).toNat < (sigma a).toNat := (borrow64Eq_lt_iff hBor).mp hTop
        exact (ih (sigma c).toNat (by omega)).2 c hFc (Nat.le_refl _)
    · let X : AtomSet := fun a => f a && decide ((sigma a).toNat ≤ k)
      have hXUnf : IsUnfoundedSet P (wfsT P) (wfsF P) X := by
        intro a hXa
        simp only [X, Bool.and_eq_true, decide_eq_true_eq] at hXa
        refine ⟨hCert.bounded_f a hXa.1, fun r hr hHead => ?_⟩
        rcases hCert.f_unfounded a hXa.1 r hr hHead with
          ⟨b, hb, hFb, c, hBor, hTop⟩ | ⟨c, hc, hTc, d, hBor, hTop⟩
        · have hLe : (sigma b).toNat ≤ (sigma a).toNat := (borrow64Eq_le_iff hBor).mp hTop
          exact Or.inl ⟨b, hb, Or.inr (by simp [X, hFb, show (sigma b).toNat ≤ k by omega])⟩
        · have hLt : (sigma c).toNat < (sigma a).toNat := (borrow64Eq_lt_iff hBor).mp hTop
          exact Or.inr ⟨c, hc, (ih (sigma c).toNat (by omega)).1 c hTc rfl⟩
      have hFStarDisj : ∀ x, wfsF P x = true → gamma P (wfsT P) x = false := by
        intro x hFx
        rw [← wfs_fix_F P x] at hFx
        exact (complGamma_iff.mp hFx).2
      have hXSub := (greatestUnfounded_spec hWf (wfsT P) (wfsF P) hFStarDisj).2 X hXUnf
      intro a hFa hSigLe
      have hIn := hXSub a (by simp [X, hFa, hSigLe])
      rw [wfs_fix_F P a] at hIn
      exact hIn
  have hTSub : SubSet t (wfsT P) := fun a hTa => (hSubStar (sigma a).toNat).1 a hTa rfl
  have hFSub : SubSet f (wfsF P) := fun a hFa => (hSubStar (sigma a).toNat).2 a hFa (Nat.le_refl _)

  -- Part 2: `S := At(P) \ f` equals `Γ_P(t)` using `(WFS-Closed)` (b) and `(WFS-S-Rank)`.
  let S : AtomSet := fun a => decide (a < P.numAtoms) && !f a
  have hGammaSubS : SubSet (gamma P t) S := by
    apply gamma_least P t S
    intro a ha
    rcases reductTp_iff.mp ha with ⟨hlt, r, hr, hHead, hPos, hNeg⟩
    have hPosF : ∀ b ∈ r.pos, f b = false := by
      intro b hb; have := hPos b hb; simp [S] at this; exact this.2
    have hFa : f a = false := hHead ▸ hCert.closed_s r hr hPosF hNeg
    simp [S, hlt, hFa]
  have hSSubGamma : SubSet S (gamma P t) := by
    suffices ∀ m a, S a = true → (ellS a).toNat = m → gamma P t a = true from
      fun a ha => this (ellS a).toNat a ha rfl
    intro m
    refine Nat.strongRecOn (motive := fun m => ∀ a, S a = true → (ellS a).toNat = m → gamma P t a = true) m ?_
    intro m ih a hSa hEll
    simp only [S, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hSa
    rcases hCert.s_rank a hSa.1 hSa.2 with ⟨r, hr, hHead, hNeg, hPos⟩
    rw [← gamma_fix P t a]
    refine reductTp_iff.mpr ⟨hSa.1, r, hr, hHead, ?_, hNeg⟩
    intro b hb
    obtain ⟨hFb, d, hBor, hTop⟩ := hPos b hb
    have hLt : (ellS b).toNat < (ellS a).toNat := (borrow64Eq_lt_iff hBor).mp hTop
    have hbLt : b < P.numAtoms := (hWf.2.2 r hr).2.1 b hb
    exact ih (ellS b).toNat (by omega) b (by simp [S, hbLt, hFb]) rfl
  have hFEqCompl : SameSet (complGamma P t) f := by
    intro a
    cases hFa : f a with
    | true =>
      have hlt := hCert.bounded_f a hFa
      cases hg : gamma P t a with
      | false => simp [complGamma, hlt, hg]
      | true => have hSa := hGammaSubS a hg; simp [S, hFa] at hSa
    | false =>
      by_cases hlt : a < P.numAtoms
      · have hGa := hSSubGamma a (by simp [S, hlt, hFa])
        simp [complGamma, hlt, hGa]
      · simp [complGamma, hlt]

  -- Part 3: `(T_k, F_k) ⊆ (t, f)` for all `k`, giving `(T*, F*) ⊆ (t, f)`.
  have hIterSub : ∀ k, SubSet (wfsIter P k).1 t ∧ SubSet (wfsIter P k).2 f := by
    intro k
    induction k with
    | zero => exact ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
    | succ k ih =>
      constructor
      · intro a ha
        rcases tpOp_iff.mp ha with ⟨_, r, hr, hHead, hPos, hNeg⟩
        exact hHead ▸ hCert.closed_t r hr (fun b hb => ih.1 b (hPos b hb)) (fun c hc => ih.2 c (hNeg c hc))
      · intro a ha
        obtain ⟨hlt, hNotGk⟩ := complGamma_iff.mp ha
        rw [← hFEqCompl a]
        refine complGamma_iff.mpr ⟨hlt, ?_⟩
        cases hGt : gamma P t a with
        | false => rfl
        | true =>
          have := gamma_anti P ih.1 a hGt
          rw [hNotGk] at this; cases this
  have hStarSubT : SubSet (wfsT P) t := (hIterSub P.numAtoms).1
  have hStarSubF : SubSet (wfsF P) f := (hIterSub P.numAtoms).2

  refine ⟨fun a => ?_, fun a => ?_⟩
  · cases h1 : t a <;> cases h2 : wfsT P a
    · rfl
    · have := hStarSubT a h2; rw [h1] at this; cases this
    · have := hTSub a h1; rw [h2] at this; cases this
    · rfl
  · cases h1 : f a <;> cases h2 : wfsF P a
    · rfl
    · have := hStarSubF a h2; rw [h1] at this; cases this
    · have := hFSub a h1; rw [h2] at this; cases this
    · rfl

/-- Computable least-stage finder: smallest `k ∈ [cur, cur + fuel)` with `pred k = true` (or `0`). -/
def findMinStage (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, cur => if pred cur then cur else findMinStage pred fuel (cur + 1)

private theorem findMinStage_spec (pred : Nat → Bool) :
    ∀ fuel cur,
      (∀ j < cur, pred j = false) →
      (∃ k, cur ≤ k ∧ k < cur + fuel ∧ pred k = true) →
      let s := findMinStage pred fuel cur
      cur ≤ s ∧ s < cur + fuel ∧ pred s = true ∧ ∀ j < s, pred j = false
  | 0, cur, _, ⟨k, hk1, hk2, _⟩ => by omega
  | fuel + 1, cur, hBefore, hEx => by
    simp only [findMinStage]
    cases hp : pred cur with
    | true =>
      simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, hp, hBefore⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hBefore' : ∀ j < cur + 1, pred j = false := by
        intro j hj
        by_cases hlt : j < cur
        · exact hBefore j hlt
        · have : j = cur := by omega
          subst this; exact hp
      have hEx' : ∃ k, cur + 1 ≤ k ∧ k < (cur + 1) + fuel ∧ pred k = true := by
        rcases hEx with ⟨k, hk1, hk2, hpk⟩
        have hne : k ≠ cur := fun heq => by subst heq; rw [hp] at hpk; cases hpk
        exact ⟨k, by omega, by omega, hpk⟩
      have hRec := findMinStage_spec pred fuel (cur + 1) hBefore' hEx'
      exact ⟨by omega, by omega, hRec.2.2.1, hRec.2.2.2⟩

/-- Canonical stage rank `σ(a)` for `WFS(P)`: least `k ∈ 1..N` with `a ∈ T_k ∪ F_k` (`0` for `U*`). -/
def canonicalSigmaNat (P : GroundProgram) (a : Nat) : Nat :=
  findMinStage (fun k => (wfsIter P k).1 a || (wfsIter P k).2 a) (P.numAtoms + 1) 0

/-- Canonical positive-Horn level rank `ℓ_S(a)` for `S* = Γ_P(T*)`: least `k ∈ 1..N` with
    `a ∈ reductStage P T* k` (`0` for `F*`). -/
def canonicalEllSNat (P : GroundProgram) (a : Nat) : Nat :=
  findMinStage (fun k => reductStage P (wfsT P) k a) (P.numAtoms + 1) 0

private theorem canonicalSigmaNat_spec_T {P : GroundProgram} {a : Nat} (hT : wfsT P a = true) :
    let s := canonicalSigmaNat P a
    1 ≤ s ∧ s ≤ P.numAtoms ∧ (wfsIter P s).1 a = true ∧ (wfsIter P (s - 1)).1 a = false := by
  let pred := fun k => (wfsIter P k).1 a || (wfsIter P k).2 a
  have hEx : ∃ k, 0 ≤ k ∧ k < 0 + (P.numAtoms + 1) ∧ pred k = true :=
    ⟨P.numAtoms, Nat.zero_le _, by omega, by simp [pred, wfsT] at hT ⊢; exact Or.inl hT⟩
  have hSpec := findMinStage_spec pred (P.numAtoms + 1) 0 (fun _ h => False.elim (Nat.not_lt_zero _ h)) hEx
  have hZero : pred 0 = false := rfl
  have hPos : 1 ≤ canonicalSigmaNat P a := by
    apply Classical.byContradiction; intro h0
    have hEq0 : canonicalSigmaNat P a = 0 := by omega
    have hP0 := hSpec.2.2.1
    change pred (canonicalSigmaNat P a) = true at hP0
    rw [hEq0, hZero] at hP0; cases hP0
  have hLeN : canonicalSigmaNat P a ≤ P.numAtoms := by
    have := hSpec.2.1; change canonicalSigmaNat P a < 0 + (P.numAtoms + 1) at this; omega
  have hInT : (wfsIter P (canonicalSigmaNat P a)).1 a = true := by
    have hp := hSpec.2.2.1
    change pred (canonicalSigmaNat P a) = true at hp
    simp only [pred, Bool.or_eq_true] at hp
    rcases hp with h1 | h2
    · exact h1
    · have hFStar : wfsF P a = true := (wfsIter_mono_le P hLeN).2 a h2
      exact False.elim (wfs_disjoint P a ⟨hT, hFStar⟩)
  have hPrev : (wfsIter P (canonicalSigmaNat P a - 1)).1 a = false := by
    have hEqS : canonicalSigmaNat P a = findMinStage pred (P.numAtoms + 1) 0 := rfl
    have hp := hSpec.2.2.2 (canonicalSigmaNat P a - 1) (by rw [← hEqS]; omega)
    simp only [pred, Bool.or_eq_false_iff] at hp
    exact hp.1
  exact ⟨hPos, hLeN, hInT, hPrev⟩

private theorem canonicalSigmaNat_spec_F {P : GroundProgram} {a : Nat} (hF : wfsF P a = true) :
    let s := canonicalSigmaNat P a
    1 ≤ s ∧ s ≤ P.numAtoms ∧ (wfsIter P s).2 a = true ∧ (wfsIter P (s - 1)).2 a = false := by
  let pred := fun k => (wfsIter P k).1 a || (wfsIter P k).2 a
  have hEx : ∃ k, 0 ≤ k ∧ k < 0 + (P.numAtoms + 1) ∧ pred k = true :=
    ⟨P.numAtoms, Nat.zero_le _, by omega, by simp [pred, wfsF] at hF ⊢; exact Or.inr hF⟩
  have hSpec := findMinStage_spec pred (P.numAtoms + 1) 0 (fun _ h => False.elim (Nat.not_lt_zero _ h)) hEx
  have hZero : pred 0 = false := rfl
  have hPos : 1 ≤ canonicalSigmaNat P a := by
    apply Classical.byContradiction; intro h0
    have hEq0 : canonicalSigmaNat P a = 0 := by omega
    have hP0 := hSpec.2.2.1
    change pred (canonicalSigmaNat P a) = true at hP0
    rw [hEq0, hZero] at hP0; cases hP0
  have hLeN : canonicalSigmaNat P a ≤ P.numAtoms := by
    have := hSpec.2.1; change canonicalSigmaNat P a < 0 + (P.numAtoms + 1) at this; omega
  have hInF : (wfsIter P (canonicalSigmaNat P a)).2 a = true := by
    have hp := hSpec.2.2.1
    change pred (canonicalSigmaNat P a) = true at hp
    simp only [pred, Bool.or_eq_true] at hp
    rcases hp with h1 | h2
    · have hTStar : wfsT P a = true := (wfsIter_mono_le P hLeN).1 a h1
      exact False.elim (wfs_disjoint P a ⟨hTStar, hF⟩)
    · exact h2
  have hPrev : (wfsIter P (canonicalSigmaNat P a - 1)).2 a = false := by
    have hEqS : canonicalSigmaNat P a = findMinStage pred (P.numAtoms + 1) 0 := rfl
    have hp := hSpec.2.2.2 (canonicalSigmaNat P a - 1) (by rw [← hEqS]; omega)
    simp only [pred, Bool.or_eq_false_iff] at hp
    exact hp.2
  exact ⟨hPos, hLeN, hInF, hPrev⟩

private theorem canonicalSigmaNat_le_of_T {P : GroundProgram} {k a : Nat}
    (hk : k ≤ P.numAtoms) (h : (wfsIter P k).1 a = true) :
    canonicalSigmaNat P a ≤ k := by
  let pred := fun m => (wfsIter P m).1 a || (wfsIter P m).2 a
  have hEx : ∃ m, 0 ≤ m ∧ m < 0 + (P.numAtoms + 1) ∧ pred m = true :=
    ⟨k, Nat.zero_le _, by omega, by simp [pred, h]⟩
  have hSpec := findMinStage_spec pred (P.numAtoms + 1) 0 (fun _ h0 => False.elim (Nat.not_lt_zero _ h0)) hEx
  apply Classical.byContradiction; intro hGt
  have hFalse := hSpec.2.2.2 k (by change k < canonicalSigmaNat P a; omega)
  simp [pred, h] at hFalse

private theorem canonicalSigmaNat_le_of_F {P : GroundProgram} {k a : Nat}
    (hk : k ≤ P.numAtoms) (h : (wfsIter P k).2 a = true) :
    canonicalSigmaNat P a ≤ k := by
  let pred := fun m => (wfsIter P m).1 a || (wfsIter P m).2 a
  have hEx : ∃ m, 0 ≤ m ∧ m < 0 + (P.numAtoms + 1) ∧ pred m = true :=
    ⟨k, Nat.zero_le _, by omega, by simp [pred, h]⟩
  have hSpec := findMinStage_spec pred (P.numAtoms + 1) 0 (fun _ h0 => False.elim (Nat.not_lt_zero _ h0)) hEx
  apply Classical.byContradiction; intro hGt
  have hFalse := hSpec.2.2.2 k (by change k < canonicalSigmaNat P a; omega)
  simp [pred, h] at hFalse

private theorem canonicalEllSNat_spec {P : GroundProgram} {a : Nat}
    (hG : gamma P (wfsT P) a = true) :
    let s := canonicalEllSNat P a
    1 ≤ s ∧ s ≤ P.numAtoms ∧ reductStage P (wfsT P) s a = true ∧
    reductStage P (wfsT P) (s - 1) a = false := by
  let pred := fun k => reductStage P (wfsT P) k a
  have hEx : ∃ k, 0 ≤ k ∧ k < 0 + (P.numAtoms + 1) ∧ pred k = true :=
    ⟨P.numAtoms, Nat.zero_le _, by omega, hG⟩
  have hSpec := findMinStage_spec pred (P.numAtoms + 1) 0 (fun _ h => False.elim (Nat.not_lt_zero _ h)) hEx
  have hPos : 1 ≤ canonicalEllSNat P a := by
    apply Classical.byContradiction; intro h0
    have hEq0 : canonicalEllSNat P a = 0 := by omega
    have hP0 := hSpec.2.2.1
    change pred (canonicalEllSNat P a) = true at hP0
    rw [hEq0] at hP0; cases hP0
  have hLeN : canonicalEllSNat P a ≤ P.numAtoms := by
    have := hSpec.2.1; change canonicalEllSNat P a < 0 + (P.numAtoms + 1) at this; omega
  have hEqS : canonicalEllSNat P a = findMinStage pred (P.numAtoms + 1) 0 := rfl
  exact ⟨hPos, hLeN, hSpec.2.2.1, hSpec.2.2.2 (canonicalEllSNat P a - 1) (by rw [← hEqS]; omega)⟩

private theorem canonicalEllSNat_le_of_stage {P : GroundProgram} {k a : Nat}
    (hk : k ≤ P.numAtoms) (h : reductStage P (wfsT P) k a = true) :
    canonicalEllSNat P a ≤ k := by
  let pred := fun m => reductStage P (wfsT P) m a
  have hEx : ∃ m, 0 ≤ m ∧ m < 0 + (P.numAtoms + 1) ∧ pred m = true :=
    ⟨k, Nat.zero_le _, by omega, h⟩
  have hSpec := findMinStage_spec pred (P.numAtoms + 1) 0 (fun _ h0 => False.elim (Nat.not_lt_zero _ h0)) hEx
  apply Classical.byContradiction; intro hGt
  have hFalse := hSpec.2.2.2 k (by change k < canonicalEllSNat P a; omega)
  simp [pred, h] at hFalse

/-- Canonical `BitVec 64` rank columns `(sigma*, ellS*)` witnessing `DualRankCert` for `WFS(P)`. -/
def canonicalSigma (P : GroundProgram) (a : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (canonicalSigmaNat P a)

def canonicalEllS (P : GroundProgram) (a : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (canonicalEllSNat P a)

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Completeness direction: `WFS(P)` always possesses a canonical `DualRankCert` over `BitVec 64`! -/
theorem dualRank_complete {P : GroundProgram} (hWf : P.WF) :
    DualRankCert P (wfsT P) (wfsF P) (canonicalSigma P) (canonicalEllS P) := by
  have hN64 : P.numAtoms < 2 ^ 64 := by have := hWf.2.1; omega
  refine ⟨fun _ h => wfs_bounded_T P h, fun _ h => wfs_bounded_F P h, fun a _ => wfs_disjoint P a,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- (WFS-T-Rank)
    intro a hTa
    obtain ⟨hPos, hLeN, hInT, _⟩ := canonicalSigmaNat_spec_T hTa
    have hEqS : canonicalSigmaNat P a = (canonicalSigmaNat P a - 1) + 1 := by omega
    rw [hEqS] at hInT
    rcases tpOp_iff.mp hInT with ⟨_, r, hr, hHead, hPosB, hNegC⟩
    refine ⟨r, hr, hHead, ?_, ?_⟩
    · intro b hb
      have hTbPrev := hPosB b hb
      have hTb : wfsT P b = true := (wfsIter_mono_le P (by omega : canonicalSigmaNat P a - 1 ≤ P.numAtoms)).1 b hTbPrev
      have hLe := canonicalSigmaNat_le_of_T (by omega) hTbPrev
      have hBor := computeBorrow64_spec (canonicalSigma P b) (canonicalSigma P a)
      have hLt : (canonicalSigma P b).toNat < (canonicalSigma P a).toNat := by
        simp only [canonicalSigma]
        rw [bv64_toNat_ofNat_lt (by omega), bv64_toNat_ofNat_lt (by omega)]
        omega
      exact ⟨hTb, computeBorrow64 _ _, hBor, (borrow64Eq_lt_iff hBor).mpr hLt⟩
    · intro c hc
      have hFcPrev := hNegC c hc
      have hFc : wfsF P c = true := (wfsIter_mono_le P (by omega : canonicalSigmaNat P a - 1 ≤ P.numAtoms)).2 c hFcPrev
      have hLe := canonicalSigmaNat_le_of_F (by omega) hFcPrev
      have hBor := computeBorrow64_spec (canonicalSigma P c) (canonicalSigma P a)
      have hLt : (canonicalSigma P c).toNat < (canonicalSigma P a).toNat := by
        simp only [canonicalSigma]
        rw [bv64_toNat_ofNat_lt (by omega), bv64_toNat_ofNat_lt (by omega)]
        omega
      exact ⟨hFc, computeBorrow64 _ _, hBor, (borrow64Eq_lt_iff hBor).mpr hLt⟩
  · -- (WFS-F-Unfounded)
    intro a hFa r hr hHead
    obtain ⟨hPos, hLeN, hInF, _⟩ := canonicalSigmaNat_spec_F hFa
    have hEqS : canonicalSigmaNat P a = (canonicalSigmaNat P a - 1) + 1 := by omega
    rw [hEqS] at hInF
    obtain ⟨_, hNotG⟩ := complGamma_iff.mp hInF
    apply Classical.byContradiction
    intro hNo
    have hPosG : ∀ b ∈ r.pos, gamma P (wfsIter P (canonicalSigmaNat P a - 1)).1 b = true := by
      intro b hb
      cases hg : gamma P (wfsIter P (canonicalSigmaNat P a - 1)).1 b with
      | true => rfl
      | false =>
        have hbLt : b < P.numAtoms := (hWf.2.2 r hr).2.1 b hb
        have hFbS : (wfsIter P (canonicalSigmaNat P a)).2 b = true := by
          rw [hEqS]; exact complGamma_iff.mpr ⟨hbLt, hg⟩
        have hFb : wfsF P b = true := (wfsIter_mono_le P hLeN).2 b hFbS
        have hLeB := canonicalSigmaNat_le_of_F hLeN hFbS
        have hBor := computeBorrow64_spec (canonicalSigma P a) (canonicalSigma P b)
        have hLe : (canonicalSigma P b).toNat ≤ (canonicalSigma P a).toNat := by
          simp only [canonicalSigma]
          rw [bv64_toNat_ofNat_lt (by omega), bv64_toNat_ofNat_lt (by omega)]
          exact hLeB
        exact False.elim (hNo (Or.inl ⟨b, hb, hFb, computeBorrow64 _ _, hBor, (borrow64Eq_le_iff hBor).mpr hLe⟩))
    have hNegT : ∀ c ∈ r.neg, (wfsIter P (canonicalSigmaNat P a - 1)).1 c = false := by
      intro c hc
      cases ht : (wfsIter P (canonicalSigmaNat P a - 1)).1 c with
      | false => rfl
      | true =>
        have hTc : wfsT P c = true := (wfsIter_mono_le P (by omega : canonicalSigmaNat P a - 1 ≤ P.numAtoms)).1 c ht
        have hLeC := canonicalSigmaNat_le_of_T (by omega) ht
        have hBor := computeBorrow64_spec (canonicalSigma P c) (canonicalSigma P a)
        have hLt : (canonicalSigma P c).toNat < (canonicalSigma P a).toNat := by
          simp only [canonicalSigma]
          rw [bv64_toNat_ofNat_lt (by omega), bv64_toNat_ofNat_lt (by omega)]
          omega
        exact False.elim (hNo (Or.inr ⟨c, hc, hTc, computeBorrow64 _ _, hBor, (borrow64Eq_lt_iff hBor).mpr hLt⟩))
    have hInG : reductTp P (wfsIter P (canonicalSigmaNat P a - 1)).1
        (gamma P (wfsIter P (canonicalSigmaNat P a - 1)).1) a = true :=
      reductTp_iff.mpr ⟨wfs_bounded_F P hFa, r, hr, hHead, hPosG, hNegT⟩
    rw [gamma_fix P _ a] at hInG
    rw [hNotG] at hInG; cases hInG
  · -- (WFS-Closed) (a)
    intro r hr hPos hNeg
    rw [← wfs_fix_T P r.head]
    exact tpOp_iff.mpr ⟨(hWf.2.2 r hr).1, r, hr, rfl, hPos, hNeg⟩
  · -- (WFS-Closed) (b)
    intro r hr hPos hNeg
    have hPosG : ∀ b ∈ r.pos, gamma P (wfsT P) b = true := by
      intro b hb
      have hbLt := (hWf.2.2 r hr).2.1 b hb
      have hFb := hPos b hb
      rw [← wfs_fix_F P b] at hFb
      simp [complGamma, hbLt] at hFb
      exact hFb
    have hInG : gamma P (wfsT P) r.head = true := by
      rw [← gamma_fix P (wfsT P) r.head]
      exact reductTp_iff.mpr ⟨(hWf.2.2 r hr).1, r, hr, rfl, hPosG, hNeg⟩
    rw [← wfs_fix_F P r.head]
    simp [complGamma, hInG]
  · -- (WFS-S-Rank)
    intro a hlt hFa
    rw [← wfs_fix_F P a] at hFa
    simp only [complGamma, hlt, decide_true, Bool.true_and, Bool.not_eq_false'] at hFa
    obtain ⟨hPos, hLeN, hInS, _⟩ := canonicalEllSNat_spec hFa
    have hEqS : canonicalEllSNat P a = (canonicalEllSNat P a - 1) + 1 := by omega
    rw [hEqS] at hInS
    rcases reductTp_iff.mp hInS with ⟨_, r, hr, hHead, hPosB, hNegC⟩
    refine ⟨r, hr, hHead, hNegC, ?_⟩
    intro b hb
    have hSbPrev := hPosB b hb
    have hGb : gamma P (wfsT P) b = true := reductStage_sub_gamma P (wfsT P) _ b hSbPrev
    have hFb : wfsF P b = false := by rw [← wfs_fix_F P b]; simp [complGamma, hGb]
    have hLeB := canonicalEllSNat_le_of_stage (by omega) hSbPrev
    have hBor := computeBorrow64_spec (canonicalEllS P b) (canonicalEllS P a)
    have hLt : (canonicalEllS P b).toNat < (canonicalEllS P a).toNat := by
      simp only [canonicalEllS]
      rw [bv64_toNat_ofNat_lt (by omega), bv64_toNat_ofNat_lt (by omega)]
      omega
    exact ⟨hFb, computeBorrow64 _ _, hBor, (borrow64Eq_lt_iff hBor).mpr hLt⟩

/-- **Master Theorem (`wfs_dualRank_iff` — `WFS-DualRank-Sound`)**:
    A partition `(t, f)` admits unsigned 64-bit `Borrow64Eq` dual ranks `(sigma, ellS)` satisfying
    `(WFS-T-Rank)`, `(WFS-F-Unfounded)`, `(WFS-Closed)`, and `(WFS-S-Rank)` **if and only if**
    `(t, f)` is the unique Van Gelder–Ross–Schlipf well-founded model `(T*, F*) = WFS(P)`! -/
theorem wfs_dualRank_iff {P : GroundProgram} (hWf : P.WF) (t f : AtomSet) :
    (∃ sigma ellS, DualRankCert P t f sigma ellS) ↔
      (SameSet t (wfsT P) ∧ SameSet f (wfsF P)) := by
  constructor
  · rintro ⟨sigma, ellS, hCert⟩
    exact dualRank_sound hWf hCert
  · rintro ⟨hT, hF⟩
    refine ⟨canonicalSigma P, canonicalEllS P, ?_⟩
    have hTeq : t = wfsT P := funext hT
    have hFeq : f = wfsF P := funext hF
    subst hTeq hFeq
    exact dualRank_complete hWf

/-! ### Anti-Spoofing Falsifier Theorems -/

/-- Circular delegation program `admin(A) <- admin(B); admin(B) <- admin(A)` (atoms `0, 1`). -/
def circularAdminProgram : GroundProgram :=
  ⟨2, [⟨0, [1], []⟩, ⟨1, [0], []⟩]⟩

theorem circularAdminProgram_wf : circularAdminProgram.WF := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [circularAdminProgram, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl <;> simp [circularAdminProgram]

/-- **Falsifier 1 (`falsifier_clark_circular_spoof_rejected`)**:
    On `admin(A) <-> admin(B)`:
    1. True `WFS(P)` classifies BOTH `admin(A)` and `admin(B)` as `False` (`F* = {0, 1}`);
    2. Circular Clark-completion spoof `T = {0, 1}, F = ∅` admits NO `DualRankCert`;
    3. Unfounded hiding-in-`U` spoof `T = ∅, F = ∅` (`U = {0, 1}`) admits NO `DualRankCert`! -/
theorem falsifier_clark_circular_spoof_rejected :
    wfsT circularAdminProgram 0 = false ∧ wfsF circularAdminProgram 0 = true ∧
    wfsT circularAdminProgram 1 = false ∧ wfsF circularAdminProgram 1 = true ∧
    (∀ sigma ellS, ¬ DualRankCert circularAdminProgram (fun a => decide (a < 2)) (fun _ => false) sigma ellS) ∧
    (∀ sigma ellS, ¬ DualRankCert circularAdminProgram (fun _ => false) (fun _ => false) sigma ellS) := by
  have hF0 : wfsF circularAdminProgram 0 = true := by decide
  have hF1 : wfsF circularAdminProgram 1 = true := by decide
  have hT0 : wfsT circularAdminProgram 0 = false := by decide
  have hT1 : wfsT circularAdminProgram 1 = false := by decide
  refine ⟨hT0, hF0, hT1, hF1, ?_, ?_⟩
  · intro sigma ellS hCert
    have hSound := (wfs_dualRank_iff circularAdminProgram_wf _ _).mp ⟨sigma, ellS, hCert⟩
    have h0 := hSound.1 0
    rw [hT0] at h0; cases h0
  · intro sigma ellS hCert
    have hSound := (wfs_dualRank_iff circularAdminProgram_wf _ _).mp ⟨sigma, ellS, hCert⟩
    have h0 := hSound.2 0
    rw [hF0] at h0; cases h0

/-- Conflicted unstratified negation program `a <- ~b; b <- ~a` (atoms `0, 1`). -/
def evenNegCycleProgram : GroundProgram :=
  ⟨2, [⟨0, [], [1]⟩, ⟨1, [], [0]⟩]⟩

theorem evenNegCycleProgram_wf : evenNegCycleProgram.WF := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [evenNegCycleProgram, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl <;> simp [evenNegCycleProgram]

/-- **Falsifier 2 (`falsifier_even_neg_cycle_2val_spoof_rejected`)**:
    On `a <- ~b; b <- ~a`:
    1. True `WFS(P)` classifies BOTH `a` and `b` as `Undefined` (`T* = ∅, F* = ∅, U* = {0, 1}`);
    2. 2-valued partial-fixpoint spoof `T = {0}, F = {1}` admits NO `DualRankCert`;
    3. Symmetric 2-valued spoof `T = {1}, F = {0}` admits NO `DualRankCert`! -/
theorem falsifier_even_neg_cycle_2val_spoof_rejected :
    wfsT evenNegCycleProgram 0 = false ∧ wfsF evenNegCycleProgram 0 = false ∧
    wfsT evenNegCycleProgram 1 = false ∧ wfsF evenNegCycleProgram 1 = false ∧
    (∀ sigma ellS, ¬ DualRankCert evenNegCycleProgram (fun a => a == 0) (fun a => a == 1) sigma ellS) ∧
    (∀ sigma ellS, ¬ DualRankCert evenNegCycleProgram (fun a => a == 1) (fun a => a == 0) sigma ellS) := by
  have hT0 : wfsT evenNegCycleProgram 0 = false := by decide
  have hF0 : wfsF evenNegCycleProgram 0 = false := by decide
  have hT1 : wfsT evenNegCycleProgram 1 = false := by decide
  have hF1 : wfsF evenNegCycleProgram 1 = false := by decide
  refine ⟨hT0, hF0, hT1, hF1, ?_, ?_⟩
  · intro sigma ellS hCert
    have hSound := (wfs_dualRank_iff evenNegCycleProgram_wf _ _).mp ⟨sigma, ellS, hCert⟩
    have h0 := hSound.1 0
    rw [hT0] at h0; cases h0
  · intro sigma ellS hCert
    have hSound := (wfs_dualRank_iff evenNegCycleProgram_wf _ _).mp ⟨sigma, ellS, hCert⟩
    have h1 := hSound.1 1
    rw [hT1] at h1; cases h1

/-! ## 4. Parametric Single-Source `SLBC v2` Circuit Emitter (`emitWfsDualRankCircuit`) -/

/-- Ceiling `log2` bounded below by `1` so `SelfShout` `addrBits ≥ 1`. -/
def natLog2CeilPos (n : Nat) : Nat :=
  let rec go (fuel k pow2 : Nat) : Nat :=
    match fuel with
    | 0 => max 1 k
    | f + 1 => if n ≤ pow2 then max 1 k else go f (k + 1) (2 * pow2)
  go 32 0 1

theorem natLog2CeilPos_spec {n : Nat} (hn : n < 2 ^ 32) :
    1 ≤ natLog2CeilPos n ∧ n ≤ 2 ^ natLog2CeilPos n := by
  suffices ∀ fuel k, n < 2 ^ (k + fuel) →
      1 ≤ natLog2CeilPos.go n fuel k (2 ^ k) ∧ n ≤ 2 ^ (natLog2CeilPos.go n fuel k (2 ^ k)) by
    simpa [natLog2CeilPos] using this 32 0 (by simpa using hn)
  intro fuel
  induction fuel with
  | zero =>
    intro k hlt
    simp only [natLog2CeilPos.go]
    refine ⟨Nat.le_max_left 1 k, ?_⟩
    have hle : k ≤ max 1 k := Nat.le_max_right 1 k
    have hpow : 2 ^ k ≤ 2 ^ max 1 k := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hlt' : n < 2 ^ k := by simpa using hlt
    exact Nat.le_trans (Nat.le_of_lt hlt') hpow
  | succ f ih =>
    intro k hlt
    simp only [natLog2CeilPos.go]
    split
    · rename_i hle
      refine ⟨Nat.le_max_left 1 k, ?_⟩
      exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right 1 k))
    · have h2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      exact ih (k + 1) (by rw [show k + 1 + f = k + (f + 1) by omega]; exact hlt)

/-- 10 contiguous witness words per atom `a ∈ 0..N` (stride `10` for `UniformRowBlock`):
    `0: t[a], 1: f[a], 2: sigma[a], 3: ellS[a], 4: tMask[a], 5: fMask[a],
     6: rT[a], 7: sumT[a], 8: rS[a], 9: sumS[a]`. -/
def ATOM_STRIDE : Nat := 10
def atomT (a : Nat) : Nat := ATOM_STRIDE * a + 0
def atomF (a : Nat) : Nat := ATOM_STRIDE * a + 1
def atomSigma (a : Nat) : Nat := ATOM_STRIDE * a + 2
def atomEllS (a : Nat) : Nat := ATOM_STRIDE * a + 3
def atomTMask (a : Nat) : Nat := ATOM_STRIDE * a + 4
def atomFMask (a : Nat) : Nat := ATOM_STRIDE * a + 5
def atomRT (a : Nat) : Nat := ATOM_STRIDE * a + 6
def atomSumT (a : Nat) : Nat := ATOM_STRIDE * a + 7
def atomRS (a : Nat) : Nat := ATOM_STRIDE * a + 8
def atomSumS (a : Nat) : Nat := ATOM_STRIDE * a + 9

/-- Rule-summary arena base word offset (`2^addrBits` words). -/
def ruleArenaOff (P : GroundProgram) : Nat := ATOM_STRIDE * P.numAtoms

/-- Number of `SelfShout` address bits for the rule-summary arena (`≥ 1`). -/
def ruleAddrBits (P : GroundProgram) : Nat := natLog2CeilPos (max 1 P.rules.length)

/-- Arena word count `2^(ruleAddrBits P)`. -/
def ruleArenaLen (P : GroundProgram) : Nat := 2 ^ ruleAddrBits P

/-- Pack `(head, validT, validS)` into one 64-bit arena word:
    bits `0..31 = head`, bit `32 = validT`, bit `33 = validS`. -/
def packRuleSummary (head : Nat) (vt vs : Bool) : BitVec 64 :=
  BitVec.ofNat 64 head ^^^
    ((if vt then 1#64 else 0#64) <<< 32) ^^^
    ((if vs then 1#64 else 0#64) <<< 33)

/-- Public I/O vector exposing `(t[0], f[0], t[1], f[1], ..., t[N-1], f[N-1])`. -/
def wfsPubIo (P : GroundProgram) : List (BitVec 64) :=
  (List.range P.numAtoms).flatMap fun a =>
    [if wfsT P a then 1#64 else 0#64, if wfsF P a then 1#64 else 0#64]

/-- Public I/O word indices `[atomT 0, atomF 0, ..., atomT (N-1), atomF (N-1)]`. -/
def wfsPubIoWords (P : GroundProgram) : List Nat :=
  (List.range P.numAtoms).flatMap fun a => [atomT a, atomF a]

/-- `bit0ToMask`: 1 `SlabAndRow` forcing `mask = if bit = 1#64 then allOnes else 0#64` (for `bit ∈ {0,1}`). -/
def bit0ToMaskRow (bit mask : Nat) : SlabAndRow :=
  let bShl := SlabLin.shift bit (.sll 1)
  let mShl := SlabLin.shift mask (.sll 1)
  let diff := (SlabLin.word mask).xor (SlabLin.word bit)
  let diffShl := mShl.xor bShl
  ⟨bShl, mShl, diffShl.xor diff⟩

/-- **`UniformRowBlock` for all `N` atoms (`SLBC v2`)**:
    Codes `0..9` name the 10 strided atom columns (`off = 0..9, stride = 10`); code `10` is `.index` (`a`). -/
def atomUniformBlock (P : GroundProgram) : UniformRowBlock :=
  let refs : List BlockRef :=
    (List.range ATOM_STRIDE).map (fun j => BlockRef.affine j ATOM_STRIDE) ++ [.index]
  let wT := SlabLin.word 0
  let wF := SlabLin.word 1
  let wTMask := SlabLin.word 4
  let wFMask := SlabLin.word 5
  let wRT := SlabLin.word 6
  let wSumT := SlabLin.word 7
  let wRS := SlabLin.word 8
  let wSumS := SlabLin.word 9
  let wIdxShl32 := SlabLin.shift 10 (.sll 32)
  let sumTShl32 := SlabLin.shift 7 (.sll 32)
  let sumTShr32 := SlabLin.shift 7 (.srl 32)
  let sumSShl32 := SlabLin.shift 9 (.sll 32)
  let sumSShr33 := SlabLin.shift 9 (.srl 33)
  let templateAndRows : List SlabAndRow :=
    [ ⟨wT, SlabLin.const (~~~1#64), SlabLin.zero⟩
    , ⟨wF, SlabLin.const (~~~1#64), SlabLin.zero⟩
    , ⟨wT, wF, SlabLin.zero⟩
    , bit0ToMaskRow 0 4
    , bit0ToMaskRow 1 5
    , ⟨wTMask, sumTShl32.xor wIdxShl32, SlabLin.zero⟩
    , ⟨wT, sumTShr32.xor (SlabLin.const 1#64), SlabLin.zero⟩
    , ⟨wFMask.not, sumSShl32.xor wIdxShl32, SlabLin.zero⟩
    , ⟨wF.xor (SlabLin.const 1#64), sumSShr33.xor (SlabLin.const 1#64), SlabLin.zero⟩
    ]
  let templateShoutReads : List ShoutReadRow :=
    [ ⟨0, wRT, [wSumT]⟩
    , ⟨0, wRS, [wSumS]⟩
    ]
  { count := P.numAtoms, idxBase := 0, refs, templateAndRows, templateShoutReads }

/-- Incremental flat-row emitter state for per-rule constraints. -/
structure RuleEmitState where
  nextWord : Nat
  rows : List SlabAndRow := []
  deriving Repr

def RuleEmitState.alloc (st : RuleEmitState) : Nat × RuleEmitState :=
  (st.nextWord, { st with nextWord := st.nextWord + 1 })

def RuleEmitState.push (st : RuleEmitState) (r : SlabAndRow) : RuleEmitState :=
  { st with rows := st.rows ++ [r] }

/-- Fold conjunction of 1-bit linear forms into a single `SlabLin` (allocating 1 temp word per step). -/
def emitAndFold : List SlabLin → SlabLin → RuleEmitState → SlabLin × RuleEmitState
  | [], init, st => (init, st)
  | x :: xs, init, st =>
    let (tmp, st1) := st.alloc
    let st2 := st1.push ⟨init, x, SlabLin.word tmp⟩
    emitAndFold xs (SlabLin.word tmp) st2

/-- Emit constraints for one positive body literal `b` of a rule with head `head` and flags `(vT, vS)`. -/
def emitPosLit (head vT vS : Nat) (acc : List Nat × RuleEmitState) (b : Nat) : List Nat × RuleEmitState :=
  let (blks, s) := acc
  let (cb, s) := s.alloc
  let s := s.push (borrow64Row (SlabLin.word (atomSigma b)) (SlabLin.word (atomSigma head)) cb)
  let s := s.push ⟨SlabLin.word vT, (SlabLin.word (atomT b)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let s := s.push ⟨SlabLin.word vT, (SlabLin.shift cb (.srl 63)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let (db, s) := s.alloc
  let s := s.push (borrow64Row (SlabLin.word (atomEllS b)) (SlabLin.word (atomEllS head)) db)
  let s := s.push ⟨SlabLin.word vS, SlabLin.word (atomF b), SlabLin.zero⟩
  let s := s.push ⟨SlabLin.word vS, (SlabLin.shift db (.srl 63)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let (eb, s) := s.alloc
  let s := s.push (borrow64Row (SlabLin.word (atomSigma head)) (SlabLin.word (atomSigma b)) eb)
  let (blk, s) := s.alloc
  let s := s.push ⟨SlabLin.word (atomF b), (SlabLin.shift eb (.srl 63)).xor (SlabLin.const 1#64), SlabLin.word blk⟩
  (blks ++ [blk], s)

/-- Emit constraints for one negative body literal `c` of a rule with head `head` and flags `(vT, vS)`. -/
def emitNegLit (head vT vS : Nat) (acc : List Nat × RuleEmitState) (c : Nat) : List Nat × RuleEmitState :=
  let (blks, s) := acc
  let (cc, s) := s.alloc
  let s := s.push (borrow64Row (SlabLin.word (atomSigma c)) (SlabLin.word (atomSigma head)) cc)
  let s := s.push ⟨SlabLin.word vT, (SlabLin.word (atomF c)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let s := s.push ⟨SlabLin.word vT, (SlabLin.shift cc (.srl 63)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let s := s.push ⟨SlabLin.word vS, SlabLin.word (atomT c), SlabLin.zero⟩
  let (blk, s) := s.alloc
  let s := s.push ⟨SlabLin.word (atomT c), SlabLin.shift cc (.srl 63), SlabLin.word blk⟩
  (blks ++ [blk], s)

/-- Emit all constraints for rule `i` (`r = ⟨head, pos, neg⟩`) into `st`. -/
def emitOneRule (arenaOff i : Nat) (r : GroundRule) (st : RuleEmitState) : RuleEmitState :=
  let (vT, st) := st.alloc
  let (vS, st) := st.alloc
  let st := st.push ⟨SlabLin.word vT, SlabLin.const (~~~1#64), SlabLin.zero⟩
  let st := st.push ⟨SlabLin.word vS, SlabLin.const (~~~1#64), SlabLin.zero⟩
  let packed := ((SlabLin.const (BitVec.ofNat 64 r.head)).xor (SlabLin.shift vT (.sll 32))).xor
    (SlabLin.shift vS (.sll 33))
  let st := st.push (SlabAndRow.eqLin (SlabLin.word (arenaOff + i)) packed)
  let (posBlks, st) := r.pos.foldl (emitPosLit r.head vT vS) ([], st)
  let (negBlks, st) := r.neg.foldl (emitNegLit r.head vT vS) ([], st)
  let notBlks := (posBlks ++ negBlks).map (fun blk => (SlabLin.word blk).xor (SlabLin.const 1#64))
  let (unblocked, st) := emitAndFold notBlks (SlabLin.word (atomF r.head)) st
  let st := st.push (SlabAndRow.eqLin unblocked SlabLin.zero)
  let litsT := r.pos.map (fun b => SlabLin.word (atomT b)) ++ r.neg.map (fun c => SlabLin.word (atomF c))
  let (bodyT, st) := emitAndFold litsT (SlabLin.const 1#64) st
  let st := st.push ⟨bodyT, (SlabLin.word (atomT r.head)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let litsS :=
    r.pos.map (fun b => (SlabLin.word (atomF b)).xor (SlabLin.const 1#64)) ++
    r.neg.map (fun c => (SlabLin.word (atomT c)).xor (SlabLin.const 1#64))
  let (bodyS, st) := emitAndFold litsS (SlabLin.const 1#64) st
  st.push ⟨bodyS, SlabLin.word (atomF r.head), SlabLin.zero⟩

/-- Emit padding zero-pins for unused rule-arena entries `numRules .. arenaLen - 1`. -/
def emitArenaPadRows (arenaOff numRules arenaLen : Nat) (st : RuleEmitState) : RuleEmitState :=
  (List.range (arenaLen - numRules)).foldl (fun s k =>
    s.push (SlabAndRow.eqLin (SlabLin.word (arenaOff + numRules + k)) SlabLin.zero)) st

/-- **Parametric Single-Source `SLBC v2` Circuit Emitter (`emitWfsDualRankCircuit`)**:
    Compiles ANY ground normal Datalog program `P` into a verified `SLBC v2` `SlabCircuit`
    checking `WFS-DualRank` (`0` handwritten Rust constraints!). -/
def emitWfsDualRankCircuit (P : GroundProgram) : SlabCircuit :=
  let arenaOff := ruleArenaOff P
  let arenaLen := ruleArenaLen P
  let st0 : RuleEmitState := { nextWord := arenaOff + arenaLen }
  let st1 := (P.rules.zipIdx).foldl (fun s (r, i) => emitOneRule arenaOff i r s) st0
  let st2 := emitArenaPadRows arenaOff P.rules.length arenaLen st1
  { numWords := st2.nextWord
    pubIoWords := wfsPubIoWords P
    andRows := st2.rows
    mulRows := []
    shoutTables := [⟨ruleAddrBits P, 1, .witnessSlice arenaOff⟩]
    shoutReads := []
    blocks := [atomUniformBlock P] }

/-! ### Bit-Level Soundness Lemmas for `emitWfsDualRankCircuit` -/

private theorem bv_bool_of_and_not1 {x : BitVec 64} (h : (x &&& ~~~1#64) = 0#64) :
    x = 0#64 ∨ x = 1#64 := by
  have hGe1 : ∀ i, 1 ≤ i → i < 64 → x.getLsbD i = false := by
    intro i hi h64
    have hbi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, h64, decide_true,
      Bool.true_and] at hbi
    have h1i : (1#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [h64, hdiv]
    simp [h1i] at hbi
    exact hbi
  cases h0 : x.getLsbD 0
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h0
    | succ j => simpa using hGe1 (j + 1) (by omega) hi
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h0
    | succ j =>
      have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [hi, hdiv]
      rw [hGe1 (j + 1) (by omega) hi, h1]

private theorem bv_bit0_mask_sound {bit mask : BitVec 64}
    (hb : bit = 0#64 ∨ bit = 1#64)
    (h : ((bit <<< 1) &&& (mask <<< 1)) ^^^ ((mask ^^^ bit) <<< 1) ^^^ (mask ^^^ bit) = 0#64) :
    mask = if bit = 1#64 then BitVec.allOnes 64 else 0#64 := by
  have hbit : ∀ i < 64,
      (((bit <<< 1).getLsbD i && (mask <<< 1).getLsbD i) ^^
        ((mask ^^^ bit) <<< 1).getLsbD i ^^ (mask ^^^ bit).getLsbD i) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    exact h0
  rcases hb with rfl | rfl
  · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
    have hAll : ∀ i < 64, mask.getLsbD i = false := by
      intro i
      induction i with
      | zero =>
        intro _; have h0 := hbit 0 (by decide)
        simpa [BitVec.getLsbD_shiftLeft] using h0
      | succ j ih =>
        intro hj
        have hj' := ih (by omega)
        have h1 := hbit (j + 1) hj
        rw [shl1_bit_succ _ j hj, shl1_bit_succ _ j hj, shl1_bit_succ _ j hj] at h1
        simp [hj'] at h1; exact h1
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hAll i hi]
  · simp only [↓reduceIte]
    have hAll : ∀ i < 64, mask.getLsbD i = true := by
      intro i
      induction i with
      | zero =>
        intro _; have h0 := hbit 0 (by decide)
        rw [shl1_bit_zero, shl1_bit_zero, shl1_bit_zero] at h0
        simp only [Bool.false_and, Bool.false_xor, BitVec.getLsbD_xor,
          show (1#64 : BitVec 64).getLsbD 0 = true by decide] at h0
        cases hm : mask.getLsbD 0 <;> simp_all
      | succ j ih =>
        intro hj
        have hj' := ih (by omega)
        have h1 := hbit (j + 1) hj
        rw [shl1_bit_succ _ j hj, shl1_bit_succ _ j hj, shl1_bit_succ _ j hj] at h1
        have h1j1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hj, hdiv]
        simp only [BitVec.getLsbD_xor, hj', h1j1, Bool.xor_false] at h1
        cases (1#64 : BitVec 64).getLsbD j <;> cases hm : mask.getLsbD (j + 1) <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [hAll i hi, BitVec.getLsbD_allOnes]; simp [hi]

private theorem packRuleSummary_shl32 {head : Nat} (_hHead : head < 2 ^ 32) (vt vs : Bool) :
    (packRuleSummary head vt vs <<< 32) = (BitVec.ofNat 64 head <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packRuleSummary, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 32
  · simp [hlt]
  · have h32 : i - 32 < 32 := by omega
    have h33 : i - 32 < 33 := by omega
    simp [hlt, h32, h33]

private theorem packRuleSummary_shr32_bit0 {head : Nat} (hHead : head < 2 ^ 32) (vt vs : Bool) :
    ((packRuleSummary head vt vs >>> 32) ^^^ 1#64).getLsbD 0 = !vt := by
  simp only [packRuleSummary, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    show (0 : Nat) + 32 = 32 by rfl, BitVec.getLsbD_shiftLeft,
    show (32 : Nat) < 64 by decide, decide_true, Bool.true_and,
    show ¬ (32 < 32) by decide, show (32 : Nat) < 33 by decide,
    show (1#64 : BitVec 64).getLsbD 0 = true by decide, decide_false, Bool.not_false,
    Bool.not_true, Bool.false_and, Bool.xor_false]
  have hH32 : (BitVec.ofNat 64 head).getLsbD 32 = false := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : head / 2 ^ 32 = 0 := Nat.div_eq_of_lt hHead
    simp [hdiv]
  rw [hH32, Bool.false_xor]
  cases vt <;> decide

private theorem packRuleSummary_shr33_bit0 {head : Nat} (hHead : head < 2 ^ 32) (vt vs : Bool) :
    ((packRuleSummary head vt vs >>> 33) ^^^ 1#64).getLsbD 0 = !vs := by
  simp only [packRuleSummary, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    show (0 : Nat) + 33 = 33 by rfl, BitVec.getLsbD_shiftLeft,
    show (33 : Nat) < 64 by decide, decide_true, Bool.true_and,
    show ¬ (33 < 32) by decide, show ¬ (33 < 33) by decide,
    show (1#64 : BitVec 64).getLsbD 0 = true by decide, decide_false, Bool.not_false,
    Nat.sub_self]
  have hH33 : (BitVec.ofNat 64 head).getLsbD 33 = false := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : head / 2 ^ 33 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  have hVt1 : ((if vt then 1#64 else 0#64) : BitVec 64).getLsbD 1 = false := by
    cases vt <;> decide
  rw [hH33, hVt1, Bool.false_xor, Bool.false_xor]
  cases vs <;> decide

private theorem shl32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a <<< 32) = (BitVec.ofNat 64 b <<< 32) ↔ a = b := by
  constructor
  · intro h
    have hEq32 : BitVec.ofNat 32 a = BitVec.ofNat 32 b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hBit := congrArg (fun v => v.getLsbD (i + 32)) h
      simp only [BitVec.getLsbD_shiftLeft, show i + 32 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 32 < 32) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
        BitVec.getLsbD_ofNat, show i < 64 by omega, hi] at hBit ⊢
      exact hBit
    have hNat := congrArg BitVec.toNat hEq32
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hNat
    exact hNat
  · intro h; subst h; rfl

private theorem emitAndFold_mono (xs : List SlabLin) (init : SlabLin) (st : RuleEmitState) :
    st.nextWord ≤ (emitAndFold xs init st).2.nextWord ∧
    ∀ r ∈ st.rows, r ∈ (emitAndFold xs init st).2.rows := by
  induction xs generalizing init st with
  | nil => exact ⟨Nat.le_refl _, fun _ h => h⟩
  | cons x xs ih =>
    simp only [emitAndFold, RuleEmitState.alloc, RuleEmitState.push]
    have hRec := ih (SlabLin.word st.nextWord)
      { nextWord := st.nextWord + 1, rows := st.rows ++ [⟨init, x, SlabLin.word st.nextWord⟩] }
    have hLe : st.nextWord + 1 ≤ _ := hRec.1
    exact ⟨by omega, fun r hr => hRec.2 r (by simp [hr])⟩

private theorem emitAndFold_sound (w : Nat → BitVec 64) :
    ∀ (xs : List SlabLin) (init : SlabLin) (st : RuleEmitState),
      (∀ r ∈ (emitAndFold xs init st).2.rows, r.Sat w) →
      (emitAndFold xs init st).1.eval w = xs.foldl (fun acc x => acc &&& x.eval w) (init.eval w)
  | [], _, _, _ => rfl
  | x :: xs, init, st, hSat => by
    simp only [emitAndFold, RuleEmitState.alloc, RuleEmitState.push] at hSat ⊢
    let st2 : RuleEmitState := { nextWord := st.nextWord + 1, rows := st.rows ++ [⟨init, x, SlabLin.word st.nextWord⟩] }
    have hRowMem : (⟨init, x, SlabLin.word st.nextWord⟩ : SlabAndRow) ∈ (emitAndFold xs (SlabLin.word st.nextWord) st2).2.rows :=
      (emitAndFold_mono xs (SlabLin.word st.nextWord) st2).2 _ (by simp [st2])
    have hRowSat : w st.nextWord = init.eval w &&& x.eval w := by
      have hs := hSat _ hRowMem
      simp only [SlabAndRow.Sat, eval_word, BitVec.xor_eq_zero_iff] at hs
      exact hs.symm
    have hRec := emitAndFold_sound w xs (SlabLin.word st.nextWord) st2 hSat
    simpa [eval_word, hRowSat] using hRec

private theorem foldl_and_eq_one_iff (w : Nat → BitVec 64) :
    ∀ (xs : List SlabLin) (init : BitVec 64),
      (init = 0#64 ∨ init = 1#64) →
      (∀ x ∈ xs, x.eval w = 0#64 ∨ x.eval w = 1#64) →
      (xs.foldl (fun acc x => acc &&& x.eval w) init = 1#64 ↔
        init = 1#64 ∧ ∀ x ∈ xs, x.eval w = 1#64)
  | [], init, _, _ => by simp
  | x :: xs, init, hInit, hXs => by
    have hx := hXs x List.mem_cons_self
    have hAndBool : init &&& x.eval w = 0#64 ∨ init &&& x.eval w = 1#64 := by
      rcases hInit with rfl | rfl <;> rcases hx with hx | hx <;> rw [hx] <;> simp
    have hRec := foldl_and_eq_one_iff w xs (init &&& x.eval w) hAndBool
      (fun y hy => hXs y (List.mem_cons_of_mem x hy))
    simp only [List.foldl_cons, hRec, List.mem_cons, forall_eq_or_imp]
    rcases hInit with rfl | rfl <;> rcases hx with hx | hx <;> rw [hx] <;> simp

private theorem emitAndFold_bounded (xs : List SlabLin) (init : SlabLin) (st : RuleEmitState)
    (hSt : ∀ r ∈ st.rows, r.Bounded st.nextWord)
    (hInit : init.Bounded st.nextWord) (hXs : ∀ x ∈ xs, x.Bounded st.nextWord) :
    (emitAndFold xs init st).1.Bounded (emitAndFold xs init st).2.nextWord ∧
    ∀ r ∈ (emitAndFold xs init st).2.rows, r.Bounded (emitAndFold xs init st).2.nextWord := by
  induction xs generalizing init st with
  | nil => exact ⟨hInit, hSt⟩
  | cons x xs ih =>
    simp only [emitAndFold, RuleEmitState.alloc, RuleEmitState.push]
    have hLe : st.nextWord ≤ st.nextWord + 1 := Nat.le_succ _
    have hSt1 : ∀ r ∈ st.rows ++ [⟨init, x, SlabLin.word st.nextWord⟩], r.Bounded (st.nextWord + 1) := by
      intro r hr
      rcases List.mem_append.mp hr with hOld | hNew
      · exact andRow_bounded_mono (hSt r hOld) hLe
      · simp only [List.mem_singleton] at hNew; subst hNew
        exact ⟨lin_bounded_mono hInit hLe, lin_bounded_mono (hXs x List.mem_cons_self) hLe,
          bounded_word (Nat.lt_succ_self _)⟩
    exact ih (SlabLin.word st.nextWord) { nextWord := st.nextWord + 1, rows := _ } hSt1
      (bounded_word (Nat.lt_succ_self _))
      (fun y hy => lin_bounded_mono (hXs y (List.mem_cons_of_mem x hy)) hLe)

private theorem emitPosLit_mono (head vT vS : Nat) (acc : List Nat × RuleEmitState) (b : Nat) :
    acc.2.nextWord ≤ (emitPosLit head vT vS acc b).2.nextWord ∧
    ∀ row ∈ acc.2.rows, row ∈ (emitPosLit head vT vS acc b).2.rows := by
  rcases acc with ⟨blks, s⟩
  simp only [emitPosLit, RuleEmitState.alloc, RuleEmitState.push]
  exact ⟨by omega, fun row hr => by simp [hr]⟩

private theorem emitNegLit_mono (head vT vS : Nat) (acc : List Nat × RuleEmitState) (c : Nat) :
    acc.2.nextWord ≤ (emitNegLit head vT vS acc c).2.nextWord ∧
    ∀ row ∈ acc.2.rows, row ∈ (emitNegLit head vT vS acc c).2.rows := by
  rcases acc with ⟨blks, s⟩
  simp only [emitNegLit, RuleEmitState.alloc, RuleEmitState.push]
  exact ⟨by omega, fun row hr => by simp [hr]⟩

private theorem foldl_posLit_mono (head vT vS : Nat) (l : List Nat) (acc : List Nat × RuleEmitState) :
    acc.2.nextWord ≤ (l.foldl (emitPosLit head vT vS) acc).2.nextWord ∧
    ∀ row ∈ acc.2.rows, row ∈ (l.foldl (emitPosLit head vT vS) acc).2.rows := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => h⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have h1 := emitPosLit_mono head vT vS acc b
    have h2 := ih (emitPosLit head vT vS acc b)
    exact ⟨Nat.le_trans h1.1 h2.1, fun row hr => h2.2 row (h1.2 row hr)⟩

private theorem foldl_negLit_mono (head vT vS : Nat) (l : List Nat) (acc : List Nat × RuleEmitState) :
    acc.2.nextWord ≤ (l.foldl (emitNegLit head vT vS) acc).2.nextWord ∧
    ∀ row ∈ acc.2.rows, row ∈ (l.foldl (emitNegLit head vT vS) acc).2.rows := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => h⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have h1 := emitNegLit_mono head vT vS acc c
    have h2 := ih (emitNegLit head vT vS acc c)
    exact ⟨Nat.le_trans h1.1 h2.1, fun row hr => h2.2 row (h1.2 row hr)⟩

private theorem emitOneRule_mono (arenaOff i : Nat) (r : GroundRule) (st : RuleEmitState) :
    st.nextWord ≤ (emitOneRule arenaOff i r st).nextWord ∧
    ∀ row ∈ st.rows, row ∈ (emitOneRule arenaOff i r st).rows := by
  unfold emitOneRule
  dsimp only [RuleEmitState.alloc, RuleEmitState.push]
  let vT := st.nextWord
  let vS := st.nextWord + 1
  let sInit : RuleEmitState :=
    { nextWord := st.nextWord + 2
      rows := ((st.rows ++ [⟨SlabLin.word vT, SlabLin.const (~~~1#64), SlabLin.zero⟩]) ++
        [⟨SlabLin.word vS, SlabLin.const (~~~1#64), SlabLin.zero⟩]) ++
        [SlabAndRow.eqLin (SlabLin.word (arenaOff + i))
          (((SlabLin.const (BitVec.ofNat 64 r.head)).xor (SlabLin.shift vT (.sll 32))).xor
            (SlabLin.shift vS (.sll 33)))] }
  have hp1 := foldl_posLit_mono r.head vT vS r.pos ([], sInit)
  have hp2 := foldl_negLit_mono r.head vT vS r.neg ([], (r.pos.foldl (emitPosLit r.head vT vS) ([], sInit)).2)
  let posRes := r.pos.foldl (emitPosLit r.head vT vS) ([], sInit)
  let negRes := r.neg.foldl (emitNegLit r.head vT vS) ([], posRes.2)
  let notBlks := (posRes.1 ++ negRes.1).map (fun blk => (SlabLin.word blk).xor (SlabLin.const 1#64))
  let f1 := emitAndFold notBlks (SlabLin.word (atomF r.head)) negRes.2
  have hf1 := emitAndFold_mono notBlks (SlabLin.word (atomF r.head)) negRes.2
  let stF1 := f1.2.push (SlabAndRow.eqLin f1.1 SlabLin.zero)
  let litsT := r.pos.map (fun b => SlabLin.word (atomT b)) ++ r.neg.map (fun c => SlabLin.word (atomF c))
  let f2 := emitAndFold litsT (SlabLin.const 1#64) stF1
  have hf2 := emitAndFold_mono litsT (SlabLin.const 1#64) stF1
  let stF2 := f2.2.push ⟨f2.1, (SlabLin.word (atomT r.head)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  let litsS :=
    r.pos.map (fun b => (SlabLin.word (atomF b)).xor (SlabLin.const 1#64)) ++
    r.neg.map (fun c => (SlabLin.word (atomT c)).xor (SlabLin.const 1#64))
  have hf3 := emitAndFold_mono litsS (SlabLin.const 1#64) stF2
  constructor
  · have h0 : st.nextWord ≤ sInit.nextWord := by simp [sInit]
    have h1 : sInit.nextWord ≤ posRes.2.nextWord := hp1.1
    have h2 : posRes.2.nextWord ≤ negRes.2.nextWord := hp2.1
    have h3 : negRes.2.nextWord ≤ f1.2.nextWord := hf1.1
    have h4 : f1.2.nextWord ≤ f2.2.nextWord := hf2.1
    have h5 : f2.2.nextWord ≤ (emitAndFold litsS (SlabLin.const 1#64) stF2).2.nextWord := hf3.1
    exact Nat.le_trans h0 (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  · intro row hrow
    have h0 : row ∈ sInit.rows := by simp [sInit, hrow]
    have h1 : row ∈ posRes.2.rows := hp1.2 row h0
    have h2 : row ∈ negRes.2.rows := hp2.2 row h1
    have h3 : row ∈ f1.2.rows := hf1.2 row h2
    have h4 : row ∈ f2.2.rows := hf2.2 row (by simp [stF1, RuleEmitState.push, h3])
    have h5 : row ∈ (emitAndFold litsS (SlabLin.const 1#64) stF2).2.rows := hf3.2 row (by simp [stF2, RuleEmitState.push, h4])
    exact List.mem_append.mpr (Or.inl h5)

private theorem emitArenaPadRows_mono (arenaOff numRules arenaLen : Nat) (st : RuleEmitState) :
    st.nextWord ≤ (emitArenaPadRows arenaOff numRules arenaLen st).nextWord ∧
    ∀ row ∈ st.rows, row ∈ (emitArenaPadRows arenaOff numRules arenaLen st).rows := by
  unfold emitArenaPadRows
  suffices ∀ (l : List Nat) (s : RuleEmitState),
      s.nextWord ≤ (l.foldl (fun s k =>
        s.push (SlabAndRow.eqLin (SlabLin.word (arenaOff + numRules + k)) SlabLin.zero)) s).nextWord ∧
      ∀ row ∈ s.rows, row ∈ (l.foldl (fun s k =>
        s.push (SlabAndRow.eqLin (SlabLin.word (arenaOff + numRules + k)) SlabLin.zero)) s).rows from
    this _ st
  intro l
  induction l with
  | nil => intro _; exact ⟨Nat.le_refl _, fun _ h => h⟩
  | cons k ks ih =>
    intro s
    simp only [List.foldl_cons, RuleEmitState.push]
    have hRec := ih { nextWord := s.nextWord, rows := s.rows ++ [SlabAndRow.eqLin (SlabLin.word (arenaOff + numRules + k)) SlabLin.zero] }
    exact ⟨hRec.1, fun row hrow => hRec.2 row (by simp [hrow])⟩

/-- **Well-Formedness (`emitWfsDualRankCircuit_wf`)**:
    For every well-formed ground program `P` (`P.rules.length < 2^32`), `emitWfsDualRankCircuit P`
    satisfies `SlabCircuit.WF`! -/
theorem emitWfsDualRankCircuit_wf {P : GroundProgram} (hWf : P.WF) (hRLt : P.rules.length < 2 ^ 32) :
    (emitWfsDualRankCircuit P).WF := by
  have hArenaSpec := natLog2CeilPos_spec (show max 1 P.rules.length < 2 ^ 32 by omega)
  have hRulesLeArena : P.rules.length ≤ ruleArenaLen P := by
    have := hArenaSpec.2; unfold ruleArenaLen ruleAddrBits; omega
  let arenaOff := ruleArenaOff P
  let arenaLen := ruleArenaLen P
  let st0 : RuleEmitState := { nextWord := arenaOff + arenaLen }
  have hSt0Bnd : ∀ r ∈ st0.rows, r.Bounded st0.nextWord := fun _ h => by cases h
  have hAtomBnd : ∀ a < P.numAtoms, ∀ off < ATOM_STRIDE, ATOM_STRIDE * a + off < arenaOff := by
    intro a ha off hoff; unfold arenaOff ruleArenaOff ATOM_STRIDE at *; omega
  have hPosFoldBnd : ∀ (head vT vS : Nat) (l : List Nat) (acc : List Nat × RuleEmitState),
      head < P.numAtoms → (∀ b ∈ l, b < P.numAtoms) →
      arenaOff + arenaLen ≤ acc.2.nextWord →
      vT < acc.2.nextWord → vS < acc.2.nextWord →
      (∀ k ∈ acc.1, k < acc.2.nextWord) →
      (∀ row ∈ acc.2.rows, row.Bounded acc.2.nextWord) →
      let res := l.foldl (emitPosLit head vT vS) acc
      acc.2.nextWord ≤ res.2.nextWord ∧
      (∀ k ∈ res.1, k < res.2.nextWord) ∧
      (∀ row ∈ res.2.rows, row.Bounded res.2.nextWord) := by
    intro head vT vS l
    induction l with
    | nil => intro acc _ _ _ _ _ hB hR; exact ⟨Nat.le_refl _, hB, hR⟩
    | cons b bs ih =>
      intro acc hHead hL hA hVT hVS hB hR
      rcases acc with ⟨blks, s⟩
      dsimp only at hA hVT hVS hB hR ⊢
      have hbLt := hL b List.mem_cons_self
      have hSigB : atomSigma b < s.nextWord + 4 := by have := hAtomBnd b hbLt 2 (by decide); unfold atomSigma; omega
      have hSigH : atomSigma head < s.nextWord + 4 := by have := hAtomBnd head hHead 2 (by decide); unfold atomSigma; omega
      have hEllB : atomEllS b < s.nextWord + 4 := by have := hAtomBnd b hbLt 3 (by decide); unfold atomEllS; omega
      have hEllH : atomEllS head < s.nextWord + 4 := by have := hAtomBnd head hHead 3 (by decide); unfold atomEllS; omega
      have hTB : atomT b < s.nextWord + 4 := by have := hAtomBnd b hbLt 0 (by decide); unfold atomT; omega
      have hFB : atomF b < s.nextWord + 4 := by have := hAtomBnd b hbLt 1 (by decide); unfold atomF; omega
      let acc1 := emitPosLit head vT vS (blks, s) b
      have hN1 : acc1.2.nextWord = s.nextWord + 4 := rfl
      have hB1 : ∀ k ∈ acc1.1, k < acc1.2.nextWord := by
        intro k hk
        simp only [acc1, emitPosLit, RuleEmitState.alloc, RuleEmitState.push,
          List.mem_append, List.mem_singleton] at hk ⊢
        rcases hk with hOld | rfl
        · exact Nat.lt_of_lt_of_le (hB k hOld) (by omega)
        · omega
      have hR1 : ∀ row ∈ acc1.2.rows, row.Bounded acc1.2.nextWord := by
        intro row hrow
        simp only [acc1, emitPosLit, RuleEmitState.alloc, RuleEmitState.push,
          List.mem_append, List.mem_singleton] at hrow ⊢
        rcases hrow with (((((((hOld | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
        · exact andRow_bounded_mono (hR row hOld) (by omega)
        · exact ⟨bounded_xor (bounded_word hSigB) (bounded_word hSigH),
            bounded_xor (bounded_word hSigH) (bounded_shift (by omega) _),
            bounded_xor (bounded_shift (by omega) _) (bounded_word (by omega))⟩
        · exact ⟨bounded_word (by omega), bounded_xor (bounded_word hTB) (bounded_const _ _), bounded_zero _⟩
        · exact ⟨bounded_word (by omega), bounded_xor (bounded_shift (by omega) _) (bounded_const _ _), bounded_zero _⟩
        · exact ⟨bounded_xor (bounded_word hEllB) (bounded_word hEllH),
            bounded_xor (bounded_word hEllH) (bounded_shift (by omega) _),
            bounded_xor (bounded_shift (by omega) _) (bounded_word (by omega))⟩
        · exact ⟨bounded_word (by omega), bounded_word hFB, bounded_zero _⟩
        · exact ⟨bounded_word (by omega), bounded_xor (bounded_shift (by omega) _) (bounded_const _ _), bounded_zero _⟩
        · exact ⟨bounded_xor (bounded_word hSigH) (bounded_word hSigB),
            bounded_xor (bounded_word hSigB) (bounded_shift (by omega) _),
            bounded_xor (bounded_shift (by omega) _) (bounded_word (by omega))⟩
        · exact ⟨bounded_word hFB, bounded_xor (bounded_shift (by omega) _) (bounded_const _ _), bounded_word (by omega)⟩
      have hRec := ih acc1 hHead (fun x hx => hL x (List.mem_cons_of_mem b hx)) (by omega) (by omega) (by omega) hB1 hR1
      have hRec1 : acc1.2.nextWord ≤ (bs.foldl (emitPosLit head vT vS) acc1).2.nextWord := hRec.1
      simp only [List.foldl_cons]
      exact ⟨Nat.le_trans (by omega : s.nextWord ≤ acc1.2.nextWord) hRec1, hRec.2.1, hRec.2.2⟩
  have hNegFoldBnd : ∀ (head vT vS : Nat) (l : List Nat) (acc : List Nat × RuleEmitState),
      head < P.numAtoms → (∀ c ∈ l, c < P.numAtoms) →
      arenaOff + arenaLen ≤ acc.2.nextWord →
      vT < acc.2.nextWord → vS < acc.2.nextWord →
      (∀ k ∈ acc.1, k < acc.2.nextWord) →
      (∀ row ∈ acc.2.rows, row.Bounded acc.2.nextWord) →
      let res := l.foldl (emitNegLit head vT vS) acc
      acc.2.nextWord ≤ res.2.nextWord ∧
      (∀ k ∈ res.1, k < res.2.nextWord) ∧
      (∀ row ∈ res.2.rows, row.Bounded res.2.nextWord) := by
    intro head vT vS l
    induction l with
    | nil => intro acc _ _ _ _ _ hB hR; exact ⟨Nat.le_refl _, hB, hR⟩
    | cons c cs ih =>
      intro acc hHead hL hA hVT hVS hB hR
      rcases acc with ⟨blks, s⟩
      dsimp only at hA hVT hVS hB hR ⊢
      have hcLt := hL c List.mem_cons_self
      have hSigC : atomSigma c < s.nextWord + 2 := by have := hAtomBnd c hcLt 2 (by decide); unfold atomSigma; omega
      have hSigH : atomSigma head < s.nextWord + 2 := by have := hAtomBnd head hHead 2 (by decide); unfold atomSigma; omega
      have hTC : atomT c < s.nextWord + 2 := by have := hAtomBnd c hcLt 0 (by decide); unfold atomT; omega
      have hFC : atomF c < s.nextWord + 2 := by have := hAtomBnd c hcLt 1 (by decide); unfold atomF; omega
      let acc1 := emitNegLit head vT vS (blks, s) c
      have hN1 : acc1.2.nextWord = s.nextWord + 2 := rfl
      have hB1 : ∀ k ∈ acc1.1, k < acc1.2.nextWord := by
        intro k hk; simp only [acc1, emitNegLit, RuleEmitState.alloc, RuleEmitState.push,
          List.mem_append, List.mem_singleton] at hk ⊢
        rcases hk with hOld | rfl
        · exact Nat.lt_of_lt_of_le (hB k hOld) (by omega)
        · omega
      have hR1 : ∀ row ∈ acc1.2.rows, row.Bounded acc1.2.nextWord := by
        intro row hrow
        simp only [acc1, emitNegLit, RuleEmitState.alloc, RuleEmitState.push,
          List.mem_append, List.mem_singleton] at hrow ⊢
        rcases hrow with ((((hOld | rfl) | rfl) | rfl) | rfl) | rfl
        · exact andRow_bounded_mono (hR row hOld) (by omega)
        · exact ⟨bounded_xor (bounded_word hSigC) (bounded_word hSigH),
            bounded_xor (bounded_word hSigH) (bounded_shift (by omega) _),
            bounded_xor (bounded_shift (by omega) _) (bounded_word (by omega))⟩
        · exact ⟨bounded_word (by omega), bounded_xor (bounded_word hFC) (bounded_const _ _), bounded_zero _⟩
        · exact ⟨bounded_word (by omega), bounded_xor (bounded_shift (by omega) _) (bounded_const _ _), bounded_zero _⟩
        · exact ⟨bounded_word (by omega), bounded_word hTC, bounded_zero _⟩
        · exact ⟨bounded_word hTC, bounded_shift (by omega) _, bounded_word (by omega)⟩
      have hRec := ih acc1 hHead (fun x hx => hL x (List.mem_cons_of_mem c hx)) (by omega) (by omega) (by omega) hB1 hR1
      have hRec1 : acc1.2.nextWord ≤ (cs.foldl (emitNegLit head vT vS) acc1).2.nextWord := hRec.1
      simp only [List.foldl_cons]
      exact ⟨Nat.le_trans (by omega : s.nextWord ≤ acc1.2.nextWord) hRec1, hRec.2.1, hRec.2.2⟩
  have hRuleBnd : ∀ (i : Nat) (r : GroundRule) (s : RuleEmitState),
      arenaOff + arenaLen ≤ s.nextWord → i < P.rules.length → r ∈ P.rules →
      (∀ row ∈ s.rows, row.Bounded s.nextWord) →
      ∀ row ∈ (emitOneRule arenaOff i r s).rows, row.Bounded (emitOneRule arenaOff i r s).nextWord := by
    intro i r s hBase hi hr hRows
    have hRb := hWf.2.2 r hr
    unfold emitOneRule
    dsimp only [RuleEmitState.alloc, RuleEmitState.push]
    let vT := s.nextWord
    let vS := s.nextWord + 1
    let sInit : RuleEmitState :=
      { nextWord := s.nextWord + 2
        rows := ((s.rows ++ [⟨SlabLin.word vT, SlabLin.const (~~~1#64), SlabLin.zero⟩]) ++
          [⟨SlabLin.word vS, SlabLin.const (~~~1#64), SlabLin.zero⟩]) ++
          [SlabAndRow.eqLin (SlabLin.word (arenaOff + i))
            (((SlabLin.const (BitVec.ofNat 64 r.head)).xor (SlabLin.shift vT (.sll 32))).xor
              (SlabLin.shift vS (.sll 33)))] }
    have hInitBnd : ∀ row ∈ sInit.rows, row.Bounded sInit.nextWord := by
      intro row hrow
      have hSN : sInit.nextWord = s.nextWord + 2 := rfl
      have hVTlt : vT < sInit.nextWord := by rw [hSN]; omega
      have hVSlt : vS < sInit.nextWord := by rw [hSN]; omega
      have hAiLt : arenaOff + i < sInit.nextWord := by rw [hSN]; omega
      simp only [sInit, List.mem_append, List.mem_singleton] at hrow
      rcases hrow with ((hOld | rfl) | rfl) | rfl
      · exact andRow_bounded_mono (hRows row hOld) (by omega)
      · exact ⟨bounded_word hVTlt, bounded_const _ _, bounded_zero _⟩
      · exact ⟨bounded_word hVSlt, bounded_const _ _, bounded_zero _⟩
      · exact ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word hAiLt)
          (bounded_xor (bounded_xor (bounded_const _ _) (bounded_shift hVTlt _))
            (bounded_shift hVSlt _))⟩
    let posRes := r.pos.foldl (emitPosLit r.head vT vS) ([], sInit)
    have hP := hPosFoldBnd r.head vT vS r.pos ([], sInit) hRb.1 hRb.2.1
      (by show arenaOff + arenaLen ≤ s.nextWord + 2; omega)
      (by show s.nextWord < s.nextWord + 2; omega)
      (by show s.nextWord + 1 < s.nextWord + 2; omega)
      (fun _ h => by cases h) hInitBnd
    let negRes := r.neg.foldl (emitNegLit r.head vT vS) ([], posRes.2)
    have hPosGe : s.nextWord + 2 ≤ posRes.2.nextWord := hP.1
    have hN := hNegFoldBnd r.head vT vS r.neg ([], posRes.2) hRb.1 hRb.2.2
      (by show arenaOff + arenaLen ≤ posRes.2.nextWord; omega)
      (by show s.nextWord < posRes.2.nextWord; omega)
      (by show s.nextWord + 1 < posRes.2.nextWord; omega)
      (fun _ h => by cases h) hP.2.2
    have hNegGe : posRes.2.nextWord ≤ negRes.2.nextWord := hN.1
    have hA1 : arenaOff + arenaLen ≤ negRes.2.nextWord := Nat.le_trans (Nat.le_trans hBase (by omega)) (Nat.le_trans hPosGe hNegGe)
    let notBlks := (posRes.1 ++ negRes.1).map (fun blk => (SlabLin.word blk).xor (SlabLin.const 1#64))
    let f1 := emitAndFold notBlks (SlabLin.word (atomF r.head)) negRes.2
    have hF1 := emitAndFold_bounded notBlks (SlabLin.word (atomF r.head)) negRes.2 hN.2.2
      (bounded_word (by have := hAtomBnd r.head hRb.1 1 (by decide); unfold atomF; omega))
      (by
        intro lin hlin
        rcases List.mem_map.mp hlin with ⟨blk, hblk, rfl⟩
        rcases List.mem_append.mp hblk with hbp | hbn
        · exact bounded_xor (bounded_word (Nat.lt_of_lt_of_le (hP.2.1 blk hbp) hN.1)) (bounded_const _ _)
        · exact bounded_xor (bounded_word (hN.2.1 blk hbn)) (bounded_const _ _))
    have hF1M := emitAndFold_mono notBlks (SlabLin.word (atomF r.head)) negRes.2
    let stF1 := f1.2.push (SlabAndRow.eqLin f1.1 SlabLin.zero)
    have hStF1Bnd : ∀ row ∈ stF1.rows, row.Bounded stF1.nextWord := by
      intro row hrow; simp only [stF1, RuleEmitState.push, List.mem_append, List.mem_singleton] at hrow
      rcases hrow with hOld | rfl
      · exact hF1.2 row hOld
      · exact ⟨bounded_zero _, bounded_zero _, bounded_xor hF1.1 (bounded_zero _)⟩
    let litsT := r.pos.map (fun b => SlabLin.word (atomT b)) ++ r.neg.map (fun c => SlabLin.word (atomF c))
    let f2 := emitAndFold litsT (SlabLin.const 1#64) stF1
    have hF2 := emitAndFold_bounded litsT (SlabLin.const 1#64) stF1 hStF1Bnd (bounded_const _ _)
      (by
        intro lin hlin
        have hGe : arenaOff + arenaLen ≤ stF1.nextWord := Nat.le_trans hA1 hF1M.1
        rcases List.mem_append.mp hlin with hp | hn
        · rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
          exact bounded_word (by have := hAtomBnd b (hRb.2.1 b hb) 0 (by decide); unfold atomT; omega)
        · rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
          exact bounded_word (by have := hAtomBnd c (hRb.2.2 c hc) 1 (by decide); unfold atomF; omega))
    have hF2M := emitAndFold_mono litsT (SlabLin.const 1#64) stF1
    let stF2 := f2.2.push ⟨f2.1, (SlabLin.word (atomT r.head)).xor (SlabLin.const 1#64), SlabLin.zero⟩
    have hStF2Bnd : ∀ row ∈ stF2.rows, row.Bounded stF2.nextWord := by
      intro row hrow; simp only [stF2, RuleEmitState.push, List.mem_append, List.mem_singleton] at hrow
      rcases hrow with hOld | rfl
      · exact hF2.2 row hOld
      · have hGe : arenaOff + arenaLen ≤ f2.2.nextWord := Nat.le_trans hA1 (Nat.le_trans hF1M.1 hF2M.1)
        have hNw : stF2.nextWord = f2.2.nextWord := rfl
        have hHeadT : atomT r.head < stF2.nextWord := by have := hAtomBnd r.head hRb.1 0 (by decide); unfold atomT; omega
        exact ⟨hF2.1, bounded_xor (bounded_word hHeadT) (bounded_const _ _), bounded_zero _⟩
    let litsS :=
      r.pos.map (fun b => (SlabLin.word (atomF b)).xor (SlabLin.const 1#64)) ++
      r.neg.map (fun c => (SlabLin.word (atomT c)).xor (SlabLin.const 1#64))
    let f3 := emitAndFold litsS (SlabLin.const 1#64) stF2
    have hF3 := emitAndFold_bounded litsS (SlabLin.const 1#64) stF2 hStF2Bnd (bounded_const _ _)
      (by
        intro lin hlin
        have hGe : arenaOff + arenaLen ≤ stF2.nextWord := Nat.le_trans hA1 (Nat.le_trans hF1M.1 hF2M.1)
        rcases List.mem_append.mp hlin with hp | hn
        · rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
          exact bounded_xor (bounded_word (by have := hAtomBnd b (hRb.2.1 b hb) 1 (by decide); unfold atomF; omega)) (bounded_const _ _)
        · rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
          exact bounded_xor (bounded_word (by have := hAtomBnd c (hRb.2.2 c hc) 0 (by decide); unfold atomT; omega)) (bounded_const _ _))
    have hF3M := emitAndFold_mono litsS (SlabLin.const 1#64) stF2
    intro row hrow
    simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with hOld | rfl
    · exact hF3.2 row hOld
    · have hGe : arenaOff + arenaLen ≤ f3.2.nextWord := Nat.le_trans hA1 (Nat.le_trans hF1M.1 (Nat.le_trans hF2M.1 hF3M.1))
      have hHeadF : atomF r.head < f3.2.nextWord := by have := hAtomBnd r.head hRb.1 1 (by decide); unfold atomF; omega
      exact ⟨hF3.1, bounded_word hHeadF, bounded_zero _⟩
  have hFoldRules : ∀ (l : List (GroundRule × Nat)) (s : RuleEmitState),
      (∀ p ∈ l, p.1 ∈ P.rules ∧ p.2 < P.rules.length) →
      arenaOff + arenaLen ≤ s.nextWord →
      (∀ row ∈ s.rows, row.Bounded s.nextWord) →
      let s' := l.foldl (fun st (r, i) => emitOneRule arenaOff i r st) s
      s.nextWord ≤ s'.nextWord ∧ ∀ row ∈ s'.rows, row.Bounded s'.nextWord := by
    intro l
    induction l with
    | nil => intro _ _ _ hR; exact ⟨Nat.le_refl _, hR⟩
    | cons ri rest ih =>
      intro s hL hBase hR
      simp only [List.foldl_cons]
      have hOne := hRuleBnd ri.2 ri.1 s hBase (hL ri List.mem_cons_self).2 (hL ri List.mem_cons_self).1 hR
      have hOneMono := emitOneRule_mono arenaOff ri.2 ri.1 s
      have hRec := ih _ (fun x hx => hL x (List.mem_cons_of_mem ri hx)) (Nat.le_trans hBase hOneMono.1) hOne
      exact ⟨Nat.le_trans hOneMono.1 hRec.1, hRec.2⟩
  have hZipMem : ∀ p ∈ P.rules.zipIdx, p.1 ∈ P.rules ∧ p.2 < P.rules.length := by
    intro p hp
    rcases List.mem_iff_getElem?.mp hp with ⟨k, hk⟩
    have hkLt : k < P.rules.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; simpa using this
    rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hkLt] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    subst hk; exact ⟨List.getElem_mem hkLt, by simpa using hkLt⟩
  have hSt1 := hFoldRules P.rules.zipIdx st0 hZipMem (Nat.le_refl _) hSt0Bnd
  have hPadBnd : ∀ (l : List Nat) (s : RuleEmitState),
      (∀ k ∈ l, arenaOff + P.rules.length + k < s.nextWord) →
      (∀ row ∈ s.rows, row.Bounded s.nextWord) →
      ∀ row ∈ (l.foldl (fun st k =>
        st.push (SlabAndRow.eqLin (SlabLin.word (arenaOff + P.rules.length + k)) SlabLin.zero)) s).rows,
      row.Bounded (l.foldl (fun st k =>
        st.push (SlabAndRow.eqLin (SlabLin.word (arenaOff + P.rules.length + k)) SlabLin.zero)) s).nextWord := by
    intro l
    induction l with
    | nil => intro _ _ hR; exact hR
    | cons k ks ih =>
      intro s hK hR
      simp only [List.foldl_cons, RuleEmitState.push]
      let s1 : RuleEmitState := { nextWord := s.nextWord, rows := s.rows ++ [SlabAndRow.eqLin (SlabLin.word (arenaOff + P.rules.length + k)) SlabLin.zero] }
      have hR1 : ∀ row ∈ s1.rows, row.Bounded s1.nextWord := by
        intro row hrow
        simp only [s1, List.mem_append, List.mem_singleton] at hrow
        rcases hrow with hOld | rfl
        · exact hR row hOld
        · exact ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word (hK k List.mem_cons_self)) (bounded_zero _)⟩
      exact ih s1 (fun x hx => hK x (List.mem_cons_of_mem k hx)) hR1
  have hSt2Bnd : ∀ row ∈ (emitArenaPadRows arenaOff P.rules.length arenaLen
      (P.rules.zipIdx.foldl (fun st (r, i) => emitOneRule arenaOff i r st) st0)).rows,
      row.Bounded (emitArenaPadRows arenaOff P.rules.length arenaLen
        (P.rules.zipIdx.foldl (fun st (r, i) => emitOneRule arenaOff i r st) st0)).nextWord := by
    unfold emitArenaPadRows
    exact hPadBnd (List.range (arenaLen - P.rules.length)) _
      (fun k hk => by
        have hkLt := List.mem_range.mp hk
        have hGe : arenaOff + arenaLen ≤ _ := hSt1.1
        omega) hSt1.2
  have hPadMono := emitArenaPadRows_mono arenaOff P.rules.length arenaLen
    (P.rules.zipIdx.foldl (fun st (r, i) => emitOneRule arenaOff i r st) st0)
  have hNumGe : arenaOff + arenaLen ≤ (emitWfsDualRankCircuit P).numWords :=
    Nat.le_trans hSt1.1 hPadMono.1
  refine ⟨?_, ?_, (fun _ h => by cases h), ?_, ?_⟩
  · intro idx hIdx
    simp only [emitWfsDualRankCircuit, wfsPubIoWords, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hIdx
    rcases hIdx with ⟨a, ha, rfl | rfl⟩
    · unfold atomT; have := hAtomBnd a ha 0 (by decide); omega
    · unfold atomF; have := hAtomBnd a ha 1 (by decide); omega
  · intro row hrow
    simp only [emitWfsDualRankCircuit, SlabCircuit.allAndRows, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hrow
    rcases hrow with hBlk | hFlat
    · have hBlkBnd : ∀ (r : Nat) (hr : r < P.numAtoms) (lin : SlabLin),
          (∀ t ∈ lin.terms, t.1 < ATOM_STRIDE + 1) →
          ((atomUniformBlock P).instLin r lin).Bounded (emitWfsDualRankCircuit P).numWords := by
        intro r hr lin hLin t ht
        simp only [UniformRowBlock.instLin, List.mem_filterMap] at ht
        rcases ht with ⟨u, huMem, huSome⟩
        have huLt := hLin u huMem
        simp only [UniformRowBlock.termWord, atomUniformBlock] at huSome
        by_cases hU10 : u.1 < ATOM_STRIDE
        · have hGet : (((List.range ATOM_STRIDE).map (fun j => BlockRef.affine j ATOM_STRIDE) ++ [.index])[u.1]?) =
              some (.affine u.1 ATOM_STRIDE) := by
            rw [List.getElem?_append_left (by simp [hU10]), List.getElem?_map,
              List.getElem?_range hU10]; rfl
          rw [hGet] at huSome
          simp only [Option.some.injEq] at huSome
          rw [← huSome]
          have hAB := hAtomBnd r hr u.1 hU10
          have hComm : u.1 + r * ATOM_STRIDE = ATOM_STRIDE * r + u.1 := by rw [Nat.mul_comm, Nat.add_comm]
          omega
        · have hUeq : u.1 = ATOM_STRIDE := by omega
          have hGet : (((List.range ATOM_STRIDE).map (fun j => BlockRef.affine j ATOM_STRIDE) ++ [.index])[u.1]?) =
              some .index := by
            rw [hUeq, List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]; rfl
          rw [hGet] at huSome; cases huSome
      simp only [UniformRowBlock.unrollAnd, List.mem_flatMap, List.mem_range, List.mem_map] at hBlk
      rcases hBlk with ⟨r, hr, row0, hRow0, rfl⟩
      simp only [atomUniformBlock, bit0ToMaskRow, List.mem_cons, List.mem_nil_iff, or_false] at hRow0
      rcases hRow0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨hBlkBnd r hr _ (by simp [SlabLin.word, SlabLin.shift, SlabLin.xor, SlabLin.const, SlabLin.not, ATOM_STRIDE]),
               hBlkBnd r hr _ (by simp [SlabLin.word, SlabLin.shift, SlabLin.xor, SlabLin.const, ATOM_STRIDE]),
               hBlkBnd r hr _ (by simp [SlabLin.word, SlabLin.shift, SlabLin.xor, SlabLin.zero, ATOM_STRIDE])⟩
    · exact hSt2Bnd row hFlat
  · intro tbl hTbl
    simp only [emitWfsDualRankCircuit, List.mem_singleton] at hTbl
    subst hTbl
    simp only [ShoutTableDecl.WF, Nat.mul_one]
    exact ⟨by decide, hNumGe⟩
  · intro rd hrd
    simp only [emitWfsDualRankCircuit, SlabCircuit.allShoutReads, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, UniformRowBlock.unrollReads, List.mem_flatMap, List.mem_range, List.mem_map] at hrd
    rcases hrd with ⟨r, hr, rd0, hRd0, rfl⟩
    have hRef : ∀ j < ATOM_STRIDE,
        ((atomUniformBlock P).instLin r (SlabLin.word j)).Bounded (emitWfsDualRankCircuit P).numWords := by
      intro j hj t ht
      simp only [UniformRowBlock.instLin, SlabLin.word, List.filterMap_cons, List.filterMap_nil,
        UniformRowBlock.termWord, atomUniformBlock] at ht
      have hGet : (((List.range ATOM_STRIDE).map (fun k => BlockRef.affine k ATOM_STRIDE) ++ [.index])[j]?) =
          some (.affine j ATOM_STRIDE) := by
        rw [List.getElem?_append_left (by simp [hj]), List.getElem?_map, List.getElem?_range hj]; rfl
      rw [hGet] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      have hAB := hAtomBnd r hr j hj
      have hComm : j + r * ATOM_STRIDE = ATOM_STRIDE * r + j := by rw [Nat.mul_comm, Nat.add_comm]
      omega
    simp only [atomUniformBlock, List.mem_cons, List.mem_nil_iff, or_false] at hRd0
    rcases hRd0 with rfl | rfl
    · refine ⟨(by simp [UniformRowBlock.instRead, emitWfsDualRankCircuit]), hRef 6 (by decide), ?_⟩
      intro v hv
      simp only [UniformRowBlock.instRead, List.map_cons, List.map_nil, List.mem_singleton] at hv
      subst hv; exact hRef 7 (by decide)
    · refine ⟨(by simp [UniformRowBlock.instRead, emitWfsDualRankCircuit]), hRef 8 (by decide), ?_⟩
      intro v hv
      simp only [UniformRowBlock.instRead, List.map_cons, List.map_nil, List.mem_singleton] at hv
      subst hv; exact hRef 9 (by decide)

/-! ### Soundness of `emitWfsDualRankCircuit`. The converse is in `WfsComplete`. -/

private theorem atomUniformBlock_view {P : GroundProgram} (r : Nat) (w : Nat → BitVec 64) :
    (∀ j < ATOM_STRIDE, (atomUniformBlock P).view r w j = w (ATOM_STRIDE * r + j)) ∧
    (atomUniformBlock P).view r w ATOM_STRIDE = BitVec.ofNat 64 r := by
  constructor
  · intro j hj
    simp only [UniformRowBlock.view, atomUniformBlock]
    rw [List.getElem?_append_left (by simp [hj]), List.getElem?_map, List.getElem?_range hj]
    simp [BlockRef.value, Nat.add_comm, Nat.mul_comm]
  · simp only [UniformRowBlock.view, atomUniformBlock]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]
    simp [BlockRef.value]

/-- Keep the ranks read from the satisfying assignment. This lets downstream
circuits identify the two columns without losing the witness-level guarantee. -/
theorem emitWfsDualRankCircuit_decode {P : GroundProgram} (hWf : P.WF) (hRLt : P.rules.length < 2 ^ 32)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hSat : (emitWfsDualRankCircuit P).Sat pubIo w) :
    pubIo = wfsPubIo P ∧
      DualRankCert P (wfsT P) (wfsF P) (fun a => w (atomSigma a)) (fun a => w (atomEllS a)) := by
  rw [sat_iff_blocks] at hSat
  obtain ⟨hPubEq, hBlks, hFlat, _, _⟩ := hSat
  have hAtomBlk : (atomUniformBlock P).Sat (emitWfsDualRankCircuit P).shoutTables w :=
    hBlks _ (by simp [emitWfsDualRankCircuit])
  let t : AtomSet := fun a => decide (a < P.numAtoms) && (w (atomT a) == 1#64)
  let f : AtomSet := fun a => decide (a < P.numAtoms) && (w (atomF a) == 1#64)
  let sigma : Nat → BitVec 64 := fun a => w (atomSigma a)
  let ellS : Nat → BitVec 64 := fun a => w (atomEllS a)
  have hAtomFacts : ∀ a < P.numAtoms,
      (w (atomT a) = 0#64 ∨ w (atomT a) = 1#64) ∧
      (w (atomF a) = 0#64 ∨ w (atomF a) = 1#64) ∧
      ¬ (w (atomT a) = 1#64 ∧ w (atomF a) = 1#64) ∧
      (w (atomT a) = 1#64 →
        (w (atomRT a)).toNat < ruleArenaLen P ∧
        w (atomSumT a) = w (ruleArenaOff P + (w (atomRT a)).toNat) ∧
        (w (atomSumT a) <<< 32) = (BitVec.ofNat 64 a <<< 32) ∧
        ((w (atomSumT a) >>> 32) ^^^ 1#64).getLsbD 0 = false) ∧
      (w (atomF a) = 0#64 →
        (w (atomRS a)).toNat < ruleArenaLen P ∧
        w (atomSumS a) = w (ruleArenaOff P + (w (atomRS a)).toNat) ∧
        (w (atomSumS a) <<< 32) = (BitVec.ofNat 64 a <<< 32) ∧
        ((w (atomSumS a) >>> 33) ^^^ 1#64).getLsbD 0 = false) := by
    intro a ha
    obtain ⟨hAnds, hRds⟩ := hAtomBlk a ha
    let v := (atomUniformBlock P).view a w
    have ⟨hView, hViewIdx⟩ := atomUniformBlock_view (P := P) a w
    have hV0 : v 0 = w (atomT a) := hView 0 (by decide)
    have hV1 : v 1 = w (atomF a) := hView 1 (by decide)
    have hV4 : v 4 = w (atomTMask a) := hView 4 (by decide)
    have hV5 : v 5 = w (atomFMask a) := hView 5 (by decide)
    have hV6 : v 6 = w (atomRT a) := hView 6 (by decide)
    have hV7 : v 7 = w (atomSumT a) := hView 7 (by decide)
    have hV8 : v 8 = w (atomRS a) := hView 8 (by decide)
    have hV9 : v 9 = w (atomSumS a) := hView 9 (by decide)
    have hV10 : v 10 = BitVec.ofNat 64 a := hViewIdx
    have hRow : ∀ row ∈ (atomUniformBlock P).templateAndRows, row.Sat v := hAnds
    simp only [atomUniformBlock, bit0ToMaskRow, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq] at hRow
    rcases hRow with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩
    have htBool : w (atomT a) = 0#64 ∨ w (atomT a) = 1#64 := by
      have h := (andZero_sat_iff v _ _).mp hr0
      rw [eval_word, eval_const, hV0] at h
      exact bv_bool_of_and_not1 h
    have hfBool : w (atomF a) = 0#64 ∨ w (atomF a) = 1#64 := by
      have h := (andZero_sat_iff v _ _).mp hr1
      rw [eval_word, eval_const, hV1] at h
      exact bv_bool_of_and_not1 h
    have hDisj : ¬ (w (atomT a) = 1#64 ∧ w (atomF a) = 1#64) := by
      rintro ⟨h1, h2⟩
      have h := (andZero_sat_iff v _ _).mp hr2
      rw [eval_word, eval_word, hV0, hV1, h1, h2] at h
      exact absurd h (by decide)
    have hTMask : w (atomTMask a) = if w (atomT a) = 1#64 then BitVec.allOnes 64 else 0#64 := by
      simp only [SlabAndRow.Sat, eval_xor, eval_shift, eval_word, eval_sll 1 _ (by decide),
        show (1 : UInt8).toNat = 1 from rfl, hV0, hV4, BitVec.xor_assoc] at hr3
      have hShiftXor : (w (atomTMask a) <<< 1 ^^^ w (atomT a) <<< 1) = (w (atomTMask a) ^^^ w (atomT a)) <<< 1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => simp
        | succ j => simp [shl1_bit_succ _ j hi]
      rw [← BitVec.xor_assoc (w (atomTMask a) <<< 1), hShiftXor] at hr3
      exact bv_bit0_mask_sound htBool (by simpa [BitVec.xor_assoc] using hr3)
    have hFMask : w (atomFMask a) = if w (atomF a) = 1#64 then BitVec.allOnes 64 else 0#64 := by
      simp only [SlabAndRow.Sat, eval_xor, eval_shift, eval_word, eval_sll 1 _ (by decide),
        show (1 : UInt8).toNat = 1 from rfl, hV1, hV5, BitVec.xor_assoc] at hr4
      have hShiftXor : (w (atomFMask a) <<< 1 ^^^ w (atomF a) <<< 1) = (w (atomFMask a) ^^^ w (atomF a)) <<< 1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => simp
        | succ j => simp [shl1_bit_succ _ j hi]
      rw [← BitVec.xor_assoc (w (atomFMask a) <<< 1), hShiftXor] at hr4
      exact bv_bit0_mask_sound hfBool (by simpa [BitVec.xor_assoc] using hr4)
    have hRdT : (w (atomRT a)).toNat < ruleArenaLen P ∧
        w (atomSumT a) = w (ruleArenaOff P + (w (atomRT a)).toNat) := by
      have h := hRds ⟨0, SlabLin.word 6, [SlabLin.word 7]⟩ (by simp [atomUniformBlock])
      rcases h with ⟨decl, hGet, _, hLt, hVals⟩
      simp only [emitWfsDualRankCircuit, List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      have hVal0 := hVals 0 (by decide)
      change (SlabLin.word 7).eval v = _ at hVal0
      change ((SlabLin.word 6).eval v).toNat < _ at hLt
      simp only [eval_word, hV6, hV7, ShoutTableDecl.entryWord, Nat.mul_one, Nat.add_zero] at hLt hVal0
      rw [show (atomUniformBlock P).view a w 6 = w (atomRT a) from hV6] at hVal0
      exact ⟨hLt, hVal0⟩
    have hRdS : (w (atomRS a)).toNat < ruleArenaLen P ∧
        w (atomSumS a) = w (ruleArenaOff P + (w (atomRS a)).toNat) := by
      have h := hRds ⟨0, SlabLin.word 8, [SlabLin.word 9]⟩ (by simp [atomUniformBlock])
      rcases h with ⟨decl, hGet, _, hLt, hVals⟩
      simp only [emitWfsDualRankCircuit, List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      have hVal0 := hVals 0 (by decide)
      change (SlabLin.word 9).eval v = _ at hVal0
      change ((SlabLin.word 8).eval v).toNat < _ at hLt
      simp only [eval_word, hV8, hV9, ShoutTableDecl.entryWord, Nat.mul_one, Nat.add_zero] at hLt hVal0
      rw [show (atomUniformBlock P).view a w 8 = w (atomRS a) from hV8] at hVal0
      exact ⟨hLt, hVal0⟩
    refine ⟨htBool, hfBool, hDisj, ?_, ?_⟩
    · intro hTa
      have h5 := (andZero_sat_iff v _ _).mp hr5
      simp only [eval_xor, eval_shift, eval_word, eval_sll 32 _ (by decide),
        show (32 : UInt8).toNat = 32 from rfl,
        hV4, hV7, hV10, hTMask, hTa, ↓reduceIte, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h5
      have h6 := (andZero_sat_iff v _ _).mp hr6
      simp only [eval_xor, eval_shift, eval_word, eval_const, eval_srl 32 _ (by decide),
        show (32 : UInt8).toNat = 32 from rfl, hV0, hV7, hTa] at h6
      have h6b := congrArg (fun x => x.getLsbD 0) h6
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
        show (1#64 : BitVec 64).getLsbD 0 = true by decide, Bool.true_and] at h6b
      exact ⟨hRdT.1, hRdT.2, h5, h6b⟩
    · intro hFa
      have h7 := (andZero_sat_iff v _ _).mp hr7
      simp only [eval_not, eval_xor, eval_shift, eval_word, eval_sll 32 _ (by decide),
        show (32 : UInt8).toNat = 32 from rfl,
        hV5, hV9, hV10, hFMask, hFa, show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte,
        BitVec.not_zero, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h7
      have h8 := (andZero_sat_iff v _ _).mp hr8
      simp only [eval_xor, eval_shift, eval_word, eval_const, eval_srl 33 _ (by decide),
        show (33 : UInt8).toNat = 33 from rfl, hV1, hV9, hFa, BitVec.zero_xor] at h8
      have h8b := congrArg (fun x => x.getLsbD 0) h8
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
        show (1#64 : BitVec 64).getLsbD 0 = true by decide, Bool.true_and] at h8b
      exact ⟨hRdS.1, hRdS.2, h7, h8b⟩
  have hArenaSpec := natLog2CeilPos_spec (show max 1 P.rules.length < 2 ^ 32 by omega)
  have hRulesLeArena : P.rules.length ≤ ruleArenaLen P := by
    have := hArenaSpec.2; unfold ruleArenaLen ruleAddrBits; omega
  have hPadZero : ∀ k, P.rules.length ≤ k → k < ruleArenaLen P → w (ruleArenaOff P + k) = 0#64 := by
    intro k hk1 hk2
    have hMem : SlabAndRow.eqLin (SlabLin.word (ruleArenaOff P + k)) SlabLin.zero ∈
        (emitWfsDualRankCircuit P).andRows := by
      simp only [emitWfsDualRankCircuit, emitArenaPadRows]
      have hInRange : k - P.rules.length ∈ List.range (ruleArenaLen P - P.rules.length) :=
        List.mem_range.mpr (by omega)
      have hEqIdx : ruleArenaOff P + P.rules.length + (k - P.rules.length) = ruleArenaOff P + k := by omega
      suffices ∀ (l : List Nat) (s : RuleEmitState) (x : Nat), x ∈ l →
          SlabAndRow.eqLin (SlabLin.word (ruleArenaOff P + P.rules.length + x)) SlabLin.zero ∈
            (l.foldl (fun st m => st.push (SlabAndRow.eqLin (SlabLin.word (ruleArenaOff P + P.rules.length + m)) SlabLin.zero)) s).rows by
        simpa [hEqIdx] using this _ _ (k - P.rules.length) hInRange
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons m ms ih =>
        intro s x hx
        simp only [List.foldl_cons, RuleEmitState.push]
        rcases List.mem_cons.mp hx with rfl | hTail
        · have hMono : ∀ (l' : List Nat) (s' : RuleEmitState) (row : SlabAndRow), row ∈ s'.rows →
              row ∈ (l'.foldl (fun st m' => st.push (SlabAndRow.eqLin (SlabLin.word (ruleArenaOff P + P.rules.length + m')) SlabLin.zero)) s').rows := by
            intro l'
            induction l' with
            | nil => intro _ _ h; exact h
            | cons u us ihu => intro s' row hr; exact ihu _ row (by simp [RuleEmitState.push, hr])
          exact hMono ms _ _ (by simp)
        · exact ih _ x hTail
    have hSatRow := hFlat _ hMem
    simpa [eqLin_sat_iff, eval_word, eval_zero] using hSatRow
  have hRuleRows : ∀ (i : Nat) (hi : i < P.rules.length),
      ∃ s0, ∀ row ∈ (emitOneRule (ruleArenaOff P) i (P.rules[i]'hi) s0).rows, row.Sat w := by
    have hFoldExtract : ∀ (l : List (GroundRule × Nat)) (s : RuleEmitState),
        (∀ row ∈ (l.foldl (fun st (r, idx) => emitOneRule (ruleArenaOff P) idx r st) s).rows, row.Sat w) →
        ∀ p ∈ l, ∃ s0, ∀ row ∈ (emitOneRule (ruleArenaOff P) p.2 p.1 s0).rows, row.Sat w := by
      intro l
      induction l with
      | nil => intro _ _ _ h; cases h
      | cons p ps ih =>
        intro s hAll q hq
        simp only [List.foldl_cons] at hAll
        rcases List.mem_cons.mp hq with rfl | hTail
        · refine ⟨s, fun row hrow => hAll row ?_⟩
          have hStepMono : ∀ (l' : List (GroundRule × Nat)) (s' : RuleEmitState),
              ∀ r' ∈ s'.rows, r' ∈ (l'.foldl (fun st (r, idx) => emitOneRule (ruleArenaOff P) idx r st) s').rows := by
            intro l'
            induction l' with
            | nil => intro _ _ h; exact h
            | cons x xs ihx =>
              intro s' r' hr'
              simp only [List.foldl_cons]
              exact ihx _ r' ((emitOneRule_mono (ruleArenaOff P) x.2 x.1 s').2 r' hr')
          exact hStepMono ps _ row hrow
        · exact ih _ hAll q hTail
    have hSt1Sat : ∀ row ∈ (P.rules.zipIdx.foldl (fun st (r, idx) => emitOneRule (ruleArenaOff P) idx r st)
        { nextWord := ruleArenaOff P + ruleArenaLen P }).rows, row.Sat w := by
      intro row hrow
      exact hFlat row ((emitArenaPadRows_mono (ruleArenaOff P) P.rules.length (ruleArenaLen P) _).2 row hrow)
    intro i hi
    have hMemZip : (P.rules[i]'hi, i) ∈ P.rules.zipIdx := by
      rw [List.mem_iff_getElem?]
      refine ⟨i, ?_⟩
      rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hi]; simp
    exact hFoldExtract P.rules.zipIdx _ hSt1Sat (P.rules[i]'hi, i) hMemZip
  have hRuleFacts : ∀ (i : Nat) (hi : i < P.rules.length),
      let r := P.rules[i]'hi
      ∃ (vt vs : Bool),
        w (ruleArenaOff P + i) = packRuleSummary r.head vt vs ∧
        (vt = true →
          (∀ b ∈ r.pos, t b = true ∧ ∃ c, borrow64Eq (sigma b) (sigma r.head) c ∧ c >>> 63 = 1#64) ∧
          (∀ c ∈ r.neg, f c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma r.head) d ∧ d >>> 63 = 1#64)) ∧
        (vs = true →
          (∀ c ∈ r.neg, t c = false) ∧
          (∀ b ∈ r.pos, f b = false ∧ ∃ d, borrow64Eq (ellS b) (ellS r.head) d ∧ d >>> 63 = 1#64)) ∧
        (f r.head = true →
          (∃ b ∈ r.pos, f b = true ∧ ∃ c, borrow64Eq (sigma r.head) (sigma b) c ∧ c >>> 63 = 0#64) ∨
          (∃ c ∈ r.neg, t c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma r.head) d ∧ d >>> 63 = 1#64)) ∧
        ((∀ b ∈ r.pos, t b = true) → (∀ c ∈ r.neg, f c = true) → t r.head = true) ∧
        ((∀ b ∈ r.pos, f b = false) → (∀ c ∈ r.neg, t c = false) → f r.head = false) := by
    intro i hi
    let r := P.rules[i]'hi
    have hrMem : r ∈ P.rules := List.getElem_mem hi
    have hRb := hWf.2.2 r hrMem
    obtain ⟨s0, hSatR⟩ := hRuleRows i hi
    unfold emitOneRule at hSatR
    dsimp only [RuleEmitState.alloc, RuleEmitState.push] at hSatR
    let vT := s0.nextWord
    let vS := s0.nextWord + 1
    let sInit : RuleEmitState :=
      { nextWord := s0.nextWord + 2
        rows := ((s0.rows ++ [⟨SlabLin.word vT, SlabLin.const (~~~1#64), SlabLin.zero⟩]) ++
          [⟨SlabLin.word vS, SlabLin.const (~~~1#64), SlabLin.zero⟩]) ++
          [SlabAndRow.eqLin (SlabLin.word (ruleArenaOff P + i))
            (((SlabLin.const (BitVec.ofNat 64 r.head)).xor (SlabLin.shift vT (.sll 32))).xor
              (SlabLin.shift vS (.sll 33)))] }
    let posRes := r.pos.foldl (emitPosLit r.head vT vS) ([], sInit)
    let negRes := r.neg.foldl (emitNegLit r.head vT vS) ([], posRes.2)
    let notBlks := (posRes.1 ++ negRes.1).map (fun blk => (SlabLin.word blk).xor (SlabLin.const 1#64))
    let f1 := emitAndFold notBlks (SlabLin.word (atomF r.head)) negRes.2
    let stF1 := f1.2.push (SlabAndRow.eqLin f1.1 SlabLin.zero)
    let litsT := r.pos.map (fun b => SlabLin.word (atomT b)) ++ r.neg.map (fun c => SlabLin.word (atomF c))
    let f2 := emitAndFold litsT (SlabLin.const 1#64) stF1
    let stF2 := f2.2.push ⟨f2.1, (SlabLin.word (atomT r.head)).xor (SlabLin.const 1#64), SlabLin.zero⟩
    let litsS := r.pos.map (fun b => (SlabLin.word (atomF b)).xor (SlabLin.const 1#64)) ++
      r.neg.map (fun c => (SlabLin.word (atomT c)).xor (SlabLin.const 1#64))
    let f3 := emitAndFold litsS (SlabLin.const 1#64) stF2
    let stFinal := f3.2.push ⟨f3.1, SlabLin.word (atomF r.head), SlabLin.zero⟩
    have hSatFinal : ∀ row ∈ stFinal.rows, row.Sat w := hSatR
    have hSatF3 : ∀ row ∈ f3.2.rows, row.Sat w := fun row hr => hSatFinal row (by simp [stFinal, RuleEmitState.push, hr])
    have hSatStF2 : ∀ row ∈ stF2.rows, row.Sat w := fun row hr => hSatF3 row ((emitAndFold_mono _ _ _).2 row hr)
    have hSatF2 : ∀ row ∈ f2.2.rows, row.Sat w := fun row hr => hSatStF2 row (by simp [stF2, RuleEmitState.push, hr])
    have hSatStF1 : ∀ row ∈ stF1.rows, row.Sat w := fun row hr => hSatF2 row ((emitAndFold_mono _ _ _).2 row hr)
    have hSatF1 : ∀ row ∈ f1.2.rows, row.Sat w := fun row hr => hSatStF1 row (by simp [stF1, RuleEmitState.push, hr])
    have hSatNeg : ∀ row ∈ negRes.2.rows, row.Sat w := fun row hr => hSatF1 row ((emitAndFold_mono _ _ _).2 row hr)
    have hSatPos : ∀ row ∈ posRes.2.rows, row.Sat w := fun row hr => hSatNeg row ((foldl_negLit_mono r.head vT vS r.neg ([], posRes.2)).2 row hr)
    have hSatInit : ∀ row ∈ sInit.rows, row.Sat w := fun row hr => hSatPos row ((foldl_posLit_mono r.head vT vS r.pos ([], sInit)).2 row hr)
    have hVTbool : w vT = 0#64 ∨ w vT = 1#64 := by
      have hMem : ⟨SlabLin.word vT, SlabLin.const (~~~1#64), SlabLin.zero⟩ ∈ sInit.rows := by simp [sInit]
      have h := (andZero_sat_iff _ _ _).mp (hSatInit _ hMem)
      rw [eval_word, eval_const] at h; exact bv_bool_of_and_not1 h
    have hVSbool : w vS = 0#64 ∨ w vS = 1#64 := by
      have hMem : ⟨SlabLin.word vS, SlabLin.const (~~~1#64), SlabLin.zero⟩ ∈ sInit.rows := by simp [sInit]
      have h := (andZero_sat_iff _ _ _).mp (hSatInit _ hMem)
      rw [eval_word, eval_const] at h; exact bv_bool_of_and_not1 h
    let vt : Bool := w vT == 1#64
    let vs : Bool := w vS == 1#64
    have hVT_eq : w vT = if vt then 1#64 else 0#64 := by rcases hVTbool with h | h <;> simp [vt, h]
    have hVS_eq : w vS = if vs then 1#64 else 0#64 := by rcases hVSbool with h | h <;> simp [vs, h]
    have hArenaPack : w (ruleArenaOff P + i) = packRuleSummary r.head vt vs := by
      have hMem : SlabAndRow.eqLin (SlabLin.word (ruleArenaOff P + i))
          (((SlabLin.const (BitVec.ofNat 64 r.head)).xor (SlabLin.shift vT (.sll 32))).xor
            (SlabLin.shift vS (.sll 33))) ∈ sInit.rows := by simp [sInit]
      have h := (eqLin_sat_iff _ _ _).mp (hSatInit _ hMem)
      simp only [eval_word, eval_xor, eval_const, eval_shift, eval_sll 32 _ (by decide),
        eval_sll 33 _ (by decide), show (32 : UInt8).toNat = 32 from rfl,
        show (33 : UInt8).toNat = 33 from rfl, hVT_eq, hVS_eq] at h
      exact h
    have hPosExtract : ∀ (l : List Nat) (acc : List Nat × RuleEmitState),
        (∀ b ∈ l, b < P.numAtoms) →
        (∀ blk ∈ acc.1, (w blk = 0#64 ∨ w blk = 1#64) ∧
          (w blk = 1#64 → ∃ b ∈ r.pos, f b = true ∧ ∃ c, borrow64Eq (sigma r.head) (sigma b) c ∧ c >>> 63 = 0#64)) →
        (∀ b ∈ l, b ∈ r.pos) →
        (∀ row ∈ (l.foldl (emitPosLit r.head vT vS) acc).2.rows, row.Sat w) →
        (∀ blk ∈ (l.foldl (emitPosLit r.head vT vS) acc).1, (w blk = 0#64 ∨ w blk = 1#64) ∧
          (w blk = 1#64 → ∃ b ∈ r.pos, f b = true ∧ ∃ c, borrow64Eq (sigma r.head) (sigma b) c ∧ c >>> 63 = 0#64)) ∧
        (vt = true → ∀ b ∈ l, t b = true ∧ ∃ c, borrow64Eq (sigma b) (sigma r.head) c ∧ c >>> 63 = 1#64) ∧
        (vs = true → ∀ b ∈ l, f b = false ∧ ∃ d, borrow64Eq (ellS b) (ellS r.head) d ∧ d >>> 63 = 1#64) := by
      intro l
      induction l with
      | nil => intro acc _ hAcc _ _; exact ⟨hAcc, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | cons b bs ih =>
        intro acc hL hAcc hSub hSatL
        have hbLt := hL b List.mem_cons_self
        have hbMem := hSub b List.mem_cons_self
        let acc1 := emitPosLit r.head vT vS acc b
        have hStepSat : ∀ row ∈ acc1.2.rows, row.Sat w :=
          fun row hr => hSatL row ((foldl_posLit_mono r.head vT vS bs acc1).2 row hr)
        let cb := acc.2.nextWord
        let db := acc.2.nextWord + 1
        let eb := acc.2.nextWord + 2
        let blk := acc.2.nextWord + 3
        have hRowIn : ∀ row ∈ [borrow64Row (SlabLin.word (atomSigma b)) (SlabLin.word (atomSigma r.head)) cb,
            ⟨SlabLin.word vT, (SlabLin.word (atomT b)).xor (SlabLin.const 1#64), SlabLin.zero⟩,
            ⟨SlabLin.word vT, (SlabLin.shift cb (.srl 63)).xor (SlabLin.const 1#64), SlabLin.zero⟩,
            borrow64Row (SlabLin.word (atomEllS b)) (SlabLin.word (atomEllS r.head)) db,
            ⟨SlabLin.word vS, SlabLin.word (atomF b), SlabLin.zero⟩,
            ⟨SlabLin.word vS, (SlabLin.shift db (.srl 63)).xor (SlabLin.const 1#64), SlabLin.zero⟩,
            borrow64Row (SlabLin.word (atomSigma r.head)) (SlabLin.word (atomSigma b)) eb,
            ⟨SlabLin.word (atomF b), (SlabLin.shift eb (.srl 63)).xor (SlabLin.const 1#64), SlabLin.word blk⟩],
            row.Sat w := by
          intro row hrow; apply hStepSat
          rcases acc with ⟨_, _⟩
          simp only [acc1, emitPosLit, RuleEmitState.alloc, RuleEmitState.push, List.mem_append,
            List.mem_cons, List.mem_nil_iff, or_false] at hrow ⊢
          rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cb, db, eb, blk]
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hRowIn
        rcases hRowIn with ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩
        have hBorC : borrow64Eq (sigma b) (sigma r.head) (w cb) := by
          simpa [borrow64Row_sat_iff, eval_word, sigma] using hR0
        have hBorD : borrow64Eq (ellS b) (ellS r.head) (w db) := by
          simpa [borrow64Row_sat_iff, eval_word, ellS] using hR3
        have hBorE : borrow64Eq (sigma r.head) (sigma b) (w eb) := by
          simpa [borrow64Row_sat_iff, eval_word, sigma] using hR6
        have hBlkEq : w blk = w (atomF b) &&& ((w eb >>> 63) ^^^ 1#64) := by
          simp only [SlabAndRow.Sat, eval_word, eval_xor, eval_shift, eval_const,
            eval_srl 63 _ (by decide), show (63 : UInt8).toNat = 63 from rfl, BitVec.xor_eq_zero_iff] at hR7
          exact hR7.symm
        have hEbTop := borrow64Eq_topBit hBorE
        have hAFb := (hAtomFacts b hbLt).2.1
        have hBlkProp : (w blk = 0#64 ∨ w blk = 1#64) ∧
            (w blk = 1#64 → ∃ b' ∈ r.pos, f b' = true ∧ ∃ c, borrow64Eq (sigma r.head) (sigma b') c ∧ c >>> 63 = 0#64) := by
          rw [hBlkEq, hEbTop]
          by_cases hlt : (sigma r.head).toNat < (sigma b).toNat
          · rcases hAFb with h0 | h1
            · simp [hlt, h0]
            · simp [hlt, h1]
          · rcases hAFb with h0 | h1
            · simp [hlt, h0]
            · refine ⟨Or.inr (by simp [hlt, h1]), fun _ => ⟨b, hbMem, by simp [f, hbLt, h1],
                w eb, hBorE, by rw [hEbTop]; simp [hlt]⟩⟩
        have hAcc' : ∀ x ∈ acc1.1, (w x = 0#64 ∨ w x = 1#64) ∧
            (w x = 1#64 → ∃ b' ∈ r.pos, f b' = true ∧ ∃ c, borrow64Eq (sigma r.head) (sigma b') c ∧ c >>> 63 = 0#64) := by
          rcases acc with ⟨blks, s⟩
          intro x hx; simp only [acc1, emitPosLit, RuleEmitState.alloc, RuleEmitState.push,
            List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · exact hAcc x hOld
          · exact hBlkProp
        have hRec := ih acc1 (fun x hx => hL x (List.mem_cons_of_mem b hx)) hAcc'
          (fun x hx => hSub x (List.mem_cons_of_mem b hx)) hSatL
        refine ⟨hRec.1, ?_, ?_⟩
        · intro hvt x hx
          rcases List.mem_cons.mp hx with hEq | hTail
          · subst x
            have hvt1 : w vT = 1#64 := by rw [hVT_eq, hvt]; rfl
            have hTrow := (andZero_sat_iff _ _ _).mp hR1
            simp only [eval_word, eval_xor, eval_const, hvt1] at hTrow
            have hTb1 : w (atomT b) = 1#64 := by
              rcases (hAtomFacts b hbLt).1 with h0 | h1
              · rw [h0] at hTrow; exact absurd hTrow (by decide)
              · exact h1
            have hCrow := (andZero_sat_iff _ _ _).mp hR2
            simp only [eval_word, eval_xor, eval_shift, eval_const, eval_srl 63 _ (by decide),
              show (63 : UInt8).toNat = 63 from rfl, hvt1] at hCrow
            have hCTop : w cb >>> 63 = 1#64 := by
              have hct := borrow64Eq_topBit hBorC
              rw [hct] at hCrow ⊢
              by_cases hlt : (sigma b).toNat < (sigma r.head).toNat
              · simp [hlt]
              · simp [hlt] at hCrow
            exact ⟨by simp [t, hbLt, hTb1], w cb, hBorC, hCTop⟩
          · exact hRec.2.1 hvt x hTail
        · intro hvs x hx
          rcases List.mem_cons.mp hx with hEq | hTail
          · subst x
            have hvs1 : w vS = 1#64 := by rw [hVS_eq, hvs]; rfl
            have hFrow := (andZero_sat_iff _ _ _).mp hR4
            simp only [eval_word, hvs1] at hFrow
            have hFb0 : w (atomF b) = 0#64 := by
              rcases hAFb with h0 | h1
              · exact h0
              · rw [h1] at hFrow; exact absurd hFrow (by decide)
            have hDrow := (andZero_sat_iff _ _ _).mp hR5
            simp only [eval_word, eval_xor, eval_shift, eval_const, eval_srl 63 _ (by decide),
              show (63 : UInt8).toNat = 63 from rfl, hvs1] at hDrow
            have hDTop : w db >>> 63 = 1#64 := by
              have hdt := borrow64Eq_topBit hBorD
              rw [hdt] at hDrow ⊢
              by_cases hlt : (ellS b).toNat < (ellS r.head).toNat
              · simp [hlt]
              · simp [hlt] at hDrow
            exact ⟨by simp [f, hbLt, hFb0], w db, hBorD, hDTop⟩
          · exact hRec.2.2 hvs x hTail
    have hNegExtract : ∀ (l : List Nat) (acc : List Nat × RuleEmitState),
        (∀ c ∈ l, c < P.numAtoms) →
        (∀ blk ∈ acc.1, (w blk = 0#64 ∨ w blk = 1#64) ∧
          (w blk = 1#64 → ∃ c ∈ r.neg, t c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma r.head) d ∧ d >>> 63 = 1#64)) →
        (∀ c ∈ l, c ∈ r.neg) →
        (∀ row ∈ (l.foldl (emitNegLit r.head vT vS) acc).2.rows, row.Sat w) →
        (∀ blk ∈ (l.foldl (emitNegLit r.head vT vS) acc).1, (w blk = 0#64 ∨ w blk = 1#64) ∧
          (w blk = 1#64 → ∃ c ∈ r.neg, t c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma r.head) d ∧ d >>> 63 = 1#64)) ∧
        (vt = true → ∀ c ∈ l, f c = true ∧ ∃ d, borrow64Eq (sigma c) (sigma r.head) d ∧ d >>> 63 = 1#64) ∧
        (vs = true → ∀ c ∈ l, t c = false) := by
      intro l
      induction l with
      | nil => intro acc _ hAcc _ _; exact ⟨hAcc, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | cons c cs ih =>
        intro acc hL hAcc hSub hSatL
        have hcLt := hL c List.mem_cons_self
        have hcMem := hSub c List.mem_cons_self
        let acc1 := emitNegLit r.head vT vS acc c
        have hStepSat : ∀ row ∈ acc1.2.rows, row.Sat w :=
          fun row hr => hSatL row ((foldl_negLit_mono r.head vT vS cs acc1).2 row hr)
        let cc := acc.2.nextWord
        let blk := acc.2.nextWord + 1
        have hRowIn : ∀ row ∈ [borrow64Row (SlabLin.word (atomSigma c)) (SlabLin.word (atomSigma r.head)) cc,
            ⟨SlabLin.word vT, (SlabLin.word (atomF c)).xor (SlabLin.const 1#64), SlabLin.zero⟩,
            ⟨SlabLin.word vT, (SlabLin.shift cc (.srl 63)).xor (SlabLin.const 1#64), SlabLin.zero⟩,
            ⟨SlabLin.word vS, SlabLin.word (atomT c), SlabLin.zero⟩,
            ⟨SlabLin.word (atomT c), SlabLin.shift cc (.srl 63), SlabLin.word blk⟩],
            row.Sat w := by
          intro row hrow; apply hStepSat
          rcases acc with ⟨_, _⟩
          simp only [acc1, emitNegLit, RuleEmitState.alloc, RuleEmitState.push, List.mem_append,
            List.mem_cons, List.mem_nil_iff, or_false] at hrow ⊢
          rcases hrow with rfl | rfl | rfl | rfl | rfl <;> simp [cc, blk]
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hRowIn
        rcases hRowIn with ⟨hR0, hR1, hR2, hR3, hR4⟩
        have hBorC : borrow64Eq (sigma c) (sigma r.head) (w cc) := by
          simpa [borrow64Row_sat_iff, eval_word, sigma] using hR0
        have hBlkEq : w blk = w (atomT c) &&& (w cc >>> 63) := by
          simp only [SlabAndRow.Sat, eval_word, eval_shift, eval_srl 63 _ (by decide),
            show (63 : UInt8).toNat = 63 from rfl, BitVec.xor_eq_zero_iff] at hR4
          exact hR4.symm
        have hCcTop := borrow64Eq_topBit hBorC
        have hATc := (hAtomFacts c hcLt).1
        have hBlkProp : (w blk = 0#64 ∨ w blk = 1#64) ∧
            (w blk = 1#64 → ∃ c' ∈ r.neg, t c' = true ∧ ∃ d, borrow64Eq (sigma c') (sigma r.head) d ∧ d >>> 63 = 1#64) := by
          rw [hBlkEq, hCcTop]
          by_cases hlt : (sigma c).toNat < (sigma r.head).toNat
          · rcases hATc with h0 | h1
            · simp [hlt, h0]
            · refine ⟨Or.inr (by simp [hlt, h1]), fun _ => ⟨c, hcMem, by simp [t, hcLt, h1],
                w cc, hBorC, by rw [hCcTop]; simp [hlt]⟩⟩
          · rcases hATc with h0 | h1
            · simp [hlt, h0]
            · simp [hlt, h1]
        have hAcc' : ∀ x ∈ acc1.1, (w x = 0#64 ∨ w x = 1#64) ∧
            (w x = 1#64 → ∃ c' ∈ r.neg, t c' = true ∧ ∃ d, borrow64Eq (sigma c') (sigma r.head) d ∧ d >>> 63 = 1#64) := by
          rcases acc with ⟨blks, s⟩
          intro x hx; simp only [acc1, emitNegLit, RuleEmitState.alloc, RuleEmitState.push,
            List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · exact hAcc x hOld
          · exact hBlkProp
        have hRec := ih acc1 (fun x hx => hL x (List.mem_cons_of_mem c hx)) hAcc'
          (fun x hx => hSub x (List.mem_cons_of_mem c hx)) hSatL
        refine ⟨hRec.1, ?_, ?_⟩
        · intro hvt x hx
          rcases List.mem_cons.mp hx with hEq | hTail
          · subst x
            have hvt1 : w vT = 1#64 := by rw [hVT_eq, hvt]; rfl
            have hFrow := (andZero_sat_iff _ _ _).mp hR1
            simp only [eval_word, eval_xor, eval_const, hvt1] at hFrow
            have hFc1 : w (atomF c) = 1#64 := by
              rcases (hAtomFacts c hcLt).2.1 with h0 | h1
              · rw [h0] at hFrow; exact absurd hFrow (by decide)
              · exact h1
            have hCrow := (andZero_sat_iff _ _ _).mp hR2
            simp only [eval_word, eval_xor, eval_shift, eval_const, eval_srl 63 _ (by decide),
              show (63 : UInt8).toNat = 63 from rfl, hvt1] at hCrow
            have hCTop : w cc >>> 63 = 1#64 := by
              rw [hCcTop] at hCrow ⊢
              by_cases hlt : (sigma c).toNat < (sigma r.head).toNat
              · simp [hlt]
              · simp [hlt] at hCrow
            exact ⟨by simp [f, hcLt, hFc1], w cc, hBorC, hCTop⟩
          · exact hRec.2.1 hvt x hTail
        · intro hvs x hx
          rcases List.mem_cons.mp hx with hEq | hTail
          · subst x
            have hvs1 : w vS = 1#64 := by rw [hVS_eq, hvs]; rfl
            have hTrow := (andZero_sat_iff _ _ _).mp hR3
            simp only [eval_word, hvs1] at hTrow
            have hTc0 : w (atomT c) = 0#64 := by
              rcases hATc with h0 | h1
              · exact h0
              · rw [h1] at hTrow; exact absurd hTrow (by decide)
            simp [t, hcLt, hTc0]
          · exact hRec.2.2 hvs x hTail
    have hP := hPosExtract r.pos ([], sInit) hRb.2.1 (fun _ h => by cases h) (fun _ h => h) hSatPos
    have hN := hNegExtract r.neg ([], posRes.2) hRb.2.2 (fun _ h => by cases h) (fun _ h => h) hSatNeg
    refine ⟨vt, vs, hArenaPack, fun hvt => ⟨hP.2.1 hvt, hN.2.1 hvt⟩,
      fun hvs => ⟨hN.2.2 hvs, hP.2.2 hvs⟩, ?_, ?_, ?_⟩
    · intro hFh
      have hFh1 : w (atomF r.head) = 1#64 := by
        simp only [f, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hFh
        exact hFh.2
      have hUnblk0 : f1.1.eval w = 0#64 := by
        have hMem : SlabAndRow.eqLin f1.1 SlabLin.zero ∈ stF1.rows := by simp [stF1, RuleEmitState.push]
        have hs := (eqLin_sat_iff _ _ _).mp (hSatStF1 _ hMem)
        simpa [eval_zero] using hs
      have hFoldEq := emitAndFold_sound w notBlks (SlabLin.word (atomF r.head)) negRes.2 hSatF1
      rw [hUnblk0] at hFoldEq
      have hNotBlkBool : ∀ x ∈ notBlks, x.eval w = 0#64 ∨ x.eval w = 1#64 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨blk, hblk, rfl⟩
        rcases List.mem_append.mp hblk with hbp | hbn
        · rcases (hP.1 blk hbp).1 with h0 | h1
          · simp [eval_xor, eval_word, eval_const, h0]
          · simp [eval_xor, eval_word, eval_const, h1]
        · rcases (hN.1 blk hbn).1 with h0 | h1
          · simp [eval_xor, eval_word, eval_const, h0]
          · simp [eval_xor, eval_word, eval_const, h1]
      have hNotAll1 : ¬ (∀ x ∈ notBlks, x.eval w = 1#64) := by
        intro hAll
        have hOne := (foldl_and_eq_one_iff w notBlks (w (atomF r.head)) (Or.inr hFh1) hNotBlkBool).mpr ⟨hFh1, hAll⟩
        simp only [eval_word] at hFoldEq
        rw [hOne] at hFoldEq; exact absurd hFoldEq (by decide)
      have hEx0 : ∃ x ∈ notBlks, x.eval w ≠ 1#64 := by
        apply Classical.byContradiction
        intro hNo; apply hNotAll1; intro x hx
        apply Classical.byContradiction; intro hne; exact hNo ⟨x, hx, hne⟩
      rcases hEx0 with ⟨x, hxMem, hxNe1⟩
      rcases List.mem_map.mp hxMem with ⟨blk, hblk, rfl⟩
      rcases List.mem_append.mp hblk with hbp | hbn
      · have hBlk1 : w blk = 1#64 := by
          rcases (hP.1 blk hbp).1 with h0 | h1
          · exfalso; apply hxNe1; simp [eval_xor, eval_word, eval_const, h0]
          · exact h1
        exact Or.inl ((hP.1 blk hbp).2 hBlk1)
      · have hBlk1 : w blk = 1#64 := by
          rcases (hN.1 blk hbn).1 with h0 | h1
          · exfalso; apply hxNe1; simp [eval_xor, eval_word, eval_const, h0]
          · exact h1
        exact Or.inr ((hN.1 blk hbn).2 hBlk1)
    · intro hPosT hNegF
      have hFoldEq := emitAndFold_sound w litsT (SlabLin.const 1#64) stF1 hSatF2
      have hLitsAll1 : ∀ x ∈ litsT, x.eval w = 1#64 := by
        intro x hx
        rcases List.mem_append.mp hx with hp | hn
        · rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
          have htb := hPosT b hb; simp [t, hRb.2.1 b hb] at htb; simp [eval_word, htb]
        · rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
          have hfc := hNegF c hc; simp [f, hRb.2.2 c hc] at hfc; simp [eval_word, hfc]
      have hBody1 : f2.1.eval w = 1#64 := by
        rw [hFoldEq, eval_const]
        exact (foldl_and_eq_one_iff w litsT 1#64 (Or.inr rfl) (fun x hx => Or.inr (hLitsAll1 x hx))).mpr ⟨rfl, hLitsAll1⟩
      have hMemClose : ⟨f2.1, (SlabLin.word (atomT r.head)).xor (SlabLin.const 1#64), SlabLin.zero⟩ ∈ stF2.rows := by
        simp [stF2, RuleEmitState.push]
      have hClose := (andZero_sat_iff _ _ _).mp (hSatStF2 _ hMemClose)
      simp only [hBody1, eval_xor, eval_word, eval_const] at hClose
      rcases (hAtomFacts r.head hRb.1).1 with h0 | h1
      · rw [h0] at hClose; exact absurd hClose (by decide)
      · have hHLt : r.head < P.numAtoms := hRb.1
        show (decide (r.head < P.numAtoms) && (w (atomT r.head) == 1#64)) = true
        rw [decide_eq_true hHLt, h1]; rfl
    · intro hPosF hNegT
      have hFoldEq := emitAndFold_sound w litsS (SlabLin.const 1#64) stF2 hSatF3
      have hLitsAll1 : ∀ x ∈ litsS, x.eval w = 1#64 := by
        intro x hx
        rcases List.mem_append.mp hx with hp | hn
        · rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
          have hfb := hPosF b hb; have hbLt := hRb.2.1 b hb
          have hfb0 : w (atomF b) = 0#64 := by
            rcases (hAtomFacts b hbLt).2.1 with h0 | h1
            · exact h0
            · simp [f, hbLt, h1] at hfb
          simp [eval_xor, eval_word, eval_const, hfb0]
        · rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
          have htc := hNegT c hc; have hcLt := hRb.2.2 c hc
          have htc0 : w (atomT c) = 0#64 := by
            rcases (hAtomFacts c hcLt).1 with h0 | h1
            · exact h0
            · simp [t, hcLt, h1] at htc
          simp [eval_xor, eval_word, eval_const, htc0]
      have hBody1 : f3.1.eval w = 1#64 := by
        rw [hFoldEq, eval_const]
        exact (foldl_and_eq_one_iff w litsS 1#64 (Or.inr rfl) (fun x hx => Or.inr (hLitsAll1 x hx))).mpr ⟨rfl, hLitsAll1⟩
      have hMemClose : ⟨f3.1, SlabLin.word (atomF r.head), SlabLin.zero⟩ ∈ stFinal.rows := by
        simp [stFinal, RuleEmitState.push]
      have hClose := (andZero_sat_iff _ _ _).mp (hSatFinal _ hMemClose)
      simp only [hBody1, eval_word] at hClose
      rcases (hAtomFacts r.head hRb.1).2.1 with h0 | h1
      · have hHLt : r.head < P.numAtoms := hRb.1
        show (decide (r.head < P.numAtoms) && (w (atomF r.head) == 1#64)) = false
        rw [decide_eq_true hHLt, h0]; rfl
      · rw [h1] at hClose; exact absurd hClose (by decide)

  have hCert : DualRankCert P t f sigma ellS := by
    refine ⟨fun a h => (Bool.and_eq_true _ _ |>.mp h |> And.left |> of_decide_eq_true),
            fun a h => (Bool.and_eq_true _ _ |>.mp h |> And.left |> of_decide_eq_true),
            fun a ha ⟨ht, hf⟩ => (hAtomFacts a ha).2.2.1 ⟨by simp [t, ha] at ht; exact ht, by simp [f, ha] at hf; exact hf⟩,
            ?_, ?_, ?_, ?_, ?_⟩
    · intro a hTa
      have ha : a < P.numAtoms := by simp [t] at hTa; exact hTa.1
      have hTa1 : w (atomT a) = 1#64 := by simp [t, ha] at hTa; exact hTa
      obtain ⟨hIdxLt, hSumEq, hShlEq, hBit32⟩ := (hAtomFacts a ha).2.2.2.1 hTa1
      let idx := (w (atomRT a)).toNat
      have hIdxR : idx < P.rules.length := by
        apply Classical.byContradiction; intro hGe
        have hZ := hPadZero idx (by omega) hIdxLt
        rw [hSumEq, hZ] at hBit32
        exact absurd hBit32 (by decide)
      obtain ⟨vt, vs, hPack, hVtSpec, _, _, _, _⟩ := hRuleFacts idx hIdxR
      rw [hSumEq, hPack] at hShlEq hBit32
      have hHeadLt : (P.rules[idx]'hIdxR).head < 2 ^ 32 := Nat.lt_trans (hWf.2.2 _ (List.getElem_mem hIdxR)).1 hWf.2.1
      rw [packRuleSummary_shl32 hHeadLt vt vs] at hShlEq
      have hHeadEq : (P.rules[idx]'hIdxR).head = a := (shl32_eq_iff hHeadLt (Nat.lt_trans ha hWf.2.1)).mp hShlEq
      rw [packRuleSummary_shr32_bit0 hHeadLt vt vs] at hBit32
      have hvtTrue : vt = true := by cases vt <;> simp at hBit32 ⊢
      exact ⟨P.rules[idx]'hIdxR, List.getElem_mem hIdxR, hHeadEq, hHeadEq ▸ (hVtSpec hvtTrue).1,
        hHeadEq ▸ (hVtSpec hvtTrue).2⟩
    · intro a hFa r hr hHead
      obtain ⟨idx, hGet⟩ := List.mem_iff_getElem?.mp hr
      have hi : idx < P.rules.length := (List.getElem?_eq_some_iff.mp hGet).1
      have hrEq : P.rules[idx]'hi = r := (List.getElem?_eq_some_iff.mp hGet).2
      obtain ⟨_, _, _, _, _, hUnf, _, _⟩ := hRuleFacts idx hi
      rw [hrEq, hHead] at hUnf
      exact hUnf hFa
    · intro r hr hPos hNeg
      obtain ⟨idx, hGet⟩ := List.mem_iff_getElem?.mp hr
      have hi : idx < P.rules.length := (List.getElem?_eq_some_iff.mp hGet).1
      have hrEq : P.rules[idx]'hi = r := (List.getElem?_eq_some_iff.mp hGet).2
      obtain ⟨_, _, _, _, _, _, hCT, _⟩ := hRuleFacts idx hi
      rw [hrEq] at hCT
      exact hCT hPos hNeg
    · intro r hr hPos hNeg
      obtain ⟨idx, hGet⟩ := List.mem_iff_getElem?.mp hr
      have hi : idx < P.rules.length := (List.getElem?_eq_some_iff.mp hGet).1
      have hrEq : P.rules[idx]'hi = r := (List.getElem?_eq_some_iff.mp hGet).2
      obtain ⟨_, _, _, _, _, _, _, hCS⟩ := hRuleFacts idx hi
      rw [hrEq] at hCS
      exact hCS hPos hNeg
    · intro a ha hFa
      have hFa0 : w (atomF a) = 0#64 := by
        rcases (hAtomFacts a ha).2.1 with h0 | h1
        · exact h0
        · simp [f, ha, h1] at hFa
      obtain ⟨hIdxLt, hSumEq, hShlEq, hBit33⟩ := (hAtomFacts a ha).2.2.2.2 hFa0
      let idx := (w (atomRS a)).toNat
      have hIdxR : idx < P.rules.length := by
        apply Classical.byContradiction; intro hGe
        have hZ := hPadZero idx (by omega) hIdxLt
        rw [hSumEq, hZ] at hBit33
        exact absurd hBit33 (by decide)
      obtain ⟨vt, vs, hPack, _, hVsSpec, _, _, _⟩ := hRuleFacts idx hIdxR
      rw [hSumEq, hPack] at hShlEq hBit33
      have hHeadLt : (P.rules[idx]'hIdxR).head < 2 ^ 32 := Nat.lt_trans (hWf.2.2 _ (List.getElem_mem hIdxR)).1 hWf.2.1
      rw [packRuleSummary_shl32 hHeadLt vt vs] at hShlEq
      have hHeadEq : (P.rules[idx]'hIdxR).head = a := (shl32_eq_iff hHeadLt (Nat.lt_trans ha hWf.2.1)).mp hShlEq
      rw [packRuleSummary_shr33_bit0 hHeadLt vt vs] at hBit33
      have hvsTrue : vs = true := by cases vs <;> simp at hBit33 ⊢
      exact ⟨P.rules[idx]'hIdxR, List.getElem_mem hIdxR, hHeadEq, (hVsSpec hvsTrue).1,
        hHeadEq ▸ (hVsSpec hvsTrue).2⟩
  obtain ⟨hEqT, hEqF⟩ := dualRank_sound hWf hCert
  constructor
  case right =>
    rw [← funext hEqT, ← funext hEqF]
    exact hCert
  rw [hPubEq]
  simp only [emitWfsDualRankCircuit, wfsPubIoWords, wfsPubIo, List.map_flatMap]
  have hFlatMapCongr : ∀ (l : List Nat) (g₁ g₂ : Nat → List (BitVec 64)),
      (∀ a ∈ l, g₁ a = g₂ a) → l.flatMap g₁ = l.flatMap g₂ := by
    intro l g₁ g₂ hEq
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hEq x List.mem_cons_self,
        ih (fun y hy => hEq y (List.mem_cons_of_mem x hy))]
  apply hFlatMapCongr
  intro a ha
  have haLt : a < P.numAtoms := List.mem_range.mp ha
  simp only [List.map_cons, List.map_nil]
  have hTa : w (atomT a) = if wfsT P a then 1#64 else 0#64 := by
    have h1 := hEqT a
    rcases (hAtomFacts a haLt).1 with h0 | h1w
    · simp [t, haLt, h0] at h1; simp [h0, ← h1]
    · simp [t, haLt, h1w] at h1; simp [h1w, ← h1]
  have hFa : w (atomF a) = if wfsF P a then 1#64 else 0#64 := by
    have h1 := hEqF a
    rcases (hAtomFacts a haLt).2.1 with h0 | h1w
    · simp [f, haLt, h0] at h1; simp [h0, ← h1]
    · simp [f, haLt, h1w] at h1; simp [h1w, ← h1]
  rw [hTa, hFa]

/-- Soundness of `emitWfsDualRankCircuit`: any satisfying witness `w` forces `pubIo = wfsPubIo P`! -/
theorem emitWfsDualRankCircuit_sound {P : GroundProgram} (hWf : P.WF) (hRLt : P.rules.length < 2 ^ 32)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hSat : (emitWfsDualRankCircuit P).Sat pubIo w) :
    pubIo = wfsPubIo P :=
  (emitWfsDualRankCircuit_decode hWf hRLt hSat).1

/-! ### Computable Witness Generator (`buildWfsDualRankWitness`) & Demo `Reasons` Program -/

/-- Check if rule `r` is a valid `(WFS-T-Rank)` witness under `WFS(P)` and `canonicalSigma P`. -/
def isRuleValidT (P : GroundProgram) (r : GroundRule) : Bool :=
  r.pos.all (fun b => wfsT P b && decide ((canonicalSigma P b).toNat < (canonicalSigma P r.head).toNat)) &&
  r.neg.all (fun c => wfsF P c && decide ((canonicalSigma P c).toNat < (canonicalSigma P r.head).toNat))

/-- Check if rule `r` is a valid `(WFS-S-Rank)` witness under `WFS(P)` and `canonicalEllS P`. -/
def isRuleValidS (P : GroundProgram) (r : GroundRule) : Bool :=
  r.neg.all (fun c => !wfsT P c) &&
  r.pos.all (fun b => !wfsF P b && decide ((canonicalEllS P b).toNat < (canonicalEllS P r.head).toNat))

/-- Find index of a rule with `head = a` satisfying `pred` (or `0` if unused). -/
def findRuleIdx (P : GroundProgram) (a : Nat) (pred : GroundRule → Bool) : Nat :=
  match P.rules.zipIdx.find? (fun (r, _) => r.head == a && pred r) with
  | some (_, i) => i
  | none => 0

private def fillAndFold (init : BitVec 64) (vals : List (BitVec 64)) (ws : Array (BitVec 64)) :
    BitVec 64 × Array (BitVec 64) :=
  vals.foldl (fun (acc, arr) v =>
    let nxt := acc &&& v
    (nxt, arr.push nxt)) (init, ws)

/-- Computable witness generator producing the exact `numWords`-long `BitVec 64` trace for
    `emitWfsDualRankCircuit P` on `WFS(P)`! -/
def buildWfsDualRankWitness (P : GroundProgram) : Array (BitVec 64) :=
  let arenaLen := ruleArenaLen P
  let ruleSummaries : Array (BitVec 64) :=
    (List.range arenaLen).foldl (fun arr i =>
      match P.rules[i]? with
      | some r => arr.push (packRuleSummary r.head (isRuleValidT P r) (isRuleValidS P r))
      | none => arr.push 0#64) #[]
  let atomWords : Array (BitVec 64) :=
    (List.range P.numAtoms).foldl (fun arr a =>
      let ta := wfsT P a
      let fa := wfsF P a
      let tW : BitVec 64 := if ta then 1#64 else 0#64
      let fW : BitVec 64 := if fa then 1#64 else 0#64
      let sigW := canonicalSigma P a
      let ellW := canonicalEllS P a
      let tMask : BitVec 64 := if ta then BitVec.allOnes 64 else 0#64
      let fMask : BitVec 64 := if fa then BitVec.allOnes 64 else 0#64
      let rT := findRuleIdx P a (isRuleValidT P)
      let sumT := ruleSummaries.getD rT 0#64
      let rS := findRuleIdx P a (isRuleValidS P)
      let sumS := ruleSummaries.getD rS 0#64
      arr ++ #[tW, fW, sigW, ellW, tMask, fMask, BitVec.ofNat 64 rT, sumT, BitVec.ofNat 64 rS, sumS]) #[]
  let ws0 := atomWords ++ ruleSummaries
  P.rules.foldl (fun ws r =>
    let vtW : BitVec 64 := if isRuleValidT P r then 1#64 else 0#64
    let vsW : BitVec 64 := if isRuleValidS P r then 1#64 else 0#64
    let ws := (ws.push vtW).push vsW
    let sigH := canonicalSigma P r.head
    let ellH := canonicalEllS P r.head
    let (posBlks, ws) := r.pos.foldl (fun (blks, arr) b =>
      let sigB := canonicalSigma P b
      let ellB := canonicalEllS P b
      let cb := computeBorrow64 sigB sigH
      let db := computeBorrow64 ellB ellH
      let eb := computeBorrow64 sigH sigB
      let fB : BitVec 64 := if wfsF P b then 1#64 else 0#64
      let blk := fB &&& ((eb >>> 63) ^^^ 1#64)
      (blks ++ [blk], (((arr.push cb).push db).push eb).push blk)) ([], ws)
    let (negBlks, ws) := r.neg.foldl (fun (blks, arr) c =>
      let sigC := canonicalSigma P c
      let cc := computeBorrow64 sigC sigH
      let tC : BitVec 64 := if wfsT P c then 1#64 else 0#64
      let blk := tC &&& (cc >>> 63)
      (blks ++ [blk], (arr.push cc).push blk)) ([], ws)
    let fH : BitVec 64 := if wfsF P r.head then 1#64 else 0#64
    let notBlkVals := (posBlks ++ negBlks).map (fun blk => blk ^^^ 1#64)
    let (_, ws) := fillAndFold fH notBlkVals ws
    let litsTVals :=
      r.pos.map (fun b => if wfsT P b then 1#64 else 0#64) ++
      r.neg.map (fun c => if wfsF P c then 1#64 else 0#64)
    let (_, ws) := fillAndFold 1#64 litsTVals ws
    let litsSVals :=
      r.pos.map (fun b => (if wfsF P b then 1#64 else 0#64) ^^^ 1#64) ++
      r.neg.map (fun c => (if wfsT P c then 1#64 else 0#64) ^^^ 1#64)
    let (_, ws) := fillAndFold 1#64 litsSVals ws
    ws) ws0

/-- Combined realistic 7-atom `Reasons` policy containing:
    * `0: delegated` (unconditional fact -> `T*`),
    * `1: grant <- delegated, ~revoked` (`T*`),
    * `2: revoked` (no rules -> `F*`),
    * `3: adminA <- adminB`, `4: adminB <- adminA` (circular positive cycle -> `F*`, blocks Clark spoof),
    * `5: conflictA <- ~conflictB`, `6: conflictB <- ~conflictA` (even negative cycle -> `U*`, blocks 2-valued spoof). -/
def reasonsDemoProgram : GroundProgram :=
  ⟨7,
    [ ⟨0, [], []⟩
    , ⟨1, [0], [2]⟩
    , ⟨3, [4], []⟩
    , ⟨4, [3], []⟩
    , ⟨5, [], [6]⟩
    , ⟨6, [], [5]⟩
    ]⟩

theorem reasonsDemoProgram_wf : reasonsDemoProgram.WF := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [reasonsDemoProgram, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [reasonsDemoProgram]

/-- Circuit-level anti-spoofing corollaries directly on `emitWfsDualRankCircuit`:
    no witness `w` can satisfy `emitWfsDualRankCircuit` for a circular Clark spoof or 2-valued spoof! -/
theorem circuit_rejects_clark_circular_spoof :
    ¬ ∃ w, (emitWfsDualRankCircuit circularAdminProgram).Sat [1#64, 0#64, 1#64, 0#64] w := by
  rintro ⟨w, hSat⟩
  have hEq := emitWfsDualRankCircuit_sound circularAdminProgram_wf (by decide) hSat
  have hWant : wfsPubIo circularAdminProgram = [0#64, 1#64, 0#64, 1#64] := by decide
  rw [hWant] at hEq
  cases hEq

theorem circuit_rejects_even_neg_cycle_2val_spoof :
    ¬ ∃ w, (emitWfsDualRankCircuit evenNegCycleProgram).Sat [1#64, 0#64, 0#64, 1#64] w := by
  rintro ⟨w, hSat⟩
  have hEq := emitWfsDualRankCircuit_sound evenNegCycleProgram_wf (by decide) hSat
  have hWant : wfsPubIo evenNegCycleProgram = [0#64, 0#64, 0#64, 0#64] := by decide
  rw [hWant] at hEq
  cases hEq

end Dsig.Logic.WfsDualRank
