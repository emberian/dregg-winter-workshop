/-! # `Dsig.Certs.RankedReasonsZk` — Characteristic-2 `RankedFixpoint` (`Reasons`) on `ZkSlab`

Formalizes non-monotonic normal logic programs (`AtomId := UInt32`, rules
`concl :- pos_1, ..., pos_k, not neg_1, ..., not neg_m`) for defeasible `Bushel` capability
authorization and proves soundness & completeness of $O(|R|)$ characteristic-2 `ZkSlab`
verification for BOTH:

1. **2-Valued Gelfond–Lifschitz Stable Equilibria (`IsGlEquilibrium` / `GlZkValid`)**:
   - Strict unsigned `Word64` (`BitVec 64`) comparisons `Ltu64Gadget` (`rankT(pos_dep) < rankT(concl)`,
     2 `WordAndRow`s per positive edge, **zero** prime-field `mod p` wraparound!) block all
     self-justifying positive cycles (`positive_cycle_refused`).
   - A committed `SelfShout` rule-summary arena (`packGlRuleSummary`) verifies in $O(|R|)$ total
     constraints that every firing rule closes its head and every `true` atom has a rank-decreasing
     supporting rule whose negative literals are all `false`.
2. **3-Valued Van Gelder–Ross–Schlipf Well-Founded Fixpoints (`wfPair` / `WfsZkValid`)**:
   - Classifies every atom into `.supported | .undefined | .unsupported` via alternating fixpoint
     witnesses `(stage, rankT, rankU : AtomId → Word64)` checked strictly with characteristic-2
     `Ltu64Gadget`, `Eq64Gadget`, and `Leq64Gadget` (2 `WordAndRow`s each) plus a `SelfShout`
     rule-summary arena (`packWfsRuleSummary`).
   - Refuses self-defeating odd loops (`p :- not p`) in 2-valued GL for EVERY candidate model
     while uniquely certifying `p` as `.undefined` in 3-valued WFS (`self_defeating_odd_loop_refused`).
-/

namespace Dsig.Certs.RankedReasonsZk

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Non-Monotonic Normal Logic Programs (`AtomId : UInt32`) & Declarative Semantics -/

/-- Compact 32-bit atom identifier (`UInt32`). -/
abbrev AtomId := UInt32

/-- Exact 64-bit unsigned machine word (`BitVec 64`). -/
abbrev Word64 := BitVec 64

/-- Boolean interpretation mapping each `AtomId` to `true`/`false`. -/
abbrev AtomSet := AtomId → Bool

/-- Normal logic program rule `concl :- pos_1, ..., pos_k, not neg_1, ..., not neg_m`.
    Unconditional facts are empty-body rules (`pos = []`, `neg = []`). -/
structure NormalRule where
  concl : AtomId
  pos : List AtomId
  neg : List AtomId
  deriving DecidableEq, Repr

/-- Finite non-monotonic normal logic program over atoms `0 .. numAtoms - 1`. -/
structure NormalProgram where
  numAtoms : Nat
  rules : List NormalRule
  deriving DecidableEq, Repr

/-- Helper constructor adding unconditional facts as empty-body rules. -/
def NormalProgram.withFacts (numAtoms : Nat) (facts : List AtomId) (rules : List NormalRule) :
    NormalProgram :=
  ⟨numAtoms, facts.map (fun a => ⟨a, [], []⟩) ++ rules⟩

/-- Well-formedness: `numAtoms < 2^32` and every head and body literal lies strictly below `numAtoms`. -/
def NormalProgram.wf (P : NormalProgram) : Bool :=
  decide (P.numAtoms < 2 ^ 32) &&
  P.rules.all fun r =>
    decide (r.concl.toNat < P.numAtoms) &&
    r.pos.all (fun a => decide (a.toNat < P.numAtoms)) &&
    r.neg.all (fun a => decide (a.toNat < P.numAtoms))

theorem wf_numAtoms_lt {P : NormalProgram} (hWf : P.wf = true) : P.numAtoms < 2 ^ 32 := by
  simp only [NormalProgram.wf, Bool.and_eq_true, decide_eq_true_eq] at hWf
  exact hWf.1

theorem wf_rule_bounds {P : NormalProgram} (hWf : P.wf = true) {r : NormalRule} (hr : r ∈ P.rules) :
    r.concl.toNat < P.numAtoms ∧
    (∀ b ∈ r.pos, b.toNat < P.numAtoms) ∧
    (∀ d ∈ r.neg, d.toNat < P.numAtoms) := by
  simp only [NormalProgram.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWf
  have h := hWf.2 r hr
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Pointwise subset relation on `AtomSet`. -/
def SubSet (I I' : AtomSet) : Prop := ∀ a, I a = true → I' a = true

/-- Pointwise extensional equality on `AtomSet`. -/
def SameSet (I I' : AtomSet) : Prop := ∀ a, I a = I' a

/-- A rule fires at interpretation `I` against defeat set `J`. -/
def fires (J I : AtomSet) (r : NormalRule) : Bool :=
  r.pos.all I && r.neg.all (fun d => !J d)

theorem fires_iff {J I : AtomSet} {r : NormalRule} :
    fires J I r = true ↔ (∀ b ∈ r.pos, I b = true) ∧ (∀ d ∈ r.neg, J d = false) := by
  simp only [fires, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']

theorem fires_mono {J J' I I' : AtomSet} (hJ : SubSet J' J) (hI : SubSet I I') {r : NormalRule}
    (hf : fires J I r = true) : fires J' I' r = true := by
  rw [fires_iff] at hf ⊢
  refine ⟨fun b hb => hI b (hf.1 b hb), fun d hd => ?_⟩
  cases hJd' : J' d
  · rfl
  · have hJd := hJ d hJd'
    rw [hf.2 d hd] at hJd
    cases hJd

theorem fires_congr {J J' I I' : AtomSet} (hJ : SameSet J J') (hI : SameSet I I') (r : NormalRule) :
    fires J I r = fires J' I' r := by
  have hJEq : J = J' := funext hJ
  have hIEq : I = I' := funext hI
  subst hJEq hIEq
  rfl

/-- Immediate consequence operator `T P J I` of the Gelfond–Lifschitz reduct `P^J`. -/
def T (P : NormalProgram) (J I : AtomSet) (a : AtomId) : Bool :=
  P.rules.any fun r => r.concl == a && fires J I r

theorem T_iff {P : NormalProgram} {J I : AtomSet} {a : AtomId} :
    T P J I a = true ↔
      ∃ r ∈ P.rules, r.concl = a ∧ (∀ b ∈ r.pos, I b = true) ∧ (∀ d ∈ r.neg, J d = false) := by
  simp only [T, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, fires_iff]

theorem T_mono (P : NormalProgram) {J J' I I' : AtomSet} (hJ : SubSet J' J) (hI : SubSet I I') :
    SubSet (T P J I) (T P J' I') := by
  intro a ha
  rw [T_iff] at ha ⊢
  rcases ha with ⟨r, hr, hc, hp, hn⟩
  have hf := fires_mono hJ hI (fires_iff.mpr ⟨hp, hn⟩)
  obtain ⟨hp', hn'⟩ := fires_iff.mp hf
  exact ⟨r, hr, hc, hp', hn'⟩

theorem T_congr (P : NormalProgram) {J J' I I' : AtomSet} (hJ : SameSet J J') (hI : SameSet I I') :
    SameSet (T P J I) (T P J' I') := by
  intro a
  simp only [T]
  have hFn : (fun r => r.concl == a && fires J I r) = (fun r => r.concl == a && fires J' I' r) := by
    funext r
    rw [fires_congr hJ hI r]
  rw [hFn]

theorem T_bounded {P : NormalProgram} (hWf : P.wf = true) (J I : AtomSet) {a : AtomId}
    (ha : T P J I a = true) : a.toNat < P.numAtoms := by
  rcases T_iff.mp ha with ⟨r, hr, rfl, _, _⟩
  exact (wf_rule_bounds hWf hr).1

/-- Inductive stages of the GL reduct `P^J` starting from `∅`. -/
def stage (P : NormalProgram) (J : AtomSet) : Nat → AtomSet
  | 0, _ => false
  | n + 1, a => T P J (stage P J n) a

theorem stage_step (P : NormalProgram) (J : AtomSet) :
    ∀ n, SubSet (stage P J n) (stage P J (n + 1))
  | 0, _, h => Bool.noConfusion h
  | n + 1, a, h => T_mono P (fun _ x => x) (stage_step P J n) a h

theorem stage_mono_le (P : NormalProgram) (J : AtomSet) {m n : Nat} (h : m ≤ n) :
    SubSet (stage P J m) (stage P J n) := by
  induction h with
  | refl => exact fun _ ha => ha
  | step _ ih => exact fun a ha => stage_step P J _ a (ih a ha)

theorem stage_anti (P : NormalProgram) {J J' : AtomSet} (hJ : SubSet J' J) :
    ∀ n, SubSet (stage P J n) (stage P J' n)
  | 0, _, h => h
  | n + 1, a, h => T_mono P hJ (stage_anti P hJ n) a h

theorem stage_congr (P : NormalProgram) {J J' : AtomSet} (hJ : SameSet J J') :
    ∀ n, SameSet (stage P J n) (stage P J' n)
  | 0, _ => rfl
  | n + 1, a => T_congr P hJ (stage_congr P hJ n) a

theorem stage_bounded {P : NormalProgram} (hWf : P.wf = true) (J : AtomSet) :
    ∀ n a, stage P J n a = true → a.toNat < P.numAtoms
  | 0, _, h => Bool.noConfusion h
  | _ + 1, _, h => T_bounded hWf J _ h

/-! ### Finite-domain Knaster–Tarski stabilization (`countTrue`) -/

private def countTrue (N : Nat) (I : AtomSet) : Nat :=
  ((List.range N).filter (fun i => I (UInt32.ofNat i))).length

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
        cases hp : p a <;> cases hq : q a <;> simp_all <;> omega <;> omega

private theorem countTrue_le_N (N : Nat) (I : AtomSet) : countTrue N I ≤ N := by
  unfold countTrue
  calc ((List.range N).filter _).length ≤ (List.range N).length := List.length_filter_le _ _
    _ = N := List.length_range

private theorem uint32_ofNat_toNat_id {a : AtomId} : UInt32.ofNat a.toNat = a := by
  exact UInt32.ofNat_toNat

private theorem rising_stabilizes (N : Nat) (_hN : N < 2 ^ 32) (f : Nat → AtomSet)
    (hStep : ∀ k, SubSet (f k) (f (k + 1)))
    (hBnd : ∀ k a, f k a = true → a.toNat < N)
    (hCongr : ∀ k, SameSet (f k) (f (k + 1)) → SameSet (f (k + 1)) (f (k + 2))) :
    SameSet (f N) (f (N + 1)) := by
  have hInc : ∀ k, (∀ j < k, ¬ SameSet (f j) (f (j + 1))) → k ≤ countTrue N (f k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hNo
        have hk := ih (fun j hj => hNo j (by omega))
        have hNe : ¬ SameSet (f k) (f (k + 1)) := hNo k (Nat.lt_succ_self k)
        have hEx : ∃ i ∈ List.range N, f k (UInt32.ofNat i) = false ∧ f (k + 1) (UInt32.ofNat i) = true := by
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
                  have haLt : a.toNat < N := hBnd (k + 1) a h2
                  have hMem : a.toNat ∈ List.range N := List.mem_range.mpr haLt
                  have h1' : f k (UInt32.ofNat a.toNat) = false := by simpa [uint32_ofNat_toNat_id] using h1
                  have h2' : f (k + 1) (UInt32.ofNat a.toNat) = true := by simpa [uint32_ofNat_toNat_id] using h2
                  exact False.elim (hNot ⟨a.toNat, hMem, h1', h2'⟩)
        have hLt : countTrue N (f k) < countTrue N (f (k + 1)) :=
          filter_len_lt (List.range N) _ _ (fun i _ hi => hStep k _ hi) hEx
        omega
  have hExists : ∃ j ≤ N, SameSet (f j) (f (j + 1)) := by
    apply Classical.byContradiction
    intro hNot
    have hGe := hInc (N + 1) (fun j hj => fun hS => hNot ⟨j, by omega, hS⟩)
    have hLe := countTrue_le_N N (f (N + 1))
    omega
  obtain ⟨j, hjLe, hjEq⟩ := hExists
  have hStay : ∀ d, SameSet (f (j + d)) (f (j + d + 1)) := by
    intro d
    induction d with
    | zero => simpa using hjEq
    | succ d ih =>
        have := hCongr (j + d) ih
        simpa [Nat.add_assoc] using this
  have hEqN : j + (N - j) = N := by omega
  simpa [hEqN] using hStay (N - j)

/-- **`Γ P J`**: the least Herbrand model of the GL reduct `P^J`. -/
def gamma (P : NormalProgram) (J : AtomSet) : AtomSet :=
  stage P J (P.numAtoms + 1)

theorem gamma_fix {P : NormalProgram} (hWf : P.wf = true) (J : AtomSet) :
    SameSet (T P J (gamma P J)) (gamma P J) := by
  have hStab := rising_stabilizes P.numAtoms (wf_numAtoms_lt hWf) (stage P J)
    (stage_step P J) (stage_bounded hWf J)
    (fun k hk => T_congr P (fun _ => rfl) hk)
  have hNext : SameSet (stage P J (P.numAtoms + 1)) (stage P J (P.numAtoms + 2)) :=
    T_congr P (fun _ => rfl) hStab
  intro a
  exact (hNext a).symm

theorem gamma_least (P : NormalProgram) (J M : AtomSet)
    (hClosed : SubSet (T P J M) M) : SubSet (gamma P J) M := by
  have hAll : ∀ n, SubSet (stage P J n) M := by
    intro n
    induction n with
    | zero => intro _ h; cases h
    | succ n ih => exact fun a ha => hClosed a (T_mono P (fun _ h => h) ih a ha)
  exact hAll (P.numAtoms + 1)

theorem gamma_anti (P : NormalProgram) {J J' : AtomSet} (hJ : SubSet J' J) :
    SubSet (gamma P J) (gamma P J') :=
  stage_anti P hJ (P.numAtoms + 1)

theorem gamma_congr (P : NormalProgram) {J J' : AtomSet} (hJ : SameSet J J') :
    SameSet (gamma P J) (gamma P J') :=
  stage_congr P hJ (P.numAtoms + 1)

theorem gamma_bounded {P : NormalProgram} (hWf : P.wf = true) (J : AtomSet) {a : AtomId}
    (ha : gamma P J a = true) : a.toNat < P.numAtoms :=
  stage_bounded hWf J (P.numAtoms + 1) a ha

theorem stage_sub_gamma {P : NormalProgram} (hWf : P.wf = true) (J : AtomSet) :
    ∀ n, SubSet (stage P J n) (gamma P J)
  | 0, _, h => Bool.noConfusion h
  | n + 1, a, ha =>
      (gamma_fix hWf J a) ▸ T_mono P (fun _ h => h) (stage_sub_gamma hWf J n) a ha

/-- **Declarative 2-Valued Gelfond–Lifschitz Stable Equilibrium (`IsGlEquilibrium`)**. -/
def IsGlEquilibrium (P : NormalProgram) (M : AtomSet) : Prop :=
  SameSet M (gamma P M)

/-- Van Gelder alternating fixpoint rounds: `t_0 = ∅`, `t_{k+1} = Γ(Γ(t_k))`. -/
def rounds (P : NormalProgram) : Nat → AtomSet
  | 0, _ => false
  | k + 1, a => gamma P (gamma P (rounds P k)) a

theorem rounds_step (P : NormalProgram) : ∀ k, SubSet (rounds P k) (rounds P (k + 1))
  | 0, _, h => Bool.noConfusion h
  | k + 1, a, h => gamma_anti P (gamma_anti P (rounds_step P k)) a h

theorem rounds_bounded {P : NormalProgram} (hWf : P.wf = true) :
    ∀ k a, rounds P k a = true → a.toNat < P.numAtoms
  | 0, _, h => Bool.noConfusion h
  | _ + 1, _, h => gamma_bounded hWf _ h

/-- **3-Valued Van Gelder–Ross–Schlipf Well-Founded Model Pair `(t, u)`**:
    `t` = sceptically supported atoms, `u = Γ(t)` = possible (`supported ∨ undefined`) atoms. -/
def wfPair (P : NormalProgram) : AtomSet × AtomSet :=
  let t := rounds P (P.numAtoms + 1)
  (t, gamma P t)

/-- 3-valued well-founded classification of an atom. -/
inductive WfStatus where
  | supported
  | undefined
  | unsupported
  deriving DecidableEq, Repr

/-- Decode `(t, u)` into 3-valued status `.supported | .undefined | .unsupported`. -/
def wfStatusOf (t u : AtomSet) (a : AtomId) : WfStatus :=
  if t a then .supported else if u a then .undefined else .unsupported

theorem rounds_fix {P : NormalProgram} (hWf : P.wf = true) :
    SameSet (gamma P (wfPair P).2) (wfPair P).1 := by
  have hStab := rising_stabilizes P.numAtoms (wf_numAtoms_lt hWf) (rounds P)
    (rounds_step P) (rounds_bounded hWf)
    (fun k hk => gamma_congr P (gamma_congr P hk))
  have hNext : SameSet (rounds P (P.numAtoms + 1)) (rounds P (P.numAtoms + 2)) :=
    gamma_congr P (gamma_congr P hStab)
  intro a
  exact (hNext a).symm

theorem rounds_sub_wf {P : NormalProgram} (hWf : P.wf = true) :
    ∀ k, SubSet (rounds P k) (wfPair P).1
  | 0, _, h => Bool.noConfusion h
  | k + 1, a, ha =>
      (rounds_fix hWf a) ▸ gamma_anti P (gamma_anti P (rounds_sub_wf hWf k)) a ha

theorem rounds_least (P : NormalProgram) (M : AtomSet)
    (hClosed : SubSet (gamma P (gamma P M)) M) : SubSet (wfPair P).1 M := by
  have hAll : ∀ k, SubSet (rounds P k) M := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
        exact fun a ha => hClosed a (gamma_anti P (gamma_anti P ih) a ha)
  exact hAll (P.numAtoms + 1)

theorem wf_supported_sub_possible {P : NormalProgram} (_hWf : P.wf = true) :
    SubSet (wfPair P).1 (wfPair P).2 := by
  have hAll : ∀ k, SubSet (rounds P k) (gamma P (rounds P k)) := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih => exact gamma_anti P (gamma_anti P ih)
  exact hAll (P.numAtoms + 1)

/-- **VGRS–GL Sandwich Theorem**: every 2-valued GL stable model sits between `(wfPair P).1`
    and `(wfPair P).2`. -/
theorem glEquilibrium_sandwiched_by_wf {P : NormalProgram} {M : AtomSet}
    (hM : IsGlEquilibrium P M) :
    SubSet (wfPair P).1 M ∧ SubSet M (wfPair P).2 := by
  have hSub : ∀ k, SubSet (rounds P k) M ∧ SubSet M (gamma P (rounds P k)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun _ h => Bool.noConfusion h, fun a ha => ?_⟩
        have hM' : gamma P M a = true := by rw [← hM a]; exact ha
        exact gamma_anti P (fun _ h => Bool.noConfusion h) a hM'
    | succ k ih =>
        have hLo : SubSet (rounds P (k + 1)) M := fun a ha => by
          rw [hM a]; exact gamma_anti P ih.2 a ha
        have hHi : SubSet M (gamma P (rounds P (k + 1))) := fun a ha => by
          have hM' : gamma P M a = true := by rw [← hM a]; exact ha
          exact gamma_anti P hLo a hM'
        exact ⟨hLo, hHi⟩
  exact hSub (P.numAtoms + 1)

/-! ## 2. Characteristic-2 `Word64` `WordAndRow` Gadgets (Zero Prime-Field `mod p` Wraparound!) -/

/-- One characteristic-2 64-bit `WordAndRow` constraint: `(a &&& b) ^^^ c = 0#64`. -/
def WordAndRowSat (a b c : Word64) : Prop :=
  (a &&& b) ^^^ c = 0#64

/-- Single-`WordAndRow` 64-bit unsigned borrow scan:
    `((x ^^^ y) &&& (y ^^^ (c <<< 1))) ^^^ ((c <<< 1) ^^^ c) = 0#64`. -/
def Borrow64Eq (x y c : Word64) : Prop :=
  WordAndRowSat (x ^^^ y) (y ^^^ (c <<< 1)) ((c <<< 1) ^^^ c)

/-- **2-`WordAndRow` strict unsigned 64-bit `<` gadget (`Ltu64Gadget`)**:
    Row 1 computes the 64-bit ripple-borrow word `c`; Row 2 extracts bit 63 via `c >>> 63`.
    Enforces `res = if x.toNat < y.toNat then 1#64 else 0#64` over ALL `[0, 2^64 - 1]` with
    **ZERO** prime-field `mod p` wraparound! -/
def Ltu64Gadget (x y c res : Word64) : Prop :=
  Borrow64Eq x y c ∧ WordAndRowSat 0#64 0#64 (res ^^^ (c >>> 63))

/-- **2-`WordAndRow` unsigned 64-bit `≤` gadget (`Leq64Gadget`)**: `x ≤ y ↔ ¬(y < x)`. -/
def Leq64Gadget (x y c res : Word64) : Prop :=
  Borrow64Eq y x c ∧ WordAndRowSat 0#64 0#64 (res ^^^ (1#64 ^^^ (c >>> 63)))

/-- **2-`WordAndRow` 64-bit equality gadget (`Eq64Gadget`)**: `x = y ↔ ¬(0 < (x ^^^ y))`. -/
def Eq64Gadget (x y c res : Word64) : Prop :=
  Borrow64Eq 0#64 (x ^^^ y) c ∧ WordAndRowSat 0#64 0#64 (res ^^^ (1#64 ^^^ (c >>> 63)))

/-- Constructive `BitVec 64` from a bit predicate `f : Nat → Bool` on `0 .. 63`. -/
def bitVec64OfFn (f : Nat → Bool) : Word64 :=
  BitVec.ofNat 64 (BitVec.ofBoolListLE ((List.range 64).map f)).toNat

private theorem getLsbD_bitVec64OfFn (f : Nat → Bool) {i : Nat} (hi : i < 64) :
    (bitVec64OfFn f).getLsbD i = f i := by
  simp only [bitVec64OfFn, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp

private theorem getLsbD_ge_64 (x : Word64) {i : Nat} (hi : 64 ≤ i) :
    x.getLsbD i = false := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x.toNat / 2 ^ i = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))
  simp [hdiv]

private theorem nat_mod_two_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n.testBit k).toNat := by
  have h1 : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have hdm1 := Nat.div_add_mod n (2 ^ k)
    have hdm2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hr1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hr2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : n = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2) := by
      have : 2 ^ k * (n / 2 ^ k) = (2 ^ k * 2) * (n / 2 ^ k / 2) + 2 ^ k * ((n / 2 ^ k) % 2) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, hdm2]
      omega
    have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
      have : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    calc
      n % (2 ^ k * 2) =
          ((n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2)) % (2 ^ k * 2) :=
        congrArg (· % (2 ^ k * 2)) hdecomp
      _ = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) % (2 ^ k * 2) := Nat.add_mul_mod_self_left _ _ _
      _ = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := Nat.mod_eq_of_lt hlt
  have h2 : (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ m =>
        have hm : m = 0 := by omega
        subst hm; simp
  rw [Nat.pow_succ, h1, h2]

private theorem bitvec_toNat_mod_succ (x : Word64) {k : Nat} (_ : k < 64) :
    x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + 2 ^ k * (x.getLsbD k).toNat := by
  rw [← BitVec.testBit_toNat]
  exact nat_mod_two_pow_succ x.toNat k

private theorem full_sub_bit (xb yb bb : Bool) :
    xb.toNat + 2 * (((xb ^^ yb) && (yb ^^ bb)) ^^ bb).toNat =
      yb.toNat + bb.toNat + (xb ^^ yb ^^ bb).toNat := by
  cases xb <;> cases yb <;> cases bb <;> rfl

private theorem bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> simp at h ⊢

private theorem bitvec_xor_eq_zero_iff (a b : Word64) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h; exact BitVec.xor_self

/-- Ripple-borrow bit for constructive witness generation. -/
private def borrowBit (x y : Word64) : Nat → Bool
  | 0 => false
  | i + 1 =>
      let b := borrowBit x y i
      ((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ b)) ^^ b

/-- Constructive 64-bit borrow witness word for `x < y`. -/
def borrowWord (x y : Word64) : Word64 :=
  bitVec64OfFn fun i => borrowBit x y (i + 1)

theorem borrow64_sound {x y c : Word64} (h : Borrow64Eq x y c) :
    c.getLsbD 63 = decide (x.toNat < y.toNat) := by
  let d := x ^^^ y ^^^ (c <<< 1)
  have hbit : ∀ i, i < 64 →
      ((((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^
        (c <<< 1).getLsbD i) ^^ c.getLsbD i) = false := by
    intro i _
    have h0 : (((x ^^^ y) &&& (y ^^^ (c <<< 1))) ^^^ ((c <<< 1) ^^^ c)).getLsbD i = (0#64).getLsbD i :=
      congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
    revert h0
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases (c <<< 1).getLsbD i <;> cases c.getLsbD i <;> decide
  have hstep : ∀ i, i < 64 →
      c.getLsbD i =
        (((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^ (c <<< 1).getLsbD i) :=
    fun i hi => bool_eq_of_xor_false (hbit i hi)
  let bin : Nat → Bool := fun k => if k = 0 then false else c.getLsbD (k - 1)
  have hinv : ∀ k, k ≤ 64 →
      x.toNat % 2 ^ k + 2 ^ k * (bin k).toNat = y.toNat % 2 ^ k + d.toNat % 2 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [bin, Nat.mod_one]
    | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hsh : (c <<< 1).getLsbD k = bin k := by
          cases k with
          | zero => simp [bin]
          | succ m =>
              simp only [bin, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                BitVec.getLsbD_shiftLeft, show m + 1 < 64 by omega, decide_true, Bool.true_and,
                show ¬ (m + 1 < 1) by omega, decide_false, Bool.not_false]
        have hbin1 : bin (k + 1) =
            (((x.getLsbD k ^^ y.getLsbD k) && (y.getLsbD k ^^ bin k)) ^^ bin k) := by
          simp only [bin, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [hstep k (by omega), hsh]
        have hdbit : d.getLsbD k = (x.getLsbD k ^^ y.getLsbD k ^^ bin k) := by
          simp only [d, BitVec.getLsbD_xor, hsh]
        rw [bitvec_toNat_mod_succ x (by omega), bitvec_toNat_mod_succ y (by omega),
          bitvec_toNat_mod_succ d (by omega), hbin1, hdbit]
        have hscale := congrArg (2 ^ k * ·) (full_sub_bit (x.getLsbD k) (y.getLsbD k) (bin k))
        simp only [Nat.mul_add, ← Nat.mul_assoc] at hscale
        rw [Nat.pow_succ]
        omega
  have h64 := hinv 64 (Nat.le_refl 64)
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt d.isLt] at h64
  simp only [bin, show (64 : Nat) ≠ 0 by decide, ↓reduceIte] at h64
  have hdlt := d.isLt
  have hxlt := x.isLt
  have hylt := y.isLt
  cases hc : c.getLsbD 63
  · rw [hc] at h64; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at h64
    by_cases hlt : x.toNat < y.toNat
    · omega
    · simp [hlt]
  · rw [hc] at h64; simp only [Bool.toNat_true, Nat.mul_one] at h64
    by_cases hlt : x.toNat < y.toNat
    · simp [hlt]
    · omega

theorem borrow64_complete (x y : Word64) : Borrow64Eq x y (borrowWord x y) := by
  unfold Borrow64Eq WordAndRowSat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  have hcur : (borrowWord x y).getLsbD i = borrowBit x y (i + 1) :=
    getLsbD_bitVec64OfFn _ hi
  have hprev : ((borrowWord x y) <<< 1).getLsbD i = borrowBit x y i := by
    cases i with
    | zero => simp [borrowBit]
    | succ j =>
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
        exact getLsbD_bitVec64OfFn _ (by omega)
  rw [hcur, hprev]
  simp only [borrowBit]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases borrowBit x y i <;> rfl

private theorem srl63_eq_bit63 (c : Word64) :
    c >>> 63 = if c.getLsbD 63 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  cases i with
  | zero => cases hc : c.getLsbD 63 <;> simp
  | succ j =>
      have hdiv : 1 / 2 ^ (j + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right (by decide) (show 1 ≤ j + 1 by omega)))
      have hge : c.getLsbD (63 + (j + 1)) = false := getLsbD_ge_64 c (by omega)
      cases hc : c.getLsbD 63 <;>
        simp [hge, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]

theorem ltu64Gadget_sound {x y c res : Word64} (h : Ltu64Gadget x y c res) :
    res = if x.toNat < y.toNat then 1#64 else 0#64 := by
  rcases h with ⟨hb, heq⟩
  simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor] at heq
  have hRes := (bitvec_xor_eq_zero_iff res (c >>> 63)).mp heq
  rw [hRes, srl63_eq_bit63, borrow64_sound hb]
  by_cases hlt : x.toNat < y.toNat <;> simp [hlt]

theorem ltu64Gadget_complete (x y : Word64) :
    Ltu64Gadget x y (borrowWord x y) (if x.toNat < y.toNat then 1#64 else 0#64) := by
  refine ⟨borrow64_complete x y, ?_⟩
  simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor]
  rw [bitvec_xor_eq_zero_iff, srl63_eq_bit63, borrow64_sound (borrow64_complete x y)]
  by_cases hlt : x.toNat < y.toNat <;> simp [hlt]

theorem leq64Gadget_sound {x y c res : Word64} (h : Leq64Gadget x y c res) :
    res = if x.toNat ≤ y.toNat then 1#64 else 0#64 := by
  rcases h with ⟨hb, heq⟩
  simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor] at heq
  have hRes := (bitvec_xor_eq_zero_iff res (1#64 ^^^ (c >>> 63))).mp heq
  rw [hRes, srl63_eq_bit63, borrow64_sound hb]
  by_cases hlt : y.toNat < x.toNat
  · have hnot : ¬ (x.toNat ≤ y.toNat) := by omega
    simp [hlt, hnot]
  · have hle : x.toNat ≤ y.toNat := by omega
    simp [hlt, hle]

theorem leq64Gadget_complete (x y : Word64) :
    Leq64Gadget x y (borrowWord y x) (if x.toNat ≤ y.toNat then 1#64 else 0#64) := by
  refine ⟨borrow64_complete y x, ?_⟩
  simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor]
  rw [bitvec_xor_eq_zero_iff, srl63_eq_bit63, borrow64_sound (borrow64_complete y x)]
  by_cases hlt : y.toNat < x.toNat
  · have hnot : ¬ (x.toNat ≤ y.toNat) := by omega
    simp [hlt, hnot]
  · have hle : x.toNat ≤ y.toNat := by omega
    simp [hlt, hle]

theorem eq64Gadget_sound {x y c res : Word64} (h : Eq64Gadget x y c res) :
    res = if x = y then 1#64 else 0#64 := by
  rcases h with ⟨hb, heq⟩
  simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor] at heq
  have hRes := (bitvec_xor_eq_zero_iff res (1#64 ^^^ (c >>> 63))).mp heq
  rw [hRes, srl63_eq_bit63, borrow64_sound hb]
  have hiff : (0 < (x ^^^ y).toNat) ↔ x ≠ y := by
    constructor
    · intro hpos heq; subst heq; simp at hpos
    · intro hne
      by_cases hz : (x ^^^ y).toNat = 0
      · exact absurd ((bitvec_xor_eq_zero_iff x y).mp (BitVec.eq_of_toNat_eq hz)) hne
      · omega
  by_cases hxy : x = y
  · subst hxy
    simp [BitVec.xor_self]
  · have hpos : (0#64).toNat < (x ^^^ y).toNat := hiff.mpr hxy
    simp only [hxy, hpos, ↓reduceIte]; rfl

theorem eq64Gadget_complete (x y : Word64) :
    Eq64Gadget x y (borrowWord 0#64 (x ^^^ y)) (if x = y then 1#64 else 0#64) := by
  refine ⟨borrow64_complete 0#64 (x ^^^ y), ?_⟩
  simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor]
  rw [bitvec_xor_eq_zero_iff, srl63_eq_bit63, borrow64_sound (borrow64_complete 0#64 (x ^^^ y))]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : (0#64).toNat < (x ^^^ y).toNat := by
      by_cases hz : (x ^^^ y).toNat = 0
      · exact absurd ((bitvec_xor_eq_zero_iff x y).mp (BitVec.eq_of_toNat_eq hz)) hxy
      · change 0 < (x ^^^ y).toNat; omega
    simp only [hxy, hpos, ↓reduceIte]; rfl

/-- Strict lexicographic 64-bit rank comparison `(s1, r1) < (s2, r2)` verified via characteristic-2
    `Ltu64Gadget` + `Eq64Gadget` + 1 `WordAndRow` conjunction! -/
def LexLt64Gadget (s1 r1 s2 r2 cS cEq cR ltS eqS ltR res : Word64) : Prop :=
  Ltu64Gadget s1 s2 cS ltS ∧
  Eq64Gadget s1 s2 cEq eqS ∧
  Ltu64Gadget r1 r2 cR ltR ∧
  WordAndRowSat (1#64 ^^^ ltS) (eqS &&& ltR) (res ^^^ ltS)

theorem lexLt64Gadget_sound {s1 r1 s2 r2 cS cEq cR ltS eqS ltR res : Word64}
    (h : LexLt64Gadget s1 r1 s2 r2 cS cEq cR ltS eqS ltR res) :
    res = 1#64 ↔ (s1.toNat < s2.toNat ∨ (s1 = s2 ∧ r1.toNat < r2.toNat)) := by
  rcases h with ⟨hS, hEq, hR, hComb⟩
  have h1 := ltu64Gadget_sound hS
  have h2 := eq64Gadget_sound hEq
  have h3 := ltu64Gadget_sound hR
  simp only [WordAndRowSat] at hComb
  have hComb' := (bitvec_xor_eq_zero_iff _ _).mp hComb
  rw [h1, h2, h3] at hComb'
  by_cases hs : s1.toNat < s2.toNat
  · have hne : s1 ≠ s2 := fun h => by subst h; omega
    simp only [hs, ↓reduceIte, hne, BitVec.xor_self, BitVec.zero_and] at hComb'
    have hRes : res = 1#64 := ((bitvec_xor_eq_zero_iff res 1#64).mp hComb'.symm)
    simp [hRes, hs]
  · by_cases heq : s1 = s2
    · by_cases hr : r1.toNat < r2.toNat
      · simp only [↓reduceIte, heq, hr] at hComb'
        have hRes : res = 1#64 := by
          have : res ^^^ 0#64 = 1#64 := by simpa using hComb'.symm
          simpa using this
        simp [hRes, heq, hr]
      · simp only [↓reduceIte, heq, hr] at hComb'
        have hRes : res = 0#64 := by
          have : res ^^^ 0#64 = 0#64 := by simpa using hComb'.symm
          simpa using this
        simp [hRes, heq, hr]
    · simp only [hs, ↓reduceIte, heq] at hComb'
      have hRes : res = 0#64 := by
        have : res ^^^ 0#64 = 0#64 := by simpa using hComb'.symm
        simpa using this
      simp [hRes, hs, heq]

theorem lexLt64Gadget_complete (s1 r1 s2 r2 : Word64)
    (hLex : s1.toNat < s2.toNat ∨ (s1 = s2 ∧ r1.toNat < r2.toNat)) :
    ∃ cS cEq cR ltS eqS ltR, LexLt64Gadget s1 r1 s2 r2 cS cEq cR ltS eqS ltR 1#64 := by
  refine ⟨borrowWord s1 s2, borrowWord 0#64 (s1 ^^^ s2), borrowWord r1 r2,
    if s1.toNat < s2.toNat then 1#64 else 0#64,
    if s1 = s2 then 1#64 else 0#64,
    if r1.toNat < r2.toNat then 1#64 else 0#64,
    ltu64Gadget_complete s1 s2, eq64Gadget_complete s1 s2, ltu64Gadget_complete r1 r2, ?_⟩
  unfold WordAndRowSat
  rcases hLex with hlt | ⟨rfl, hr⟩
  · simp [hlt]
  · simp [hr]

/-! ## 3. Rule-Summary `SelfShout` Arena & $O(|R|)$ Characteristic-2 GL `ZkSlab` Verification -/

private theorem uint32_eq_of_toNat_eq {a b : AtomId} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq h

private theorem atom_bit_ge32 (c : AtomId) (i : Nat) (hi : 32 ≤ i) :
    (BitVec.ofNat 64 c.toNat).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : c.toNat / 2 ^ i = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le c.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hi))
  simp [hdiv]

private theorem shift32_bit (i : Nat) (hi : i < 64) :
    (1#64 <<< 32).getLsbD i = decide (i = 32) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h32 : i < 32
  · simp [hi, h32, show i ≠ 32 by omega]
  · by_cases heq : i = 32
    · subst heq; decide
    · have hdiv : 1 / 2 ^ (i - 32) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, h32, heq, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem shift33_bit (i : Nat) (hi : i < 64) :
    (1#64 <<< 33).getLsbD i = decide (i = 33) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h33 : i < 33
  · simp [hi, h33, show i ≠ 33 by omega]
  · by_cases heq : i = 33
    · subst heq; decide
    · have hdiv : 1 / 2 ^ (i - 33) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, h33, heq, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]

/-- Pack a rule summary word for the 2-valued GL `SelfShout` arena:
    bits `0..31` = `concl`, bit `32` = `validSupport`. -/
def packGlRuleSummary (concl : AtomId) (validSupport : Bool) : Word64 :=
  BitVec.ofNat 64 concl.toNat ||| (if validSupport then (1#64 <<< 32) else 0#64)

theorem packGlRuleSummary_bit32_eq_true {c1 c2 : AtomId} {v : Bool}
    (h : packGlRuleSummary c1 v = packGlRuleSummary c2 true) :
    c1 = c2 ∧ v = true := by
  have hb32 := congrArg (fun w => w.getLsbD 32) h
  have hv : v = true := by
    cases v
    · simp only [packGlRuleSummary, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
        BitVec.getLsbD_or, atom_bit_ge32 c1 32 (Nat.le_refl 32), shift32_bit 32 (by decide),
        decide_true, Bool.or_true] at hb32
    · rfl
  subst hv
  have hEqNat : c1.toNat = c2.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 32
    · have hbi := congrArg (fun w => w.getLsbD i) h
      simp only [packGlRuleSummary, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
        show i < 64 by omega, decide_true, Bool.true_and, shift32_bit i (show i < 64 by omega),
        show i ≠ 32 by omega, decide_false, Bool.or_false] at hbi
      exact hbi
    · have h1 : c1.toNat.testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : c1.toNat / 2 ^ i = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le c1.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hdiv]
      have h2 : c2.toNat.testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : c2.toNat / 2 ^ i = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le c2.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hdiv]
      rw [h1, h2]
  exact ⟨uint32_eq_of_toNat_eq hEqNat, rfl⟩

theorem packGlRuleSummary_ne_zero (c : AtomId) : packGlRuleSummary c true ≠ 0#64 := by
  intro h
  have hb32 := congrArg (fun w => w.getLsbD 32) h
  simp [packGlRuleSummary] at hb32

/-- Untrusted characteristic-2 `ZkSlab` certificate for 2-valued Gelfond–Lifschitz equilibrium. -/
structure GlZkCert where
  /-- Untrusted `Word64` rank witness per atom. -/
  rankT : AtomId → Word64
  /-- Untrusted supporting rule index queried via `SelfShout`. -/
  support : AtomId → Nat
  /-- Per-(rule, positive-literal) 64-bit borrow witness word for `Ltu64Gadget`. -/
  borrowWit : Nat → Nat → Word64
  /-- Per-rule `validSupport` bit computed in the $O(|R|)$ rule pass. -/
  validSupportFlag : Nat → Bool
  /-- Committed write-once `SelfShout` rule-summary arena (`0`-padded past `P.rules.length`). -/
  ruleArena : List Word64

/-- **$O(|R|)$ Characteristic-2 `ZkSlab` GL Equilibrium Verification Relation (`GlZkValid`)**:
    1. Program well-formed & `M` vanishes outside `< P.numAtoms`;
    2. Rule closure (`WordAndRow`): every firing rule has `M r.concl = true`;
    3. `SelfShout` rule-summary arena consistency (`O(|R|)`): each rule `i < P.rules.length`
       commits `packGlRuleSummary r.concl (validSupportFlag i)`, where `validSupportFlag i = true`
       enforces all `neg` literals `false` AND every `pos` literal `true` with a 2-`WordAndRow`
       `Ltu64Gadget` witnessing `rankT(pos) < rankT(concl)` (padded tail slots are `0#64`);
    4. `SelfShout` atom support queries (`O(N)`): every `M a = true` looks up `ruleArena[support a]`
       and matches `packGlRuleSummary a true`. -/
def GlZkValid (P : NormalProgram) (M : AtomSet) (cert : GlZkCert) : Prop :=
  P.wf = true ∧
  (∀ a, P.numAtoms ≤ a.toNat → M a = false) ∧
  (∀ r ∈ P.rules,
    WordAndRowSat (if fires M M r then 1#64 else 0#64)
      (1#64 ^^^ (if M r.concl then 1#64 else 0#64)) 0#64) ∧
  P.rules.length ≤ cert.ruleArena.length ∧
  (∀ (i : Nat) (hi : i < P.rules.length),
    let r := P.rules[i]'hi
    cert.ruleArena[i]? = some (packGlRuleSummary r.concl (cert.validSupportFlag i)) ∧
    (cert.validSupportFlag i = true →
      (∀ d ∈ r.neg, M d = false) ∧
      (∀ (j : Nat) (hj : j < r.pos.length),
        let b := r.pos[j]'hj
        M b = true ∧ Ltu64Gadget (cert.rankT b) (cert.rankT r.concl) (cert.borrowWit i j) 1#64))) ∧
  (∀ i, P.rules.length ≤ i → i < cert.ruleArena.length → cert.ruleArena[i]? = some 0#64) ∧
  (∀ a, M a = true → cert.ruleArena[cert.support a]? = some (packGlRuleSummary a true))

private theorem gl_closure_from_row {P : NormalProgram} {M : AtomSet}
    (hCl : ∀ r ∈ P.rules,
      WordAndRowSat (if fires M M r then 1#64 else 0#64)
        (1#64 ^^^ (if M r.concl then 1#64 else 0#64)) 0#64) :
    SubSet (T P M M) M := by
  intro a ha
  rcases T_iff.mp ha with ⟨r, hr, rfl, hp, hn⟩
  have hFire : fires M M r = true := fires_iff.mpr ⟨hp, hn⟩
  have hRow := hCl r hr
  simp only [hFire, ↓reduceIte, WordAndRowSat, BitVec.xor_zero] at hRow
  cases hM : M r.concl
  · simp [hM] at hRow
  · rfl

/-- **Master GL Soundness Theorem (`rankedReasonsZk_gl_sound`)**:
    Any model `M` accepted by the $O(|R|)$ characteristic-2 `ZkSlab` certificate (`WordAndRow`
    `Ltu64Gadget` + `SelfShout` rule-summary arena) is a genuine 2-valued Gelfond–Lifschitz
    stable equilibrium (`IsGlEquilibrium P M`)! -/
theorem rankedReasonsZk_gl_sound {P : NormalProgram} {M : AtomSet} {cert : GlZkCert}
    (h : GlZkValid P M cert) : IsGlEquilibrium P M := by
  rcases h with ⟨hWf, _, hCl, hArenaLen, hRules, hPad, hQueries⟩
  have hLeast : SubSet (gamma P M) M := gamma_least P M M (gl_closure_from_row hCl)
  have hGrounded : ∀ (n : Nat) (a : AtomId), (cert.rankT a).toNat = n → M a = true →
      gamma P M a = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro a hRank hMa
        have hQ := hQueries a hMa
        let idx := cert.support a
        have hIdxLtArena : idx < cert.ruleArena.length :=
          Decidable.byContradiction fun hge => by
            rw [List.getElem?_eq_none (by omega)] at hQ; cases hQ
        have hIdxLtRules : idx < P.rules.length := by
          by_cases hlt : idx < P.rules.length
          · exact hlt
          · have hZ := hPad idx (by omega) hIdxLtArena
            rw [hZ, Option.some.injEq] at hQ
            exact False.elim (packGlRuleSummary_ne_zero a hQ.symm)
        obtain ⟨hArenaI, hValidI⟩ := hRules idx hIdxLtRules
        rw [hArenaI, Option.some.injEq] at hQ
        obtain ⟨hHeadEq, hFlagTrue⟩ := packGlRuleSummary_bit32_eq_true hQ
        obtain ⟨hNeg, hPos⟩ := hValidI hFlagTrue
        rw [← gamma_fix hWf M a]
        apply T_iff.mpr
        refine ⟨P.rules[idx]'hIdxLtRules, List.getElem_mem hIdxLtRules, hHeadEq, ?_, hNeg⟩
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨hMb, hLtu⟩ := hPos j hj
        have hLtuEq := ltu64Gadget_sound hLtu
        have hLt : (cert.rankT ((P.rules[idx]'hIdxLtRules).pos[j]'hj)).toNat < (cert.rankT a).toNat := by
          rw [← hHeadEq]
          by_cases hlt : (cert.rankT ((P.rules[idx]'hIdxLtRules).pos[j]'hj)).toNat <
              (cert.rankT (P.rules[idx]'hIdxLtRules).concl).toNat
          · exact hlt
          · simp [hlt] at hLtuEq
        exact ih _ (by omega) _ rfl hMb
  intro a
  cases hMa : M a with
  | true => exact (hGrounded (cert.rankT a).toNat a rfl hMa).symm
  | false =>
      cases hGa : gamma P M a with
      | false => rfl
      | true =>
          have hT := hLeast a hGa
          rw [hMa] at hT; cases hT

/-! ### Least-stage witness helper for constructive completeness -/

private theorem least_nat {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  have aux : ∀ n, p n → ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases hsm : ∃ k, k < n ∧ p k
        · obtain ⟨k, hk, hpk⟩ := hsm; exact ih k hk hpk
        · exact ⟨n, hn, fun k hk =>
            if hle : n ≤ k then hle else False.elim (hsm ⟨k, by omega, hk⟩)⟩
  exact aux n hn

private noncomputable def firstNat (p : Nat → Prop) : Nat :=
  open Classical in
  if h : ∃ n, p n then Classical.choose (least_nat h) else 0

private theorem firstNat_spec {p : Nat → Prop} (h : ∃ n, p n) : p (firstNat p) := by
  classical
  simpa [firstNat, h] using (Classical.choose_spec (least_nat h)).1

private theorem firstNat_le {p : Nat → Prop} {n : Nat} (h : p n) : firstNat p ≤ n := by
  classical
  simpa [firstNat, show ∃ n, p n from ⟨n, h⟩] using
    (Classical.choose_spec (least_nat (show ∃ n, p n from ⟨n, h⟩))).2 n h

private theorem firstNat_lt_64 {p : Nat → Prop} {B : Nat} (hB : B < 2 ^ 64) {n : Nat}
    (hn : n ≤ B) (hp : p n) : firstNat p < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (firstNat_le hp) hn) hB

private theorem getElem?_map_range {α : Type} (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some]

/-- **Master GL Completeness Theorem (`rankedReasonsZk_gl_complete`)**:
    For every well-formed normal logic program `P` (`P.numAtoms < 2^32`) and every Gelfond–Lifschitz
    stable equilibrium `M` (`IsGlEquilibrium P M`), there exists a characteristic-2 `ZkSlab`
    certificate `cert : GlZkCert` (`Word64` ranks `< 2^32 + 1 < 2^64`, exact `borrowWord` witnesses,
    and `SelfShout` rule-summary arena) satisfying `GlZkValid P M cert`! -/
theorem rankedReasonsZk_gl_complete {P : NormalProgram} {M : AtomSet}
    (hWf : P.wf = true) (hEq : IsGlEquilibrium P M) :
    ∃ cert : GlZkCert, GlZkValid P M cert := by
  classical
  have hNumLt32 : P.numAtoms < 2 ^ 32 := wf_numAtoms_lt hWf
  have hBoundLt64 : P.numAtoms + 1 < 2 ^ 64 := by omega
  let rankNat : AtomId → Nat := fun a => firstNat (fun n => stage P M n a = true)
  let rankW : AtomId → Word64 := fun a => BitVec.ofNat 64 (rankNat a)
  have hRankToNat : ∀ a, M a = true → (rankW a).toNat = rankNat a := by
    intro a hMa
    have hGa : stage P M (P.numAtoms + 1) a = true := by
      change gamma P M a = true; rw [← hEq a]; exact hMa
    have hLt : rankNat a < 2 ^ 64 := firstNat_lt_64 hBoundLt64 (Nat.le_refl _) hGa
    simp [rankW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  let validRule : Nat → Bool := fun i =>
    match P.rules[i]? with
    | none => false
    | some r =>
        r.neg.all (fun d => !M d) &&
        r.pos.all (fun b => M b && decide ((rankW b).toNat < (rankW r.concl).toNat))
  let arena : List Word64 :=
    (List.range P.rules.length).map fun i =>
      match P.rules[i]? with
      | none => 0#64
      | some r => packGlRuleSummary r.concl (validRule i)
  have hSupportEx : ∀ a : AtomId, M a = true →
      ∃ idx < P.rules.length,
        (P.rules[idx]?).map NormalRule.concl = some a ∧ validRule idx = true := by
    intro a hMa
    have hGa : stage P M (P.numAtoms + 1) a = true := by
      change gamma P M a = true; rw [← hEq a]; exact hMa
    have hFirst : stage P M (rankNat a) a = true :=
      firstNat_spec (p := fun n => stage P M n a = true) ⟨P.numAtoms + 1, hGa⟩
    cases hrn : rankNat a with
    | zero => rw [hrn] at hFirst; cases hFirst
    | succ k =>
        rw [hrn] at hFirst
        rcases T_iff.mp hFirst with ⟨r, hr, hConcl, hPos, hNeg⟩
        obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hr
        refine ⟨idx, hIdx, by simp [List.getElem?_eq_getElem hIdx, hConcl], ?_⟩
        simp only [validRule, List.getElem?_eq_getElem hIdx, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨hNeg, fun b hb => ?_⟩
        have hStB : stage P M k b = true := hPos b hb
        have hMb : M b = true := by
          rw [hEq b]; exact stage_sub_gamma hWf M k b hStB
        have hLe : rankNat b ≤ k := firstNat_le hStB
        refine ⟨hMb, ?_⟩
        rw [hRankToNat b hMb, hConcl, hRankToNat a hMa, hrn]
        omega
  let suppFn : AtomId → Nat := fun a =>
    if h : M a = true then Classical.choose (hSupportEx a h) else 0
  let borrowFn : Nat → Nat → Word64 := fun i j =>
    match P.rules[i]? with
    | none => 0#64
    | some r =>
        match r.pos[j]? with
        | none => 0#64
        | some b => borrowWord (rankW b) (rankW r.concl)
  refine ⟨⟨rankW, suppFn, borrowFn, validRule, arena⟩, hWf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hGe
    cases hMa : M a with
    | false => rfl
    | true =>
        have hGa : gamma P M a = true := by rw [← hEq a]; exact hMa
        have hLt := gamma_bounded hWf M hGa
        omega
  · intro r hr
    unfold WordAndRowSat
    by_cases hf : fires M M r = true
    · obtain ⟨hp, hn⟩ := fires_iff.mp hf
      have hT : T P M M r.concl = true := T_iff.mpr ⟨r, hr, rfl, hp, hn⟩
      have hG : gamma P M r.concl = true := by
        rw [← gamma_fix hWf M r.concl]
        exact T_mono P (fun _ h => h) (fun b hb => by rw [← hEq b]; exact hb) r.concl hT
      have hMc : M r.concl = true := by rw [hEq r.concl]; exact hG
      simp [hf, hMc]
    · simp [hf]
  · simp [arena]
  · intro i hi
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [show arena[i]? = some (match P.rules[i]? with | none => 0#64 | some r => packGlRuleSummary r.concl (validRule i))
        from getElem?_map_range P.rules.length _ hi]
      rw [List.getElem?_eq_getElem hi]
    · intro hVal
      simp only [validRule, List.getElem?_eq_getElem hi, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hVal
      refine ⟨hVal.1, fun j hj => ?_⟩
      obtain ⟨hMb, hLt⟩ := hVal.2 ((P.rules[i]'hi).pos[j]'hj) (List.getElem_mem hj)
      refine ⟨hMb, ?_⟩
      dsimp only
      have hBW : borrowFn i j = borrowWord (rankW ((P.rules[i]'hi).pos[j]'hj)) (rankW (P.rules[i]'hi).concl) := by
        simp [borrowFn, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      rw [hBW]
      simpa [hLt] using ltu64Gadget_complete (rankW ((P.rules[i]'hi).pos[j]'hj)) (rankW (P.rules[i]'hi).concl)
  · intro i hGe hLt
    simp [arena] at hLt
    omega
  · intro a hMa
    have hDef : suppFn a = Classical.choose (hSupportEx a hMa) := by simp [suppFn, hMa]
    have hSpec := Classical.choose_spec (hSupportEx a hMa)
    have hIdx : suppFn a < P.rules.length := by rw [hDef]; exact hSpec.1
    have hHead : (P.rules[suppFn a]'hIdx).concl = a := by
      have hMap : (P.rules[suppFn a]?).map NormalRule.concl = some a := by
        rw [hDef]; exact hSpec.2.1
      simp only [List.getElem?_eq_getElem hIdx, Option.map_some, Option.some.injEq] at hMap
      exact hMap
    have hVal : validRule (suppFn a) = true := by rw [hDef]; exact hSpec.2.2
    dsimp only
    rw [show arena[suppFn a]? = some (match P.rules[suppFn a]? with | none => 0#64 | some r => packGlRuleSummary r.concl (validRule (suppFn a)))
      from getElem?_map_range P.rules.length _ hIdx]
    rw [List.getElem?_eq_getElem hIdx]; dsimp only
    rw [hHead, hVal]

/-! ## 4. 3-Valued Van Gelder Well-Founded Fixpoints (`WfsZkCert` / `WfsZkValid`) on `ZkSlab` -/

/-- Pack BOTH support flags into one 64-bit `SelfShout` rule-summary arena word:
    bits `0..31` = `concl`, bit `32` = `validSupportT`, bit `33` = `validSupportU`. -/
def packWfsRuleSummary (concl : AtomId) (validT validU : Bool) : Word64 :=
  BitVec.ofNat 64 concl.toNat |||
    (if validT then (1#64 <<< 32) else 0#64) |||
    (if validU then (1#64 <<< 33) else 0#64)

private theorem low32_of_packWfs (c : AtomId) (vt vu : Bool) :
    (packWfsRuleSummary c vt vu &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 c.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packWfsRuleSummary, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have hMask : (0xFFFFFFFF : Nat).testBit i = true := by
      have : 0xFFFFFFFF = 2 ^ 32 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
    cases vt <;> cases vu <;>
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, shift32_bit i hi, shift33_bit i hi,
        show i ≠ 32 by omega, show i ≠ 33 by omega, decide_false, Bool.or_false, hMask, Bool.and_true]
  · have hMask : (0xFFFFFFFF : Nat).testBit i = false := by
      have : 0xFFFFFFFF = 2 ^ 32 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
    have hC : c.toNat.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : c.toNat / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le c.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hdiv]
    simp [hMask, hC]

private theorem packWfs_matchT {c1 c2 : AtomId} {vt vu : Bool}
    (h : (packWfsRuleSummary c1 vt vu &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 c2.toNat ||| (1#64 <<< 32))) :
    c1 = c2 ∧ vt = true := by
  have hb32 := congrArg (fun w => w.getLsbD 32) h
  have hvt : vt = true := by
    cases vt
    · cases vu <;>
        (simp only [packWfsRuleSummary, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_or, atom_bit_ge32 c1 32 (Nat.le_refl 32),
          shift32_bit 32 (by decide), shift33_bit 32 (by decide)] at hb32;
         simp at hb32)
    · rfl
  have hLow : (packWfsRuleSummary c1 vt vu &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 c2.toNat := by
    have hAnd := congrArg (fun w => w &&& 0xFFFFFFFF#64) h
    have hL : (packWfsRuleSummary c1 vt vu &&& 0x1_FFFFFFFF#64) &&& 0xFFFFFFFF#64 =
        packWfsRuleSummary c1 vt vu &&& 0xFFFFFFFF#64 := by
      rw [BitVec.and_assoc]; rfl
    have hR : (BitVec.ofNat 64 c2.toNat ||| (1#64 <<< 32)) &&& 0xFFFFFFFF#64 =
        BitVec.ofNat 64 c2.toNat := by
      simpa [packWfsRuleSummary] using low32_of_packWfs c2 true false
    rw [hL, hR] at hAnd; exact hAnd
  rw [low32_of_packWfs] at hLow
  have hNat : c1.toNat = c2.toNat := by
    have ht := congrArg BitVec.toNat hLow
    simp only [BitVec.toNat_ofNat] at ht
    have h1 : c1.toNat < 2 ^ 64 := Nat.lt_trans c1.toBitVec.isLt (by decide)
    have h2 : c2.toNat < 2 ^ 64 := Nat.lt_trans c2.toBitVec.isLt (by decide)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
    exact ht
  exact ⟨uint32_eq_of_toNat_eq hNat, hvt⟩

private theorem packWfs_matchU {c1 c2 : AtomId} {vt vu : Bool}
    (h : (packWfsRuleSummary c1 vt vu &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 c2.toNat ||| (1#64 <<< 33))) :
    c1 = c2 ∧ vu = true := by
  have hb33 := congrArg (fun w => w.getLsbD 33) h
  have hvu : vu = true := by
    cases vu
    · cases vt <;>
        (simp only [packWfsRuleSummary, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_or, atom_bit_ge32 c1 33 (by decide),
          shift32_bit 33 (by decide), shift33_bit 33 (by decide)] at hb33;
         simp at hb33)
    · rfl
  have hLow : (packWfsRuleSummary c1 vt vu &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 c2.toNat := by
    have hAnd := congrArg (fun w => w &&& 0xFFFFFFFF#64) h
    have hL : (packWfsRuleSummary c1 vt vu &&& 0x2_FFFFFFFF#64) &&& 0xFFFFFFFF#64 =
        packWfsRuleSummary c1 vt vu &&& 0xFFFFFFFF#64 := by
      rw [BitVec.and_assoc]; rfl
    have hR : (BitVec.ofNat 64 c2.toNat ||| (1#64 <<< 33)) &&& 0xFFFFFFFF#64 =
        BitVec.ofNat 64 c2.toNat := by
      simpa [packWfsRuleSummary] using low32_of_packWfs c2 false true
    rw [hL, hR] at hAnd; exact hAnd
  rw [low32_of_packWfs] at hLow
  have hNat : c1.toNat = c2.toNat := by
    have ht := congrArg BitVec.toNat hLow
    simp only [BitVec.toNat_ofNat] at ht
    have h1 : c1.toNat < 2 ^ 64 := Nat.lt_trans c1.toBitVec.isLt (by decide)
    have h2 : c2.toNat < 2 ^ 64 := Nat.lt_trans c2.toBitVec.isLt (by decide)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
    exact ht
  exact ⟨uint32_eq_of_toNat_eq hNat, hvu⟩

private theorem packWfs_maskT_eq (a : AtomId) (vu : Bool) :
    (packWfsRuleSummary a true vu &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 a.toNat ||| (1#64 <<< 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases vu <;>
  · simp only [packWfsRuleSummary, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
      BitVec.getLsbD_and, BitVec.getLsbD_or, shift32_bit k hk, shift33_bit k hk]
    by_cases h32 : k < 32
    · have hM : (0x1_FFFFFFFF#64).getLsbD k = true := by
        rw [BitVec.getLsbD_ofNat]; simp only [hk, decide_true, Bool.true_and]
        have : 0x1_FFFFFFFF = 2 ^ 33 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; simp [show k < 33 by omega]
      simp [hM, show k ≠ 32 by omega, show k ≠ 33 by omega]
    · by_cases hk32 : k = 32
      · subst hk32
        simp
      · have hM : (0x1_FFFFFFFF#64).getLsbD k = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [hk, decide_true, Bool.true_and]
          have : 0x1_FFFFFFFF = 2 ^ 33 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; simp [show ¬ k < 33 by omega]
        simp [hM, atom_bit_ge32 a k (by omega), hk32]

private theorem packWfs_maskU_eq (a : AtomId) (vt : Bool) :
    (packWfsRuleSummary a vt true &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 a.toNat ||| (1#64 <<< 33)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases vt <;>
  · simp only [packWfsRuleSummary, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
      BitVec.getLsbD_and, BitVec.getLsbD_or, shift32_bit k hk, shift33_bit k hk]
    by_cases h32 : k < 32
    · have hM : (0x2_FFFFFFFF#64).getLsbD k = true := by
        rw [BitVec.getLsbD_ofNat]; simp only [hk, decide_true, Bool.true_and]
        have hEq : (0x2_FFFFFFFF : Nat) = (2 ^ 32 - 1) + 2 ^ k * (2 * 2 ^ (32 - k)) := by
          have h1 : 2 ^ k * (2 * 2 ^ (32 - k)) = 2 ^ 33 := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, ← Nat.pow_add,
              show k + (32 - k) = 32 by omega, ← Nat.pow_succ']
          rw [h1]
        rw [Nat.testBit_eq_decide_div_mod_eq, hEq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
        simp [h32]
      simp [hM, show k ≠ 32 by omega, show k ≠ 33 by omega]
    · by_cases hk32 : k = 32
      · subst hk32
        have hM : (0x2_FFFFFFFF#64).getLsbD 32 = false := by decide
        rw [hM, atom_bit_ge32 a 32 (Nat.le_refl 32)]
        simp
      · by_cases hk33 : k = 33
        · subst hk33
          simp
        · have hM : (0x2_FFFFFFFF#64).getLsbD k = false := by
            rw [BitVec.getLsbD_ofNat]; simp only [hk, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
            have hlt : (0x2_FFFFFFFF : Nat) < 2 ^ 34 := by decide
            have hdiv : (0x2_FFFFFFFF : Nat) / 2 ^ k = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hdiv]
          simp [hM, atom_bit_ge32 a k (by omega), hk33]

/-- Untrusted characteristic-2 `ZkSlab` certificate for 3-valued Van Gelder well-founded fixpoints
    using `Word64` rank witnesses `(stage, rankT, rankU)` and a `SelfShout` rule-summary arena. -/
structure WfsZkCert where
  stage : AtomId → Word64
  rankT : AtomId → Word64
  rankU : AtomId → Word64
  supportT : AtomId → Nat
  supportU : AtomId → Nat
  validSupportTFlag : Nat → Bool
  validSupportUFlag : Nat → Bool
  /-- Per-(rule, pos-idx) borrow witnesses for `LexLt64Gadget` (`cS`, `cEq`, `cR`, `ltS`, `eqS`, `ltR`). -/
  lexPosWit : Nat → Nat → Word64 × Word64 × Word64 × Word64 × Word64 × Word64
  /-- Per-(rule, neg-idx) borrow witness for `Ltu64Gadget (stage d) (stage head)`. -/
  negStageWit : Nat → Nat → Word64
  /-- Per-(rule, pos-idx) borrow witness for `Ltu64Gadget (rankU b) (rankU head)`. -/
  rankUPosWit : Nat → Nat → Word64
  /-- Universal blocker borrow witness per rule when `u head = false`. -/
  blockerIsNeg : Nat → Bool
  blockerLitIdx : Nat → Nat
  blockerLeqWit : Nat → Word64
  /-- Committed write-once `SelfShout` rule-summary arena (`0`-padded past `P.rules.length`). -/
  ruleArena : List Word64

/-- **$O(|R|)$ Characteristic-2 `ZkSlab` 3-Valued Well-Founded Verification Relation (`WfsZkValid`)**. -/
def WfsZkValid (P : NormalProgram) (t u : AtomSet) (cert : WfsZkCert) : Prop :=
  P.wf = true ∧
  (∀ a, P.numAtoms ≤ a.toNat → t a = false ∧ u a = false) ∧
  (∀ a, WordAndRowSat (if t a then 1#64 else 0#64) (1#64 ^^^ (if u a then 1#64 else 0#64)) 0#64) ∧
  (∀ r ∈ P.rules,
    WordAndRowSat (if fires u t r then 1#64 else 0#64)
      (1#64 ^^^ (if t r.concl then 1#64 else 0#64)) 0#64) ∧
  P.rules.length ≤ cert.ruleArena.length ∧
  (∀ (i : Nat) (hi : i < P.rules.length),
    let r := P.rules[i]'hi
    cert.ruleArena[i]? = some (packWfsRuleSummary r.concl (cert.validSupportTFlag i) (cert.validSupportUFlag i)) ∧
    (cert.validSupportTFlag i = true →
      (∀ (j : Nat) (hj : j < r.pos.length),
        let b := r.pos[j]'hj
        let (cS, cEq, cR, ltS, eqS, ltR) := cert.lexPosWit i j
        t b = true ∧ LexLt64Gadget (cert.stage b) (cert.rankT b) (cert.stage r.concl) (cert.rankT r.concl)
          cS cEq cR ltS eqS ltR 1#64) ∧
      (∀ (j : Nat) (hj : j < r.neg.length),
        let d := r.neg[j]'hj
        u d = false ∧ Ltu64Gadget (cert.stage d) (cert.stage r.concl) (cert.negStageWit i j) 1#64)) ∧
    (cert.validSupportUFlag i = true →
      (∀ d ∈ r.neg, t d = false) ∧
      (∀ (j : Nat) (hj : j < r.pos.length),
        let b := r.pos[j]'hj
        u b = true ∧ Ltu64Gadget (cert.rankU b) (cert.rankU r.concl) (cert.rankUPosWit i j) 1#64)) ∧
    (u r.concl = false →
      if cert.blockerIsNeg i then
        ∃ (hj : cert.blockerLitIdx i < r.neg.length),
          let d := r.neg[cert.blockerLitIdx i]'hj
          t d = true ∧ Leq64Gadget (cert.stage d) (cert.stage r.concl) (cert.blockerLeqWit i) 1#64
      else
        ∃ (hj : cert.blockerLitIdx i < r.pos.length),
          let b := r.pos[cert.blockerLitIdx i]'hj
          u b = false ∧ Leq64Gadget (cert.stage b) (cert.stage r.concl) (cert.blockerLeqWit i) 1#64)) ∧
  (∀ i, P.rules.length ≤ i → i < cert.ruleArena.length → cert.ruleArena[i]? = some 0#64) ∧
  (∀ a, t a = true →
    ∃ w, cert.ruleArena[cert.supportT a]? = some w ∧
      (w &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 a.toNat ||| (1#64 <<< 32))) ∧
  (∀ a, u a = true →
    ∃ w, cert.ruleArena[cert.supportU a]? = some w ∧
      (w &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 a.toNat ||| (1#64 <<< 33)))

/-- **3-Valued Well-Founded Soundness Theorem (`rankedReasonsZk_wfs_sound`)**:
    Any pair `(t, u)` certified by `WfsZkValid` equals the exact Van Gelder–Ross–Schlipf
    well-founded fixpoint `wfPair P`, hence every atom's `.supported | .undefined | .unsupported`
    classification is exact! -/
theorem rankedReasonsZk_wfs_sound {P : NormalProgram} {t u : AtomSet} {cert : WfsZkCert}
    (h : WfsZkValid P t u cert) :
    SameSet t (wfPair P).1 ∧
    SameSet u (wfPair P).2 ∧
    (∀ a, wfStatusOf t u a = wfStatusOf (wfPair P).1 (wfPair P).2 a) := by
  rcases h with ⟨hWf, _, hMono, hLowerCl, hArenaLen, hRules, hPad, hQT, hQU⟩
  have hSubTU : SubSet t u := by
    intro a hta
    have hRow := hMono a
    simp only [hta, ↓reduceIte, WordAndRowSat, BitVec.xor_zero] at hRow
    cases hua : u a
    · simp [hua] at hRow
    · rfl
  have hTCl : SubSet (T P u t) t := by
    intro a ha
    rcases T_iff.mp ha with ⟨r, hr, rfl, hp, hn⟩
    have hf : fires u t r = true := fires_iff.mpr ⟨hp, hn⟩
    have hRow := hLowerCl r hr
    simp only [hf, ↓reduceIte, WordAndRowSat, BitVec.xor_zero] at hRow
    cases htc : t r.concl
    · simp [htc] at hRow
    · rfl
  -- Step 1: Show `SameSet u (gamma P t)`.
  have hUClosed : SubSet (T P t u) u := by
    intro a ha
    rcases T_iff.mp ha with ⟨r, hr, rfl, hp, hn⟩
    cases huc : u r.concl with
    | true => rfl
    | false =>
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        have hBlk := (hRules i hi).2.2.2 huc
        split at hBlk
        · obtain ⟨hj, htd, _⟩ := hBlk
          have := hn _ (List.getElem_mem hj)
          rw [htd] at this; cases this
        · obtain ⟨hj, hub, _⟩ := hBlk
          have := hp _ (List.getElem_mem hj)
          rw [hub] at this; cases this
  have hULeast : SubSet (gamma P t) u := gamma_least P t u hUClosed
  have hUGrounded : ∀ n a, (cert.rankU a).toNat = n → u a = true → gamma P t a = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro a hRank hua
        obtain ⟨w, hAw, hMask⟩ := hQU a hua
        let idx := cert.supportU a
        have hIdxLtArena : idx < cert.ruleArena.length :=
          Decidable.byContradiction fun hge => by
            rw [List.getElem?_eq_none (by omega)] at hAw; cases hAw
        have hIdxLtRules : idx < P.rules.length := by
          by_cases hlt : idx < P.rules.length
          · exact hlt
          · have hZ := hPad idx (by omega) hIdxLtArena
            rw [hZ, Option.some.injEq] at hAw
            subst hAw
            have hb33 := congrArg (fun x => x.getLsbD 33) hMask
            simp at hb33
        obtain ⟨hArenaI, _, hValU, _⟩ := hRules idx hIdxLtRules
        rw [hArenaI, Option.some.injEq] at hAw
        subst hAw
        obtain ⟨hHead, hVU⟩ := packWfs_matchU hMask
        obtain ⟨hNeg, hPos⟩ := hValU hVU
        rw [← gamma_fix hWf t a]
        apply T_iff.mpr
        refine ⟨P.rules[idx]'hIdxLtRules, List.getElem_mem hIdxLtRules, hHead, ?_, hNeg⟩
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨hub, hLtu⟩ := hPos j hj
        have hLtuEq := ltu64Gadget_sound hLtu
        have hLt : (cert.rankU ((P.rules[idx]'hIdxLtRules).pos[j]'hj)).toNat < (cert.rankU a).toNat := by
          rw [← hHead]
          by_cases hlt : (cert.rankU ((P.rules[idx]'hIdxLtRules).pos[j]'hj)).toNat <
              (cert.rankU (P.rules[idx]'hIdxLtRules).concl).toNat
          · exact hlt
          · simp [hlt] at hLtuEq
        exact ih _ (by omega) _ rfl hub
  have hUeq : SameSet u (gamma P t) := by
    intro a
    cases hua : u a with
    | true => exact (hUGrounded (cert.rankU a).toNat a rfl hua).symm
    | false =>
        cases hga : gamma P t a with
        | false => rfl
        | true => have := hULeast a hga; rw [hua] at this; cases this
  -- Step 2: `(wfPair P).1 ⊆ t` via `rounds_least`.
  have hLeastT : SubSet (wfPair P).1 t := by
    apply rounds_least P t
    have hClosedG : SubSet (gamma P u) t := gamma_least P u t hTCl
    intro a ha
    have ha' : gamma P u a = true := by
      rw [gamma_congr P hUeq a]; exact ha
    exact hClosedG a ha'
  -- Step 3: Simultaneous strong induction on `stage` (and inner `rankT`) proving:
  --   `t a = true → (wfPair P).1 a = true` AND `u a = false → (wfPair P).2 a = false`.
  have hStages : ∀ k,
      (∀ a, t a = true → (cert.stage a).toNat ≤ k → (wfPair P).1 a = true) ∧
      (∀ a, u a = false → (cert.stage a).toNat ≤ k → (wfPair P).2 a = false) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        have hTruths : ∀ n a, (cert.rankT a).toNat = n → t a = true →
            (cert.stage a).toNat ≤ k → (wfPair P).1 a = true := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ihr =>
              intro a hRank hta hSk
              by_cases hLtK : (cert.stage a).toNat < k
              · exact (ih (cert.stage a).toNat hLtK).1 a hta (Nat.le_refl _)
              · have hEqK : (cert.stage a).toNat = k := by omega
                obtain ⟨w, hAw, hMask⟩ := hQT a hta
                let idx := cert.supportT a
                have hIdxLtArena : idx < cert.ruleArena.length :=
                  Decidable.byContradiction fun hge => by
                    rw [List.getElem?_eq_none (by omega)] at hAw; cases hAw
                have hIdxLtRules : idx < P.rules.length := by
                  by_cases hlt : idx < P.rules.length
                  · exact hlt
                  · have hZ := hPad idx (by omega) hIdxLtArena
                    rw [hZ, Option.some.injEq] at hAw
                    subst hAw
                    have hb32 := congrArg (fun x => x.getLsbD 32) hMask
                    simp at hb32
                obtain ⟨hArenaI, hValT, _, _⟩ := hRules idx hIdxLtRules
                rw [hArenaI, Option.some.injEq] at hAw
                subst hAw
                obtain ⟨hHead, hVT⟩ := packWfs_matchT hMask
                obtain ⟨hPos, hNeg⟩ := hValT hVT
                rw [← rounds_fix hWf a, ← gamma_fix hWf (wfPair P).2 a]
                apply T_iff.mpr
                refine ⟨P.rules[idx]'hIdxLtRules, List.getElem_mem hIdxLtRules, hHead, ?_, ?_⟩
                · intro b hb
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
                  obtain ⟨htb, hLex⟩ := hPos j hj
                  have hLexP := (lexLt64Gadget_sound hLex).mp rfl
                  rw [rounds_fix hWf _]
                  rw [hHead] at hLexP
                  rcases hLexP with hSlt | ⟨hSeq, hRlt⟩
                  · exact (ih _ (by omega)).1 _ htb (Nat.le_refl _)
                  · exact ihr _ (by omega) _ rfl htb (by rw [hSeq]; exact hSk)
                · intro d hd
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
                  obtain ⟨hud, hLtu⟩ := hNeg j hj
                  have hLtuEq := ltu64Gadget_sound hLtu
                  have hSlt : (cert.stage ((P.rules[idx]'hIdxLtRules).neg[j]'hj)).toNat < (cert.stage a).toNat := by
                    rw [← hHead]
                    by_cases hlt : (cert.stage ((P.rules[idx]'hIdxLtRules).neg[j]'hj)).toNat <
                        (cert.stage (P.rules[idx]'hIdxLtRules).concl).toNat
                    · exact hlt
                    · simp [hlt] at hLtuEq
                  exact (ih _ (by omega)).2 _ hud (Nat.le_refl _)
        have htK : ∀ a, t a = true → (cert.stage a).toNat ≤ k → (wfPair P).1 a = true :=
          fun a => hTruths (cert.rankT a).toNat a rfl
        refine ⟨htK, ?_⟩
        have hExcl : ∀ m a, u a = false → (cert.stage a).toNat ≤ k →
            stage P (wfPair P).1 m a = false := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm =>
              intro a hua hSk
              cases hSt : stage P (wfPair P).1 (m + 1) a with
              | false => rfl
              | true =>
                  rcases T_iff.mp hSt with ⟨r, hr, hConcl, hPos, hNeg⟩
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
                  have huc : u (P.rules[i]'hi).concl = false := by rw [hConcl]; exact hua
                  have hBlk := (hRules i hi).2.2.2 huc
                  split at hBlk
                  · obtain ⟨hj, htd, hLeq⟩ := hBlk
                    have hLeqEq := leq64Gadget_sound hLeq
                    have hLe : (cert.stage ((P.rules[i]'hi).neg[cert.blockerLitIdx i]'hj)).toNat ≤
                        (cert.stage (P.rules[i]'hi).concl).toNat := by
                      by_cases hle : (cert.stage ((P.rules[i]'hi).neg[cert.blockerLitIdx i]'hj)).toNat ≤
                          (cert.stage (P.rules[i]'hi).concl).toNat
                      · exact hle
                      · simp [hle] at hLeqEq
                    have hInWf := htK _ htd (by rw [hConcl] at hLe; omega)
                    have hNot := hNeg _ (List.getElem_mem hj)
                    rw [hInWf] at hNot; cases hNot
                  · obtain ⟨hj, hub, hLeq⟩ := hBlk
                    have hLeqEq := leq64Gadget_sound hLeq
                    have hLe : (cert.stage ((P.rules[i]'hi).pos[cert.blockerLitIdx i]'hj)).toNat ≤
                        (cert.stage (P.rules[i]'hi).concl).toNat := by
                      by_cases hle : (cert.stage ((P.rules[i]'hi).pos[cert.blockerLitIdx i]'hj)).toNat ≤
                          (cert.stage (P.rules[i]'hi).concl).toNat
                      · exact hle
                      · simp [hle] at hLeqEq
                    have hOut := ihm _ hub (by rw [hConcl] at hLe; omega)
                    have hIn := hPos _ (List.getElem_mem hj)
                    rw [hOut] at hIn; cases hIn
        exact hExcl (P.numAtoms + 1)
  have hTeq : SameSet t (wfPair P).1 := by
    intro a
    cases hta : t a with
    | true => exact ((hStages (cert.stage a).toNat).1 a hta (Nat.le_refl _)).symm
    | false =>
        cases hwa : (wfPair P).1 a with
        | false => rfl
        | true => have := hLeastT a hwa; rw [hta] at this; cases this
  have hUeqWf : SameSet u (wfPair P).2 := fun a =>
    (hUeq a).trans (gamma_congr P hTeq a)
  exact ⟨hTeq, hUeqWf, fun a => by simp [wfStatusOf, hTeq a, hUeqWf a]⟩

/-- **3-Valued Well-Founded Completeness Theorem (`rankedReasonsZk_wfs_complete`)**:
    Every well-formed normal logic program `P` (`P.numAtoms < 2^32`) admits an $O(|R|)$
    characteristic-2 `ZkSlab` certificate `cert : WfsZkCert` certifying its exact Van Gelder
    well-founded model `(wfPair P).1, (wfPair P).2`! -/
theorem rankedReasonsZk_wfs_complete {P : NormalProgram} (hWf : P.wf = true) :
    ∃ cert : WfsZkCert, WfsZkValid P (wfPair P).1 (wfPair P).2 cert := by
  classical
  have hNumLt32 : P.numAtoms < 2 ^ 32 := wf_numAtoms_lt hWf
  have hBoundLt64 : P.numAtoms + 1 < 2 ^ 64 := by omega
  let t := (wfPair P).1
  let u := (wfPair P).2
  let trueStageN : AtomId → Nat := fun a => firstNat (fun k => rounds P k a = true)
  let falseStageN : AtomId → Nat := fun a => firstNat (fun k => gamma P (rounds P k) a = false)
  let stageN : AtomId → Nat := fun a => if t a then trueStageN a else falseStageN a
  let rankTN : AtomId → Nat := fun a =>
    firstNat (fun n => stage P (gamma P (rounds P (trueStageN a - 1))) n a = true)
  let rankUN : AtomId → Nat := fun a => firstNat (fun n => stage P t n a = true)
  let stageW : AtomId → Word64 := fun a => BitVec.ofNat 64 (stageN a)
  let rankTW : AtomId → Word64 := fun a => BitVec.ofNat 64 (rankTN a)
  let rankUW : AtomId → Word64 := fun a => BitVec.ofNat 64 (rankUN a)
  have hStageT_toNat : ∀ a, t a = true → (stageW a).toNat = trueStageN a := by
    intro a hta
    have hLt : trueStageN a < 2 ^ 64 := firstNat_lt_64 hBoundLt64 (Nat.le_refl _) hta
    simp [stageW, stageN, hta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  have hStageF_toNat : ∀ a, u a = false → (stageW a).toNat = falseStageN a := by
    intro a hua
    have hta : t a = false := by
      cases ht : t a with
      | false => rfl
      | true =>
          have hSub : (wfPair P).2 a = true := wf_supported_sub_possible hWf a ht
          change u a = true at hSub
          rw [hua] at hSub; cases hSub
    have hLt : falseStageN a < 2 ^ 64 := firstNat_lt_64 hBoundLt64 (Nat.le_refl _) hua
    simp [stageW, stageN, hta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  have hRankT_toNat : ∀ a, t a = true → (rankTW a).toNat = rankTN a := by
    intro a hta
    have hSpec : rounds P (trueStageN a) a = true :=
      firstNat_spec (p := fun k => rounds P k a = true) ⟨P.numAtoms + 1, hta⟩
    have hPos : 0 < trueStageN a := by
      cases hts : trueStageN a with
      | zero => rw [hts] at hSpec; cases hSpec
      | succ _ => omega
    have hSub : trueStageN a - 1 + 1 = trueStageN a := by omega
    have hG : stage P (gamma P (rounds P (trueStageN a - 1))) (P.numAtoms + 1) a = true := by
      have : rounds P (trueStageN a - 1 + 1) a = true := by rw [hSub]; exact hSpec
      exact this
    have hLt : rankTN a < 2 ^ 64 := firstNat_lt_64 hBoundLt64 (Nat.le_refl _) hG
    simp [rankTW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  have hRankU_toNat : ∀ a, u a = true → (rankUW a).toNat = rankUN a := by
    intro a hua
    have hLt : rankUN a < 2 ^ 64 := firstNat_lt_64 hBoundLt64 (Nat.le_refl _) hua
    simp [rankUW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  let validT : Nat → Bool := fun i =>
    match P.rules[i]? with
    | none => false
    | some r =>
        r.pos.all (fun b =>
          t b && decide ((stageW b).toNat < (stageW r.concl).toNat ∨
            (stageW b = stageW r.concl ∧ (rankTW b).toNat < (rankTW r.concl).toNat))) &&
        r.neg.all (fun d => !u d && decide ((stageW d).toNat < (stageW r.concl).toNat))
  let validU : Nat → Bool := fun i =>
    match P.rules[i]? with
    | none => false
    | some r =>
        r.neg.all (fun d => !t d) &&
        r.pos.all (fun b => u b && decide ((rankUW b).toNat < (rankUW r.concl).toNat))
  let arena : List Word64 :=
    (List.range P.rules.length).map fun i =>
      match P.rules[i]? with
      | none => 0#64
      | some r => packWfsRuleSummary r.concl (validT i) (validU i)
  have hSuppTEx : ∀ a, t a = true →
      ∃ idx < P.rules.length, (P.rules[idx]?).map NormalRule.concl = some a ∧ validT idx = true := by
    intro a hta
    have hSpec : rounds P (trueStageN a) a = true :=
      firstNat_spec (p := fun k => rounds P k a = true) ⟨P.numAtoms + 1, hta⟩
    have hPos : 0 < trueStageN a := by
      cases hts : trueStageN a with
      | zero => rw [hts] at hSpec; cases hSpec
      | succ _ => omega
    have hSub : trueStageN a - 1 + 1 = trueStageN a := by omega
    have hG : stage P (gamma P (rounds P (trueStageN a - 1))) (P.numAtoms + 1) a = true := by
      have : rounds P (trueStageN a - 1 + 1) a = true := by rw [hSub]; exact hSpec
      exact this
    have hFirstR : stage P (gamma P (rounds P (trueStageN a - 1))) (rankTN a) a = true :=
      firstNat_spec (p := fun n => stage P (gamma P (rounds P (trueStageN a - 1))) n a = true) ⟨P.numAtoms + 1, hG⟩
    cases hrn : rankTN a with
    | zero => rw [hrn] at hFirstR; cases hFirstR
    | succ k =>
        rw [hrn] at hFirstR
        rcases T_iff.mp hFirstR with ⟨r, hr, hConcl, hPosB, hNegD⟩
        obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hr
        refine ⟨idx, hIdx, by simp [List.getElem?_eq_getElem hIdx, hConcl], ?_⟩
        simp only [validT, List.getElem?_eq_getElem hIdx, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        constructor
        · intro b hb
          have hStB := hPosB b hb
          have hGb : rounds P (trueStageN a) b = true := by
            rw [← hSub]
            exact stage_sub_gamma hWf (gamma P (rounds P (trueStageN a - 1))) k b hStB
          have htb : t b = true := rounds_sub_wf hWf (trueStageN a) b hGb
          have hSLe : trueStageN b ≤ trueStageN a := firstNat_le hGb
          refine ⟨htb, ?_⟩
          rw [hConcl, hStageT_toNat b htb, hStageT_toNat a hta]
          by_cases hSlt : trueStageN b < trueStageN a
          · exact Or.inl hSlt
          · have hSeqN : trueStageN b = trueStageN a := by omega
            have hSeqW : stageW b = stageW a := by
              apply BitVec.eq_of_toNat_eq
              rw [hStageT_toNat b htb, hStageT_toNat a hta, hSeqN]
            refine Or.inr ⟨hSeqW, ?_⟩
            rw [hRankT_toNat b htb, hRankT_toNat a hta, hrn]
            have hRle : rankTN b ≤ k := firstNat_le (by simpa [hSeqN] using hStB)
            omega
        · intro d hd
          have hNd := hNegD d hd
          have hud : u d = false := by
            cases hu : u d with
            | false => rfl
            | true =>
                have := gamma_anti P (rounds_sub_wf hWf (trueStageN a - 1)) d hu
                rw [hNd] at this; cases this
          refine ⟨hud, ?_⟩
          rw [hConcl, hStageF_toNat d hud, hStageT_toNat a hta]
          have hFLe : falseStageN d ≤ trueStageN a - 1 := firstNat_le hNd
          omega
  have hSuppUEx : ∀ a, u a = true →
      ∃ idx < P.rules.length, (P.rules[idx]?).map NormalRule.concl = some a ∧ validU idx = true := by
    intro a hua
    have hFirstU : stage P t (rankUN a) a = true :=
      firstNat_spec (p := fun n => stage P t n a = true) ⟨P.numAtoms + 1, hua⟩
    cases hrn : rankUN a with
    | zero => rw [hrn] at hFirstU; cases hFirstU
    | succ k =>
        rw [hrn] at hFirstU
        rcases T_iff.mp hFirstU with ⟨r, hr, hConcl, hPosB, hNegD⟩
        obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hr
        refine ⟨idx, hIdx, by simp [List.getElem?_eq_getElem hIdx, hConcl], ?_⟩
        simp only [validU, List.getElem?_eq_getElem hIdx, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨hNegD, fun b hb => ?_⟩
        have hStB := hPosB b hb
        have hub : u b = true := stage_sub_gamma hWf t k b hStB
        have hLe : rankUN b ≤ k := firstNat_le hStB
        refine ⟨hub, ?_⟩
        rw [hRankU_toNat b hub, hConcl, hRankU_toNat a hua, hrn]
        omega
  have hBlockerEx : ∀ (i : Nat) (hi : i < P.rules.length), u (P.rules[i]'hi).concl = false →
      ∃ (p : Bool × Nat),
        if p.1 then
          ∃ (hj : p.2 < (P.rules[i]'hi).neg.length),
            let d := (P.rules[i]'hi).neg[p.2]'hj
            t d = true ∧ (stageW d).toNat ≤ (stageW (P.rules[i]'hi).concl).toNat
        else
          ∃ (hj : p.2 < (P.rules[i]'hi).pos.length),
            let b := (P.rules[i]'hi).pos[p.2]'hj
            u b = false ∧ (stageW b).toNat ≤ (stageW (P.rules[i]'hi).concl).toNat := by
    intro i hi huc
    let r := P.rules[i]'hi
    have hNotG : gamma P (rounds P (falseStageN r.concl)) r.concl = false :=
      firstNat_spec (p := fun k => gamma P (rounds P k) r.concl = false) ⟨P.numAtoms + 1, huc⟩
    by_cases hNegEx : ∃ d ∈ r.neg, rounds P (falseStageN r.concl) d = true
    · obtain ⟨d, hd, hdm⟩ := hNegEx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      have htd : t (r.neg[j]'hj) = true := rounds_sub_wf hWf _ _ hdm
      refine ⟨(true, j), hj, htd, ?_⟩
      rw [hStageT_toNat _ htd, hStageF_toNat r.concl huc]
      exact firstNat_le hdm
    · have hPosEx : ∃ b ∈ r.pos, gamma P (rounds P (falseStageN r.concl)) b = false := by
        apply Classical.byContradiction
        intro hAllPos
        have hFire : T P (rounds P (falseStageN r.concl)) (gamma P (rounds P (falseStageN r.concl))) r.concl = true := by
          apply T_iff.mpr
          refine ⟨r, List.getElem_mem hi, rfl, ?_, ?_⟩
          · intro b hb
            cases hgb : gamma P (rounds P (falseStageN r.concl)) b with
            | true => rfl
            | false => exact False.elim (hAllPos ⟨b, hb, hgb⟩)
          · intro d hd
            cases hrd : rounds P (falseStageN r.concl) d with
            | false => rfl
            | true => exact False.elim (hNegEx ⟨d, hd, hrd⟩)
        rw [gamma_fix hWf _ r.concl] at hFire
        rw [hNotG] at hFire; cases hFire
      obtain ⟨b, hb, hgb⟩ := hPosEx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have hub : u (r.pos[j]'hj) = false := by
        cases hu : u (r.pos[j]'hj) with
        | false => rfl
        | true =>
            have := gamma_anti P (rounds_sub_wf hWf (falseStageN r.concl)) _ hu
            rw [hgb] at this; cases this
      refine ⟨(false, j), hj, hub, ?_⟩
      rw [hStageF_toNat _ hub, hStageF_toNat r.concl huc]
      exact firstNat_le hgb
  let suppTFn : AtomId → Nat := fun a =>
    if h : t a = true then Classical.choose (hSuppTEx a h) else 0
  let suppUFn : AtomId → Nat := fun a =>
    if h : u a = true then Classical.choose (hSuppUEx a h) else 0
  let lexWitFn : Nat → Nat → Word64 × Word64 × Word64 × Word64 × Word64 × Word64 := fun i j =>
    match P.rules[i]? with
    | none => (0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
    | some r =>
        match r.pos[j]? with
        | none => (0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
        | some b =>
            (borrowWord (stageW b) (stageW r.concl),
             borrowWord 0#64 (stageW b ^^^ stageW r.concl),
             borrowWord (rankTW b) (rankTW r.concl),
             if (stageW b).toNat < (stageW r.concl).toNat then 1#64 else 0#64,
             if stageW b = stageW r.concl then 1#64 else 0#64,
             if (rankTW b).toNat < (rankTW r.concl).toNat then 1#64 else 0#64)
  let negStageWitFn : Nat → Nat → Word64 := fun i j =>
    match P.rules[i]? with
    | none => 0#64
    | some r =>
        match r.neg[j]? with
        | none => 0#64
        | some d => borrowWord (stageW d) (stageW r.concl)
  let rankUPosWitFn : Nat → Nat → Word64 := fun i j =>
    match P.rules[i]? with
    | none => 0#64
    | some r =>
        match r.pos[j]? with
        | none => 0#64
        | some b => borrowWord (rankUW b) (rankUW r.concl)
  let blkPairFn : Nat → Bool × Nat := fun i =>
    if hi : i < P.rules.length then
      if hu : u (P.rules[i]'hi).concl = false then
        Classical.choose (hBlockerEx i hi hu)
      else (false, 0)
    else (false, 0)
  let blkIsNegFn : Nat → Bool := fun i => (blkPairFn i).1
  let blkIdxFn : Nat → Nat := fun i => (blkPairFn i).2
  let blkLeqWitFn : Nat → Word64 := fun i =>
    if hi : i < P.rules.length then
      let r := P.rules[i]'hi
      if blkIsNegFn i then
        match r.neg[blkIdxFn i]? with
        | none => 0#64
        | some d => borrowWord (stageW r.concl) (stageW d)
      else
        match r.pos[blkIdxFn i]? with
        | none => 0#64
        | some b => borrowWord (stageW r.concl) (stageW b)
    else 0#64
  refine ⟨⟨stageW, rankTW, rankUW, suppTFn, suppUFn, validT, validU, lexWitFn, negStageWitFn,
    rankUPosWitFn, blkIsNegFn, blkIdxFn, blkLeqWitFn, arena⟩, hWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hGe
    constructor
    · cases hta : (wfPair P).1 a with
      | false => rfl
      | true => have := rounds_bounded hWf (P.numAtoms + 1) a hta; omega
    · cases hua : (wfPair P).2 a with
      | false => rfl
      | true => have := gamma_bounded hWf t hua; omega
  · intro a
    unfold WordAndRowSat
    cases hta : (wfPair P).1 a with
    | false => simp
    | true => simp [wf_supported_sub_possible hWf a hta]
  · intro r hr
    unfold WordAndRowSat
    by_cases hf : fires (wfPair P).2 (wfPair P).1 r = true
    · obtain ⟨hp, hn⟩ := fires_iff.mp hf
      have hT : T P (wfPair P).2 (gamma P (wfPair P).2) r.concl = true := T_iff.mpr ⟨r, hr, rfl,
        fun b hb => by rw [rounds_fix hWf b]; exact hp b hb, hn⟩
      have hG : gamma P (wfPair P).2 r.concl = true := by rw [← gamma_fix hWf (wfPair P).2 r.concl]; exact hT
      have htc : (wfPair P).1 r.concl = true := by rw [← rounds_fix hWf r.concl]; exact hG
      simp [hf, htc]
    · simp [hf]
  · simp [arena]
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [show arena[i]? = some (match P.rules[i]? with | none => 0#64 | some r => packWfsRuleSummary r.concl (validT i) (validU i))
        from getElem?_map_range P.rules.length _ hi]
      rw [List.getElem?_eq_getElem hi]
    · intro hVT
      simp only [validT, List.getElem?_eq_getElem hi, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hVT
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · obtain ⟨htb, hLex⟩ := hVT.1 ((P.rules[i]'hi).pos[j]'hj) (List.getElem_mem hj)
        refine ⟨htb, ?_⟩
        dsimp only [lexWitFn]
        rw [List.getElem?_eq_getElem hi]; dsimp only
        rw [List.getElem?_eq_getElem hj]; dsimp only
        refine ⟨ltu64Gadget_complete _ _, eq64Gadget_complete _ _, ltu64Gadget_complete _ _, ?_⟩
        unfold WordAndRowSat
        rcases hLex with hlt | ⟨heq, hr⟩
        · simp [hlt]
        · simp [heq, hr]
      · obtain ⟨hud, hLt⟩ := hVT.2 ((P.rules[i]'hi).neg[j]'hj) (List.getElem_mem hj)
        refine ⟨hud, ?_⟩
        dsimp only [negStageWitFn]
        rw [List.getElem?_eq_getElem hi]; dsimp only
        rw [List.getElem?_eq_getElem hj]; dsimp only
        simpa [hLt] using ltu64Gadget_complete (stageW ((P.rules[i]'hi).neg[j]'hj)) (stageW (P.rules[i]'hi).concl)
    · intro hVU
      simp only [validU, List.getElem?_eq_getElem hi, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hVU
      refine ⟨hVU.1, fun j hj => ?_⟩
      obtain ⟨hub, hLt⟩ := hVU.2 ((P.rules[i]'hi).pos[j]'hj) (List.getElem_mem hj)
      refine ⟨hub, ?_⟩
      dsimp only [rankUPosWitFn]
      rw [List.getElem?_eq_getElem hi]; dsimp only
      rw [List.getElem?_eq_getElem hj]; dsimp only
      simpa [hLt] using ltu64Gadget_complete (rankUW ((P.rules[i]'hi).pos[j]'hj)) (rankUW (P.rules[i]'hi).concl)
    · intro huc
      have huc' : u (P.rules[i]'hi).concl = false := huc
      have hPairEq : blkPairFn i = Classical.choose (hBlockerEx i hi huc') := by
        simp [blkPairFn, hi, huc']
      have hSpec := Classical.choose_spec (hBlockerEx i hi huc')
      rw [← hPairEq] at hSpec
      dsimp only
      change if (blkPairFn i).1 = true then _ else _
      cases hB : (blkPairFn i).1 with
      | true =>
          rw [hB] at hSpec
          simp only [↓reduceIte] at hSpec ⊢
          obtain ⟨hj, htd, hLe⟩ := hSpec
          refine ⟨hj, htd, ?_⟩
          have hWit : blkLeqWitFn i = borrowWord (stageW (P.rules[i]'hi).concl)
              (stageW ((P.rules[i]'hi).neg[(blkPairFn i).2]'hj)) := by
            simp only [blkLeqWitFn, blkIsNegFn, blkIdxFn, hi, ↓reduceDIte, hB, ↓reduceIte,
              List.getElem?_eq_getElem hj]
          rw [hWit]
          dsimp only [blkIdxFn]
          simpa [hLe] using leq64Gadget_complete (stageW ((P.rules[i]'hi).neg[(blkPairFn i).2]'hj)) (stageW (P.rules[i]'hi).concl)
      | false =>
          rw [hB] at hSpec
          simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
          obtain ⟨hj, hub, hLe⟩ := hSpec
          refine ⟨hj, hub, ?_⟩
          have hWit : blkLeqWitFn i = borrowWord (stageW (P.rules[i]'hi).concl)
              (stageW ((P.rules[i]'hi).pos[(blkPairFn i).2]'hj)) := by
            simp only [blkLeqWitFn, blkIsNegFn, blkIdxFn, hi, ↓reduceDIte, hB, Bool.false_eq_true, ↓reduceIte,
              List.getElem?_eq_getElem hj]
          rw [hWit]
          dsimp only [blkIdxFn]
          simpa [hLe] using leq64Gadget_complete (stageW ((P.rules[i]'hi).pos[(blkPairFn i).2]'hj)) (stageW (P.rules[i]'hi).concl)
  · intro i hGe hLt
    simp [arena] at hLt
    omega
  · intro a hta
    have hta' : t a = true := hta
    have hDef : suppTFn a = Classical.choose (hSuppTEx a hta') := by simp [suppTFn, hta']
    have hSpec := Classical.choose_spec (hSuppTEx a hta')
    have hIdx : suppTFn a < P.rules.length := by rw [hDef]; exact hSpec.1
    have hHead : (P.rules[suppTFn a]'hIdx).concl = a := by
      have hMap : (P.rules[suppTFn a]?).map NormalRule.concl = some a := by
        rw [hDef]; exact hSpec.2.1
      simp only [List.getElem?_eq_getElem hIdx, Option.map_some, Option.some.injEq] at hMap
      exact hMap
    have hVT : validT (suppTFn a) = true := by rw [hDef]; exact hSpec.2.2
    refine ⟨packWfsRuleSummary a true (validU (suppTFn a)), ?_, packWfs_maskT_eq a (validU (suppTFn a))⟩
    dsimp only
    rw [show arena[suppTFn a]? = some (match P.rules[suppTFn a]? with | none => 0#64 | some r => packWfsRuleSummary r.concl (validT (suppTFn a)) (validU (suppTFn a)))
      from getElem?_map_range P.rules.length _ hIdx]
    rw [List.getElem?_eq_getElem hIdx]; dsimp only
    rw [hHead, hVT]
  · intro a hua
    have hua' : u a = true := hua
    have hDef : suppUFn a = Classical.choose (hSuppUEx a hua') := by simp [suppUFn, hua']
    have hSpec := Classical.choose_spec (hSuppUEx a hua')
    have hIdx : suppUFn a < P.rules.length := by rw [hDef]; exact hSpec.1
    have hHead : (P.rules[suppUFn a]'hIdx).concl = a := by
      have hMap : (P.rules[suppUFn a]?).map NormalRule.concl = some a := by
        rw [hDef]; exact hSpec.2.1
      simp only [List.getElem?_eq_getElem hIdx, Option.map_some, Option.some.injEq] at hMap
      exact hMap
    have hVU : validU (suppUFn a) = true := by rw [hDef]; exact hSpec.2.2
    refine ⟨packWfsRuleSummary a (validT (suppUFn a)) true, ?_, packWfs_maskU_eq a (validT (suppUFn a))⟩
    dsimp only
    rw [show arena[suppUFn a]? = some (match P.rules[suppUFn a]? with | none => 0#64 | some r => packWfsRuleSummary r.concl (validT (suppUFn a)) (validU (suppUFn a)))
      from getElem?_map_range P.rules.length _ hIdx]
    rw [List.getElem?_eq_getElem hIdx]; dsimp only
    rw [hHead, hVU]

/-! ## 5. Refutation Theorems (`positive_cycle_refused`, `self_defeating_odd_loop_refused`) & Defeasible `Bushel` Grant -/

/-- Self-justifying positive cycle program: `p :- p` (atom `0`). -/
def posCycleProg : NormalProgram :=
  ⟨1, [⟨0, [0], []⟩]⟩

/-- **Positive Cycle Refutation (`positive_cycle_refused`)**:
    On `p :- p`:
    1. NO characteristic-2 `ZkSlab` certificate (for ANY `Word64` ranks!) can justify `p = true`
       as a 2-valued Gelfond–Lifschitz stable model;
    2. In 3-valued well-founded semantics, EVERY valid `ZkSlab` certificate classifies `p` as
       `.unsupported`! -/
theorem positive_cycle_refused :
    (∀ cert : GlZkCert, ¬ GlZkValid posCycleProg (fun a => a == 0) cert) ∧
    (∀ t u cert, WfsZkValid posCycleProg t u cert → wfStatusOf t u 0 = .unsupported) := by
  constructor
  · intro cert hValid
    have hEq := rankedReasonsZk_gl_sound hValid 0
    have hGamma : gamma posCycleProg (fun a => a == 0) 0 = false := by decide
    simp [hGamma] at hEq
  · intro t u cert hValid
    have hSt := (rankedReasonsZk_wfs_sound hValid).2.2 0
    have hWf : wfStatusOf (wfPair posCycleProg).1 (wfPair posCycleProg).2 0 = .unsupported := by decide
    exact hSt.trans hWf

/-- Self-defeating odd negative loop program: `p :- not p` (atom `0`). -/
def oddLoopProg : NormalProgram :=
  ⟨1, [⟨0, [], [0]⟩]⟩

/-- **Self-Defeating Odd Loop Refutation (`self_defeating_odd_loop_refused`)**:
    On `p :- not p`:
    1. **2-Valued GL**: NO candidate model `M` (neither `p = true` nor `p = false`) admits ANY
       valid `ZkSlab` certificate (`∀ M cert, ¬ GlZkValid oddLoopProg M cert`)!
    2. **3-Valued WFS**: A valid `ZkSlab` certificate EXISTS, and EVERY valid WFS certificate
       classifies `p` as `.undefined`! -/
theorem self_defeating_odd_loop_refused :
    (∀ (M : AtomSet) (cert : GlZkCert), ¬ GlZkValid oddLoopProg M cert) ∧
    (∃ t u cert, WfsZkValid oddLoopProg t u cert) ∧
    (∀ t u cert, WfsZkValid oddLoopProg t u cert → wfStatusOf t u 0 = .undefined) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M cert hValid
    have hEq := rankedReasonsZk_gl_sound hValid 0
    cases hM0 : M 0 with
    | true =>
        have hG : gamma oddLoopProg M 0 = false := by
          simp [gamma, stage, T, fires, oddLoopProg, hM0]
        rw [hM0, hG] at hEq; cases hEq
    | false =>
        have hG : gamma oddLoopProg M 0 = true := by
          simp [gamma, stage, T, fires, oddLoopProg, hM0]
        rw [hM0, hG] at hEq; cases hEq
  · exact ⟨(wfPair oddLoopProg).1, (wfPair oddLoopProg).2,
      rankedReasonsZk_wfs_complete (P := oddLoopProg) (by decide)⟩
  · intro t u cert hValid
    have hSt := (rankedReasonsZk_wfs_sound hValid).2.2 0
    have hWf : wfStatusOf (wfPair oddLoopProg).1 (wfPair oddLoopProg).2 0 = .undefined := by decide
    exact hSt.trans hWf

/-- Competing even negative cycle program: `a :- not b`, `b :- not a` (atoms `0`, `1`). -/
def evenNegCycleProg : NormalProgram :=
  ⟨2, [⟨0, [], [1]⟩, ⟨1, [], [0]⟩]⟩

/-- **Even Negative Cycle Pinning (`even_neg_cycle_wfs_refuses_2valued_choice`)**:
    Because `WfsZkValid` enforces the alternating falsehood/stage rank `stage : AtomId → Word64`
    (not merely dual Horn rankings!), on `(a :- not b, b :- not a)`:
    1. BOTH 2-valued models `{a}` and `{b}` ARE valid Gelfond–Lifschitz equilibria (`GlZkValid`);
    2. NEITHER cheating 2-valued model `{a}` nor `{b}` is accepted by 3-valued `WfsZkValid` for
       ANY rank witness `cert`;
    3. EVERY valid `WfsZkValid` certificate uniquely classifies BOTH `a` and `b` as `.undefined`! -/
theorem even_neg_cycle_wfs_refuses_2valued_choice :
    (∃ cert, GlZkValid evenNegCycleProg (fun a => a == 0) cert) ∧
    (∃ cert, GlZkValid evenNegCycleProg (fun a => a == 1) cert) ∧
    (∀ cert, ¬ WfsZkValid evenNegCycleProg (fun a => a == 0) (fun a => a == 0) cert) ∧
    (∀ cert, ¬ WfsZkValid evenNegCycleProg (fun a => a == 1) (fun a => a == 1) cert) ∧
    (∀ t u cert, WfsZkValid evenNegCycleProg t u cert →
      wfStatusOf t u 0 = .undefined ∧ wfStatusOf t u 1 = .undefined) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply rankedReasonsZk_gl_complete (by decide)
    intro a
    by_cases h0 : a = 0
    · subst h0; decide
    · by_cases h1 : a = 1
      · subst h1; decide
      · have hNe0 : (a == 0) = false := beq_eq_false_iff_ne.mpr h0
        have hNe0' : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h0)
        have hNe1' : (1 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
        simp [gamma, stage, T, fires, evenNegCycleProg, hNe0, hNe0', hNe1']
  · apply rankedReasonsZk_gl_complete (by decide)
    intro a
    by_cases h0 : a = 0
    · subst h0; decide
    · by_cases h1 : a = 1
      · subst h1; decide
      · have hNe1 : (a == 1) = false := beq_eq_false_iff_ne.mpr h1
        have hNe0' : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h0)
        have hNe1' : (1 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
        simp [gamma, stage, T, fires, evenNegCycleProg, hNe1, hNe0', hNe1']
  · intro cert hValid
    have h0 := (rankedReasonsZk_wfs_sound hValid).1 0
    have hWf0 : (wfPair evenNegCycleProg).1 0 = false := by decide
    simp [hWf0] at h0
  · intro cert hValid
    have h1 := (rankedReasonsZk_wfs_sound hValid).1 1
    have hWf1 : (wfPair evenNegCycleProg).1 1 = false := by decide
    simp [hWf1] at h1
  · intro t u cert hValid
    have hS := (rankedReasonsZk_wfs_sound hValid).2.2
    exact ⟨(hS 0).trans (by decide), (hS 1).trans (by decide)⟩

/-- Defeasible `Bushel` capability authorization program:
    atom `0` = `delegated`, atom `1` = `revoked`, atom `2` = `grant`.
    Rule: `grant :- delegated, not revoked`. -/
def bushelGrantProg (revokedPresent : Bool) : NormalProgram :=
  let facts : List AtomId := if revokedPresent then [0, 1] else [0]
  NormalProgram.withFacts 3 facts [⟨2, [0], [1]⟩]

/-- **Defeasible `Bushel` Capability Authorization Theorem**:
    * Without `revoked`: `grant` (`2`) is `.supported` in WFS and certified in GL;
    * Once `revoked` (`1`) is asserted: `grant` (`2`) becomes `.unsupported` and any GL claim
      setting `grant = true` is refused! -/
theorem bushelGrant_defeasible_authorization :
    wfStatusOf (wfPair (bushelGrantProg false)).1 (wfPair (bushelGrantProg false)).2 2 = .supported ∧
    wfStatusOf (wfPair (bushelGrantProg true)).1 (wfPair (bushelGrantProg true)).2 2 = .unsupported ∧
    (∀ cert : GlZkCert, ¬ GlZkValid (bushelGrantProg true) (fun a => a == 0 || a == 1 || a == 2) cert) := by
  refine ⟨by decide, by decide, ?_⟩
  intro cert hValid
  have hEq := rankedReasonsZk_gl_sound hValid 2
  have hG : gamma (bushelGrantProg true) (fun a => a == 0 || a == 1 || a == 2) 2 = false := by decide
  simp [hG] at hEq


def checkAndRow (a b c : Word64) : Bool := decide ((a &&& b) = c)

theorem andRow_of_check {a b c : Word64} (h : checkAndRow a b c = true) : WordAndRowSat a b c :=
  (bitvec_xor_eq_zero_iff _ _).mpr (of_decide_eq_true h)

/-- Read the borrow word and result from the two checked rows. -/
theorem checked_ltu64 {x y c res : Word64}
    (h : (checkAndRow (x ^^^ y) (y ^^^ (c <<< 1)) ((c <<< 1) ^^^ c) &&
      checkAndRow 0#64 0#64 (res ^^^ (c >>> 63))) = true) :
    res = if x.toNat < y.toNat then 1#64 else 0#64 := by
  obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
  exact ltu64Gadget_sound (x := x) (y := y) (c := c) ⟨andRow_of_check hb, andRow_of_check hr⟩

end Dsig.Certs.RankedReasonsZk
